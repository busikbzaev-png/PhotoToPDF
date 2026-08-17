from __future__ import annotations

import os
import re
import sys
import shutil
import tempfile
import threading
import queue
import subprocess
from dataclasses import dataclass
from datetime import datetime
from pathlib import Path
from typing import Iterable

import tkinter as tk
from tkinter import ttk, filedialog, messagebox
from tkinter.scrolledtext import ScrolledText

from PIL import Image, ImageOps, ImageFont, ImageDraw


APP_NAME = "Фото → PDF"
ALLOWED_EXTENSIONS = {".jpg", ".jpeg", ".png", ".webp", ".tif", ".tiff"}
FILE_TYPES = [
    ("Изображения", "*.jpg *.jpeg *.png *.webp *.tif *.tiff"),
    ("JPG", "*.jpg *.jpeg"),
    ("PNG", "*.png"),
    ("WEBP", "*.webp"),
    ("TIFF", "*.tif *.tiff"),
    ("Все файлы", "*.*"),
]

A4_PORTRAIT = (595.2756, 841.8898)
A4_LANDSCAPE = (841.8898, 595.2756)


@dataclass(frozen=True)
class QualityPreset:
    max_side_px: int
    jpeg_quality: int
    subsampling: int


QUALITY_PRESETS = {
    "Высокое качество": QualityPreset(max_side_px=6000, jpeg_quality=95, subsampling=0),
    "Оптимальное": QualityPreset(max_side_px=3200, jpeg_quality=90, subsampling=1),
    "Компактный PDF": QualityPreset(max_side_px=1800, jpeg_quality=80, subsampling=2),
}


def natural_key(value: str):
    parts = re.split(r"(\d+)", value.casefold())
    return [int(p) if p.isdigit() else p for p in parts]


def natural_sort_paths(paths: Iterable[Path]) -> list[Path]:
    return sorted(paths, key=lambda p: (natural_key(p.name), str(p).casefold()))


def human_size(size: int) -> str:
    units = ["Б", "КБ", "МБ", "ГБ"]
    value = float(size)
    for unit in units:
        if value < 1024 or unit == units[-1]:
            if unit == "Б":
                return f"{int(value)} {unit}"
            return f"{value:.1f} {unit}"
        value /= 1024
    return f"{size} Б"


def find_bold_font(size: int):
    candidates = []
    if sys.platform.startswith("win"):
        windir = os.environ.get("WINDIR", r"C:\Windows")
        fonts = Path(windir) / "Fonts"
        candidates.extend([
            fonts / "segoeuib.ttf",
            fonts / "arialbd.ttf",
            fonts / "calibrib.ttf",
            fonts / "tahomabd.ttf",
        ])
    candidates.extend([
        Path("/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"),
        Path("/Library/Fonts/Arial Bold.ttf"),
    ])
    for path in candidates:
        try:
            if path.exists():
                return ImageFont.truetype(str(path), size=size), True
        except OSError:
            pass
    return ImageFont.load_default(), False


def make_header_jpeg(photo_number: int, page_width_pt: float, page_height_pt: float, header_height_pt: float) -> tuple[bytes, int, int]:
    scale = 3.0
    width_px = max(1200, int(page_width_pt * scale))
    height_px = max(150, int(header_height_pt * scale))
    image = Image.new("RGB", (width_px, height_px), "white")
    draw = ImageDraw.Draw(image)

    font_size = max(48, int(height_px * 0.48))
    font, supports_cyrillic = find_bold_font(font_size)
    label = f"ФОТО №{photo_number}" if supports_cyrillic else f"PHOTO #{photo_number}"

    bbox = draw.textbbox((0, 0), label, font=font)
    text_w = bbox[2] - bbox[0]
    text_h = bbox[3] - bbox[1]
    x = (width_px - text_w) / 2
    y = (height_px - text_h) / 2 - bbox[1]
    draw.text((x, y), label, font=font, fill="black")

    import io
    buffer = io.BytesIO()
    image.save(buffer, format="JPEG", quality=92, optimize=True, subsampling=0)
    data = buffer.getvalue()
    image.close()
    buffer.close()
    return data, width_px, height_px


def normalize_to_rgb(image: Image.Image) -> Image.Image:
    if image.mode == "RGB":
        return image.copy()
    if image.mode in ("RGBA", "LA") or "transparency" in image.info:
        rgba = image.convert("RGBA")
        background = Image.new("RGB", rgba.size, "white")
        background.paste(rgba, mask=rgba.getchannel("A"))
        rgba.close()
        return background
    return image.convert("RGB")


def prepare_photo_jpeg(source: Path, destination: Path, preset: QualityPreset) -> tuple[int, int]:
    with Image.open(source) as original:
        try:
            original.seek(0)
        except (EOFError, AttributeError):
            pass

        # JPEG draft can reduce peak RAM for very large JPEGs before full decoding.
        try:
            if (original.format or "").upper() in {"JPEG", "MPO"}:
                original.draft("RGB", (preset.max_side_px, preset.max_side_px))
        except Exception:
            pass

        oriented = ImageOps.exif_transpose(original)
        try:
            oriented.load()
            rgb = normalize_to_rgb(oriented)
        finally:
            if oriented is not original:
                oriented.close()

    try:
        width, height = rgb.size
        largest = max(width, height)
        if largest > preset.max_side_px:
            ratio = preset.max_side_px / largest
            new_size = (
                max(1, round(width * ratio)),
                max(1, round(height * ratio)),
            )
            resized = rgb.resize(new_size, Image.Resampling.LANCZOS)
            rgb.close()
            rgb = resized

        width, height = rgb.size
        rgb.save(
            destination,
            format="JPEG",
            quality=preset.jpeg_quality,
            subsampling=preset.subsampling,
            optimize=True,
            progressive=False,
        )
        return width, height
    finally:
        rgb.close()


class StreamingPhotoPDF:
    """Minimal streaming PDF writer.

    Each page contains two JPEG XObjects: a numbered header and the photo.
    Image bytes are copied to the PDF immediately, so previous decoded photos
    are not retained in RAM.
    """

    def __init__(self, partial_path: Path):
        self.partial_path = partial_path
        self.file = open(partial_path, "wb")
        self.offsets: dict[int, int] = {}
        self.next_object = 3  # 1 = Catalog, 2 = Pages (written at the end)
        self.page_objects: list[int] = []
        self.closed = False

        self.file.write(b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n")
        self._write_object(1, b"<< /Type /Catalog /Pages 2 0 R >>")

    def _reserve_object(self) -> int:
        number = self.next_object
        self.next_object += 1
        return number

    def _begin_object(self, number: int):
        self.offsets[number] = self.file.tell()
        self.file.write(f"{number} 0 obj\n".encode("ascii"))

    def _end_object(self):
        self.file.write(b"\nendobj\n")

    def _write_object(self, number: int, body: bytes):
        self._begin_object(number)
        self.file.write(body)
        self._end_object()

    def _write_jpeg_stream_from_file(self, number: int, jpeg_path: Path, width: int, height: int):
        length = jpeg_path.stat().st_size
        header = (
            f"<< /Type /XObject /Subtype /Image /Width {width} /Height {height} "
            f"/ColorSpace /DeviceRGB /BitsPerComponent 8 /Filter /DCTDecode /Length {length} >>\nstream\n"
        ).encode("ascii")
        self._begin_object(number)
        self.file.write(header)
        with open(jpeg_path, "rb") as src:
            shutil.copyfileobj(src, self.file, length=1024 * 1024)
        self.file.write(b"\nendstream")
        self._end_object()

    def _write_jpeg_stream_from_bytes(self, number: int, jpeg_bytes: bytes, width: int, height: int):
        header = (
            f"<< /Type /XObject /Subtype /Image /Width {width} /Height {height} "
            f"/ColorSpace /DeviceRGB /BitsPerComponent 8 /Filter /DCTDecode /Length {len(jpeg_bytes)} >>\nstream\n"
        ).encode("ascii")
        self._begin_object(number)
        self.file.write(header)
        self.file.write(jpeg_bytes)
        self.file.write(b"\nendstream")
        self._end_object()

    def add_photo_page(self, jpeg_path: Path, image_width_px: int, image_height_px: int, photo_number: int):
        if image_width_px > image_height_px:
            page_w, page_h = A4_LANDSCAPE
        else:
            page_w, page_h = A4_PORTRAIT

        header_h = 52.0
        margin = 14.0
        available_w = page_w - 2 * margin
        available_h = page_h - header_h - 2 * margin
        scale = min(available_w / image_width_px, available_h / image_height_px)
        draw_w = image_width_px * scale
        draw_h = image_height_px * scale
        x = (page_w - draw_w) / 2
        y = margin + (available_h - draw_h) / 2

        photo_obj = self._reserve_object()
        header_obj = self._reserve_object()
        content_obj = self._reserve_object()
        page_obj = self._reserve_object()

        self._write_jpeg_stream_from_file(photo_obj, jpeg_path, image_width_px, image_height_px)
        header_bytes, header_w_px, header_h_px = make_header_jpeg(photo_number, page_w, page_h, header_h)
        self._write_jpeg_stream_from_bytes(header_obj, header_bytes, header_w_px, header_h_px)

        content = (
            "q\n"
            f"{draw_w:.4f} 0 0 {draw_h:.4f} {x:.4f} {y:.4f} cm\n"
            "/ImPhoto Do\n"
            "Q\n"
            "q\n"
            f"{page_w:.4f} 0 0 {header_h:.4f} 0 {page_h - header_h:.4f} cm\n"
            "/ImHeader Do\n"
            "Q\n"
            "0.82 G\n0.6 w\n"
            f"0 {page_h - header_h:.4f} m {page_w:.4f} {page_h - header_h:.4f} l S\n"
        ).encode("ascii")
        self._begin_object(content_obj)
        self.file.write(f"<< /Length {len(content)} >>\nstream\n".encode("ascii"))
        self.file.write(content)
        self.file.write(b"endstream")
        self._end_object()

        page_body = (
            f"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {page_w:.4f} {page_h:.4f}] "
            f"/Resources << /XObject << /ImPhoto {photo_obj} 0 R /ImHeader {header_obj} 0 R >> >> "
            f"/Contents {content_obj} 0 R >>"
        ).encode("ascii")
        self._write_object(page_obj, page_body)
        self.page_objects.append(page_obj)

    def finish(self):
        if self.closed:
            return
        kids = " ".join(f"{n} 0 R" for n in self.page_objects)
        pages_body = f"<< /Type /Pages /Kids [{kids}] /Count {len(self.page_objects)} >>".encode("ascii")
        self._write_object(2, pages_body)

        xref_offset = self.file.tell()
        max_obj = self.next_object - 1
        self.file.write(f"xref\n0 {max_obj + 1}\n".encode("ascii"))
        self.file.write(b"0000000000 65535 f \n")
        for obj_num in range(1, max_obj + 1):
            offset = self.offsets.get(obj_num)
            if offset is None:
                self.file.write(b"0000000000 00000 f \n")
            else:
                self.file.write(f"{offset:010d} 00000 n \n".encode("ascii"))

        trailer = (
            f"trailer\n<< /Size {max_obj + 1} /Root 1 0 R >>\n"
            f"startxref\n{xref_offset}\n%%EOF\n"
        ).encode("ascii")
        self.file.write(trailer)
        self.file.flush()
        try:
            os.fsync(self.file.fileno())
        except OSError:
            pass
        self.file.close()
        self.closed = True

    def abort(self):
        if not self.closed:
            try:
                self.file.close()
            except Exception:
                pass
            self.closed = True
        try:
            self.partial_path.unlink(missing_ok=True)
        except Exception:
            pass


class PhotoPdfApp:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title(APP_NAME)
        self.root.geometry("780x520")
        self.root.minsize(720, 500)

        self.files: list[Path] = []
        self.output_dir: Path | None = None
        self.last_output: Path | None = None
        self.worker_queue: queue.Queue = queue.Queue()
        self.processing = False

        self._build_ui()
        self.root.after(100, self._poll_queue)
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

    def _build_ui(self):
        outer = ttk.Frame(self.root, padding=18)
        outer.pack(fill="both", expand=True)

        title = ttk.Label(outer, text="Фотографии → один нумерованный PDF", font=("Segoe UI", 16, "bold"))
        title.pack(anchor="w", pady=(0, 6))
        subtitle = ttk.Label(
            outer,
            text="1 фотография = 1 страница. Нумерация: ФОТО №1, ФОТО №2, ФОТО №3…",
        )
        subtitle.pack(anchor="w", pady=(0, 16))

        choose_frame = ttk.Frame(outer)
        choose_frame.pack(fill="x")

        self.folder_button = ttk.Button(choose_frame, text="Выбрать папку", command=self.choose_folder)
        self.folder_button.pack(side="left")
        self.files_button = ttk.Button(choose_frame, text="Выбрать фотографии", command=self.choose_files)
        self.files_button.pack(side="left", padx=(10, 0))

        self.selection_label = ttk.Label(outer, text="Фотографии пока не выбраны", wraplength=720)
        self.selection_label.pack(fill="x", anchor="w", pady=(14, 14))

        settings = ttk.LabelFrame(outer, text="Качество PDF", padding=12)
        settings.pack(fill="x", pady=(0, 14))
        self.quality_var = tk.StringVar(value="Оптимальное")
        self.quality_combo = ttk.Combobox(
            settings,
            textvariable=self.quality_var,
            values=list(QUALITY_PRESETS.keys()),
            state="readonly",
            width=28,
        )
        self.quality_combo.pack(side="left")
        ttk.Label(
            settings,
            text="По умолчанию: хороший баланс качества и размера для анализа фотографий.",
        ).pack(side="left", padx=(14, 0))

        self.create_button = ttk.Button(outer, text="Создать PDF", command=self.start_creation, state="disabled")
        self.create_button.pack(fill="x", ipady=7, pady=(0, 16))

        progress_box = ttk.LabelFrame(outer, text="Прогресс", padding=12)
        progress_box.pack(fill="x")
        self.progress = ttk.Progressbar(progress_box, orient="horizontal", mode="determinate", maximum=100)
        self.progress.pack(fill="x")
        self.progress_label = ttk.Label(progress_box, text="Ожидание")
        self.progress_label.pack(anchor="w", pady=(8, 0))

        result = ttk.Frame(outer)
        result.pack(fill="x", pady=(18, 0))
        self.done_label = ttk.Label(result, text="", font=("Segoe UI", 11, "bold"))
        self.done_label.pack(side="left")
        self.open_pdf_button = ttk.Button(result, text="Открыть PDF", command=self.open_pdf, state="disabled")
        self.open_pdf_button.pack(side="right")
        self.open_folder_button = ttk.Button(result, text="Открыть папку", command=self.open_folder, state="disabled")
        self.open_folder_button.pack(side="right", padx=(0, 10))

    def choose_folder(self):
        folder = filedialog.askdirectory(title="Выберите папку с фотографиями")
        if not folder:
            return
        folder_path = Path(folder)
        files = [p for p in folder_path.iterdir() if p.is_file() and p.suffix.casefold() in ALLOWED_EXTENSIONS]
        self._set_files(files, folder_path)

    def choose_files(self):
        selected = filedialog.askopenfilenames(title="Выберите фотографии", filetypes=FILE_TYPES)
        if not selected:
            return
        files = [Path(p) for p in selected if Path(p).suffix.casefold() in ALLOWED_EXTENSIONS]
        output_dir = files[0].parent if files else None
        self._set_files(files, output_dir)

    def _set_files(self, files: list[Path], output_dir: Path | None):
        files = natural_sort_paths(files)
        self.files = files
        self.output_dir = output_dir
        self.last_output = None
        self.progress["value"] = 0
        self.progress_label.config(text="Ожидание")
        self.done_label.config(text="")
        self.open_pdf_button.config(state="disabled")
        self.open_folder_button.config(state="disabled")

        if not files:
            self.selection_label.config(text="В выбранном месте не найдено поддерживаемых фотографий.")
            self.create_button.config(state="disabled")
            messagebox.showwarning("Нет фотографий", "Не найдены JPG, JPEG, PNG, WEBP, TIFF.")
            return

        first = files[0].name
        last = files[-1].name
        self.selection_label.config(
            text=f"Выбрано: {len(files)} фото. Естественная сортировка: {first} … {last}\nPDF будет создан в: {output_dir}"
        )
        self.create_button.config(state="normal")

    def _make_output_path(self) -> Path | None:
        if not self.output_dir:
            return None
        stamp = datetime.now().strftime("%Y-%m-%d_%H-%M")
        candidate = self.output_dir / f"photos_{stamp}.pdf"
        if candidate.exists():
            overwrite = messagebox.askyesno(
                "Файл уже существует",
                f"Файл уже существует:\n{candidate}\n\nПерезаписать его?",
            )
            if overwrite:
                return candidate
            index = 2
            while True:
                alternative = self.output_dir / f"photos_{stamp}_{index}.pdf"
                if not alternative.exists():
                    return alternative
                index += 1
        return candidate

    def start_creation(self):
        if self.processing or not self.files:
            return
        output_path = self._make_output_path()
        if output_path is None:
            return

        preset = QUALITY_PRESETS[self.quality_var.get()]
        files_snapshot = list(self.files)

        self.processing = True
        self._set_controls_enabled(False)
        self.done_label.config(text="")
        self.last_output = None
        self.progress["value"] = 0
        self.progress_label.config(text=f"Обработано 0 из {len(files_snapshot)}")

        thread = threading.Thread(
            target=self._worker,
            args=(files_snapshot, output_path, preset),
            daemon=True,
        )
        thread.start()

    def _worker(self, files: list[Path], output_path: Path, preset: QualityPreset):
        partial_path = output_path.with_suffix(output_path.suffix + ".part")
        partial_path.unlink(missing_ok=True)
        writer = None
        failed: list[tuple[str, str]] = []
        total = len(files)

        try:
            writer = StreamingPhotoPDF(partial_path)
            with tempfile.TemporaryDirectory(prefix="photo_pdf_") as temp_dir:
                temp_path = Path(temp_dir) / "current.jpg"

                for attempted, source in enumerate(files, start=1):
                    temp_path.unlink(missing_ok=True)
                    try:
                        width, height = prepare_photo_jpeg(source, temp_path, preset)
                    except Exception as exc:
                        failed.append((str(source), f"{type(exc).__name__}: {exc}"))
                    else:
                        photo_number = len(writer.page_objects) + 1
                        # At this point the source image has been fully decoded and validated.
                        # PDF write errors are treated as fatal I/O errors, not as bad-photo errors.
                        writer.add_photo_page(temp_path, width, height, photo_number)
                    finally:
                        temp_path.unlink(missing_ok=True)

                    self.worker_queue.put(("progress", attempted, total, source.name))

            if not writer.page_objects:
                writer.abort()
                self.worker_queue.put(("fatal", "Не удалось обработать ни одной фотографии."))
                return

            writer.finish()
            os.replace(partial_path, output_path)
            self.worker_queue.put(("done", str(output_path), len(writer.page_objects), failed))
        except Exception as exc:
            if writer is not None:
                writer.abort()
            else:
                partial_path.unlink(missing_ok=True)
            self.worker_queue.put(("fatal", f"{type(exc).__name__}: {exc}"))

    def _poll_queue(self):
        try:
            while True:
                message = self.worker_queue.get_nowait()
                kind = message[0]
                if kind == "progress":
                    _, current, total, name = message
                    percent = current / total * 100 if total else 0
                    self.progress["value"] = percent
                    self.progress_label.config(text=f"Обработано {current} из {total} — {name}")
                elif kind == "done":
                    _, output, page_count, failed = message
                    self._on_done(Path(output), page_count, failed)
                elif kind == "fatal":
                    _, error = message
                    self._on_fatal(error)
        except queue.Empty:
            pass
        self.root.after(100, self._poll_queue)

    def _on_done(self, output: Path, page_count: int, failed: list[tuple[str, str]]):
        self.processing = False
        self.last_output = output
        self._set_controls_enabled(True)
        self.progress["value"] = 100
        try:
            size_text = human_size(output.stat().st_size)
        except OSError:
            size_text = "неизвестный размер"
        self.progress_label.config(text=f"Готово: {page_count} страниц, {size_text}")
        self.done_label.config(text="Готово")
        self.open_pdf_button.config(state="normal")
        self.open_folder_button.config(state="normal")

        if failed:
            messagebox.showwarning(
                "PDF создан с пропусками",
                f"PDF создан. Страниц: {page_count}.\nНе удалось обработать файлов: {len(failed)}.\nСейчас будет показан список.",
            )
            self._show_failed_files(failed)
        else:
            messagebox.showinfo("Готово", f"PDF успешно создан.\nСтраниц: {page_count}\n\n{output}")

    def _on_fatal(self, error: str):
        self.processing = False
        self._set_controls_enabled(True)
        self.done_label.config(text="Ошибка")
        self.progress_label.config(text="Создание PDF не завершено")
        messagebox.showerror("Ошибка", error)

    def _set_controls_enabled(self, enabled: bool):
        state = "normal" if enabled else "disabled"
        self.folder_button.config(state=state)
        self.files_button.config(state=state)
        self.create_button.config(state=(state if self.files else "disabled"))
        self.quality_combo.config(state=("readonly" if enabled else "disabled"))
        if not enabled:
            self.open_pdf_button.config(state="disabled")
            self.open_folder_button.config(state="disabled")

    def _show_failed_files(self, failed: list[tuple[str, str]]):
        window = tk.Toplevel(self.root)
        window.title("Не удалось обработать")
        window.geometry("760x420")
        window.transient(self.root)

        ttk.Label(window, text=f"Пропущено файлов: {len(failed)}", font=("Segoe UI", 11, "bold")).pack(
            anchor="w", padx=12, pady=(12, 6)
        )
        text = ScrolledText(window, wrap="word")
        text.pack(fill="both", expand=True, padx=12, pady=(0, 12))
        for path, error in failed:
            text.insert("end", f"{path}\n  {error}\n\n")
        text.config(state="disabled")

    def open_pdf(self):
        if not self.last_output or not self.last_output.exists():
            return
        self._open_path(self.last_output)

    def open_folder(self):
        if not self.last_output:
            return
        self._open_path(self.last_output.parent)

    @staticmethod
    def _open_path(path: Path):
        try:
            if sys.platform.startswith("win"):
                os.startfile(str(path))  # type: ignore[attr-defined]
            elif sys.platform == "darwin":
                subprocess.Popen(["open", str(path)])
            else:
                subprocess.Popen(["xdg-open", str(path)])
        except Exception as exc:
            messagebox.showerror("Не удалось открыть", str(exc))

    def _on_close(self):
        if self.processing:
            if not messagebox.askyesno(
                "Идёт создание PDF",
                "PDF ещё создаётся. Закрытие программы прервёт обработку. Закрыть?",
            ):
                return
        self.root.destroy()


def main():
    root = tk.Tk()
    try:
        style = ttk.Style(root)
        if sys.platform.startswith("win") and "vista" in style.theme_names():
            style.theme_use("vista")
    except Exception:
        pass
    PhotoPdfApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()
