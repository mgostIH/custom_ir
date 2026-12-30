"""Non-semantic ELF metadata stripping preserving loader and relocation semantics."""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
from pathlib import Path
import shutil
import subprocess


NON_ALLOC_METADATA_SECTIONS = (
    ".comment",
    ".note.gnu.build-id",
    ".note.ABI-tag",
    ".note.gnu.property",
    ".gnu_debuglink",
    ".gnu_debugaltlink",
)


@dataclass(frozen=True)
class StripResult:
    output_path: Path
    image_filename: str
    sha256: str
    pt_load_count_before: int | None
    pt_load_count_after: int | None
    stripped_with_tools: bool


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _is_elf(path: Path) -> bool:
    with path.open("rb") as f:
        return f.read(4) == b"\x7fELF"


def _pt_load_count(path: Path) -> int | None:
    readelf = shutil.which("readelf")
    if not readelf:
        return None
    proc = subprocess.run(
        [readelf, "-lW", str(path)],
        check=True,
        capture_output=True,
        text=True,
    )
    return sum(1 for line in proc.stdout.splitlines() if line.lstrip().startswith("LOAD "))


def _has_section(path: Path, name: str) -> bool:
    readelf = shutil.which("readelf")
    if not readelf:
        return False
    proc = subprocess.run(
        [readelf, "-SW", str(path)],
        check=True,
        capture_output=True,
        text=True,
    )
    for line in proc.stdout.splitlines():
        tokens = line.split()
        if name in tokens:
            return True
    return False


def strip_nonsemantic(source: Path, dest_dir: Path) -> StripResult:
    """Copy `source` into `dest_dir/<sha256[:16]>.bin` with nonsemantic metadata removed.

    Preserves all allocatable segments, dynamic symbol tables, relocations, and
    instruction decoding bytes required by loader-faithful binary analysis.
    """
    dest_dir.mkdir(parents=True, exist_ok=True)
    tmp_out = dest_dir / ".staging.bin"
    shutil.copy2(source, tmp_out)

    before_loads: int | None = None
    after_loads: int | None = None
    used_tools = False

    if _is_elf(tmp_out):
        before_loads = _pt_load_count(tmp_out)
        strip_bin = shutil.which("strip")
        if strip_bin:
            subprocess.run(
                [strip_bin, "--strip-debug", "--strip-unneeded", str(tmp_out)],
                check=True,
                capture_output=True,
            )
            used_tools = True
        objcopy_bin = shutil.which("objcopy")
        if objcopy_bin:
            remove_args: list[str] = []
            for sec in NON_ALLOC_METADATA_SECTIONS:
                if _has_section(tmp_out, sec):
                    remove_args.extend(["--remove-section", sec])
            if remove_args:
                subprocess.run(
                    [objcopy_bin, *remove_args, str(tmp_out)],
                    check=True,
                    capture_output=True,
                )
                used_tools = True
        after_loads = _pt_load_count(tmp_out)
        if before_loads is not None and after_loads is not None and before_loads != after_loads:
            tmp_out.unlink(missing_ok=True)
            raise RuntimeError(
                f"stripping altered PT_LOAD count ({before_loads} -> {after_loads})"
            )

    digest = sha256_file(tmp_out)
    image_filename = f"{digest[:16]}.bin"
    final_path = dest_dir / image_filename
    tmp_out.replace(final_path)
    return StripResult(
        output_path=final_path,
        image_filename=image_filename,
        sha256=digest,
        pt_load_count_before=before_loads,
        pt_load_count_after=after_loads,
        stripped_with_tools=used_tools,
    )
