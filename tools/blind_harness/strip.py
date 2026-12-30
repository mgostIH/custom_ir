"""Non-semantic ELF metadata stripping preserving loader and relocation semantics."""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


# Only strictly non-allocatable sections may be removed; SHF_ALLOC notes such as
# .note.ABI-tag, .note.gnu.build-id, and .note.gnu.property stay untouched.
NON_ALLOC_METADATA_SECTIONS = (
    ".comment",
    ".gnu_debuglink",
    ".gnu_debugaltlink",
)
# Match readelf -SW columns strictly; Flg may be blank (only [WAXMSILGTExOop] chars).
_SECTION_LINE_RE = re.compile(
    r"^\s*\[\s*\d+\]\s+(\S+)\s+\S+\s+[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+([WAXMSILGTExOop]*)\s+\d+"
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


def _program_header_counts(path: Path) -> dict[str, int] | None:
    readelf = shutil.which("readelf")
    if not readelf:
        return None
    proc = subprocess.run(
        [readelf, "-lW", str(path)],
        check=True,
        capture_output=True,
        text=True,
    )
    counts = {"LOAD": 0, "NOTE": 0, "GNU_PROPERTY": 0}
    for line in proc.stdout.splitlines():
        tokens = line.split()
        if tokens and tokens[0] in counts:
            counts[tokens[0]] += 1
    return counts


def _section_flags(path: Path) -> dict[str, str]:
    readelf = shutil.which("readelf")
    if not readelf:
        return {}
    proc = subprocess.run(
        [readelf, "-SW", str(path)],
        check=True,
        capture_output=True,
        text=True,
    )
    sections: dict[str, str] = {}
    for line in proc.stdout.splitlines():
        match = _SECTION_LINE_RE.match(line)
        if match:
            sections[match.group(1)] = match.group(2)
    return sections


def strip_nonsemantic(source: Path, dest_dir: Path) -> StripResult:
    """Copy `source` into `dest_dir/<sha256[:16]>.bin` with nonsemantic metadata removed.

    Preserves all allocatable segments (including `PT_LOAD`, `PT_NOTE`, and
    `PT_GNU_PROPERTY`), dynamic symbol tables, relocations, and instruction
    decoding bytes required by loader-faithful binary analysis.
    """
    dest_dir.mkdir(parents=True, exist_ok=True)
    fd, raw_tmp = tempfile.mkstemp(prefix=".strip-", suffix=".bin", dir=dest_dir)
    os.close(fd)
    tmp_out = Path(raw_tmp)

    before_ph: dict[str, int] | None = None
    after_ph: dict[str, int] | None = None
    used_tools = False

    try:
        shutil.copy2(source, tmp_out)
        if _is_elf(tmp_out):
            before_ph = _program_header_counts(tmp_out)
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
                flags_by_sec = _section_flags(tmp_out)
                remove_args: list[str] = []
                for sec in NON_ALLOC_METADATA_SECTIONS:
                    sec_flags = flags_by_sec.get(sec)
                    if sec_flags is not None and "A" not in sec_flags:
                        remove_args.extend(["--remove-section", sec])
                if remove_args:
                    subprocess.run(
                        [objcopy_bin, *remove_args, str(tmp_out)],
                        check=True,
                        capture_output=True,
                    )
                    used_tools = True
            after_ph = _program_header_counts(tmp_out)
            if before_ph is not None and after_ph is not None and before_ph != after_ph:
                raise RuntimeError(
                    f"stripping altered program headers ({before_ph} -> {after_ph})"
                )

        digest = sha256_file(tmp_out)
        image_filename = f"{digest[:16]}.bin"
        final_path = dest_dir / image_filename
        if final_path.is_symlink():
            raise RuntimeError(f"refusing to overwrite symlink {final_path}")
        tmp_out.replace(final_path)
    except Exception:
        tmp_out.unlink(missing_ok=True)
        raise

    return StripResult(
        output_path=final_path,
        image_filename=image_filename,
        sha256=digest,
        pt_load_count_before=before_ph["LOAD"] if before_ph is not None else None,
        pt_load_count_after=after_ph["LOAD"] if after_ph is not None else None,
        stripped_with_tools=used_tools,
    )
