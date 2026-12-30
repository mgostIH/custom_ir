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
_SECTION_LINE_RE = re.compile(
    r"^\s*\[\s*\d+\]\s+(\S+)\s+(\S+)\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)\s+[0-9a-fA-F]+\s+([WAXMSILGTExOop]*)\s+\d+"
)
_PH_LINE_RE = re.compile(
    r"^\s*(LOAD|NOTE|DYNAMIC|GNU_PROPERTY)\s+0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+0x[0-9a-fA-F]+\s+0x([0-9a-fA-F]+)"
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


def _hash_segment_slice(data: bytes, kind: str, off: int, size: int) -> str:
    payload = bytearray(data[off : off + size])
    # Removing non-allocatable sections legitimately updates Ehdr's section-header
    # table pointer/counts (e_shoff, e_shnum, e_shstrndx) inside offset-0 PT_LOAD.
    if kind == "LOAD" and off == 0 and len(data) >= 64 and data[:4] == b"\x7fELF":
        ei_class = data[4]
        ranges = ((40, 48), (60, 64)) if ei_class == 2 else ((32, 36), (48, 52))
        for start, end in ranges:
            if end <= len(payload):
                payload[start:end] = b"\x00" * (end - start)
    return hashlib.sha256(payload).hexdigest()


def _elf_snapshot(
    path: Path, readelf: str
) -> tuple[dict[str, list[str]], dict[str, list[str]], list[tuple[str, str, str, str]]]:
    """Hash raw bytes of allocatable segments and every non-NOBITS SHF_ALLOC section."""
    ph_proc = subprocess.run([readelf, "-lW", str(path)], check=True, capture_output=True, text=True)
    sec_proc = subprocess.run([readelf, "-SW", str(path)], check=True, capture_output=True, text=True)
    data = path.read_bytes()

    ph_hashes: dict[str, list[str]] = {"LOAD": [], "NOTE": [], "DYNAMIC": [], "GNU_PROPERTY": []}
    for line in ph_proc.stdout.splitlines():
        m = _PH_LINE_RE.match(line)
        if not m:
            continue
        kind, off_hex, filesz_hex = m.group(1), m.group(2), m.group(3)
        off, size = int(off_hex, 16), int(filesz_hex, 16)
        ph_hashes[kind].append(_hash_segment_slice(data, kind, off, size))

    flags_by_name: dict[str, list[str]] = {}
    alloc_sec_hashes: list[tuple[str, str, str, str]] = []
    for line in sec_proc.stdout.splitlines():
        m = _SECTION_LINE_RE.match(line)
        if not m:
            continue
        name, sec_type, addr_hex, off_hex, size_hex, flags = (
            m.group(1),
            m.group(2),
            m.group(3),
            m.group(4),
            m.group(5),
            m.group(6),
        )
        flags_by_name.setdefault(name, []).append(flags)
        if "A" in flags and sec_type != "NOBITS":
            off, size = int(off_hex, 16), int(size_hex, 16)
            alloc_sec_hashes.append(
                (name, addr_hex, size_hex, hashlib.sha256(data[off : off + size]).hexdigest())
            )
    alloc_sec_hashes.sort()
    return (ph_hashes, flags_by_name, alloc_sec_hashes)


def strip_nonsemantic(source: Path, dest_dir: Path) -> StripResult:
    """Copy `source` into `dest_dir/<sha256[:16]>.bin` with nonsemantic metadata removed.

    Preserves exact byte payloads of all `PT_LOAD`, `PT_NOTE`, `PT_DYNAMIC`, and
    `PT_GNU_PROPERTY` segments plus allocatable relocation and dynamic-symbol
    sections; disables GNU `strip` note merging (`--no-merge-notes`).
    """
    dest_dir.mkdir(parents=True, exist_ok=True)
    fd, raw_tmp = tempfile.mkstemp(prefix=".strip-", suffix=".bin", dir=dest_dir)
    os.close(fd)
    tmp_out = Path(raw_tmp)

    before_loads: int | None = None
    after_loads: int | None = None
    stripped_ok = False

    try:
        shutil.copy2(source, tmp_out)
        if _is_elf(tmp_out):
            readelf = shutil.which("readelf")
            strip_bin = shutil.which("strip")
            if not readelf or not strip_bin:
                raise RuntimeError("ELF stripping requires both readelf and strip")
            before_ph, flags_by_name, before_secs = _elf_snapshot(tmp_out, readelf)
            before_loads = len(before_ph["LOAD"])
            subprocess.run(
                [strip_bin, "--strip-debug", "--strip-unneeded", "--no-merge-notes", str(tmp_out)],
                check=True,
                capture_output=True,
            )
            stripped_ok = True
            objcopy_bin = shutil.which("objcopy")
            if objcopy_bin:
                remove_args: list[str] = []
                for sec in NON_ALLOC_METADATA_SECTIONS:
                    sec_flags = flags_by_name.get(sec)
                    if sec_flags and all("A" not in f for f in sec_flags):
                        remove_args.extend(["--remove-section", sec])
                if remove_args:
                    subprocess.run(
                        [objcopy_bin, *remove_args, str(tmp_out)],
                        check=True,
                        capture_output=True,
                    )
            after_ph, _, after_secs = _elf_snapshot(tmp_out, readelf)
            after_loads = len(after_ph["LOAD"])
            if before_ph != after_ph:
                raise RuntimeError("stripping altered ELF segment payload or count")
            if before_secs != after_secs:
                raise RuntimeError("stripping altered allocatable dynamic/relocation sections")

        digest = sha256_file(tmp_out)
        image_filename = f"{digest[:16]}.bin"
        final_path = dest_dir / image_filename
        if final_path.is_symlink() or final_path.is_dir():
            raise RuntimeError(f"refusing to overwrite unsafe path {final_path}")
        tmp_out.replace(final_path)
    except Exception:
        tmp_out.unlink(missing_ok=True)
        raise

    return StripResult(
        output_path=final_path,
        image_filename=image_filename,
        sha256=digest,
        pt_load_count_before=before_loads,
        pt_load_count_after=after_loads,
        stripped_with_tools=stripped_ok,
    )
