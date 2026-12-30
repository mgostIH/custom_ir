"""Non-semantic ELF metadata stripping preserving loader and relocation semantics."""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


# Only strictly non-allocatable sections may be removed; SHF_ALLOC notes such as
# .note.ABI-tag, .note.gnu.build-id, and .note.gnu.property stay untouched.
NON_ALLOC_METADATA_SECTIONS = (
    ".comment",
    ".gnu_debuglink",
    ".gnu_debugaltlink",
)
_SHF_ALLOC = 0x2
_SHT_NOBITS = 8
_PRESERVED_PT_TYPES = frozenset(
    {
        1,  # PT_LOAD
        2,  # PT_DYNAMIC
        3,  # PT_INTERP
        4,  # PT_NOTE
        6,  # PT_PHDR
        7,  # PT_TLS
        0x6474E550,  # PT_GNU_EH_FRAME
        0x6474E551,  # PT_GNU_STACK
        0x6474E552,  # PT_GNU_RELRO
        0x6474E553,  # PT_GNU_PROPERTY
    }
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


def _read_cstr(blob: bytes, offset: int) -> str:
    if offset < 0 or offset >= len(blob):
        return ""
    end = blob.find(b"\x00", offset)
    if end == -1:
        end = len(blob)
    return blob[offset:end].decode("utf-8", errors="surrogateescape")


def _elf_snapshot(
    path: Path,
) -> tuple[
    tuple[int, int, int, int, int],
    list[tuple[int, int, int, int, int, int, int, int, str]],
    dict[str, list[int]],
    list[tuple[str, int, int, int, int, int, int, str]],
]:
    """Parse ELF32/ELF64 Ehdr, Phdr, and Shdr directly to capture exact mappings and payloads."""
    data = path.read_bytes()
    if len(data) < 52 or data[:4] != b"\x7fELF":
        raise RuntimeError("invalid ELF header")
    ei_class = data[4]
    ei_data = data[5]
    if ei_class not in (1, 2) or ei_data not in (1, 2):
        raise RuntimeError("unsupported ELF class or endianness")
    endian = "<" if ei_data == 1 else ">"

    if ei_class == 2:
        if len(data) < 64:
            raise RuntimeError("truncated ELF64 header")
        e_type, e_machine, e_version, e_entry, e_phoff, e_shoff, e_flags = struct.unpack_from(
            f"{endian}HHIQQQI", data, 16
        )
        e_phentsize, e_phnum, e_shentsize, e_shnum, e_shstrndx = struct.unpack_from(
            f"{endian}HHHHH", data, 54
        )
        ehdr_sh_meta = ((40, 48), (60, 64))
    else:
        e_type, e_machine, e_version, e_entry, e_phoff, e_shoff, e_flags = struct.unpack_from(
            f"{endian}HHIIIII", data, 16
        )
        e_phentsize, e_phnum, e_shentsize, e_shnum, e_shstrndx = struct.unpack_from(
            f"{endian}HHHHH", data, 42
        )
        ehdr_sh_meta = ((32, 36), (48, 52))
    ehdr_meta = (e_type, e_machine, e_version, e_entry, e_flags)

    # Extended numbering (PN_XNUM / SHN_XINDEX) is intentionally rejected rather than truncated.
    # `e_shnum == 0` with `e_shoff == 0` is a valid sectionless ELF.
    if e_phnum == 0xFFFF or (e_shnum == 0 and e_shoff != 0) or (e_shnum > 0 and e_shstrndx == 0xFFFF):
        raise RuntimeError("unsupported extended ELF header numbering")

    ph_records: list[tuple[int, int, int, int, int, int, int, int, str]] = []
    for i in range(e_phnum):
        base = e_phoff + i * e_phentsize
        if ei_class == 2:
            p_type, p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align = (
                struct.unpack_from(f"{endian}IIQQQQQQ", data, base)
            )
        else:
            p_type, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_flags, p_align = (
                struct.unpack_from(f"{endian}IIIIIIII", data, base)
            )
        if p_type not in _PRESERVED_PT_TYPES:
            continue
        if p_offset + p_filesz > len(data):
            raise RuntimeError("ELF segment extends past EOF")
        payload = bytearray(data[p_offset : p_offset + p_filesz])
        if p_type == 1 and p_offset == 0:
            for start, end in ehdr_sh_meta:
                if end <= len(payload):
                    payload[start:end] = b"\x00" * (end - start)
        ph_records.append(
            (
                p_type,
                p_flags,
                p_offset,
                p_vaddr,
                p_paddr,
                p_filesz,
                p_memsz,
                p_align,
                hashlib.sha256(payload).hexdigest(),
            )
        )

    sh_raw: list[tuple[int, int, int, int, int, int, int, int]] = []
    for i in range(e_shnum):
        base = e_shoff + i * e_shentsize
        if ei_class == 2:
            (
                sh_name,
                sh_type,
                sh_flags,
                sh_addr,
                sh_offset,
                sh_size,
                _sh_link,
                _sh_info,
                sh_addralign,
                sh_entsize,
            ) = struct.unpack_from(f"{endian}IIQQQQIIQQ", data, base)
        else:
            (
                sh_name,
                sh_type,
                sh_flags,
                sh_addr,
                sh_offset,
                sh_size,
                _sh_link,
                _sh_info,
                sh_addralign,
                sh_entsize,
            ) = struct.unpack_from(f"{endian}IIIIIIIIII", data, base)
        sh_raw.append((sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_addralign, sh_entsize))

    if e_shnum == 0:
        return (ehdr_meta, ph_records, {}, [])
    if e_shstrndx >= len(sh_raw):
        raise RuntimeError("invalid e_shstrndx")
    str_off, str_size = sh_raw[e_shstrndx][4], sh_raw[e_shstrndx][5]
    shstrtab = data[str_off : str_off + str_size]

    flags_by_name: dict[str, list[int]] = {}
    alloc_secs: list[tuple[str, int, int, int, int, int, int, str]] = []
    for sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_addralign, sh_entsize in sh_raw:
        name = _read_cstr(shstrtab, sh_name)
        flags_by_name.setdefault(name, []).append(sh_flags)
        if (sh_flags & _SHF_ALLOC) != 0:
            if sh_type == _SHT_NOBITS:
                digest = "NOBITS"
            else:
                if sh_offset + sh_size > len(data):
                    raise RuntimeError(f"ELF section {name!r} extends past EOF")
                digest = hashlib.sha256(data[sh_offset : sh_offset + sh_size]).hexdigest()
            alloc_secs.append(
                (name, sh_type, sh_flags, sh_addr, sh_size, sh_addralign, sh_entsize, digest)
            )
    alloc_secs.sort()
    return (ehdr_meta, ph_records, flags_by_name, alloc_secs)


def strip_nonsemantic(source: Path, dest_dir: Path) -> StripResult:
    """Copy `source` into `dest_dir/<sha256[:16]>.bin` with nonsemantic metadata removed.

    Preserves exact loader mappings (type, flags, vaddr, paddr, filesz, memsz,
    align, payload hash) and every `SHF_ALLOC` section (including `NOBITS`
    metadata) using direct ELF header parsing; disables GNU `strip` note merging
    (`--no-merge-notes`).
    """
    dest_dir.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd, raw_tmp = tempfile.mkstemp(prefix=".strip-", suffix=".bin", dir=dest_dir)
    os.close(fd)
    tmp_out = Path(raw_tmp)

    before_loads: int | None = None
    after_loads: int | None = None
    stripped_ok = False

    try:
        shutil.copy2(source, tmp_out)
        if _is_elf(tmp_out):
            before_eh, before_ph, flags_by_name, before_secs = _elf_snapshot(tmp_out)
            before_loads = sum(1 for r in before_ph if r[0] == 1)
            # Sectionless ELFs (e_shnum == 0, e_shoff == 0) have no section/symbol/debug
            # table to strip, and GNU strip rejects BFD inputs with zero sections.
            if flags_by_name:
                strip_bin = shutil.which("strip")
                if not strip_bin:
                    raise RuntimeError("ELF stripping requires strip")
                subprocess.run(
                    [strip_bin, "--strip-debug", "--strip-unneeded", "--no-merge-notes", str(tmp_out)],
                    check=True,
                    capture_output=True,
                )
                objcopy_bin = shutil.which("objcopy")
                if objcopy_bin:
                    remove_args: list[str] = []
                    for sec in NON_ALLOC_METADATA_SECTIONS:
                        sec_flags = flags_by_name.get(sec)
                        if sec_flags and all((f & _SHF_ALLOC) == 0 for f in sec_flags):
                            remove_args.extend(["--remove-section", sec])
                    if remove_args:
                        subprocess.run(
                            [objcopy_bin, *remove_args, str(tmp_out)],
                            check=True,
                            capture_output=True,
                        )
                stripped_ok = True
            after_eh, after_ph, _, after_secs = _elf_snapshot(tmp_out)
            after_loads = sum(1 for r in after_ph if r[0] == 1)
            if before_eh != after_eh:
                raise RuntimeError("stripping altered ELF header execution fields")
            if before_ph != after_ph:
                raise RuntimeError("stripping altered ELF segment mappings or payloads")
            if before_secs != after_secs:
                raise RuntimeError("stripping altered allocatable ELF sections")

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
