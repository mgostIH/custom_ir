# /// script
# requires-python = ">=3.11"
# dependencies = ["unicorn==2.1.4"]
# ///
"""Generate a SAT witness in Rust and run the original Thumb bytes on Unicorn.

uv run tools/diff_save.py [--real | --checkout DIR]
The real case checks one staged sector, not all 28 flash-sector iterations.
"""
import argparse
import os
import struct
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

from unicorn import UC_ARCH_ARM, UC_HOOK_MEM_READ, UC_MODE_ARM, UC_PROT_EXEC, UC_PROT_READ, Uc, UcError
from unicorn.arm_const import (
    UC_CPU_ARM_TI925T, UC_ARM_REG_CPSR, UC_ARM_REG_LR, UC_ARM_REG_PC, UC_ARM_REG_R0,
    UC_ARM_REG_R1, UC_ARM_REG_R6, UC_ARM_REG_R7, UC_ARM_REG_R8, UC_ARM_REG_R10, UC_ARM_REG_SP,
)

ROOT = Path(__file__).resolve().parents[1]
PAGE = 4096


@dataclass(frozen=True)
class Entry:
    checksum: int
    validator: int
    stop: int
    gptr: int
    rom: int
    sector: int
    table: int
    sp: int
    sentinel: int


def machine(entry, rom, sector):
    uc = Uc(UC_ARCH_ARM, UC_MODE_ARM)
    uc.ctl_set_cpu_model(UC_CPU_ARM_TI925T)
    length = (len(rom) + PAGE - 1) & -PAGE
    uc.mem_map(entry.rom, length, UC_PROT_READ | UC_PROT_EXEC)
    uc.mem_write(entry.rom, rom)
    if not entry.rom <= entry.sentinel < entry.rom + length:
        uc.mem_map(entry.sentinel & -PAGE, PAGE, UC_PROT_READ | UC_PROT_EXEC)
    uc.mem_map(0x02000000, 256 * 1024)
    uc.mem_map(0x03000000, 32 * 1024)
    uc.mem_write(entry.sector, sector)
    uc.reg_write(UC_ARM_REG_CPSR, 0x1f)
    uc.reg_write(UC_ARM_REG_SP, entry.sp)
    uc.reg_write(UC_ARM_REG_LR, entry.sentinel | 1)
    return uc


def checksum_ref(data):
    total = sum(v for (v,) in struct.iter_unpack("<I", data)) & 0xFFFFFFFF
    return (total + (total >> 16)) & 0xFFFF


def checksum(entry, rom, sector):
    uc = machine(entry, rom, sector)
    uc.reg_write(UC_ARM_REG_R0, entry.sector)
    uc.reg_write(UC_ARM_REG_R1, len(sector))
    uc.emu_start(entry.checksum | 1, entry.sentinel, count=100000)
    if uc.reg_read(UC_ARM_REG_PC) != entry.sentinel or uc.reg_read(UC_ARM_REG_SP) != entry.sp:
        raise ValueError("checksum did not return to the sentinel with its stack restored")
    actual = uc.reg_read(UC_ARM_REG_R0)
    if actual != checksum_ref(sector) or uc.mem_read(entry.sector, PAGE) != sector:
        raise ValueError(f"incorrect checksum or modified sector: r0={actual:#x}")
    return actual


def validate(entry, rom, sector, *, accepted, checked_checksum):
    uc = machine(entry, rom, sector)
    uc.reg_write(UC_ARM_REG_R7, entry.gptr)
    uc.reg_write(UC_ARM_REG_R10, entry.table)
    uc.mem_write(entry.gptr, struct.pack("<I", entry.sector))
    uc.mem_write(entry.table + 12, struct.pack("<H", 3968))
    footer_reads = []

    def read(_, kind, address, size, value, user):
        footer_reads.append((address - entry.sector, size))

    uc.hook_add(UC_HOOK_MEM_READ, read, begin=entry.sector + 4084, end=entry.sector + 4095)
    uc.emu_start(entry.validator | 1, entry.stop, count=100000)
    if uc.reg_read(UC_ARM_REG_PC) != entry.stop or uc.reg_read(UC_ARM_REG_SP) != entry.sp:
        raise ValueError("validation did not reach the slot-loop boundary with its stack restored")
    mask, counter = uc.reg_read(UC_ARM_REG_R6), uc.reg_read(UC_ARM_REG_R8)
    expected = (2, int.from_bytes(sector[4092:], "little")) if accepted else (0, 0)
    if (mask, counter) != expected or uc.mem_read(entry.sector, PAGE) != sector:
        raise ValueError(f"wrong validation outcome: mask={mask:#x} counter={counter:#x}")
    if (4088, 4) not in footer_reads or ((4086, 2) in footer_reads) != checked_checksum:
        raise ValueError(f"unexpected footer accesses: {footer_reads}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--real", action="store_true", help="use the checkout named by POKEEMERALD_DIR")
    source.add_argument("--checkout", type=Path, help="directory containing the ELF and ROM")
    args = parser.parse_args()
    checkout = args.checkout
    if args.real:
        if not os.environ.get("POKEEMERALD_DIR"):
            print("error: --real requires POKEEMERALD_DIR (or pass --checkout DIR)", file=sys.stderr)
            return 2
        checkout = Path(os.environ["POKEEMERALD_DIR"])
    with tempfile.TemporaryDirectory(prefix="emerald-save-") as temp:
        out = Path(temp)
        cmd = ["cargo", "run", "--quiet", "--release", "--locked", "-p", "emerald-save", "--",
               "--iterations", "1", "--oracle-out", temp]
        if checkout is not None:
            if not all((checkout / f"pokeemerald.{ext}").is_file() for ext in ("elf", "gba")):
                print(f"error: missing pokeemerald.elf or pokeemerald.gba in {checkout}", file=sys.stderr)
                return 2
            cmd.extend(["--checkout", str(checkout.resolve())])
        subprocess.run(cmd, check=True, cwd=ROOT)
        entry = Entry(*(int(v, 16) for v in (out / "entry.txt").read_text().split()))
        rom = (out / "rom.bin").read_bytes()
        if checkout is not None and rom != (checkout / "pokeemerald.gba").read_bytes():
            raise ValueError("exported ROM differs from cartridge image")
        sector = (out / "sector.bin").read_bytes()
        if len(sector) != PAGE:
            raise ValueError("witness is not a full sector")
        benchmark = bytes(((i * 73) ^ (i >> 4) ^ 0xa5) & 255 for i in range(PAGE))
        result = checksum(entry, rom, benchmark)
        witness_sum = checksum(entry, rom, sector)
        validate(entry, rom, sector, accepted=True, checked_checksum=True)
        for offset in (4088, 4086):
            bad = bytearray(sector)
            bad[offset] ^= 1
            validate(entry, rom, bytes(bad), accepted=False, checked_checksum=offset == 4086)
        print(f"Unicorn: 4096-byte benchmark checksum={result:#06x}, whole witness checksum={witness_sum:#06x}; "
              "accepted SAT sector, rejected both one-bit corruptions")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, UcError, subprocess.CalledProcessError) as error:
        sys.exit(f"save-sector oracle failed: {error}")
