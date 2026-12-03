# /// script
# requires-python = ">=3.11"
# dependencies = ["pyelftools==0.32", "unicorn==2.1.4"]
# ///
"""Run from the workspace with `uv run tools/diff_gba.py`.

Unicorn's ARMv4T TI925T is not an ARM7TDMI. Generate only aligned multi-byte
accesses, and test ARM7 unaligned semantics in the Rust goldens. Non-S ARM
multiplies compare all flags; after MULS/MLAS/long S and Thumb MUL, expose N/Z/V
with carry-independent predicates, then overwrite C before C is read or compared.
The ARM7-specific multiply C is for the Rust goldens too. No compared flags,
registers or bytes are masked, and no mismatches are ignored.

Compare complete RAM and ordered data access addresses/sizes/values (including
ROM literal reads), both execution modes and every GPR including the canonical PC.
Unicorn and Rust start at the same address and stop at the same sentinel PC.

Use `uv run tools/diff_gba.py --fold-readonly --cases 0` to compare folded
canonical L1 on the real Emerald fixtures plus a global-pointer accessor.
This mode requires the ELF and verifies that executed ROM reads actually
became literals at their uses without removing those reads from the trace.
"""

import argparse
import json
import os
import random
import struct
import subprocess
import sys
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path

from elftools.common.exceptions import ELFError
from elftools.elf.constants import SH_FLAGS
from elftools.elf.elffile import ELFFile
from unicorn import (
    UC_ARCH_ARM,
    UC_HOOK_CODE,
    UC_HOOK_MEM_READ,
    UC_HOOK_MEM_WRITE,
    UC_MEM_READ,
    UC_MODE_ARM,
    UC_PROT_EXEC,
    UC_PROT_READ,
    UC_PROT_WRITE,
    Uc,
    UcError,
)
from unicorn.arm_const import (
    UC_ARM_REG_CPSR,
    UC_ARM_REG_LR,
    UC_ARM_REG_PC,
    UC_ARM_REG_R0,
    UC_ARM_REG_R12,
    UC_ARM_REG_SP,
    UC_CPU_ARM_TI925T,
)

ROOT = Path(__file__).resolve().parents[1]
# The Emerald ELF comes from --elf, else $POKEEMERALD_DIR/pokeemerald.elf; no path is guessed.
CHECKOUT = os.environ.get("POKEEMERALD_DIR")
DEFAULT_ELF = Path(CHECKOUT) / "pokeemerald.elf" if CHECKOUT else None
CODE = 0x08000000
RETURN = 0x080FF000
RAM = 0x02000000
RAM_SIZE = 256
PAGE = 4096
T = 1 << 5
FLAGS = 0xF0000000 | T
REGS = (*range(UC_ARM_REG_R0, UC_ARM_REG_R12 + 1), UC_ARM_REG_SP, UC_ARM_REG_LR, UC_ARM_REG_PC)
WORDS = (0, 1, 2, 0x7FFFFFFE, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFE, 0xFFFFFFFF)
SHIFTS = (0, 1, 7, 31, 32, 33, 63, 64, 127, 254, 255, 256, 257, 0x80000000, 0x80000020)
CAMERA_ROUTINE = "GetCameraCoords"
Access = tuple[str, int, int, int]


@dataclass(frozen=True)
class Case:
    name: str
    code_base: int
    code: bytes
    stop: int
    budget: int
    regs: tuple[int, ...]
    flags: int
    ram: bytes
    ram_base: int = RAM

    def request(self) -> str:
        fields = (self.stop, self.budget, self.flags, *self.regs, self.code_base)
        return " ".join([*(f"{v:x}" for v in fields), self.code.hex(), f"{self.ram_base:x}", self.ram.hex()]) + "\n"

    def describe(self) -> dict:
        return dict(
            name=self.name,
            code_base=hex(self.code_base),
            code=self.code.hex(),
            stop=hex(self.stop),
            budget=self.budget,
            ram_base=hex(self.ram_base),
            regs=list(map(hex, self.regs)),
            nzcv_t=hex(self.flags),
            ram=self.ram.hex(),
        )


@dataclass(frozen=True)
class State:
    regs: tuple[int, ...]
    flags: int
    ram: bytes
    accesses: tuple[Access, ...]
    error: str | None = None

    def describe(self) -> dict:
        return dict(
            regs=list(map(hex, self.regs)),
            nzcv_t=hex(self.flags),
            ram=self.ram.hex(),
            accesses=[(kind, hex(addr), size, hex(value)) for kind, addr, size, value in self.accesses],
            error=self.error,
        )


def rust_state(process: subprocess.Popen, case: Case, fold_readonly: bool) -> tuple[State, int]:
    process.stdin.write(case.request())
    process.stdin.flush()
    line = process.stdout.readline()
    if not line:
        raise RuntimeError("Rust runner exited without a response")
    state_fields = 21 if fold_readonly else 20
    fields = line.rstrip("\n").split(" ", maxsplit=state_fields)
    status = fields[0]
    if status not in ("OK", "ERR") or len(fields) != state_fields + (status == "ERR"):
        raise RuntimeError(f"bad Rust runner response: {line.rstrip()}")
    accesses = []
    if fields[19] != "-":
        for entry in fields[19].split(","):
            address, size, value = entry[1:].split(":")
            accesses.append((entry[0], int(address, 16), int(size), int(value, 16)))
    return State(
        tuple(int(r, 16) for r in fields[2:18]),
        int(fields[1], 16),
        bytes.fromhex(fields[18]),
        tuple(accesses),
        fields[state_fields] if status == "ERR" else None,
    ), int(fields[20]) if fold_readonly else 0


def oracle_state(case: Case) -> State:
    uc = Uc(UC_ARCH_ARM, UC_MODE_ARM)
    uc.ctl_set_cpu_model(UC_CPU_ARM_TI925T)
    page = case.code_base & -PAGE
    code_end = case.code_base + len(case.code)
    uc.mem_map(page, ((code_end - page + PAGE - 1) & -PAGE), UC_PROT_READ | UC_PROT_EXEC)
    uc.mem_write(case.code_base, case.code)
    ram_page = case.ram_base & -PAGE
    ram_end = case.ram_base + len(case.ram)
    uc.mem_map(ram_page, ((ram_end - ram_page + PAGE - 1) & -PAGE), UC_PROT_READ | UC_PROT_WRITE)
    uc.mem_write(case.ram_base, case.ram)
    # Select System mode before writing its banked SP/LR; emu_start's low bit enters Thumb.
    uc.reg_write(UC_ARM_REG_CPSR, (case.flags & ~T) | 0x1F)
    uc.reg_write_batch(tuple(zip(REGS, case.regs)))
    accesses: list[Access] = []
    error = None

    def code_hook(uc, address, size, _):
        nonlocal error
        if not case.code_base <= address <= code_end - size:
            error = f"fetch outside code image at {address:#x}"
            uc.emu_stop()

    def mem_hook(uc, kind, address, size, value, _):
        nonlocal error
        reading = kind == UC_MEM_READ
        if size > 1 and address % size:
            error = f"unaligned {size}-byte data access outside oracle overlap at {address:#x}"
        elif not (case.ram_base <= address <= ram_end - size
                  or (reading and case.code_base <= address <= code_end - size)):
            error = f"data access outside mapped image at {address:#x}"
        if error is not None:
            uc.emu_stop()
            return
        if reading:
            value = int.from_bytes(uc.mem_read(address, size), "little")
        else:
            value &= (1 << (size * 8)) - 1
        accesses.append(("r" if reading else "w", address, size, value))

    uc.hook_add(UC_HOOK_CODE, code_hook)
    uc.hook_add(UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, mem_hook)
    try:
        uc.emu_start(case.regs[15] | bool(case.flags & T), case.stop, count=case.budget)
    except UcError as exc:
        error = error or str(exc)
    regs = uc.reg_read_batch(REGS)
    if error is None and regs[15] != case.stop:
        error = f"instruction budget exhausted at {regs[15]:#x}"
    return State(
        regs,
        uc.reg_read(UC_ARM_REG_CPSR) & FLAGS,
        bytes(uc.mem_read(case.ram_base, len(case.ram))),
        tuple(accesses),
        error,
    )


def arm(*insns: int) -> bytes:
    return struct.pack(f"<{len(insns)}I", *insns)


def thumb(*insns: int) -> bytes:
    return struct.pack(f"<{len(insns)}H", *insns)


def make_case(name, rng, index, code, *, is_thumb=False, regs=None, ram=None,
              code_base=CODE, entry=None, stop=None, budget=128, ram_base=RAM):
    initial = [rng.choice(WORDS) if rng.getrandbits(1) else rng.getrandbits(32) for _ in range(13)]
    initial.extend((ram_base + 240, rng.getrandbits(32), code_base if entry is None else entry))
    for reg, value in (regs or {}).items():
        initial[reg] = value
    return Case(
        name, code_base, code, code_base + len(code) if stop is None else stop, budget,
        tuple(initial), ((index & 15) << 28) | (T if is_thumb else 0),
        rng.randbytes(RAM_SIZE) if ram is None else bytes(ram), ram_base,
    )


def condition(rng):
    return rng.choice((14, 14, 14, *range(14)))


def arm_dp(op, s, rd, rn, operand, *, immediate=False, cond=14):
    return (cond << 28) | (immediate << 25) | (op << 21) | (s << 20) | (rn << 16) | (rd << 12) | operand


def arm_alu_insn(rng):
    op = rng.randrange(16)
    s = op in range(8, 12) or bool(rng.getrandbits(1))
    rd = 0 if op in range(8, 12) else rng.randrange(8)
    rn = 0 if op in (13, 15) else rng.randrange(8)
    form = rng.randrange(3)
    if form == 0:
        operand = (rng.randrange(16) << 8) | rng.randrange(256)
    else:
        shift = rng.randrange(4)
        rm = rng.randrange(8)
        operand = (shift << 5) | rm
        if form == 1:
            operand |= rng.choice((0, 1, 31, rng.randrange(32))) << 7
        else:
            operand |= (rng.randrange(8) << 8) | 0x10
    return arm_dp(op, s, rd, rn, operand, immediate=form == 0, cond=condition(rng))


def arm_alu(rng, index):
    code = [arm_alu_insn(rng) for _ in range(rng.randint(3, 10))]
    # Keep R10/R11 intact so this final flag-writing op sees known edges.
    lhs, rhs = rng.choices(WORDS, k=2)
    kind = rng.randrange(3)
    if kind == 0:
        op = rng.choice((2, 3, 4, 5, 6, 7, 10, 11))
        code.append(arm_dp(op, True, 0 if op in (10, 11) else 7, 10, 11))
    elif kind == 1:
        code.append(arm_dp(13, True, 7, 0, (12 << 8) | (rng.randrange(4) << 5) | 0x10 | 10))
    else:
        code.append(arm_dp(13, True, 7, 0, (rng.randrange(4) << 5) | 10))
    return make_case("arm-alu", rng, index, arm(*code), regs={10: lhs, 11: rhs, 12: rng.choice(SHIFTS)})


def thumb_alu_insn(rng, registers=range(8), *, high=False):
    form = rng.randrange(5 if high else 4)
    rd, rs, rn = rng.choices(registers, k=3)
    if form == 0:
        return 0x4000 | (rng.choice((*range(13), 14, 15)) << 6) | (rs << 3) | rd
    if form == 1:
        return (rng.randrange(3) << 11) | (rng.choice((0, 1, 31, rng.randrange(32))) << 6) | (rs << 3) | rd
    if form == 2:
        return 0x1800 | (rng.randrange(4) << 9) | (rn << 6) | (rs << 3) | rd
    if form == 3:
        return 0x2000 | (rng.randrange(4) << 11) | (rd << 8) | rng.randrange(256)
    # High register ADD/CMP/MOV, one operand in R8..R12 (or PC as a source).
    high_reg = rng.randrange(8, 13)
    op = rng.randrange(3)
    if rng.getrandbits(1):
        source = high_reg if op == 1 else rng.choice((high_reg, 15))
        return 0x4440 | (op << 8) | ((source & 7) << 3) | rd
    return 0x4480 | (op << 8) | (rs << 3) | (high_reg & 7)


def thumb_alu(rng, index):
    code = [thumb_alu_insn(rng, range(5), high=True) for _ in range(rng.randint(3, 10))]
    op = rng.choice((2, 3, 4, 5, 6, 7, 10, 11))
    rhs = rng.choice(SHIFTS if op in (2, 3, 4, 7) else WORDS)
    code.append(0x4000 | (op << 6) | (7 << 3) | 6)
    return make_case("thumb-alu", rng, index, thumb(*code), is_thumb=True, regs={6: rng.choice(WORDS), 7: rhs})


def arm_memory(rng, index):
    items = []
    for _ in range(rng.randint(3, 7)):
        items.append(0xE1A0A008)  # mov r10, r8, restoring the base before each transfer
        rd = rng.randrange(8)
        cond = condition(rng)
        up, pre = rng.randrange(2), rng.randrange(2)
        use_reg = rng.getrandbits(1)
        wb = rng.getrandbits(1) if pre else 0
        offset = 9 if use_reg else rng.choice((0, 4, 8, 12))
        transfer = rng.randrange(3)
        if transfer == 0:
            # Mode 2: word/byte, immediate or scaled register, pre/post-indexed.
            if use_reg and rng.getrandbits(1):
                offset |= 2 << 7  # LSL #2, keeping the offset aligned
            insn = 0x04000000 | (use_reg << 25) | (rng.getrandbits(1) << 22) | offset
        elif transfer == 1:
            # Mode 3: unsigned halfword, signed byte, signed halfword.
            sh = rng.randint(1, 3)
            insn = 0x90 | (sh << 5) | ((not use_reg) << 22) | offset
        else:
            # Mode 4: all four block addressing modes, no base in list.
            mask = rng.randrange(1, 256)
            items.append((cond << 28) | 0x080A0000 | (pre << 24) | (up << 23)
                         | (rng.getrandbits(1) << 21) | (rng.getrandbits(1) << 20) | mask)
            continue
        load = 1 if transfer == 1 and sh > 1 else rng.getrandbits(1)
        items.append((cond << 28) | insn | (pre << 24) | (up << 23) | (wb << 21)
                     | (load << 20) | (10 << 16) | (rd << 12))
    return make_case("arm-memory", rng, index, arm(*items), regs={8: RAM + 80, 9: rng.choice((0, 4, 8))})


def thumb_memory(rng, index):
    mask = rng.randrange(1, 64)
    items = [0xB400 | mask, 0xB088]  # push ..., then sub sp, #32
    for _ in range(rng.randint(4, 9)):
        rd = rng.randrange(6)
        transfer = rng.randrange(4)
        if transfer == 0:
            items.append(0x5000 | (rng.randrange(8) << 9) | (7 << 6) | (6 << 3) | rd)
        elif transfer == 1:
            items.append(rng.choice((0x6000, 0x7000, 0x8000)) | (rng.getrandbits(1) << 11)
                         | (rng.randrange(16) << 6) | (6 << 3) | rd)
        elif transfer == 2:
            items.append(0x9000 | (rng.getrandbits(1) << 11) | (rd << 8) | rng.randrange(8))
        else:
            items.extend((0x1C35, 0xC500 | (rng.getrandbits(1) << 11) | rng.randrange(1, 32)))
    items.extend((0xB008, 0xBC00 | mask))  # add sp, #32, then pop ...
    return make_case("thumb-memory", rng, index, thumb(*items), is_thumb=True, regs={6: RAM + 80, 7: rng.choice((0, 4, 8, 12))})


def arm_branch(at, target, *, cond=14, link=False):
    return (cond << 28) | 0x0A000000 | (link << 24) | ((target - at - 2) & 0xFFFFFF)


def thumb_branch(at, target, *, cond=None):
    offset = target - at - 2
    return 0xE000 | (offset & 0x7FF) if cond is None else 0xD000 | (cond << 8) | (offset & 255)


def thumb_bl(at, target):
    offset = target - at - 2
    return 0xF000 | ((offset >> 11) & 0x7FF), 0xF800 | (offset & 0x7FF)


def arm_control(rng, index):
    code = arm(
        0xE3500000,                  # cmp r0, #0
        arm_branch(1, 5, cond=0),    # beq done
        arm_branch(2, 6, link=True), # bl subroutine
        0xE1A0200F,                  # mov r2, pc
        arm_branch(4, 8),            # b end
        arm_branch(5, 8),            # done: b end
        arm_alu_insn(rng),           # subroutine:
        0xE12FFF1E,                  # bx lr
    )
    return make_case("arm-control", rng, index, code, regs={0: rng.choice((0, 1, 0xFFFFFFFF))})


def thumb_control(rng, index):
    code = thumb(
        0x2400 | rng.randint(1, 12),                # movs r4, #counter
        thumb_alu_insn(rng, (0, 1, 2, 3, 5, 6, 7)), # loop:
        0x3C01,                                    # subs r4, #1
        thumb_branch(3, 1, cond=1),                  # bne loop
        *thumb_bl(4, 7),                            # bl subroutine
        thumb_branch(6, 10),                        # b end
        0xA000 | rng.randrange(256),               # subroutine: add r0, pc, #imm
        thumb_alu_insn(rng),
        0x4770,                                    # bx lr
    )
    return make_case("thumb-control", rng, index, code, is_thumb=True)


# Observe overlapping S-multiply flags without reading ARM7-specific C, then
# define all flags with a fresh CMP. This is emitted guest code, not comparison masking.
OBSERVE_MUL = (
    0xE3A0B000,  # mov r11, #0
    0x438BB001,  # orrmi r11, r11, #1
    0x038BB002,  # orreq r11, r11, #2
    0x638BB004,  # orrvs r11, r11, #4
    0xE1580008,  # cmp r8, r8
)


def arm_multiply(rng, index):
    def mul(set_flags, cond):
        rd, acc, rm, rs = rng.sample(range(8), 4)
        family = rng.randrange(6)
        if family < 2:  # MUL, MLA (unused accumulator field must be zero for MUL)
            opcode = (family << 21) | (rd << 16) | ((acc if family else 0) << 12)
        else:  # UMULL, UMLAL, SMULL, SMLAL
            opcode = 0x00800000 | ((family - 2) << 21) | (rd << 16) | (acc << 12)
        return (cond << 28) | opcode | (set_flags << 20) | (rs << 8) | 0x90 | rm

    items = [mul(False, condition(rng)) for _ in range(rng.randint(2, 6))]
    if rng.getrandbits(1):
        items.extend((mul(True, 14), *OBSERVE_MUL))
    return make_case("arm-multiply", rng, index, arm(*items))


def mixed_mode(rng, index):
    rd, rs = rng.sample(range(8), 2)
    code = arm(arm_alu_insn(rng), 0xE1A0200F, 0xE12FFF18, 0xE1A00000)
    code += thumb(thumb_alu_insn(rng), 0x467A, 0x4340 | (rs << 3) | rd, 0x4748)
    code += arm(*OBSERVE_MUL, arm_alu_insn(rng))
    start_thumb = bool(rng.getrandbits(1))
    return make_case("interworking", rng, index, code, is_thumb=start_thumb,
                     entry=CODE + 16 if start_thumb else CODE, regs={8: CODE + 17, 9: CODE + 24})


GENERATORS = (arm_alu, thumb_alu, arm_memory, thumb_memory, arm_control, thumb_control, arm_multiply, mixed_mode)


def compiled_routines(path: Path, *, fold_readonly: bool) -> tuple[dict[str, tuple[int, bytes]], int | None]:
    with path.open("rb") as file:
        elf = ELFFile(file)
        if elf["e_machine"] != "EM_ARM" or elf.elfclass != 32 or not elf.little_endian:
            raise ValueError(f"{path} is not a little-endian ARM32 ELF")
        symbols = elf.get_section_by_name(".symtab")
        if symbols is None:
            raise ValueError(f"{path} has no symbol table; use an unstripped Emerald ELF")

        def defined_symbol(name, kind):
            found = [sym for sym in symbols.get_symbol_by_name(name) or ()
                     if sym["st_info"]["type"] == kind and sym["st_size"]
                     and isinstance(sym["st_shndx"], int)]
            if len(found) != 1:
                raise ValueError(f"expected one defined {name} {kind} symbol in {path}, got {len(found)}")
            return found[0]

        result = {}
        names = (*ROUTINES, CAMERA_ROUTINE) if fold_readonly else ROUTINES
        for name in names:
            sym = defined_symbol(name, "STT_FUNC")
            entry = sym["st_value"]
            section = elf.get_section(sym["st_shndx"])
            flags = section["sh_flags"]
            if fold_readonly and (section["sh_type"] != "SHT_PROGBITS"
                                  or not flags & SH_FLAGS.SHF_ALLOC or flags & SH_FLAGS.SHF_WRITE):
                raise ValueError(f"{name} is not in a file-backed read-only section in {path}")
            offset = (entry & ~1) - section["sh_addr"]
            if not 0 <= offset <= section["sh_size"] - sym["st_size"]:
                raise ValueError(f"{name} extends outside its ELF section")
            file.seek(section["sh_offset"] + offset)
            code = file.read(sym["st_size"])
            if len(code) != sym["st_size"]:
                raise ValueError(f"truncated code for {name} in {path}")
            result[name] = (entry, code)
        global_pointer = None
        if fold_readonly:
            sym = defined_symbol("gSaveBlock1Ptr", "STT_OBJECT")
            global_pointer = sym["st_value"]
            if sym["st_size"] != 4 or global_pointer % 4 or not 0x03000000 <= global_pointer <= 0x03007FFC:
                raise ValueError(f"gSaveBlock1Ptr is not an aligned IWRAM pointer in {path}")
        return result, global_pointer


def fallback_routines() -> dict[str, tuple[int, bytes]]:
    # Self-contained CRC-16, trailing-zero, string-length and byte-copy loops.
    # These are not replacements for the compiled fixtures when an ELF is present.
    return {
        "CalcCRC16": (CODE | 1, thumb(
            0xB430, 0x4A0A, 0x4B0A, 0x2900, thumb_branch(4, 16, cond=0),
            0x7804, 0x3001, 0x4062, 0x2508, 0x0852, thumb_branch(10, 12, cond=3),
            0x405A, 0x3D01, thumb_branch(13, 9, cond=1), 0x3901,
            thumb_branch(15, 5, cond=1), 0x43D0, 0x0400, 0x0C00, 0xBC30, 0x4770, 0x46C0,
        ) + arm(0x1121, 0x8408)),
        "CountTrailingZeroBits": (CODE | 1, thumb(
            0x2100, 0x2201, 0x2800, thumb_branch(3, 9, cond=0),
            0x4210, thumb_branch(5, 9, cond=1), 0x0840, 0x3101, thumb_branch(8, 4), 0x1C08, 0x4770,
        )),
        "StringLength": (CODE | 1, thumb(
            0x2100, 0x5C42, 0x2AFF, thumb_branch(3, 6, cond=0), 0x3101, thumb_branch(5, 1), 0x1C08, 0x4770,
        )),
        "memcpy": (CODE, arm(
            0xE1A03000, 0xE3520000, 0x012FFF1E, 0xE4D1C001, 0xE4C3C001, 0xE2522001,
            arm_branch(6, 3, cond=1), 0xE12FFF1E,
        )),
    }


ROUTINES = {
    "CalcCRC16": (0, 1, 3, 7, 17, 31),
    "CountTrailingZeroBits": (0, 1, 2, 7, 15, 23, 31, 32),
    "StringLength": (0, 1, 7, 17, 31, 63),
    "memcpy": (0, 1, 3, 4, 15, 16, 17, 31, 63),
}


def fixture_cases(routines, seed) -> Iterator[Case]:
    rng = random.Random(seed)
    for name, sizes in ROUTINES.items():
        entry, code = routines[name]
        # Return in the callee's mode (including Thumb POP PC on ARMv4T).
        regs = {14: RETURN | (entry & 1)}
        for index, n in enumerate(sizes):
            ram = bytearray(rng.randbytes(RAM_SIZE))
            if name == "CalcCRC16":
                regs.update({0: RAM + 16, 1: n})
            elif name == "CountTrailingZeroBits":
                regs[0] = ((rng.getrandbits(32) | 1) << n) & 0xFFFFFFFF
            elif name == "StringLength":
                regs[0] = RAM + 16
                ram[16:16 + n] = bytes(rng.randrange(255) for _ in range(n))
                ram[16 + n] = 255
            else:
                alignment = index & 1
                regs.update({0: RAM + 96 + alignment, 1: RAM + 16 + alignment, 2: n})
            yield make_case(f"{name}/{n}", rng, index, code, is_thumb=bool(entry & 1),
                            code_base=entry & ~1, stop=RETURN, regs=regs, ram=ram, budget=4096)


def camera_case(routines, seed, global_pointer):
    entry, code = routines[CAMERA_ROUTINE]
    rng = random.Random(seed)
    ram_base = global_pointer & -RAM_SIZE
    # Keep the mutable pointer at its ELF address. Put the pointed-to camera
    # fields, output slots, and stack in the other half of the same RAM image.
    half = RAM_SIZE // 2
    scratch = ram_base + (half if global_pointer - ram_base < half else 0)
    ram = bytearray(rng.randbytes(RAM_SIZE))
    struct.pack_into("<I", ram, global_pointer - ram_base, scratch)
    regs = {0: scratch + 4, 1: scratch + 6, 13: scratch + half, 14: RETURN | (entry & 1)}
    return make_case(CAMERA_ROUTINE, rng, 0, code, is_thumb=bool(entry & 1),
                     code_base=entry & ~1, stop=RETURN, regs=regs, ram=ram, ram_base=ram_base)


def compare(process, case, seed, index, fold_readonly) -> int | None:
    oracle = lifted = None
    try:
        oracle = oracle_state(case)
        lifted, folded_reads = rust_state(process, case, fold_readonly)
        if oracle.error or lifted.error or oracle != lifted:
            raise RuntimeError("execution error" if oracle.error or lifted.error else "state mismatch")
    except (OSError, RuntimeError, ValueError, UcError) as exc:
        print(json.dumps(dict(
            error=str(exc), seed=hex(seed), index=index, initial=case.describe(),
            unicorn=oracle.describe() if oracle is not None else None,
            rust=lifted.describe() if lifted is not None else None,
        ), indent=2), file=sys.stderr)
        return None
    return folded_reads


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--cases", type=int, default=10240, help="randomized sequences (default: %(default)s; 0 runs only fixtures)")
    pipeline = parser.add_mutually_exclusive_group()
    pipeline.add_argument("--l1", dest="runner_arg", action="store_const", const="--l1",
                          help="execute canonicalized L1 rather than raw L0")
    pipeline.add_argument("--egglog", dest="runner_arg", action="store_const", const="--egglog",
                          help="execute equality-saturated L1")
    pipeline.add_argument("--fold-readonly", dest="runner_arg", action="store_const", const="--fold-readonly",
                          help="fold ROM read results in canonical L1 (requires real Emerald fixtures)")
    parser.add_argument("--seed", type=lambda text: int(text, 0), default=0xA7D1, help="random seed, decimal or 0x-prefixed")
    parser.add_argument("--elf", type=Path, help="unstripped Emerald ELF (default: $POKEEMERALD_DIR/pokeemerald.elf)")
    parser.add_argument("--require-real-fixtures", action="store_true", help="fail rather than use built-in snippets when the ELF is absent")
    args = parser.parse_args()
    if args.cases < 0:
        parser.error("--cases must be nonnegative")
    path = args.elf or DEFAULT_ELF
    fold_readonly = args.runner_arg == "--fold-readonly"
    global_pointer = None
    if path is None and (args.require_real_fixtures or fold_readonly):
        parser.error("real Emerald fixtures need --elf PATH or POKEEMERALD_DIR")
    if path is not None and (args.elf or args.require_real_fixtures or fold_readonly or path.is_file()):
        try:
            routines, global_pointer = compiled_routines(path, fold_readonly=fold_readonly)
        except (OSError, ValueError, ELFError) as exc:
            parser.error(str(exc))
        source = str(path)
    else:
        routines = fallback_routines()
        source = "built-in snippets (no Emerald ELF: pass --elf or set POKEEMERALD_DIR)"
    with subprocess.Popen(
        ["cargo", "run", "--quiet", "--release", "-p", "arch-gba", "--example", "gba_runner",
         *(["--", args.runner_arg] if args.runner_arg else [])],
        cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1,
    ) as process:
        rng = random.Random(args.seed)
        for index in range(args.cases):
            group, slot = divmod(index, len(GENERATORS))
            case = GENERATORS[slot](rng, group)
            if compare(process, case, args.seed, index, fold_readonly) is None:
                return 1
        # Stop between halves with one instruction of fuel; a fused BL would skip the sentinel.
        pc = CODE + PAGE - 2
        boundary = make_case("page-crossing-bl-prefix", rng, 0, thumb(0xF000, 0xF800),
                             is_thumb=True, code_base=pc, stop=pc + 2, budget=1)
        if compare(process, boundary, args.seed, None, fold_readonly) is None:
            return 1
        count = crc_folds = 0
        for case in fixture_cases(routines, args.seed):
            folds = compare(process, case, args.seed, None, fold_readonly)
            if folds is None:
                return 1
            count += 1
            if case.name.startswith("CalcCRC16/"):
                crc_folds += folds
        if global_pointer is not None:
            camera_folds = compare(process, camera_case(routines, args.seed, global_pointer),
                                   args.seed, None, fold_readonly)
            if camera_folds is None:
                return 1
            if not crc_folds or not camera_folds:
                print(f"missing executed ROM literal replacements: CalcCRC16={crc_folds}, "
                      f"{CAMERA_ROUTINE}={camera_folds}", file=sys.stderr)
                return 1
    if process.returncode:
        return 1
    print(f"matched {args.cases} randomized sequences and {count} fixture runs ({source}); seed={args.seed:#x}")
    if global_pointer is not None:
        print(f"matched {CAMERA_ROUTINE}; executed ROM literal replacements: "
              f"CalcCRC16={crc_folds}, {CAMERA_ROUTINE}={camera_folds}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
