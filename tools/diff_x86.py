# /// script
# requires-python = ">=3.11"
# dependencies = ["unicorn==2.1.4"]
# ///
"""Run from the workspace with `uv run tools/diff_x86.py`.

Each sequence is executed in Unicorn long mode and by the persistent Rust runner,
which replays both lifted L0 and the shared egglog-optimized pipeline. All modeled
registers, all RAM bytes, and the executed instruction addresses must match.
"""

import argparse
import json
import math
import random
import struct
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

from unicorn import UC_ARCH_X86, UC_HOOK_CODE, UC_MODE_64, UC_PROT_EXEC, UC_PROT_READ, Uc, UcError
from unicorn import x86_const as x86

ROOT = Path(__file__).resolve().parents[1]
# Nonzero high halves catch accidentally truncating addresses to 32 bits.
CODE, RAM = 0x1_0010_0000, 0x1_0020_0000
PAGE = 4096
BUDGET = 64
CF, PF, AF, ZF, SF, OF = (1 << bit for bit in (0, 2, 4, 6, 7, 11))
FLAGS = CF | PF | AF | ZF | SF | OF
MXCSR_MASKED = 0x1F80
PE = 1 << 5
GPR_NAMES = ("rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", *(f"r{i}" for i in range(8, 16)))
XMM_NAMES = tuple(f"xmm{i}" for i in range(16))
GPRS = tuple(getattr(x86, f"UC_X86_REG_{name.upper()}") for name in GPR_NAMES)
XMMS = tuple(getattr(x86, f"UC_X86_REG_{name.upper()}") for name in XMM_NAMES)
WIDTHS = (8, 16, 32, 64)
ALU = (("add", 0x00, 0), ("adc", 0x10, 2), ("sbb", 0x18, 3), ("sub", 0x28, 5), ("cmp", 0x38, 7))
PACKED = (
    ("pxor", 0xEF), ("por", 0xEB), ("pand", 0xDB),
    ("paddb", 0xFC), ("paddw", 0xFD), ("paddd", 0xFE), ("paddq", 0xD4),
    ("psubb", 0xF8), ("psubw", 0xF9), ("psubd", 0xFA), ("psubq", 0xFB),
)
FP = (("add", 0x58), ("sub", 0x5C), ("mul", 0x59), ("div", 0x5E), ("sqrt", 0x51))
JCC_TRUE = (OF, 0, CF, 0, ZF, 0, CF, 0, SF, 0, PF, 0, SF, 0, ZF, 0)


@dataclass(frozen=True)
class State:
    rip: int
    flags: int
    mxcsr: int
    gprs: tuple[int, ...]
    xmms: tuple[int, ...]
    ram: bytes
    pcs: tuple[int, ...] = ()


@dataclass(frozen=True)
class Case:
    name: str
    code: bytes
    initial: State

    @property
    def stop(self):
        return self.initial.rip + len(self.code)

    def request(self):
        state = self.initial
        values = (BUDGET, state.rip, self.stop, RAM, state.flags, state.mxcsr, *state.gprs, *state.xmms)
        return " ".join([*(f"{v:x}" for v in values), self.code.hex(), state.ram.hex()]) + "\n"


def make_case(name, rng, code, *, gprs=None, xmms=None, flags=None, mxcsr=None):
    registers = [rng.getrandbits(64) for _ in GPRS]
    vectors = [rng.getrandbits(128) for _ in XMMS]
    for i, value in (gprs or {}).items():
        registers[i] = value
    for i, value in (xmms or {}).items():
        vectors[i] = value
    if flags is None:
        flags = rng.getrandbits(12) & FLAGS
    if mxcsr is None:
        mxcsr = MXCSR_MASKED | (rng.randrange(4) << 13) | rng.randrange(64)
    return Case(name, code, State(CODE, flags, mxcsr, tuple(registers), tuple(vectors), rng.randbytes(PAGE)))


def unicorn_state(case):
    uc = Uc(UC_ARCH_X86, UC_MODE_64)
    state = case.initial
    uc.mem_map(state.rip, PAGE)
    uc.mem_write(state.rip, case.code)
    uc.mem_protect(state.rip, PAGE, UC_PROT_READ | UC_PROT_EXEC)
    uc.mem_map(RAM, PAGE)
    uc.mem_write(RAM, state.ram)
    uc.reg_write(x86.UC_X86_REG_EFLAGS, state.flags | 2)  # RFLAGS bit 1 is fixed to 1.
    uc.reg_write(x86.UC_X86_REG_MXCSR, state.mxcsr)
    for reg, value in zip(GPRS, state.gprs, strict=True):
        uc.reg_write(reg, value)
    for reg, value in zip(XMMS, state.xmms, strict=True):
        uc.reg_write(reg, value)
    pcs = []

    def trace(_uc, address, _size, _data):
        pcs.append(address)

    uc.hook_add(UC_HOOK_CODE, trace)
    uc.emu_start(state.rip, case.stop, count=BUDGET)
    rip = uc.reg_read(x86.UC_X86_REG_RIP)
    if rip != case.stop:
        raise RuntimeError(f"Unicorn left the sequence at {rip:#x}, expected stop {case.stop:#x}")
    return State(
        rip, uc.reg_read(x86.UC_X86_REG_EFLAGS) & FLAGS, uc.reg_read(x86.UC_X86_REG_MXCSR),
        tuple(uc.reg_read(reg) for reg in GPRS), tuple(uc.reg_read(reg) for reg in XMMS),
        bytes(uc.mem_read(RAM, PAGE)), tuple(pcs),
    )


def rust_state(line):
    fields = line.split()
    if len(fields) < 38 or fields[0] != "OK":
        raise RuntimeError(line.strip() or "x86_runner closed stdout unexpectedly")
    rip, flags, mxcsr, *rest = fields[1:]
    gprs = tuple(int(value, 16) for value in rest[:16])
    xmms = tuple(int(value, 16) for value in rest[16:32])
    pcs = () if rest[33:] == ["-"] else tuple(int(pc, 16) for pc in rest[33:])
    return State(int(rip, 16), int(flags, 16), int(mxcsr, 16), gprs, xmms, bytes.fromhex(rest[32]), pcs)


def differences(expected, actual):
    result = {}
    values = zip(
        ("rip", "rflags", "mxcsr", *GPR_NAMES, *XMM_NAMES),
        (expected.rip, expected.flags, expected.mxcsr, *expected.gprs, *expected.xmms),
        (actual.rip, actual.flags, actual.mxcsr, *actual.gprs, *actual.xmms),
        strict=True,
    )
    for name, a, b in values:
        if a != b:
            result[name] = {"unicorn": hex(a), "rust": hex(b)}
    if expected.ram != actual.ram:
        delta = [(hex(RAM + i), hex(a), hex(b)) for i, (a, b) in enumerate(zip(expected.ram, actual.ram)) if a != b]
        result["ram"] = {"lengths": [len(expected.ram), len(actual.ram)],
                         "changed_bytes": len(delta), "first_differences": delta[:16]}
    if expected.pcs != actual.pcs:
        result["executed_pcs"] = {"unicorn": list(map(hex, expected.pcs)), "rust": list(map(hex, actual.pcs))}
    return result


def compare(process, case, seed, index, count):
    mode, delta = "Unicorn", {}
    try:
        expected = unicorn_state(case)
        mode = "runner"
        process.stdin.write(case.request())
        process.stdin.flush()
        l0 = process.stdout.readline()
        if l0.startswith("BAD ") or not l0:
            raise RuntimeError(l0.strip() or "x86_runner closed stdout unexpectedly")
        optimized = process.stdout.readline()
        for mode, line in (("L0", l0), ("optimized", optimized)):
            actual = rust_state(line)
            if actual != expected:
                delta = differences(expected, actual)
                raise RuntimeError("state mismatch")
    except (OSError, RuntimeError, ValueError, UcError) as exc:
        print(json.dumps({
            "error": str(exc), "mode": mode, "case": case.name, "index": index, "seed": hex(seed),
            "reproduce": f"uv run tools/diff_x86.py --seed {seed:#x} --cases {count} --case {index}",
            "differences": delta, "runner_request": case.request().strip(),
        }, indent=2), file=sys.stderr)
        return False
    return True


def rex(*, wide=False, reg=0, index=0, rm=0, force=False):
    bits = (wide << 3) | ((reg >> 3) << 2) | ((index >> 3) << 1) | (rm >> 3)
    return bytes([0x40 | bits]) if bits or force else b""


def size_prefix(width, reg=0, rm=0, *, high_byte=False, register_rm=True):
    force = width == 8 and not high_byte and (4 <= reg < 8 or register_rm and 4 <= rm < 8)
    return (b"\x66" if width == 16 else b"") + rex(wide=width == 64, reg=reg, rm=rm, force=force)


def rr(opcode, width, reg, rm, *, high_byte=False):
    return size_prefix(width, reg, rm, high_byte=high_byte) + bytes([opcode, 0xC0 | ((reg & 7) << 3) | (rm & 7)])


def alu_reg(rng, index):
    group, op = divmod(index, len(ALU))
    width = WIDTHS[group % len(WIDTHS)]
    name, opcode, _ = ALU[op]
    word = width != 8
    # Regular and reversed opcode directions; retain the result in R11 and copy to RAX.
    mov = rr(0x88 + word, width, 9, 11)
    operation = (rr(opcode + word, width, 10, 11) if group % 2 == 0
                 else rr(opcode + 2 + word, width, 11, 10))
    code = mov + operation + rr(0x8A + word, width, 0, 11)
    sign = 1 << (width - 1)
    edge = (0, 1, 0xF, 0x10, sign - 1, sign, (sign << 1) - 1)
    args = {i: rng.choice(edge) if rng.getrandbits(1) else rng.getrandbits(width) for i in (9, 10)}
    args = {i: value | ((rng.getrandbits(64) >> width) << width) for i, value in args.items()}
    return make_case(f"{name}-reg-{width}", rng, code, gprs=args)


def alu_mem(rng, index):
    group, op = divmod(index, len(ALU))
    width = WIDTHS[group % len(WIDTHS)]
    name, _, extension = ALU[op]
    # Group-1 imm8 form, sign-extending for word/dword/qword, with an unaligned operand.
    code = size_prefix(width, rm=13, register_rm=False) + bytes([0x80 if width == 8 else 0x83,
                                                                 0x45 | extension << 3, 0xF3, 0xFF])
    code += bytes.fromhex("4d 8b 75 f3")  # MOV R14,[R13-13] observes the resulting bytes.
    return make_case(f"{name}-mem-imm8-{width}", rng, code, gprs={13: RAM + 40})


def inc_dec(rng, index):
    width = WIDTHS[index // 2 % len(WIDTHS)]
    extension = index % 2
    target = 4 if width == 8 else 12  # AH without REX, otherwise R12.
    code = rr(0xFE if width == 8 else 0xFF, width, extension, target, high_byte=width == 8)
    code += bytes.fromhex("90")
    sign = 1 << (width - 1)
    edge = rng.choice((0, 1, sign - 1, sign, (sign << 1) - 1))
    offset = 8 if width == 8 else 0
    low, high = (1 << offset) - 1, (1 << (offset + width)) - 1
    initial = rng.getrandbits(64) & ~(high ^ low) | (edge << offset)
    return make_case("dec" if extension else "inc", rng, code, gprs={0 if width == 8 else target: initial})


def rip_relative(code, opcode, address):
    return opcode + struct.pack("<i", address - (CODE + len(code) + len(opcode) + 4))


def memory(rng, _index):
    code = bytes.fromhex("""
        4f 89 4c b5 f9        47 8b 64 b5 fb
        47 0f b6 7c b5 f9     4f 0f bf 54 b5 fc
        66 44 89 84 24 93 00 00 00
        8a 04 b5 c0 ff ff ff  4f 8d 5c f5 80
    """)
    # SIB store/loads, RSP+disp32, no-base SIB, unmapped LEA (must not load), then RIP-relative data.
    code += rip_relative(code, bytes.fromhex("48 8b 0d"), RAM + 256)  # MOV RCX,[RIP+disp32]
    code += rip_relative(code, bytes.fromhex("48 89 0d"), RAM + 288)  # MOV [RIP+disp32],RCX
    return make_case("sib-rip-relative-memory", rng, code, gprs={4: RAM + 512, 6: RAM // 4 + 16,
                                                                  13: RAM + 96, 14: 3})


def subregisters(rng):
    code = bytes.fromhex("""
        b8 78 56 34 12     b4 80              88 e6
        0f b6 de          0f be f6           41 b0 8a
        44 88 c4          4c 0f be e4        66 41 b9 00 80
        4d 0f bf d9       49 be ff ff ff ff 00 00 00 80
        4d 63 d6          49 c7 c7 00 00 00 80
    """)
    # AH vs SPL under REX, high-byte MOVZX/MOVSX, 16-bit preserve, MOVABS and MOVSXD.
    return make_case("partial-register-moves", rng, code)


def jcc(cc, displacement, near):
    if near:
        return bytes([0x0F, 0x80 + cc]) + struct.pack("<i", displacement)
    return bytes([0x70 + cc]) + struct.pack("<b", displacement)


def branch(rng, index):
    cc, taken = divmod(index % 32, 2)
    fall = rr(0x89, 64, 1, 8)
    target = rr(0x89, 64, 2, 8)
    near = bool((cc + taken) % 2)
    code = jcc(cc, len(fall) + 2, near) + fall + bytes([0xEB, len(target)]) + target
    flags = JCC_TRUE[cc if taken else cc ^ 1] | (rng.getrandbits(5) & AF)
    return make_case(f"jcc-{cc:x}-{'near' if near else 'short'}-{'taken' if taken else 'fallthrough'}",
                     rng, code, flags=flags)


def loop(rng):
    begin = bytes.fromhex("49 c7 c0 03 00 00 00")  # MOV R8,3
    body = bytes.fromhex("48 ff c0 49 ff c8")     # INC RAX; DEC R8
    code = begin + body + jcc(5, -(len(body) + 6), True) + bytes.fromhex("e9 01 00 00 00 90")
    return make_case("backward-jne-near-jmp", rng, code)


def sse(prefix, opcode, reg, rm):
    return bytes([prefix]) + rex(reg=reg, rm=rm) + bytes([0x0F, opcode, 0xC0 | (reg & 7) << 3 | (rm & 7)])


def packed(rng, index):
    name, opcode = PACKED[index % len(PACKED)]
    code = sse(0x66, 0x6F, 15, 1) + sse(0x66, opcode, 15, 8) + sse(0xF3, 0x7F, 15, 0)
    operands = None
    if index < len(PACKED):
        # Every lane size gets wraparound and nonuniform neighboring lane values.
        operands = {1: int("ffff00007fff8000ff00fe0180ff017f", 16),
                    8: int("000100020001ffff01020102ff010201", 16)}
    return make_case(name, rng, code, xmms=operands)


def lane(rng, width, value):
    bits = int.from_bytes(struct.pack("<f" if width == 32 else "<d", value), "little")
    return (rng.getrandbits(128 - width) << width) | bits


def floating(rng, index, *, tie=False, rc=None):
    group, op = divmod(index, len(FP))
    width = 32 if group % 2 == 0 else 64
    name, opcode = FP[op]
    code = sse(0xF3 if width == 32 else 0xF2, opcode, 9, 14) + sse(0xF3, 0x6F, 3, 9)
    rc = rng.randrange(4) if rc is None else rc
    sticky = rng.randrange(64)
    # Unicorn 2.1.4 does not expose newly raised SSE sticky flags, even via
    # STMXCSR. Check full MXCSR without masking: generate exact operations,
    # or explicitly start a tie case with the sole raised flag (PE) already set.
    if tie:
        a, b = 1.0, math.ldexp(1.0, -24 if width == 32 else -53)
        sticky |= PE
    else:
        exponent = rng.randrange(-40, 41)
        a = math.ldexp(rng.choice((-1.0, 1.0)), exponent)
        b = math.ldexp(rng.choice((-1.0, 1.0)), exponent + rng.randrange(-2, 3))
        if name == "sqrt":
            b = rng.choice((-0.0, 0.0, math.ldexp(1.0, 2 * exponent)))
    return make_case(f"{name}{'ss' if width == 32 else 'sd'}-{'tie' if tie else 'exact'}-rc{rc}",
                     rng, code, mxcsr=MXCSR_MASKED | rc << 13 | sticky,
                     xmms={9: lane(rng, width, a), 14: lane(rng, width, b)})


def fixtures(rng):
    yield subregisters(rng)
    yield memory(rng, 0)
    yield make_case("read-own-opcode", rng, bytes.fromhex("8a 05 fa ff ff ff"))
    yield make_case("read-code-page-padding", rng, bytes.fromhex("8b 05 02 00 00 00"))
    yield loop(rng)
    yield make_case("adc-ah-bh", rng, bytes.fromhex("10 fc 90"), gprs={0: 0x7F00, 3: 0}, flags=CF)
    yield make_case("sbb-spl-r8b", rng, bytes.fromhex("44 18 c4 90"), gprs={4: 0, 8: 0}, flags=CF)
    for index in range(32):
        yield branch(rng, index)
    for index in range(len(PACKED)):
        yield packed(rng, index)
    for index in range(2 * len(FP)):
        yield floating(rng, index)
    for width_index in range(2):
        for rc in range(4):
            yield floating(rng, width_index * len(FP), tie=True, rc=rc)


GENERATORS = (alu_reg, alu_mem, inc_dec, memory, packed, floating, branch)


def cases(seed, count):
    yield from fixtures(random.Random(seed))
    rng = random.Random(seed)
    for index in range(count):
        group, slot = divmod(index, len(GENERATORS))
        yield GENERATORS[slot](rng, group)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cases", type=int, default=256, help="seeded sequences besides fixtures (default: %(default)s)")
    parser.add_argument("--seed", type=lambda text: int(text, 0), default=0x5EED8664, help="decimal or 0x-prefixed seed")
    parser.add_argument("--case", type=int, help="only run the given zero-based case index (fixtures precede seeded cases)")
    args = parser.parse_args()
    if args.cases < 0 or args.case is not None and args.case < 0:
        parser.error("--cases and --case must be nonnegative")
    matched = 0
    with subprocess.Popen(
        ["cargo", "run", "--quiet", "--release", "-p", "arch-x86", "--example", "x86_runner"],
        cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1,
    ) as process:
        for index, case in enumerate(cases(args.seed, args.cases)):
            if args.case is not None and index != args.case:
                continue
            if not compare(process, case, args.seed, index, args.cases):
                return 1
            matched += 1
            if args.case is not None:
                break
    if process.returncode:
        return 1
    if not matched:
        parser.error("--case selects no sequence")
    print(f"matched {matched} x86-64 sequences: Unicorn = L0 = optimized; seed={args.seed:#x}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
