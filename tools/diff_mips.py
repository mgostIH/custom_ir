# /// script
# requires-python = ">=3.11"
# dependencies = ["unicorn==2.1.4"]
# ///
"""Run `uv run tools/diff_mips.py` for Unicorn vs. L0, canonical L1, and egglog L1.

Checks every GPR, HI/LO, final PC, full RAM, and ordered bundle-entry PCs.
Scalar aligned memory accesses compare address, width, and value; lane stores
compare changed bytes, and lane loads compare the merged register results.
Branch delay slots are part of their bundle. For branch cases, compare RAM
changes at each bundle boundary instead of bus events: Unicorn 2.1.4's memory
hooks can make it execute the wrong instructions after a hooked delay slot.
All three IR pipelines must agree on their exact memory trace.
Alignment/overflow traps compare cause, fault path, registers, and RAM, but not
exception-vector PC or CP0 state. The oracle uses the related VR5432 CPU model,
not an exact VR4300. MMIO, timing, interrupts, and unpredictable operands
(e.g. divide by zero) are outside this harness.
"""

import argparse
import random
import subprocess
import sys
from dataclasses import dataclass
from itertools import groupby
from pathlib import Path

from unicorn import (
    UC_ARCH_MIPS, UC_ERR_READ_UNALIGNED, UC_ERR_WRITE_UNALIGNED, UC_HOOK_CODE,
    UC_HOOK_INTR, UC_HOOK_MEM_READ, UC_HOOK_MEM_WRITE, UC_MEM_READ,
    UC_MODE_BIG_ENDIAN, UC_MODE_MIPS64, UC_TLB_CPU, Uc, UcError,
    mips_const as mips,
)

ROOT = Path(__file__).resolve().parents[1]
# Direct-mapped, sign-extended KSEG0, with Unicorn's architectural TLB enabled.
CODE, RAM = 0xFFFFFFFF80100000, 0xFFFFFFFF80200000
PHYSICAL_MASK = 0x1FFFFFFF
PAGE = 4096
MASK = (1 << 64) - 1
BUDGET = 128
REGS = (*[getattr(mips, f"UC_MIPS_REG_{i}") for i in range(32)],
        mips.UC_MIPS_REG_HI, mips.UC_MIPS_REG_LO)
NAMES = (*[f"r{i}" for i in range(32)], "hi", "lo")
PIPELINES = ("L0", "canonical L1", "egglog L1")
OVERFLOW = 12
# QEMU/Unicorn internal interrupt number, not the architectural ExcCode.
UC_MIPS_EXCP_OVERFLOW = 21
LANES = (0x22, 0x26, 0x2A, 0x2E)
Access = tuple[int, str, int, int, int]


@dataclass(frozen=True)
class State:
    pc: int
    regs: tuple[int, ...]
    ram: bytes
    pcs: tuple[int, ...]
    accesses: tuple[Access, ...]
    trap: int | None


@dataclass(frozen=True)
class Case:
    name: str
    words: tuple[int, ...]
    regs: tuple[int, ...]
    ram: bytes
    slots: tuple[int, ...]  # Word indices, supplied by the program generator.
    trap: int | None

    @property
    def stop(self):
        return CODE + 4 * len(self.words)

    @property
    def code(self):
        return b"".join(word.to_bytes(4, "big") for word in self.words)

    def request(self):
        return " ".join([*(f"{v:x}" for v in (CODE, self.stop, RAM, *self.regs)),
                         self.code.hex(), self.ram.hex()]) + "\n"


def make_case(name, rng, words, *, regs=None, slots=(), trap=None, patches=()):
    registers = [0, *(rng.getrandbits(64) for _ in range(len(REGS) - 1))]
    for i, value in (regs or {}).items():
        registers[i] = value & MASK
    ram = bytearray(rng.randbytes(PAGE))
    for offset, data in patches:
        ram[offset:offset + len(data)] = data
    return Case(name, tuple(words), tuple(registers), bytes(ram), tuple(slots), trap)


def oracle(case):
    uc = Uc(UC_ARCH_MIPS, UC_MODE_MIPS64 | UC_MODE_BIG_ENDIAN)
    # The closest pinned Unicorn core; only VR4300/MIPS III instructions are generated.
    uc.ctl_set_cpu_model(mips.UC_CPU_MIPS64_VR5432)
    uc.ctl_set_tlb_mode(UC_TLB_CPU)
    # Kernel mode with KX/SX/UX enabled; crucially clear ERL/EXL from the reset state.
    uc.reg_write(mips.UC_MIPS_REG_CP0_STATUS, 0xE0)
    code_phys, ram_phys = CODE & PHYSICAL_MASK, RAM & PHYSICAL_MASK
    uc.mem_map(code_phys, PAGE)
    uc.mem_write(code_phys, case.code)
    uc.mem_map(ram_phys, PAGE)
    uc.mem_write(ram_phys, case.ram)
    for reg, value in zip(REGS, case.regs, strict=True):
        uc.reg_write(reg, value)
    pcs, accesses, interrupts = [], [], []
    slot_pcs = {CODE + 4 * index for index in case.slots}
    ram = case.ram
    reached_stop = False

    def observe_ram(guest):
        nonlocal ram
        if pcs:
            after = bytes(guest.mem_read(ram_phys, PAGE))
            accesses.extend((len(pcs) - 1, "w", RAM + i, 1, new)
                            for i, (old, new) in enumerate(zip(ram, after, strict=True)) if old != new)
            ram = after

    def on_code(guest, address, size, _):
        nonlocal reached_stop
        # An explicit hook lands PC on the sentinel *before* it executes. With
        # emu_start's "until" on MIPS, PC can instead remain at the last hook.
        if address == case.stop:
            reached_stop = True
            guest.emu_stop()
            return
        if not CODE <= address < case.stop or size != 4:
            raise RuntimeError(f"invalid Unicorn fetch {address:#x}/{size}")
        if address not in slot_pcs:
            if slot_pcs:
                observe_ram(guest)
            pcs.append(address)
        elif not pcs or pcs[-1] != address - 4:
            raise RuntimeError(f"unexpected entry through slot at {address:#x}")

    def on_access(guest, kind, address, size, value, _):
        # With the architectural TLB the memory hook sees the translated address.
        if not ram_phys <= address <= ram_phys + PAGE - size:
            raise RuntimeError(f"Unicorn data access outside RAM: {address:#x}/{size}")
        if kind == UC_MEM_READ:
            value = int.from_bytes(guest.mem_read(address, size), "big")
        else:
            value &= (1 << (size * 8)) - 1  # Unicorn's hook value is signed int64.
        accesses.append((len(pcs) - 1, "r" if kind == UC_MEM_READ else "w",
                         RAM + address - ram_phys, size, value))

    def on_interrupt(guest, number, _):
        interrupts.append(number)
        guest.emu_stop()

    uc.hook_add(UC_HOOK_CODE, on_code)
    if not slot_pcs:
        uc.hook_add(UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, on_access)
    uc.hook_add(UC_HOOK_INTR, on_interrupt)
    trap = None
    try:
        uc.emu_start(CODE, 0, count=BUDGET)
    except UcError as error:
        if error.errno == UC_ERR_READ_UNALIGNED:
            trap = 4  # AdEL
        elif error.errno == UC_ERR_WRITE_UNALIGNED:
            trap = 5  # AdES
        else:
            raise RuntimeError(f"Unicorn could not execute: {error}; interrupts={interrupts}") from error
    else:
        if interrupts == [UC_MIPS_EXCP_OVERFLOW]:
            trap = OVERFLOW
        elif interrupts:
            raise RuntimeError(f"unexpected Unicorn interrupts {interrupts}")
    pc = uc.reg_read(mips.UC_MIPS_REG_PC)
    if trap != case.trap:
        raise RuntimeError(f"Unicorn trap {trap}, expected {case.trap}; PC={pc:#x}")
    if trap is None and (not reached_stop or pc != case.stop):
        raise RuntimeError(f"Unicorn did not reach sentinel {case.stop:#x}; PC={pc:#x}")
    if slot_pcs:
        observe_ram(uc)
    else:
        ram = bytes(uc.mem_read(ram_phys, PAGE))
    return State(pc, tuple(uc.reg_read(reg) for reg in REGS), ram, tuple(pcs), tuple(accesses), trap)


def rust_state(line):
    fields = line.split()
    if len(fields) != 40 or fields[0] != "OK":
        raise RuntimeError(line.strip() or "differential runner closed stdout unexpectedly")
    _, trap, pc, *rest = fields
    *regs, ram, pcs, entries = rest

    def access(entry):
        bundle, kind, addr, size, value = entry.split(":")
        return int(bundle, 16), kind, int(addr, 16), int(size, 16), int(value, 16)

    return State(int(pc, 16), tuple(int(v, 16) for v in regs), bytes.fromhex(ram),
                 tuple(int(v, 16) for v in pcs.split(",")),
                 () if entries == "-" else tuple(map(access, entries.split(","))),
                 None if trap == "-" else int(trap))


def normalized_accesses(case, state):
    # LWL/LWR can generate a probing read as well as an aligned read in
    # Unicorn; register comparison verifies the merged results. Lane stores can
    # split into several writes or read/modify/write a whole aligned container.
    # Compare changes at the end of each lane instruction or branch bundle.
    shadow = bytearray(case.ram)
    trace = []
    for bundle, accesses in groupby(state.accesses, key=lambda a: a[0]):
        pc = state.pcs[bundle]
        effects_only = bool(case.slots) or case.words[(pc - CODE) // 4] >> 26 in LANES
        before = {}
        for entry in accesses:
            _, kind, address, size, value = entry
            if not effects_only:
                trace.append(entry)
            if kind == "w":
                offset = address - RAM
                data = value.to_bytes(size, "big")
                for i, byte in enumerate(data, offset):
                    if effects_only:
                        before.setdefault(i, shadow[i])
                    shadow[i] = byte
        trace.extend((bundle, "w", RAM + i, 1, shadow[i]) for i in sorted(before) if shadow[i] != before[i])
    return trace


def compare(case, expected, actual, *, against_unicorn):
    if expected.trap != actual.trap:
        raise RuntimeError(f"trap expected {expected.trap}, got {actual.trap}")
    if (expected.trap is None or not against_unicorn) and expected.pc != actual.pc:
        raise RuntimeError(f"PC expected {expected.pc:#x}, got {actual.pc:#x}")
    for name, old, new in zip(NAMES, expected.regs, actual.regs, strict=True):
        if old != new:
            raise RuntimeError(f"{name} expected {old:#018x}, got {new:#018x}")
    if expected.pcs != actual.pcs:
        raise RuntimeError(f"bundle PCs expected {list(map(hex, expected.pcs))}, got {list(map(hex, actual.pcs))}")
    if expected.ram != actual.ram:
        for i, (old, new) in enumerate(zip(expected.ram, actual.ram, strict=True)):
            if old != new:
                raise RuntimeError(f"RAM[{RAM + i:#x}] expected {old:#04x}, got {new:#04x}")
    a, b = expected.accesses, actual.accesses
    if against_unicorn:
        a, b = normalized_accesses(case, expected), normalized_accesses(case, actual)
    if a != b:
        raise RuntimeError(f"ordered accesses expected {a!r}, got {b!r}")


def r(funct, rs=0, rt=0, rd=0, sa=0):
    return rs << 21 | rt << 16 | rd << 11 | sa << 6 | funct


def i(opcode, rs, rt, imm):
    return opcode << 26 | rs << 21 | rt << 16 | (imm & 0xFFFF)


def j(opcode, index):
    return opcode << 26 | ((CODE // 4 + index) & 0x3FFFFFF)


def signed_word(n):
    return ((n & 0xFFFFFFFF) ^ 0x80000000) - 0x80000000


def integer(rng, index):
    words = [r(op, 1, 2, dest) for dest, op in enumerate((0x21, 0x23, 0x20, 0x22), 6)]
    # The four word arithmetic ops see sign-extended, non-overflowing operands.
    a, b = rng.randrange(-(1 << 30), 1 << 30), rng.randrange(-(1 << 30), 1 << 30)
    words += [r(op, 3, 4, dest) for dest, op in enumerate((0x2D, 0x2F, 0x24, 0x25, 0x26, 0x27, 0x2A, 0x2B), 10)]
    words += [i(op, 3, dest, rng.randrange(-32768, 32768))
              for dest, op in enumerate((0x19, 0xA, 0xB, 0xC, 0xD, 0xE), 18)]
    words += [i(0x9, 1, 24, rng.randrange(-32768, 32768)), i(0xF, 0, 25, rng.getrandbits(16)),
              i(0x19, 3, 0, 1), r(0x25, 0, 4, 26)]
    return make_case(f"integer-{index}", rng, words, regs={1: a, 2: b})


def shifts(rng, index, *, count=None):
    if count is None:
        count = rng.getrandbits(64)
    words = [r(op, rt=1, rd=dst, sa=count % 32) for dst, op in enumerate((0, 2, 3), 4)]
    words += [r(op, 3, 1, dst) for dst, op in enumerate((4, 6, 7), 7)]
    words += [r(op, rt=2, rd=dst, sa=count % 32)
              for dst, op in enumerate((0x38, 0x3A, 0x3B, 0x3C, 0x3E, 0x3F), 10)]
    words += [r(op, 3, 2, dst) for dst, op in enumerate((0x14, 0x16, 0x17), 16)]
    return make_case(f"shifts-{index}", rng, words,
                     regs={1: signed_word(rng.getrandbits(32)), 3: count})


def hilo(rng, index):
    op = 0x18 + index % 8  # MULT/U, DIV/U, DMULT/U, DDIV/U
    a, b = rng.getrandbits(64), rng.getrandbits(64)
    if op < 0x1C:
        a, b = signed_word(a), signed_word(b)
    # Keep division inputs determinate even on original MIPS III.
    if b == 0 or (b & MASK) == MASK and a in (-(1 << 31), 1 << 63):
        b = 1
    words = [r(0x11, rs=3), r(0x13, rs=4), r(0x10, rd=6), r(0x12, rd=7),
             r(op, 1, 2), r(0x10, rd=8), r(0x12, rd=9)]
    return make_case(f"hilo-{op:02x}-{index}", rng, words, regs={1: a, 2: b})


# Widths in bytes. Use both signed and unsigned loads, and round-trip stores.
MEMORY = ((0x20, 1), (0x24, 1), (0x21, 2), (0x25, 2), (0x23, 4), (0x27, 4), (0x37, 8),
          (0x28, 1), (0x29, 2), (0x2B, 4), (0x3F, 8))


def memory(rng, index, *, fixed=False):
    words = []
    for dest, (op, width) in enumerate(MEMORY, 1):
        disp = -16 if fixed else rng.randrange(-32, 32) * width
        words.append(i(op, 20, dest, disp))
        if dest >= 8:
            words.append(i({1: 0x24, 2: 0x25, 4: 0x27, 8: 0x37}[width], 20, dest + 4, disp))
    return make_case(f"memory-{index}", rng, words, regs={20: RAM + 0x800},
                     patches=((0x7F0, bytes.fromhex("80 01 ff 7f fe dc ba 98")),))


def lanes(rng, index):
    # Exercise every byte position; LE mistakes show up even when the pair spans blocks.
    offset = index % 4
    words = [i(0x22, 20, 1, offset), i(0x26, 20, 2, offset),
             i(0x22, 20, 3, offset), i(0x26, 20, 3, offset + 3),
             i(0x2A, 20, 4, offset + 16), i(0x2E, 20, 4, offset + 32),
             i(0x2A, 20, 4, offset + 48), i(0x2E, 20, 4, offset + 51)]
    # VR4300 preserves the upper half on a partial LWR merge, but Unicorn
    # sign-extends. Canonical word inputs let us check all four merge lanes
    # without claiming arbitrary upper-half parity.
    regs = {k: signed_word(rng.getrandbits(32)) for k in range(1, 5)}
    return make_case(f"word-lanes-{offset}", rng, words, regs={**regs, 20: RAM + 0x800})


# The predicate is "rs == rhs", "rs != rhs", "rs <= 0", "rs > 0", "rs < 0", or "rs >= 0".
BRANCHES = (("beq", 4, None, 1, 0), ("bne", 5, None, 0, 1),
            ("blez", 6, 0, 1 << 32, 0), ("bgtz", 7, 0, 0, 1 << 32),
            ("beql", 0x14, None, 1, 0), ("bnel", 0x15, None, 0, 1),
            ("blezl", 0x16, 0, 1 << 32, 0), ("bgtzl", 0x17, 0, 0, 1 << 32),
            ("bltz", 1, 0, 0, -(1 << 40)), ("bgez", 1, 1, -(1 << 40), 0),
            ("bltzl", 1, 2, 0, -(1 << 40)), ("bgezl", 1, 3, -(1 << 40), 0),
            ("bltzal", 1, 0x10, 0, -(1 << 40)), ("bgezal", 1, 0x11, -(1 << 40), 0),
            ("bltzall", 1, 0x12, 0, -(1 << 40)), ("bgezall", 1, 0x13, -(1 << 40), 0))


def branch(rng, index, *, taken, use_store, annul_unaligned=False):
    name, op, sub, false, true = BRANCHES[index % len(BRANCHES)]
    target = 5
    rhs = rng.getrandbits(64) if sub is None else 0
    rs = rhs + (true if taken else false)
    opposite = rhs + (false if taken else true)
    regs = {1: rs, 2: rhs, 3: opposite, 20: RAM + 0x800}
    if annul_unaligned:
        slot = i(0x37, 20, 8, 1)
    elif sub is not None and sub >= 0x10:
        slot = i(0x3F, 20, 31, -8)  # Link is visible in an executed delay slot.
    elif use_store:
        slot = i(0x3F, 20, 4, -8)
    else:
        slot = r(0x25, 3, 0, 1)  # Changes the predicate if evaluated too late.
    words = [i(op, 1, 2 if sub is None else sub, target - 1), slot,
             i(0x19, 6, 6, 1), j(2, 6), i(0x3F, 20, 5, 0), i(0x19, 6, 6, -1)]
    return make_case(f"{name}-{'taken' if taken else 'fallthrough'}", rng, words, slots=(1, 4), regs=regs)


def jumps(rng):
    # Both JAL and JALR publish the link before the slot; JR/JALR capture the
    # register target before the slot writes it. Every path has a poison word.
    for name, word, slot in (("j", j(2, 3), i(0x19, 7, 7, 1)),
                             ("jal", j(3, 3), r(0x25, 31, 0, 7)),
                             ("jr", r(8, rs=1), r(0x25, 2, 0, 1)),
                             ("jalr", r(9, rs=1, rd=5), i(0x19, 5, 1, 0))):
        yield make_case(name, rng, [word, slot, i(0x19, 8, 8, 1), i(0x19, 9, 9, 1)],
                        slots=(1,), regs={1: CODE + 12, 2: CODE + 8})


def fixtures(rng):
    # This first case cannot succeed with a 32-bit core or little-endian decoder.
    yield make_case("mips64-be-probe", rng, [i(0x19, 1, 2, 1)], regs={1: 0x1234567887654321})
    yield memory(rng, 0, fixed=True)
    for index in range(4):
        yield lanes(rng, index)
    for count in (0, 1, 31, 32, 33, 63, 64, 65, 127):
        yield shifts(rng, count, count=count)
    for index in range(8):
        yield hilo(rng, index)
    for index in range(len(BRANCHES)):
        for taken in (False, True):
            yield branch(rng, index, taken=taken, use_store=bool(index % 2))
    yield branch(rng, 4, taken=False, use_store=False, annul_unaligned=True)
    yield from jumps(rng)
    yield make_case("backward-bne", rng, [i(0x19, 1, 1, -1), i(5, 1, 0, -2), i(0x3F, 20, 1, -8)],
                    slots=(2,), regs={1: 3, 20: RAM + 0x800})
    for op, width in MEMORY:
        if width > 1:
            yield make_case(f"unaligned-{op:02x}", rng, [i(op, 20, 1, 1)], regs={20: RAM + 0x800},
                            trap=5 if op in (0x29, 0x2B, 0x3F) else 4)
    for op, limit in ((8, (1 << 31) - 1), (0x18, (1 << 63) - 1)):
        yield make_case(f"overflow-{op:02x}", rng, [i(op, 1, 2, 1)], regs={1: limit}, trap=OVERFLOW)


def cases(seed, count):
    rng = random.Random(seed)
    yield from fixtures(rng)
    for index in range(count):
        gen = rng.choice((integer, shifts, hilo, memory, lanes, branch))
        if gen is branch:
            yield branch(rng, rng.randrange(len(BRANCHES)), taken=bool(rng.getrandbits(1)),
                         use_store=bool(rng.getrandbits(1)))
        else:
            yield gen(rng, index)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=lambda text: int(text, 0), default=0x5EED4300)
    parser.add_argument("--cases", type=int, default=96, help="randomized sequences beyond fixtures (default: %(default)s)")
    parser.add_argument("--case", type=int, help="only run this zero-based case index, including fixtures")
    args = parser.parse_args()
    if args.cases < 0 or args.case is not None and args.case < 0:
        parser.error("--cases and --case must be nonnegative")
    matched = 0
    cmd = ["cargo", "run", "--quiet", "--release", "-p", "arch-mips", "--example", "differential"]
    with subprocess.Popen(cmd, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True, bufsize=1) as process:
        for index, case in enumerate(cases(args.seed, args.cases)):
            if args.case is not None and args.case != index:
                continue
            side = "Unicorn"
            try:
                want = oracle(case)
                process.stdin.write(case.request())
                process.stdin.flush()
                side = "Rust runner"
                first = process.stdout.readline()
                if first.startswith("BAD "):
                    raise RuntimeError(first.strip())
                lines = (first, process.stdout.readline(), process.stdout.readline())
                baseline = None
                for side, line in zip(PIPELINES, lines, strict=True):
                    actual = rust_state(line)
                    compare(case, want, actual, against_unicorn=True)
                    if baseline is None:
                        baseline = actual
                    else:
                        compare(case, baseline, actual, against_unicorn=False)
            except (UcError, RuntimeError, OSError, ValueError) as error:
                print(f"case {index} ({case.name}), {side}: {error}", file=sys.stderr)
                print(f"words: {' '.join(f'{word:08x}' for word in case.words)}", file=sys.stderr)
                print(f"reproduce: uv run tools/diff_mips.py --seed {args.seed:#x} --cases {args.cases} --case {index}",
                      file=sys.stderr)
                return 1
            matched += 1
        process.stdin.close()
    if process.returncode:
        return 1
    if not matched:
        parser.error("--case selects no sequence")
    print(f"matched {matched} MIPS64 big-endian sequences: Unicorn = L0 = canonical L1 = egglog L1; seed={args.seed:#x}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
