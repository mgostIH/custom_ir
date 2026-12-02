# /// script
# requires-python = ">=3.11"
# dependencies = ["unicorn==2.1.4"]
# ///
"""Run from the workspace with `uv run tools/diff_native.py [--aot]`.

The Rust fixture runner first checks native code against ir-eval, including every
ordered Recorder request and reply (even IR register reads). Unicorn executes the
original guest loops and independently checks the instruction path, all modeled
registers/flags, the entire RAM page, and ordered data access addresses/sizes/values.
Unicorn does not expose IR-level register access callbacks.

With --aot, also link the emitted host object into a C program and run it. This
requires a host C compiler (CC, default cc), not a guest cross-compiler.
"""

import argparse
import os
import shlex
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

from unicorn import (
    UC_ARCH_ARM,
    UC_ARCH_X86,
    UC_HOOK_CODE,
    UC_ERR_READ_UNMAPPED,
    UC_HOOK_MEM_READ_UNMAPPED,
    UC_HOOK_MEM_READ,
    UC_HOOK_MEM_WRITE,
    UC_MEM_READ,
    UC_MODE_64,
    UC_MODE_ARM,
    UC_PROT_EXEC,
    UC_PROT_READ,
    Uc,
    UcError,
    arm_const,
    x86_const,
)

ROOT = Path(__file__).resolve().parents[1]
RUNNER = ["cargo", "run", "--quiet", "-p", "ir-cranelift", "--example", "parity", "--"]
PAGE = 4096
ARM_GPRS = (*(f"r{i}" for i in range(13)), "sp", "lr", "pc")
X86_GPRS = (
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", *(f"r{i}" for i in range(8, 16)), "rip",
)
X86_REGS = (*X86_GPRS, "mxcsr", *(f"xmm{i}" for i in range(16)))
ARM_FLAGS = dict(n=31, z=30, c=29, v=28, t=5)
X86_FLAGS = dict(cf=0, pf=2, af=4, zf=6, sf=7, of=11)
Access = tuple[str, int, int, int]


@dataclass(frozen=True)
class Case:
    name: str
    isa: str
    entry: int
    ram_base: int
    code: bytes
    initial_regs: dict[str, int]
    final_regs: dict[str, int]
    initial_ram: bytes
    final_ram: bytes
    pcs: list[int]
    accesses: list[Access]

    @property
    def stop(self):
        return self.entry + len(self.code)


def fixtures(text):
    lines = text.splitlines()
    tags = ("case", "code", "initial_regs", "final_regs", "initial_ram", "final_ram", "pcs", "accesses")
    for i in range(0, len(lines), len(tags)):
        fields = [line.split() for line in lines[i:i + len(tags)]]
        if tuple(line[0] for line in fields if line) != tags:
            raise ValueError(f"bad Rust fixture starting at output line {i + 1}")
        ((_, name, isa, entry, ram_base), (_, code), (_, *initial_regs), (_, *final_regs),
         (_, initial_ram), (_, final_ram), (_, *pcs), (_, *accesses)) = fields

        def registers(entries):
            return {key: int(value) for key, value in (entry.split("=") for entry in entries)}

        def access(entry):
            kind, address, size, value = entry.split(":")
            return kind, int(address, 16), int(size), int(value, 16)

        yield Case(
            name, isa, int(entry, 16), int(ram_base, 16), bytes.fromhex(code),
            registers(initial_regs), registers(final_regs), bytes.fromhex(initial_ram),
            bytes.fromhex(final_ram), [int(pc, 16) for pc in pcs], [access(a) for a in accesses],
        )


def compare_guest(case, *, fault=False):
    if case.isa == "x86":
        uc = Uc(UC_ARCH_X86, UC_MODE_64)
        reg_ids = {name: getattr(x86_const, f"UC_X86_REG_{name.upper()}") for name in X86_REGS}
        flags_reg, flag_bits = x86_const.UC_X86_REG_EFLAGS, X86_FLAGS
        # Bit 1 is fixed, DF is deliberately set and preserved by the fixture.
        fixed_flags, start, pc_name = 2 | (1 << 10), case.entry, "rip"
    elif case.isa in ("arm", "thumb"):
        uc = Uc(UC_ARCH_ARM, UC_MODE_ARM)
        uc.ctl_set_cpu_model(arm_const.UC_CPU_ARM_TI925T)
        reg_ids = {name: getattr(arm_const, f"UC_ARM_REG_{name.upper()}") for name in ARM_GPRS}
        flags_reg, flag_bits = arm_const.UC_ARM_REG_CPSR, ARM_FLAGS
        # System mode selects the shared SP/LR bank. emu_start enters Thumb via bit 0.
        fixed_flags, start, pc_name = 0x1F, case.entry | (case.isa == "thumb"), "pc"
    else:
        raise ValueError(f"unknown ISA {case.isa!r}")

    def flags(regs):
        return fixed_flags | sum(regs[name] << bit for name, bit in flag_bits.items())

    uc.mem_map(case.entry, PAGE, UC_PROT_READ | UC_PROT_EXEC)
    uc.mem_write(case.entry, case.code)
    uc.mem_map(case.ram_base, PAGE)
    uc.mem_write(case.ram_base, case.initial_ram)
    uc.reg_write(flags_reg, flags(case.initial_regs) & ~(1 << 5) if case.isa != "x86" else flags(case.initial_regs))
    for name, reg in reg_ids.items():
        uc.reg_write(reg, case.initial_regs[name])
    if fault:
        pointer = "rdi" if case.isa == "x86" else "r0"
        address = case.ram_base + PAGE
        uc.reg_write(reg_ids[pointer], address)
        faults = []
        def unmapped(guest, kind, addr, size, value, user):
            faults.append((addr, size))
            return False
        uc.hook_add(UC_HOOK_MEM_READ_UNMAPPED, unmapped)
        try:
            uc.emu_start(start, case.stop, count=128)
        except UcError as error:
            if error.errno != UC_ERR_READ_UNMAPPED or faults != [(address, 4)]:
                raise
        else:
            raise RuntimeError("unmapped first load did not fault")
        for name, reg in reg_ids.items():
            expected = address if name == pointer else case.initial_regs[name]
            if uc.reg_read(reg) != expected:
                raise RuntimeError(f"unmapped read changed {name}")
        if uc.reg_read(flags_reg) != flags(case.initial_regs) or bytes(uc.mem_read(case.ram_base, PAGE)) != case.initial_ram:
            raise RuntimeError("unmapped read changed flags or RAM")
        return

    pcs = []
    accesses = []

    def on_code(guest, address, size, _):
        if not case.entry <= address <= case.stop - size:
            guest.emu_stop()
            raise RuntimeError(f"fetch outside guest code at {address:#x}")
        pcs.append(address)

    def on_access(guest, kind, address, size, value, _):
        if not case.ram_base <= address <= case.ram_base + len(case.initial_ram) - size:
            guest.emu_stop()
            raise RuntimeError(f"data access outside guest RAM at {address:#x}")
        if kind == UC_MEM_READ:
            value = int.from_bytes(guest.mem_read(address, size), "little")
        else:
            # Unicorn supplies write values as signed int64, but guest memory is bytes.
            value &= (1 << (size * 8)) - 1
        accesses.append(("r" if kind == UC_MEM_READ else "w", address, size, value))

    uc.hook_add(UC_HOOK_CODE, on_code)
    uc.hook_add(UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, on_access)
    uc.emu_start(start, case.stop, count=128)

    actual_flags = uc.reg_read(flags_reg)
    actual = {name: uc.reg_read(reg) for name, reg in reg_ids.items()}
    actual.update({name: (actual_flags >> bit) & 1 for name, bit in flag_bits.items()})
    if actual[pc_name] != case.stop:
        raise RuntimeError(f"Unicorn left guest at {actual[pc_name]:#x}, expected stop {case.stop:#x}")
    if actual.keys() != case.final_regs.keys():
        raise RuntimeError(f"different modeled register sets: {actual.keys() ^ case.final_regs.keys()}")
    for name, expected in case.final_regs.items():
        if actual[name] != expected:
            raise RuntimeError(f"{name}: expected {expected:#x}, Unicorn {actual[name]:#x}")
    expected_flags = flags(case.final_regs)
    if actual_flags != expected_flags:
        raise RuntimeError(f"full status register: expected {expected_flags:#x}, Unicorn {actual_flags:#x}")
    for label, expected, actual in (
        ("instruction path", case.pcs, pcs), ("ordered data accesses", case.accesses, accesses),
    ):
        if actual != expected:
            raise RuntimeError(f"{label}: expected {expected!r}, Unicorn {actual!r}")
    ram = bytes(uc.mem_read(case.ram_base, PAGE))
    if ram != case.final_ram:
        offset = next(i for i, (a, b) in enumerate(zip(ram, case.final_ram, strict=True)) if a != b)
        raise RuntimeError(f"RAM {case.ram_base + offset:#x}: expected {case.final_ram[offset]:#x}, Unicorn {ram[offset]:#x}")


C_HARNESS = r"""
#include <assert.h>
#include <stdint.h>

extern uint32_t ir_entry(uint64_t *cells, void *ctx,
                         uint32_t (*cb)(void *, uint32_t, uint32_t), uint32_t entry);

struct Host {
    uint64_t *cells;
    uint64_t observed;
    uint32_t callbacks;
    uint32_t reject;
};

static uint32_t record(void *opaque, uint32_t block, uint32_t inst) {
    struct Host *host = opaque;
    assert(block == 2 && inst == 0);
    host->observed = host->cells[RESULT_SLOT];
    ++host->callbacks;
    return host->reject;
}

static void run(uint64_t n, uint64_t seed, uint64_t budget, uint32_t reject, uint32_t expected_status) {
    uint64_t expected = seed;
    for (uint64_t i = n; i != 0; --i)
        expected = (expected ^ i) + 3;
    uint64_t cells[FRAME_WORDS] = {[0] = budget, [N_SLOT] = n, [SEED_SLOT] = seed};
    struct Host host = {.cells = cells, .reject = reject};
    uint32_t status = ir_entry(cells, &host, record, 0);
    assert(status == expected_status);
    if (status == STATUS_FUEL) {
        assert(host.callbacks == 0);
        assert(cells[0] == 0);
    } else {
        assert(host.callbacks == 1);
        assert(cells[RESULT_SLOT] == expected);
        assert(host.observed == expected);
        assert(cells[0] == budget - (n + 3));
    }
}

int main(void) {
    run(0, UINT64_MAX, 3, 0, 2);
    run(7, UINT64_MAX - 4, 17, 0, 2);
    run(3, UINT64_C(0xbadf00d), 8, 42, STATUS_FAILED);
    run(3, UINT64_C(0xface), 0, 0, STATUS_FUEL);
    run(3, UINT64_C(0x1234), 5, 0, STATUS_FUEL);
    return 0;
}
"""


WINDOW_HARNESS = r"""
#include <assert.h>
#include <stdint.h>
#include <string.h>

struct ir_region {
    uint64_t guest_base, byte_len;
    const uint8_t *host_ptr;
    uint32_t flags;
};
extern uint32_t ir_entry(uint64_t *, void *, uint32_t (*)(void *, uint32_t, uint32_t),
                         uint32_t, const struct ir_region *);
struct host { uint64_t *cells; int miss; unsigned calls; };
static uint32_t callback(void *ctx, uint32_t block, uint32_t inst) {
    struct host *h = ctx;
    ++h->calls;
    if (block == 0) {
        assert(h->miss && inst == 0 && h->cells[0] == 1);
        h->cells[RESULT_SLOT] = UINT32_C(0xaabbccdd);
        h->cells[0] = 8; /* Slow read rejoins the hot path with updated fuel. */
    } else {
        assert(block == 1 && inst == 0 && h->cells[0] == (h->miss ? 7u : 0u));
        h->cells[0] = 4;
    }
    return 0;
}
int main(void) {
    const uint8_t rom[] = {0xaa, 0xbb, 0xcc, 0xdd};
    for (int miss = 0; miss < 2; ++miss) {
        uint8_t ram[] = {0, 0, 0, 0, 0};
        const struct ir_region regions[2] = {
            {0x4000, miss ? 0 : sizeof rom, miss ? NULL : rom, 2},
            {UINT64_MAX-4, sizeof ram, ram, 1},
        };
        uint64_t cells[FRAME_WORDS] = {[0]=2, [SRC_SLOT]=0x4000, [DST_SLOT]=UINT64_MAX-3};
        struct host h = {cells, miss, 0};
        assert(ir_entry(cells, &h, callback, 0, regions) == 2);
        assert(h.calls == (unsigned)(miss + 1));
        assert(cells[RESULT_SLOT] == UINT32_C(0xaabbccdd) && cells[0] == 3);
        assert(memcmp(ram, "\x00\xdd\xcc\xbb\xaa", sizeof ram) == 0);
        cells[0] = 100;
        assert(ir_entry(cells, &h, callback, 123, regions) == STATUS_FAILED);
        assert(cells[0] == 100);
    }
    return 0;
}
"""


def compare_aot(mode, source):
    with tempfile.TemporaryDirectory(prefix="ir-native-") as temp:
        temp = Path(temp)
        obj, harness, exe = (temp / name for name in ("ir.o", "check.c", "check"))
        layout = subprocess.check_output([*RUNNER, mode, obj], cwd=ROOT, text=True)
        harness.write_text(layout + source, encoding="ascii")
        cc = shlex.split(os.environ.get("CC", "cc"))
        subprocess.run([*cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", harness, obj, "-o", exe], check=True)
        subprocess.run([exe], check=True)
    print(f"AOT: linked C invocation passed ({mode})")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--aot", action="store_true", help="also invoke the emitted object from C")
    args = parser.parse_args()
    name = "Rust guest fixture producer"
    try:
        emitted = subprocess.check_output(RUNNER, cwd=ROOT, text=True)
        cases = list(fixtures(emitted))
        if {case.name for case in cases} != {f"{isa}-{n}" for isa in ("arm", "thumb", "x86") for n in (1, 3, 7)} or len(cases) != 9:
            raise RuntimeError("expected exactly three loop cases for each ISA")
        for case in cases:
            name = case.name
            compare_guest(case)
            if case.name.endswith("-1"):
                compare_guest(case, fault=True)
                print(f"{name}: unmapped read, faulting PC and unchanged state match")
            print(f"{name}: native, ir-eval and Unicorn match")
        if args.aot:
            name = "AOT"
            compare_aot("--emit-object", C_HARNESS)
            compare_aot("--emit-window-object", WINDOW_HARNESS)
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError, UcError) as error:
        print(f"{name}: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
