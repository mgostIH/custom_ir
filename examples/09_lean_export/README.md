# Demo 09: Verified Lean 4 Export (`export-lean --with-semantics`)

This demo compiles an integer-only x86-64 function (`int_mix` in `kernel.s`) and exports it with `custom-ir export-lean --with-semantics`.

`../run_all.sh` then:

1. Checks that `export-lean` succeeds and writes valid Lean 4 source including `CustomIR.runFunction`.
2. When `lean` is on `PATH`:
   - Appends a concrete execution theorem on `rsp=0x70000008`, `rdi=10`, `rsi=3`, and return slot `[0x70000008]=0x409000`, proving `runFunction` returns `some` with `.indirectJump 0 0x409000`, `rax = 63`, `rsp = 0x70000010`, and `traps = []` via `decide` (pure Lean kernel check, no `native_decide`).
   - Runs a negative control asserting `rax = 64` and requires `lean` to exit nonzero.
3. When `lean` is absent from `PATH`:
   - Prints an explicit export-only notice (not counted as kernel-verified).
   - Fails under `REQUIRE_ALL=1` / `--require-all`.
