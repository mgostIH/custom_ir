# Demo 09: Check one execution in Lean 4

`export-lean --with-semantics` writes a function and an interpreter. It does
not run Lean. To check a result, run `REQUIRE_ALL=1 ./examples/run_all.sh`
from the repository root with `lean` on `PATH`.

The script compiles [`int_mix`](kernel.s), exports it as `intMix` and checks
for the definitions of `intMix` and `runFunction`. It then adds a theorem for
`rdi = 10`, `rsi = 3`, `rsp = 0x70000008` and a return address of `0x409000`
at the top of the stack.

Lean checks `by decide` for this input: `runFunction` returns `some` with
`.indirectJump 0 0x409000`, `rax = 63`, `rsp = 0x70000010` and `traps = []`.
The script also requires Lean to reject `rax = 64`. Neither check covers
other inputs. Without Lean the script reports an export-only skip, which
`REQUIRE_ALL=1` or `--require-all` turns into a failure.
