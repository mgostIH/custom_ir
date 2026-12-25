# Demo 07: Change a return value without rewriting the ELF

Run `REQUIRE_ALL=1 ./examples/run_all.sh` from the repository root. This demo
requires `ir-gdb-adapter` and `qemu-x86_64` even for the static steps.

1. Compile [demo.c](demo.c). `answer()` returns 41. `patch init`, `patch add`
   and `patch verify` produce and validate a JSON patch set (`"format_version": 1`)
   that changes the result to 42.
2. `compare --base-vs-patch --check-callee-saved` reports `Divergent`. It
   observes `rax` and the SysV callee-saved general-purpose registers.
3. The MCP client creates a revision with `patch_create` and
   `patch_apply_inline`, then inspects it with `decompile_pseudo` and `eval_function`.
4. The client writes the revision to a live QEMU target with `apply_revision`,
   reads the bytes back and reverts to `base`. Restoring the bytes advances
   `code_generation` to 2. Trust stays `diverged`, so the session refuses
   observation extraction. The script checks the original ELF's digest.
