# Demo 07: Change a return value without rewriting the ELF

Run `REQUIRE_ALL=1 ./examples/run_all.sh` from the repository root. This demo
requires `ir-gdb-adapter`, `/usr/bin/qemu-x86_64`, `/usr/bin/cc`, and `cargo`
for the live QEMU step.

1. Compile [demo.c](demo.c). `answer()` returns 41. `custom-ir patch init`,
   `patch add`, and `patch verify` produce and validate a JSON patch set
   (`"format_version": 1`) that changes the result to 42 without touching the
   original ELF.
2. `custom-ir compare --base-vs-patch --check-callee-saved` reports
   `Divergent`, observing `rax` and the SysV callee-saved general-purpose
   registers.
3. The live step runs `cargo test -p ir-cli --test qemu_patch_live`, which
   drives `ir_sdk::live::Session` directly (MCP does not serve live runtime
   execution) to apply the patch revision to a live QEMU target, read bytes
   back, execute, and revert to `base`. Restoring the bytes advances
   `code_generation` to 2 and leaves trust `diverged`, so observation
   extraction stays refused.
4. The script verifies the original ELF's SHA-1 digest is unchanged.
