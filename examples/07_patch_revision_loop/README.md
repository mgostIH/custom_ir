# Demo 07: First-Class Patch Revision Loop (Stage B ↔ Stage A)

Compiles [`demo.c`](demo.c) (`answer()` returning `41`), creates a canonical `[patch_set] version = 1` revision changing `41` to `42` without touching the original ELF, then exercises:

1. `custom-ir patch init / add / verify`
2. `custom-ir compare --base-vs-patch --check-callee-saved` (verifying `Divergent` and that `rax` + SysV callee-saved GPRs are observed)
3. `custom-ir mcp` `patch_create`, `patch_apply_inline`, `decompile_pseudo`, and `eval_function`
4. Live `qemu-x86_64 -g <port>` GDB `apply_revision` + memory readback + revert to `base` + extraction refusal + diverged-close metadata suppression

Asserts the input ELF stays byte-identical on disk. Run via `REQUIRE_ALL=1 examples/run_all.sh`.
