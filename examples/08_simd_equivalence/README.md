# Demo 08: Scalar vs AVX2 Equivalence and x86 NaN Payload Divergence

This demo compiles fixed x86-64 assembly (`kernels.s`) with `cc -nostdlib -no-pie` so results do not depend on host compiler auto-vectorization.

`../run_all.sh` runs four checks with `custom-ir compare`:

1. `scalar_add8` vs `avx2_add8` under `--observe ram` with disjoint 32-byte spans at `0x100000`, `0x200000`, and `0x300000`, `--assume-default-mxcsr`, and `--init-reg mxcsr:0x1f80`: expects exit `0` (`Equivalent`, recorded premises).
2. `scalar_zero32` vs `avx2_zero32` (`vpxor %ymm1, %ymm1, %ymm1; vmovdqu %ymm1, (%rdi); vzeroupper`): expects exit `0` (`Equivalent`), verifying that unsimplified reads of `xmm1`/`ymm1h` are seeded as shared unconstrained entry registers.
3. `scalar_add8` vs `avx2_add8_buggy` (same return value `rax = 0`, flips bit 0 of output byte 31): expects exit `1` (`Divergent`, `ReplayedCounterexample`).
4. `snan_addss_lr` vs `snan_addss_rl` (`0x7f800001` and `0x7f800003` added in opposite operand order under `--assume-default-mxcsr` and `--init-reg mxcsr:0x1f80`): expects exit `1` (`Divergent`, `ReplayedCounterexample` with `0x7fc00001` vs `0x7fc00003`).

Case 4 demonstrates modeled x86 NaN-propagation bitwise non-equivalence when operand order swaps; IEEE-754 leaves quiet NaN payload selection implementation-defined.
