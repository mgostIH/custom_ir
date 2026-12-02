# Implementation report

The executable pipeline is L0 lift/replay → L1 canonicalization and equality saturation → additive L2 analysis. `cargo test` does not invoke Python, an assembler, a compiler for a guest ISA, or an emulator. No ROM or third-party test executable is bundled.

## What landed

| Commit | Scope |
| --- | --- |
| `4e7d80fb81` | Versioned the existing Phase 0 smoke implementation before retiring it. |
| `24d067c8d0` | Arbitrary-width bitvectors, multi-result SSA, mnemonic text, verifier, byte provenance, host events, stepping interpreter. |
| `7e8c282c99` | ARM7TDMI ARM/Thumb lifting, interworking, banked registers, bus accesses, multiply flags, Unicorn and pokeemerald oracle. |
| `1138f84c2e` | Linked CFGs, register promotion, propagation, dead flags, memory address normalization, SMT-LIB counterexample queries. |
| `05b983420f` | F32/F64 integer-only softfloat, policy and rounding controls, ordered result and exception flags. |
| `359cfc09c0` | Width-indexed egglog rules, Z3 rule checks, x86-64 GPR/subregister and SSE2 subset using the same L0/L1 pipeline. |
| `40567d92a3` | Stack recovery, field variance, type and call-site sketches, ABI summaries, compiled ARM/Thumb benchmark. |

Later fixes address post-commit review findings; the hashes above identify the feature introductions, not isolated versions to use instead of HEAD. Phase 7 is intentionally hooks only: algebraic AST, provenance side tables and event stepping, not a Lean exporter, native compiler or concolic executor.

## Reproduction

```sh
cargo test --locked
cargo clippy --locked --all-targets -- -D warnings
uv run tools/diff_gba.py --require-real-fixtures
uv run tools/diff_gba.py --l1 --require-real-fixtures
uv run tools/diff_gba.py --egglog --require-real-fixtures
uv run tools/diff_x86.py
uv run tools/verify_equiv.py
uv run tools/verify_rules.py
uv run --with z3-solver==4.15.3.0 cargo test -p ir-core --test smt -- --ignored
```

The GBA differential ran 10,240 seeded sequences and 29 executions of real routines from `../Github/pokeemerald/pokeemerald.elf` at each pipeline level. It compared all GPRs, PC, NZCV/T, test RAM and ordered data accesses. The x86 differential matched 324 sequences on Unicorn, L0 and optimized IR, including code-page reads. `verify_equiv.py` accepted equivalent ARM/Thumb blocks and found counterexamples to deliberately incorrect branches, memory accesses and host-state handling. `verify_rules.py` consumes the **actual** egglog registry, checks its guards and width-indexed identities, and rejects deliberately bad controls.

An additional temporary oracle compared **3,456,000** results and complete exception-flag words in **288** F32/F64 operation, rounding and tininess combinations against [Berkeley TestFloat](https://www.jhauser.us/arithmetic/TestFloat.html). Quiet NaNs were compared by class in that external check; Rust tests check configured payload/sign propagation separately. The temporary generator and harness are not project dependencies.

A separate structural sweep lifted and verified all 65,536 standalone Thumb halfwords, 131,072 seeded ARM words, and the 114,475 decodable members of 131,072 seeded x86 windows. It checked the bytes and provenance for every emitted operation and terminator, with sampled text round trips. This verifies IR well-formedness, **not** hardware semantics. Z3 also returned `unsat` for L0/L1 counterexample queries on the actual pokeemerald `GetCameraCoords` and `SetCameraCoords` instruction regions.

The 29 real fixture executions were also repeated with each routine linked into one whole-function CFG before optimization. Unicorn matched linked L0, canonicalized L1 and saturated L1 on all 29, including loop backedges.

To inspect IR or recovered evidence:

```sh
cargo run -p ir-passes --example gba_ir -- thumb 08000000 884200d00220
cargo run -p ir-analysis --example gba_types -- ../Github/pokeemerald/pokeemerald.gba thumb 08088b80 14
```

The second example reads one contiguous region from the caller's ROM; address and size are hexadecimal. `08088b80` is `GetCameraCoords` in the checkout used here. Check the ELF symbols if using a different build.

## Boundaries and doubts

- **Lossless is a replay contract**, not a claim that testing proves every instruction sequence on physical hardware. The GBA lifter targets the ARM7TDMI CPU, not a cycle-accurate console. Host code supplies RAM, MMIO, interrupt and trap behavior. Unmodeled privileged/banked transfer forms and unsupported encodings do not silently succeed.
- Unicorn’s TI925T model is not a hardware oracle for ARM7-specific multiply carry, unaligned transfers, or the Game Pak save bus. Those use separate Rust goldens and [hardware-derived reference cases](https://github.com/mgba-emu/suite). The [multiply carry model](https://bmchtech.github.io/post/multiply/) is deliberate. No compared-state mismatches were discarded.
- **x86-64 is a subset**, not a general x86 process emulator. Scalar integer operations, subregister writes, addressing, branches, and selected legacy register-register SSE2 forms are modeled. Unsupported operations and unsupported MXCSR configurations/operands trap. The Unicorn corpus avoids relying on newly raised SSE sticky flags in Unicorn; Rust goldens exercise them.
- L1 assumes independent, initialized, infallible architectural register cells, not MMIO hidden inside register callbacks. Host-observable effects and potential faults delimit optimization regions. The bitvector SMT checker rejects cyclic CFGs, call/resume and FP rather than proving weakened substitutes. Interpretation covers loops; FP has its own differential and flag tests.
- **L2 is evidence, not a recovered C declaration.** Pointer fields, scalar interpretations and possible return registers can be ambiguous. This is a finite [Retypd-style](https://arxiv.org/abs/1603.05495) solver for observed labels, not the unrestricted paper algorithm. The caller supplies code boundaries, ABI and function entries. A direct-call analysis view can distinguish a GBA BL from a jump; dynamic indirect targets are not guessed. Argument/result registers are not a full aggregate or varargs calling-convention classifier.
- The checked-in C benchmark and relocation-free machine bytes exercise nested pointers, signed and unsigned byte fields, and a word spill at entry SP−4 on both ARM and Thumb. The fixture contains exact regeneration commands; generating it is not part of `cargo test`.
