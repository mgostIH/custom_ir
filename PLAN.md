# PLAN.md — Multi-Level Lossless Binary Analysis IR

## Status & Architecture Map

The plan below is the original brief, kept as written. This table reconciles
its phase gates with what shipped; [`docs/archive/REPORT.md`](docs/archive/REPORT.md) has the archived
verification results and [`docs/archive/HISTORY.md`](docs/archive/HISTORY.md) the per-milestone record.

| Phase / gate | Status | Where it lives | Deviation from the plan |
|---|---|---|---|
| 0 Smoke test | Done, then removed | (`crates/smoke_ir` deleted) | Scaffolding only, as intended |
| 1 L0 core, text format, verifier, evaluator | Done | `ir-core`, `ir-eval` | Arbitrary widths up to 65,535 bits |
| 2 GBA lifter + Unicorn oracle | Done | `arch-gba`, `tools/diff_gba.py` | Plus ARM7-specific Rust goldens and live mGBA bus replay where Unicorn is not a hardware oracle |
| 3 L0→L1 + Z3 translation validation | Done | `ir-passes`, `ir-core::smt`, `ir-sat::equiv` | Also pure-Rust SAT equivalence; the exported SMT-LIB2 queries are solved offline by `sat-smt`, with Z3 as a cross-check; cyclic CFGs are rejected, never weakened |
| 4 FP IR + softfloat | Done | `ir-core::fp`, `ir-eval::softfloat` | Checked against Berkeley TestFloat (3,456,000 results) |
| 5 egglog + second architecture | Done | `ir-passes::saturate` (5 rule packs, 140 rules), `arch-mips`, `arch-x86` | Rules proved in Z3 and Lean; per-ISA packs never imply ABI or alignment |
| 6 L2 + Retypd-style types | Done (finite, observed-label solver) | `ir-analysis` (core), `ir-index` (whole ROM), `ir-report` (briefs, dossiers) | Not Retypd's full pushdown inference; a whole-ROM streaming index and queries were added |
| 7 Hooks: Lean, SAT, native, concolic | Shipped beyond hooks | `ir-lean`, `ir-sat`, `ir-cranelift`, `ir-sat::concolic` | Lean exports semantics, proofs and certificates; L3 contract-bound summaries |
| Hardening round | Done | `ir-fuzz`, `ir-cli` | Five-oracle differential fuzzer; one `custom-ir` CLI; `--checkout`/`POKEEMERALD_DIR` |
| Stabilization round | Done | `ir-index` (optional evidence), `ir-cli`, `ir-fuzz`, `gba-image`, `gba-replay` | Isolated optional evidence, honest five-oracle fuzzer, `emerald-save` made a leaf crate |
| Round 3 | Done | `ir-passes::simplify`/`returns`, `ir-analysis` (stride, frame, closure, effects), `ir-index` queries, `ir-lean` | Zero-identity folding, prologue-spill isolation, compact closure, name/function/failure queries, exact `via_call` memoization; whole round vs `38c5a602fc` on Emerald: −16% wall, −22% peak RSS |
| SAT/SMT round 1 | Done | `../sat_solver/crates/sat-smt`, `ir-sat` (`smtlib`, `word`, `spec::exact`, `equiv::ram`, `path`, `check`), `custom-ir check` | Word-level `QF_AUFBV` solver with ROM tables replaces Z3 in tests; exact proofs with certificates; RAM translation validation; path projections read immutable bytes as ROM tables; reachability/bounds/assertion CLI |
| SAT/SMT round 2 | Done | `sat-smt` (lazy dividers), `ir-sat` (`frontier`, `spec::exact`, `equiv::ram`, `path`), `ir-passes::inline`, `custom-ir check` | Generic wide division (corpus 4.74 → 2.30 s, Z3 11.32 s); reconverging paths merge, though RAM-TV does not merge under a private stack; `check` names, private-stack store slices and `--inline-depth`; RAM-TV calls via explicit callee contracts |
| SAT/SMT round 3 | Done | `sat-smt` (division facts, lazy products, QF_FP), `sat-cdcl` (assumption probe), `ir-sat` (`spec::exact` inductive loops, `path`/`check` reasons, `word` FP lowering), `custom-ir verify --inductive`/`check` | Division identities decided from 8 to 64 bits; corpus 2.34 → 1.18 s (Z3 11.02 s); real `__udivsi3`, `__divsi3` and guarded `__modsi3` proved inductively from contract annotations, with uncut cycles as `UncutCycle` obligations instead of a static rejection; exact `Op::Fp` with traps; `__udivsi3 --mutant` needs a 2 G tick limit; certified Ackermann metered (`GateLimit` beyond its allowance) |
| SAT/SMT round 4 | Done | `ir-analysis` (closure hubs, variant cache, summary fallbacks), `sat-smt` (term limit, offset products, Euclidean uniqueness, `PropEngine`), `ir-sat` (Houdini `synthesize`, obligation traces, SAT indirect resolver), `ir-cli` (`verify --houdini`/`--export-summary`, `check --callee-summary`, `inspect --index-sat-indirect`) | Emerald index 15,909/15,913 (target 15,913; 4 affine-budget failures; +25% peak RSS; strided observations −3.8% once callee-saved registers cross calls only with a proof); exact receipts composed in `check` only, not in `spec::exact`; the multiplicative invariant does not prove the real helpers; SAT closure resolves 12 of 734 functions |
| SAT/SMT round 5 | Done | `sat-smt` (fixed-bit exposure, ite factoring, product distribution, division continuation), `ir-analysis` (widened affine retry, `codeptr`, `Tag::CodePointer`, `RegionTree`), `ir-index` (`indirect:*` edges, format V4), `ir-sat` (`reachable_call`/`reachable_access`, `sink`, `dep`), `ir-cli` (`verify --callee-summary`/`--extra-results`, `check --sink`/`--depends-on`/`--ram`), Tier-L lifter differentials | Emerald index 15,913/15,913; multiplicative invariant proves real `__udivsi3`/`__divsi3` (0.20/0.41 s) and hybrid Houdini real `__udivsi3` (118 s); 11,564 corroborated or proved indirect-call edges; composed `verify` with SAT obligations; `r2` receipts −5 applications net; `__udivsi3 --mutant` needs 16 G ticks (was 2 G); Probe C reverted (8.9% coverage); SM64 jal roots 2,301 analyzed, no code-pointer sites |

Crate DAG (acyclic): `ir-core → ir-eval → ir-passes → ir-analysis → ir-index →
ir-report`, with `ir-sat`, `ir-lean` and `ir-cranelift` beside them, `gba-image`
and `gba-replay` below `ir-cli` on top, and `emerald-save` as a leaf no crate
depends on. The workspace layout in section 4 predates this split.

---

## 1. Project Mission & Hard Constraints

Build a **pure-Rust**, modular binary representation and analysis framework that preserves exact machine semantics at the lowest level while enabling clean algebraic simplification, static analysis (including Retypd-style polymorphic type recovery, `arXiv:1603.05495`), and future emulation/recompilation/concolic execution.

**Hard Constraints:**

* **Core language:** 100% Rust (`cargo` workspace). `cargo test` must pass with **zero Python or external runtime dependencies**.
* **Dev / verification tooling:** Optional `uv`-managed Python scripts in `tools/` are allowed strictly for differential oracle testing (Unicorn Engine) and SMT translation validation (Z3). Never import or shell out to Python from `crates/`.
* **First real target:** Game Boy Advance (**ARM7TDMI / ARMv4T**, both ARM and Thumb modes), designed cleanly so MIPS III (N64), x86-64, and other ISAs can be added without rewriting core passes.
* **Out of scope for now:** Connecting a custom SAT solver, C-code decompiler output, or full weak-memory concurrency verification (leave clean event hooks for interrupts/barriers/concurrency, do not solve them yet).
* **Lean 4 readiness (future):** We will eventually export core IR semantics and rewrite rules to Lean 4 to formally verify critical properties. Keep the core AST strictly algebraic and separate from text parsing/printing, source spans, and instruction provenance. We do **not** intend to formally verify the text parser.

---

## 2. Modularity Boundary: What Is Shared vs. Per-Architecture

Do not over-abstract architecture quirks into leaky shared abstractions. Each architecture crate owns its own quirks and may include its own pre-canonicalization helpers before handing off to the shared pipeline.

| Layer | **Strictly Shared (Core Workspace)** | **Per-Architecture (`lifters/arch-*`, free to specialize)** |
| --- | --- | --- |
| **Decoding & Modes** | `ir-core` owns the opaque execution-mode tag `ContextId(u32)` and address key `(ContextId, Pc)` (`Pc` is a `u64`). `arch-common` owns the `Lifter` trait and multi-instruction windows. | Instruction decoder crate (e.g., `unarm` / `yaxpeax-arm` for ARMv4T, `iced-x86` for x86-64), ARM/Thumb mode bits, ROM bank or x86 16/32/64-bit mode decoding. |
| **Machine State** | Opaque `RegId(u16)` + bit width, flat `BvN` storage, ordered `ReadReg`/`WriteReg`/`ReadMem`/`WriteMem`/`Trap`/`Barrier`/`DeviceIO` events. | Register file layout, sub-register aliasing (`RAX`/`EAX`/`AH` vs. ARM banked `SP_irq`/`LR_svc`), PC pipeline offsets (e.g., ARM `pc + 8`, Thumb `pc + 4`). |
| **Instruction Semantics** | ~40 pure algebraic bitvector ops (`Add`, `Sub`, `Xor`, `SDiv`, `SLt`, `AShr`, `AddWithCarry`, `LaneMap`, `ByteSelect`). Phase 4 adds parameterized FP ops and custom pure-Rust softfloat. | Flag update formulas, ARM barrel shifter & predicated execution, Thumb 2-halfword `BL` fusion, MIPS delay-slot bundling, x86 `REP` loops, architecture-specific `FpPolicy` presets once FP lands. |
| **Memory & ABI** | Base-plus-offset address shape, generic memory access events, Retypd subtyping constraint solver. | Endianness/alignment quirks (e.g., ARMv4T unaligned `LDR` rotation), MMIO/BIOS regions, calling conventions (AAPCS vs. System V AMD64), stack-pointer register ID. |
| **Optimization & Proofs** | L0→L1 SSA construction (block parameters), DCE, copy/semi-syntactic constant propagation, `egglog` algebraic simplification, SMT-LIB2 exporter, future Lean 4 AST exporter. | Optional arch-specific pre-L1 cleanup passes (e.g., folding constant PC-relative literal pool loads on GBA, stripping dead CPSR writes). |

---

## 3. The Three-Level IR Stack

All levels share the same core pure expression AST so passes never translate between incompatible IRs.

* **L0 (Machine-Exact IR):** Flat SSA micro-ops, explicit flags, and strictly ordered architectural events (`ReadReg`, `WriteReg`, `ReadMem`, `WriteMem`, `Trap`, `Barrier`, `DeviceIO`). **Lossless means exact architectural replay:** given the same initial architectural state and external inputs, replay must match register and flag bits, memory accesses, traps, and device I/O events, including observable event order. Cycle timing is not part of this guarantee.
* **L0 provenance:** Preserve original instruction bytes and `(ContextId, Pc)` mappings in a side-table outside `ir-core::ast`. Key mappings by L0 operation, event, or terminator ID; allow a mapping to cover multiple source instructions in original order for bundles such as Thumb `BL` or future MIPS delay slots.
* **L1 (Canonical Analysis IR):** Structured CFG using **SSA block parameters** (no `phi` nodes), registers promoted to SSA values across blocks while memory/MMIO remain ordered events, dead-flag elimination, copy propagation, **semi-syntactic constant propagation** (substitute constants at use sites rather than unifying unrelated uses of `0`, preserving Retypd precision), and preserved `Add(base, const)` shapes inside memory ops. **Provably equivalent to L0** on observable architectural state.
* **L2 (Recovered / Typed IR):** Side-table metadata attached to L1 (stack frame slots, Retypd subtyping constraints and inferred types, recovered call signatures). **Strictly additive**—never mutates L0/L1 ground truth.

### Core IR Design Invariants

1. **Flat untyped bitvectors (`BvN`, arbitrary width `1..=512+`):** Signedness and FP interpretation live on *operations*, never on register storage.
2. **Algebraic minimality (~40 pure ops):** Keep `Xor`, `Sub`, `SDiv`, `UDiv`, `SLt`, `ULt`, `AShr`, `LShr`, `SExt`, `ZExt`, `AddWithCarry`, and `SubWithBorrow` primitive. Never desugar them into gate soup during lifting.
3. **Compact SIMD:** Use `LaneMap(lane_width, ScalarOp)` over flat `Bv128`/`Bv256` for lane-wise operations; `Extract`/`Concat` for static shuffles; `ByteSelect` for dynamic shuffles.
4. **Multi-result SSA instructions:** An instruction may bind an ordered list of typed results. Phase 1 uses this for `AddWithCarry` (`adc`) and `SubWithBorrow` (`sbb`): the arithmetic result, carry/borrow, and signed overflow. Phase 4 uses the same representation for FP results and exception flags.
5. **Human-Readable Mnemonic-First Text Format (No S-Expressions):**
* Keep grammar LL(1) / recursive-descent simple, line-oriented, uncluttered, and easy to scan—no deeply nested parentheses.
* Separate the AST (`ir-core::ast`) from text parsing/printing (`ir-core::text`), source spans (`ir-core::span`), and instruction provenance (`ir-core::provenance`).
* Instructions put the mnemonic before the operands. Multiple results use comma-separated typed bindings on the left. Event attributes go in brackets after the mnemonic (`...` below stands for access attributes).

```text
%r: bv32 = add %a, %b
%sum: bv32, %c: bv1, %v: bv1 = adc %a, %b, %cin
%loaded: bv32 = read_mem[...] %addr
```

Block-parameter example:

```text
fn @sum_loop(%n: bv32) -> bv32 {
  bb0:
    %zero: bv32 = const 0
    jump bb1(%zero, %zero)

  bb1(%i: bv32, %acc: bv32):
    %cond: bv1 = ult %i, %n
    br_if %cond, bb2, bb3(%acc)

  bb2:
    %acc2: bv32 = add %acc, %i
    %i2: bv32 = add %i, 1:bv32
    jump bb1(%i2, %acc2)

  bb3(%res: bv32):
    ret %res
}

```

---

## 4. Workspace Layout

```text
workspace/
├── Cargo.toml                 # Workspace root (strict clippy lints, edition 2024/2021)
├── rustfmt.toml
├── PLAN.md
├── crates/
│   ├── ir-core/               # Pure AST (L0/L1), events, provenance side-table, verifier, mnemonic-first parser/printer; later SMT-LIB2 and FP ops
│   ├── ir-eval/               # Pure-Rust event-stepping interpreter and MachineEnv trait; custom IEEE-754 softfloat in Phase 4
│   ├── ir-passes/             # L0→L1 SSA (block params), DCE, semi-syntactic const prop, egglog algebraic simplification
│   ├── ir-analysis/           # L2 side-tables: stack-slot recovery, Retypd constraint extraction & solver
│   └── lifters/
│       ├── arch-common/       # Shared Lifter trait, decode windows, register descriptor helpers
│       ├── arch-gba/          # GBA ARM7TDMI (ARMv4T: ARM + Thumb) lifter + GBA memory/CPSR helpers
│       └── (future) arch-mips/, arch-x86/
├── tools/                     # Optional uv Python env (Unicorn differential oracle, Z3 equivalence verifier)
└── tests/                     # End-to-end differential & golden IR snapshot tests

```

---

## 5. Phased Implementation Roadmap

### Phase 0 — Empty Folder to Minimal Smoke Test (Disposable Scaffolding)

**Goal:** Verify toolchain, workspace layout, mnemonic-first syntax ergonomics, and block-parameter SSA execution before building the real IR. Keep this ultra-small and treat `smoke_ir` as throwaway code.

* Initialize git repository, Cargo workspace, `rustfmt.toml`, and clippy workspace lints (`unwrap_used` discouraged in library code, exhaustive matching enforced).
* Create a tiny throwaway crate or module `smoke_ir` containing:
* 5 pure ops (`Const`, `Add`, `Sub`, `Xor`, `Ult`) over `Bv32` and `Bv1`.
* Basic blocks with **SSA block parameters** and 3 terminators (`Jump`, `BranchIf`, `Ret`).
* A simple human-readable mnemonic-first printer + recursive-descent parser.
* A ~30-line structural verifier (checks value definition, dominance, bitwidths, and block-argument arity).
* A trivial constant-folding pass and a tiny interpreter.


* **Exit Criteria:**
1. `cargo test` passes with zero warnings.
2. One end-to-end test parses a 3-block loop (e.g., sum `0..n` or integer GCD) from mnemonic-first text, prints and re-parses it (exact AST equality), verifies it, constant-folds it, interprets both unoptimized and folded forms, and asserts identical results.
3. **Stop and report** to the user with the printed IR output so syntax feel can be approved before Phase 1.



---

### Phase 1 — Bitvector L0 Core, Mnemonic-First Syntax, Verifier & Evaluator

**Goal:** Replace the Phase 0 toy with the lossless bitvector **L0** foundation in `ir-core` and `ir-eval`. No FP opcodes, `FpFormat`, `FpPolicy`, or softfloat in this phase—not even placeholders.

* Implement `ir-core`:
  * Pure algebraic bitvector AST (`ValueId`, `Width(u16)`, ~40 pure ops, `LaneMap`, `ByteSelect`) decoupled from source spans and instruction provenance.
  * Ordered multi-result SSA bindings, including the arithmetic result, carry/borrow, and signed overflow for `adc` and `sbb`.
  * Ordered architectural events (`ReadReg`, `WriteReg`, `ReadMem`, `WriteMem`, `Trap`, `Barrier`, `DeviceIO`) and terminators (`Jump`, `BranchIf`, `IndirectJump`, `Call`, `Return`, `TrapExit`).
  * An instruction provenance side-table with original bytes and `(ContextId, Pc)` mappings, keyed by L0 operation, event, or terminator ID. Lifters populate it in later phases.
  * Mnemonic-first printer + parser covering every Phase 1 L0 opcode, verified with property-based round-trip tests (`parse(print(ir)) == ir`).
  * Strict structural verifier: exact operand and result widths, multi-result arity and types, SSA dominance, and block parameter arity and types.
* Implement `ir-eval`:
  * Event-stepping interpreter covering every Phase 1 opcode, including all results of multi-result instructions. Parameterize it with a `MachineEnv` trait (register bank, byte-addressable memory with endianness/alignment hooks, trap/device handler).

* **Exit Criteria:**
1. Every Phase 1 L0 opcode has dedicated evaluation and text round-trip tests; exercise edge widths (`bv1`, `bv8`, `bv32`, `bv64`, `bv128`) where applicable.
2. `adc` and `sbb` tests cover carry/borrow and signed overflow independently and reject invalid result arity or widths.
3. Replay tests check register and flag bits plus ordered memory, trap, and device I/O events. Provenance tests check that original bytes and `(ContextId, Pc)` mappings, including bundled instruction order, are preserved outside the AST.



---

### Phase 2 — GBA (ARM7TDMI / ARMv4T) Lifter & Unicorn Differential Oracle

**Goal:** Prove L0 lifts real machine code with zero semantic loss on both **ARM (32-bit)** and **Thumb (16-bit)** instruction sets.

* Implement `arch-common` (`Lifter` trait, multi-instruction lift windows). Use the core `ContextId` to distinguish ARM and Thumb execution contexts.
* Implement `arch-gba` using a pure-Rust ARMv4T decoder (prefer `unarm`, which natively targets ARMv4T ARM + Thumb including 2-halfword Thumb `BL`, or `yaxpeax-arm` as fallback):
* Model GPRs `R0..R15`, `CPSR` flags (`N`, `Z`, `C`, `V`), mode/Thumb state bit (`T`), and ARM `pc + 8` / Thumb `pc + 4` read semantics faithfully.
* Lift full ARMv4T data processing (including barrel shifter carry-out edge cases like `ROR #0` / `RRX` and `LSL #32`), `MUL`/`MLA`/`UMULL`/`SMULL`, `LDR`/`STR`/`LDRH`/`LDRSB`/`LDM`/`STM` (including writeback and ARMv4T unaligned load rotation), branches (`B`, `BL`, `BX` mode-switching), and conditional execution predicates.
* Emit explicit `Trap(Unimplemented)` for unmodeled privileged/coprocessor ops (`SWI`, `MRS`/`MSR`, `MRC`/`MCR`)—never silently approximate.
* Populate L0 provenance from decoded instructions, preserving original bytes and `(ContextId, Pc)` for each instruction in a bundle.


* Set up `tools/` with `uv` (`pyproject.toml`) containing a **Unicorn Engine** (`unicorn` Python package, `UC_ARCH_ARM` + `UC_MODE_ARM` / `UC_MODE_THUMB`) differential test harness:
* Feed randomized instruction sequences, flag-edge-case generators, and small real ARM/Thumb compiled snippets into both Unicorn and a thin Rust test runner executing `arch-gba` + `ir-eval`.
* Assert bit-for-bit equality on `R0..R15`, `CPSR` `NZCV` + `T` bit, and all modified memory bytes.


* **Exit Criteria:**
1. `cargo test` runs self-contained Rust golden tests for all lifted ARM/Thumb instruction families, including original bytes and address mappings for ARM, Thumb, and bundled Thumb `BL` (no Python needed).
2. `uv run tools/diff_gba.py` passes 10,000+ randomized ARM and Thumb instruction sequences plus real multi-block loops (e.g., CRC/memcpy/soft-division/search routines) with **0 mismatches** against Unicorn.



---

### Phase 3 — L0 → L1 Canonicalization & Z3 Translation Validation

**Goal:** Turn raw L0 micro-ops into clean, readable L1 SSA while formally validating that zero semantics are lost.

* Implement CFG construction in `ir-passes` (handling conditional ARM instructions, `BX` ARM↔Thumb transitions via `ContextId`, and basic-block splitting).
* Implement register-to-SSA promotion producing **block parameters** (leaving `ReadMem`/`WriteMem`/`DeviceIO`/`Trap` in exact program order).
* Implement core L1 passes:
* Dead-code & dead-flag elimination (collapsing `CMP`/`SUBS` + CPSR writes + conditional branch into direct `BranchIf(ult/slt/eq ...)` whenever flags are dead out).
* Copy propagation and **semi-syntactic constant propagation** (inline constants at use sites without merging distinct semantic uses of `0`).
* Memory address normalization preserving `Add(base, const)` structure.


* Add a pure-Rust **SMT-LIB2 exporter** in `ir-core` (for pure bitvector/block subgraphs) and an optional `uv` + `z3-solver` translation-validation script in `tools/verify_equiv.py` that proves `L0_block ≡ L1_block` universally over all symbolic inputs.
* **Exit Criteria:**
1. Lifted GBA ARM/Thumb functions shrink into clean, human-readable L1 mnemonic-first IR.
2. L1 passes differential execution parity against L0 and Unicorn.
3. `uv run tools/verify_equiv.py` proves bit-exact L0 ≡ L1 equivalence on lifted single-block and acyclic multi-block test suites.



---

### Phase 4 — Floating-Point IR & Custom Softfloat

**Goal:** Add FP semantics end to end before introducing the first FPU-bearing architecture (N64 MIPS III or x86-64). This phase is not a prerequisite for the GBA lifter.

* Add parameterized FP opcodes, `FpFormat`, and `FpPolicy` in `ir-core`. FP interpretation lives on operations, never on register storage. Each FP op takes `(FpFormat, FpPolicy, rounding_mode: Bv3)` and uses the existing multi-result SSA bindings for `(result: BvN, flags: Bv5)`.
* Start with `F32` and `F64`; design `FpFormat` to extend to `F16`, `Bf16`, `F80`, and `Custom { exp_bits: u8, sig_bits: u8 }` without exposing unevaluable formats. `FpPolicy` covers DAZ, FTZ, NaN propagation, before/after-rounding tininess, and subnormal traps.
* Build a custom, zero-dependency pure-Rust IEEE-754 engine in `ir-eval` for `F32` and `F64` (add, sub, mul, div, sqrt, fma, comparisons, and integer/FP conversions), with all four IEEE rounding modes and exact five-bit exception flags.
* Apply the closed-op rule to every FP opcode: AST, mnemonic-first parser/printer, verifier, and evaluator land together.

* **Exit Criteria:**
1. Every FP opcode round-trips through text, is verified, and evaluates both results. No accepted opcode/format combination lacks evaluator semantics.
2. IEEE-754 edge-case tests cover subnormals, signed zeros, infinities, quiet/signaling NaN payloads, rounding ties-to-even and directed modes, DAZ/FTZ, and subnormal traps. Cross-check standard results against Rust's hardware `f32`/`f64` where applicable; use explicit bit-vector expectations for directed rounding, exception flags, and policy-specific behavior.

---

### Phase 5 — Algebraic Simplification (`egglog`) & Architecture #2 Stress Test

**Goal:** Preserve and exploit algebraic structure via equality saturation, and prove `ir-core` has no accidental GBA/ARM assumptions.

* Integrate the `egglog` Rust crate (`egglog = "3.0.0"`) inside `ir-passes` to run equality saturation over pure L1 expression DAGs (XOR/affine simplifications, shift/mask/rotate identities, sign/zero-extension folding, and recovering clean expressions from ISA flag idioms).
* Validate every `egglog` rewrite rule against Z3 in `tools/`.
* After Phase 4 passes, design and implement a **second, structurally different architecture lifter** (either N64 MIPS III to stress-test branch delay slots + custom `FpPolicy` traps, or an x86-64 core subset via `iced-x86` to stress-test variable-length instructions, sub-registers, and SSE).
* Audit `ir-core` and `ir-passes` for any ARM-isms and clean them up before L2.
* **Exit Criteria:** Two distinct architectures lift into the same L0/L1 pipeline, pass Unicorn differential testing, and simplify through the exact same `egglog` rule engine.

---

### Phase 6 — L2 Analysis & Retypd-Style Type Recovery (`arXiv:1603.05495`)

**Goal:** Recover high-level types, structs, and pointer offsets purely as L2 metadata over L1.

* Implement stack-pointer tracking and frame-slot identification (parameterized by per-arch SP register ID and ABI).
* Build a Retypd-style subtyping constraint extractor over L1 (signed/unsigned op usage, pointer `base + offset` dereferences, load/store variance, call-site polymorphism).
* Solve constraints (either via a dedicated pushdown-automaton solver in `ir-analysis` or via `egglog`'s Datalog engine) and attach inferred types to L2 side-tables keyed by `(ContextId, Pc)` and SSA `ValueId`.
* **Exit Criteria:** Accurately recover pointer vs. integer distinction, signedness, and struct field offsets on small compiled ARM/Thumb C benchmarks (e.g., linked lists, struct arrays, or isolated GBA/decomp-style functions).

---

### Phase 7 — Future Extensions (Hooks Only—Do Not Build Prematurely)

* **Lean 4 Exporter (`ir-lean`):** Emit `ir-core::ast` pure expressions, events, and rewrite lemmas as Lean 4 definitions (`BitVec`, inductive ops) to formally prove critical algebraic rewrites or pass soundness.
* **Fast Recompilation / Execution:** Lower L1 + `FpPolicy` to Cranelift or C (native host floats when policy matches standard IEEE-754, custom softfloat fallback otherwise).
* **Dynamic Trace Ingestion & Concolic Hooks:** Import concrete execution traces from accurate console emulators (e.g., mGBA / ares) to handle interrupts/MMIO/DMA deterministically and feed path constraints to SMT or the user's custom Rust SAT solver.

---

## 6. Agent Operating Rules

1. **Zero silent approximations:** Never fake an unimplemented instruction, flag, or FP edge case. Emit `Trap(Unimplemented)` or return a lift error.
2. **Closed op checklist:** Every IR opcode must be implemented across all 4 touchpoints in the same PR/commit: `ir-core` AST enum, mnemonic-first printer + parser, verifier rule, and `ir-eval` evaluator rule. Do not add placeholder opcodes.
3. **Keep AST pure and Lean-friendly:** Do not embed source spans, formatting details, architecture-specific hacks, original instruction bytes, or `(ContextId, Pc)` provenance mappings in `ir-core::ast`. Store provenance in a separate side-table indexed by L0 IDs.
4. **Verify every transformation:** Every pass in `ir-passes` must have deterministic unit tests plus an equivalence check (interpreter differential test and/or `tools/` Z3 proof).
5. **Strict phase gates:** Complete all exit criteria for the active phase, run `cargo test` and `cargo clippy --all-targets`, and pause to present a brief summary and sample IR output before moving to the next phase.

---

## 7. Per-Commit Review Checklist

Every commit passes `cargo test --locked --workspace` and
`cargo clippy --locked --workspace --all-targets -- -D warnings` offline, and its
message states which of these gates apply and which tests cover them:

1. **Optional-evidence isolation:** optional evidence (via_call delegation,
   specialization hints, witness lists) has its own work budget and a
   per-function size cap. Exhaustion, a cap or a cache read error degrades only
   that evidence, with a truncation or omission marker and a diagnostic; it never
   fails a primary summary, changes the mandatory result, or aborts publication
   of the index snapshot.
2. **Budget exhaustion:** every new bound has a test that exhausts it and checks
   the explicit failure or truncation diagnostic, never a silent partial result.
3. **Degraded mode:** every fallback path (cache reload, generic summary, capped
   witness list) has a test that forces it and checks what is reported.
4. **CLI exit code:** every new result or verdict path has a CLI test of its exit
   status, including with stdout closed: a counterexample or error never exits 0
   (`verify`: 0 proof or pass, 1 counterexample, 2 error).

---
