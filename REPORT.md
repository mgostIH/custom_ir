# Report: current state and verification

The executable pipeline is L0 lift/replay → L1 canonicalization and equality
saturation → additive L2 evidence → opt-in L3 contract-bound summaries (see the
[README](README.md) for the levels, crates and glossary). `cargo test` invokes
no Python, assembler, guest compiler, emulator, solver or prover, and no ROM or
third-party executable is bundled. The per-milestone record, earlier metrics and
reproduction commands are preserved in [`docs/HISTORY.md`](docs/HISTORY.md);
whole-ROM performance is in [`PROFILE.md`](PROFILE.md).

## Hardening round (from `73051a59c4`)

| Commit | Milestone | Offline passed / ignored |
|---|---|---:|
| `1efb806ebb` | Audit fixes and defensive bounds (below) | 822 / 22 |
| `4522ab7` | Five-oracle differential IR fuzzer (`ir-fuzz`) | 823 / 23 |
| `f9424f2` | `ir-analysis` split into `ir-analysis` / `ir-index` / `ir-report`; `smoke_ir` removed | 826 / 23 |
| `5198360` | One `custom-ir` binary (`ir-cli`); `--checkout` / `POKEEMERALD_DIR` | 841 / 23 |
| M5 commit | README, status map, this report, `docs/HISTORY.md`, two-tier CI; `custom-ir query --help` | 841 / 23 |

### Audit fixes, each with a regression test

1. `GbaBus` accepts `align == 1` or the natural width, so `--assume-aligned-loads`
   (checked) views replay through the real bus; a misaligned checked read is
   rejected before the host or any writeback (`arch-gba` `transfer.rs`).
2. Cranelift uses inline stack probes (no `__cranelift_probestack` relocation). A
   host panic payload is moved out of the `extern "C"` callback and dropped on
   the Rust side; a payload whose destructor itself panics no longer aborts
   (`ir-cranelift/tests/panic.rs`).
3. In `ir_sat::spec::differential`, a statically present op the bus rejects
   disables fast memory windows instead of failing the run; reached ops are
   still checked exactly by the slow path (`spec_native.rs`).
4. Explicit real runs with a missing ROM/ELF exit non-zero in Rust and `tools/`;
   nothing prints `SKIP` for an explicit request (`emerald-save/tests/cli.rs`,
   `ir-cli/tests/cli.rs`).
5. `cse::local` replay tests: per-output aliasing of `adc`/`sbb`, a use numbered
   before its dominator, and negative controls (memory, registers, faulting FP).
6. `tools/verify_rules.py` derives its pack list from the Rust `RULES` registry and
   fails on any drift from `RulePacks::names` or `rules/*.egg`; a Rust unit test
   checks the same.
7. Imported callee summaries keep at most 256 parameter-access witnesses,
   shortest forwarding distance first (positive evidence only, so no soundness
   flag changes). `rewrite_corpus` rejects residual register-targeted branches
   that are not ABI returns, so "complete" metrics never count partial CFGs.

### Five-oracle differential fuzzer

`crates/ir-fuzz` generates verified functions from `(seed, case)`, cycling six
shapes (straight, diamond, bounded loop, memory, registers, call). Generation is
biased to `bv1`, widths 2-8, 16/32, 63/64/65, 17/33/96/127/128 (up to 192 via
`concat`); shift/rotate counts at, above and far beyond the width; division and
remainder by zero and `INT_MIN / -1`; `adc`/`sbb` carry and borrow; every
conversion, `select`, `extract`, `byte_select`, `lane_map` and comparison; phi
merges with randomly numbered blocks; loops of at most seven iterations; calls
resumed after the host changes registers; and little/big-endian, aligned and
unaligned memory over a JIT-mapped window and a callback-only window. Inputs
cover 0, 1, all ones, `INT_MIN`, `INT_MAX`, alternating bits and random values.
A 64-bit digest of every dominating value is returned, so a wrong result
anywhere is observable.

| Tier | Cases / inputs | Oracles (agreeing runs) |
|---|---|---|
| Offline (`cargo test`, about 1.4 s) | 96 / 288 | `ir-eval` 288, Cranelift callbacks 288, Cranelift fast window 288, SAT exact 80, SMT-LIB2 emitted 213 |
| Deep (`IR_FUZZ_CASES=256 … -- --ignored`) | 256 / 768 | `ir-eval` 768, Cranelift 768 + 768, SAT exact 642, Z3 588 `unsat`, Lean 768 kernel-checked |

During development the deep tier also ran 400 cases (1,200 inputs, seed
`0x1234abcd`) with zero mismatches. It found no real semantic bug; the only
failure it reported was a harness bug (a call-only, event-free case classified
as pure), which was fixed. A deliberate mutation of `ir-eval`'s signed division
by zero was caught on the first offline case. The SAT oracle proves `f(x) == y`
for returns, final registers and both memory windows under an exact contract;
Z3 checks event-free acyclic cases concretely and the rest as `f ≡
canonicalize(f)`. The Lean oracle is the new fuel-bounded `runFunction`
operational semantics in `crates/ir-lean/src/semantics.lean`.

### Crates after the split (Rust lines)

| Crate | Lines | Was |
|---|---:|---|
| `ir-analysis` | 33,950 | 44,438 (the whole of L2 plus index and rendering) |
| `ir-index` | 5,685 | in `ir-analysis` |
| `ir-report` | 4,930 | in `ir-analysis` |
| `ir-cli` | 10,136 | CLI examples in `emerald-save` (12,006 → 4,991) and `arch-mips` (6,081 → 3,140) |
| `ir-fuzz` | 1,329 | new |

`ir-analysis` no longer depends on `flate2`, `tempfile` or `egglog`; `ir-lean` and
`ir-sat` depend only on `ir-analysis` from the L2 crates.

## Verification on the M5 tree

Commands run with `CARGO_NET_OFFLINE=true` and
`POKEEMERALD_DIR=../Github/pokeemerald` where a ROM is needed. Cargo prints two
lint-inheritance *manifest* notices from the sibling `sat_solver` checkout; there
are no workspace warnings.

| Check | Result |
|---|---|
| `cargo test --locked --workspace` | 841 passed, 0 failed, 23 ignored |
| `cargo clippy --locked --all-targets -- -D warnings` | exit 0 |
| `cargo test --locked -p ir-lean -- --ignored` | 16 passed |
| `uv run tools/verify_rules.py` | 140 rules proved plus negative controls; registry: 5 packs match `RULES`, `RulePacks::names` and `rules/*.egg` |
| `uv run tools/verify_equiv.py`; ignored Z3 tests (`ir-core --test smt`, `arch-mips --test control`) | all 17 translation cases as expected; 3 + 1 passed |
| Five-oracle deep fuzzer, 256 cases | 0 mismatches (counts above) |
| `uv run tools/diff_gba.py --egglog --require-real-fixtures` | 10,240 sequences + 29 real fixture runs matched |
| `uv run tools/diff_mips.py`; `uv run tools/diff_x86.py` | 167 MIPS64 BE and 916 x86-64 sequences matched |
| `uv run tools/diff_native.py --aot` | 12 native/eval/Unicorn cases, 4 fault cases, 2 linked AOT invocations |
| `uv run tools/diff_mgba.py --real` | 12 windows, 162 steps, 81 CPU bus actions, 1,076 DMA actions, 2 IRQ transitions, 53 audited native fast hits |
| `uv run tools/diff_save.py --real` | Unicorn accepted the SAT-built sector and rejected both one-bit corruptions |
| Ignored real-ROM tests (`damage_alignment`, `damage_spill`) | 1 + 1 passed |
| `custom-ir verify` positive controls | 3 exact UNSAT proofs with CNF/DRAT (`GetCameraCoords`, `SetCameraCoords`, `GetBackgroundEventAtPosition --assume-aligned-loads`); 6 × 10,000 differential cases passed (`CalculateChecksum`, `__divsi3`, `__udivsi3`, `__modsi3`, `GetItemHoldEffect`, `SanitizeItemId`; not proofs) |
| `custom-ir verify` negative controls | exit 1 with counterexamples for 3 mutants (camera get/set, checksum) and the lossless unaligned search |

### `custom-ir` smoke checks on Emerald

```text
$ custom-ir inspect --real --symbol CalculateBaseDamage --max-functions 1 --format brief \
    --view clean --mem2reg --use-summaries --project project --index target/retypd-datalog/final/emerald-all.index
Brief "Emerald ELF query" — L3 projected from clean private-stack mem2reg L1; 1 analyzed / 1 discovered functions

$ custom-ir query emerald-all.index --global-struct gSaveBlock1Ptr --offset +0x490 --witness-limit 5
  field +0x490 bv32 R0 W0; via_call R20 W10
    R … via_call caller=Cmd_getmoneyreward@0x804e6d8/ctx1 callee=AddMoney@0x80e5154/ctx1 … leaf=GetMoney@0x80e5114/ctx1

$ custom-ir query emerald-all.index --callees SetBoxMonData
Callees of SetBoxMonData@0x806ad9c/ctx1
  direct (proved) -> CalculateBoxMonChecksum@0x8068c78/ctx1 at 0x806adf4/ctx1 continuation-reads=[0]

$ custom-ir inspect --real --checkout /nonexistent; echo $?
custom-ir inspect: missing pokeemerald.elf or pokeemerald.gba in /nonexistent
1
```

### Invariants

- `rg unsafe crates/` matches two prose comments in `ir-analysis` and the
  `ir-cranelift` manifest lint comment; the only code is
  `crates/ir-cranelift/src/lib.rs` (`#[allow(unsafe_code)]` at line 226, the
  `unsafe` block at line 253). `unsafe_code = "forbid"` everywhere else.
- `rg "sorry|axiom |admit|native_decide" crates/ir-lean/src/` is empty.
- `crates/ir-analysis/Cargo.toml` has no `flate2`, `tempfile` or `egglog`.
- `rg "Github/pokeemerald" crates/ tools/` is empty; `crates/smoke_ir` is gone.

## Boundaries

- **Lossless is a replay contract** against a supplied host, not a hardware
  proof. The GBA lifter models the ARM7TDMI, not a cycle-accurate console.
- **SMT and SAT equivalence** reject cyclic CFGs and floating point rather than
  prove weakened substitutes; the fuzzer's Z3 tier therefore covers acyclic
  cases, and calls only through translation validation.
- **L2 is evidence, not a C declaration**: a finite Retypd-style solver over
  observed labels. Shapes, clusters and witnesses do not prove alias identity,
  object bounds or source types. Imported witness lists are capped (above).
- **Differential receipts are tests, not proofs**; L3 applies only receipts
  issued for exact bytes in a byte-matched project image.
- **CI** needs the sibling `sat_solver` checkout; the workflow marks where it
  plugs in once hosted.
