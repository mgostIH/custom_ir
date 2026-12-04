# Implementation history

The milestone-by-milestone record previously kept in `REPORT.md`, preserved
verbatim (newest first): metrics, commit tables and reproduction commands as
they stood at each revision. [`REPORT.md`](../REPORT.md) is the current-state
reference.

Commands below predate the hardening round that introduced `custom-ir` and
`POKEEMERALD_DIR`. Their current equivalents:

| Then | Now |
|---|---|
| `target/release/examples/inspect_module ARGS` | `target/release/custom-ir inspect ARGS` |
| `inspect_module --query-index INDEX QUERY` | `custom-ir query INDEX QUERY` |
| `target/release/examples/verify_spec ARGS` | `custom-ir verify ARGS` |
| `target/release/examples/inspect_n64 ARGS` | `custom-ir n64 ARGS` |
| `--real [CHECKOUT]` (default `../Github/pokeemerald`) | `--real [--checkout DIR]`, else `$POKEEMERALD_DIR` |
| `--hardware CHECKOUT TRACE...` | `--hardware [--checkout DIR] TRACE...` |
| `ir_analysis::{whole, index}` / `ir_analysis::{brief, dossier}` | `ir_index::{whole, …}` / `ir_report::{brief, dossier}` |

---


The executable pipeline is L0 lift/replay → L1 canonicalization and equality saturation → additive L2 analysis. `cargo test` does not invoke Python, an assembler, a compiler for a guest ISA, or an emulator. No ROM or third-party test executable is bundled.

## Pure-Rust Retypd and witnessed pointer-cell queries (from `bbfdec2138`)

**Emerald now analyzes 15,886 of 15,913 functions in 72.779 s** (previously 15,871 in 126.819 s). Variance closure fell from 51.185 to 4.325 s. Memory did not improve: peak RSS rose from 580,796 to 768,600 KiB. [Three-way profile, remaining limits, and reproduction commands](../PROFILE.md#4-condensed-retypd-closure-three-way-comparison).

| Implementation commit | Offline passed / ignored | What changed |
|---|---:|---|
| `3f0422c318` | 790 / 22 | SCC-condensed, label-keyed delta solver in Rust. Seeded six-rule oracle exercises dynamic cycles and affine rounds. Lean checks mutual-subtype quotient, key locality and a one-way-subtype counterexample. No direct `egglog` dependency in `ir-analysis`; L1 rule packs are unchanged. |
| `3ad9f1731f` | 798 / 22 | Demand-driven constant discovery and incremental affine propagation. Specialized witnesses retain canonical block IDs; opposite-endian value flows do not pass through a stack web. Missing provenance returns `Err`; live reports recheck the index SHA-1, ISA and ABI. |
| `16f7d3bc0c` | 805 / 22 | Call-mediated fields cite both the issuing call and the leaf instruction. Never count them as local reads/writes. ARM/Thumb PC-relative literal fetches stay out of object queries, while folded external ROM data loads now count. |
| `187b6aa24c` | 811 / 22 | Hardware views preserve report options and honor the output writer; `reg:$f31` resolves even if absent from the function. `--include-local` expands internal transfers. Live and matched-index names appear without repeated call counts or fully substituted snapshots. Projected dead-read removal preserves RAM/device events and their sites. |

`ExtractMonDataToSummaryStruct` now passes even in the full index. `gSaveBlock1Ptr +0x490` has **0 local** reads/writes versus **20 delegated reads / 10 delegated writes**. `ScrCmd_addmoney@0x0809b47c → AddMoney → GetMoney@0x080e511a` is one read witness, not a local load at the call instruction. `CalculateBaseDamage` with clean Mem2Reg + L3 retains 952 ops / 14 shapes and no unused SP reads; canonical remains 2,751 / 17.

### Verification on this revision

The workspace command and strict Clippy passed offline at each implementation commit. Cargo also prints two pre-existing *manifest* notices about missing lint inheritance in the external `sat_solver` checkout; no workspace code warnings. Raw `rg unsafe crates/` includes two prose comments and the existing JIT manifest; the **only allowance** is `ir-cranelift/src/lib.rs:211`, the only unsafe block at line 238. No `sorry`, `admit`, `native_decide`, or axiom declarations in the Lean sources.

| Check (external tools are opt-in) | Result |
|---|---|
| `cargo test --locked -p ir-lean -- --ignored` | 16 passed, including the closure proof and axiom audit |
| `uv run tools/verify_rules.py`; ignored Z3 tests in `ir-core --test smt` and `arch-mips --test control` | 140 rules plus negative controls; 3 + 1 tests passed |
| `uv run tools/diff_gba.py --egglog --require-real-fixtures` | 10,240 sequences + 29 real fixture runs matched |
| `uv run tools/diff_mips.py`; `uv run tools/diff_x86.py` | 167 MIPS64 BE and 916 x86-64 sequences matched |
| `uv run tools/diff_native.py --aot` | 12 native/eval/Unicorn loop cases, 4 fault cases, 2 linked AOT invocations passed |
| `uv run tools/diff_mgba.py --real` | 12 windows, 162 steps, 81 CPU bus actions, 1,076 DMA actions, 2 IRQ transitions, 53 audited native fast hits; live keypad counterfactual verified. Eight of these windows also fed hardware/static correlation. |
| `verify_spec` real demonstrations | 3 exact UNSAT miters with CNF/DRAT output (camera get/set, aligned search); 6 × 10,000 differential cases with matching receipts (not proofs); 4 expected counterexamples (camera mutations, checksum mutation, unaligned search) |
| `cargo test --locked -p arch-mips --example inspect_n64`; `POKEEMERALD_DIR=… cargo test --locked -p emerald-save --test damage_alignment -- --ignored` | 10 + 1 passed |

For `verify_spec` use `target/release/examples/verify_spec --real --demo NAME` with `--sat --proof-dir DIR` (search additionally `--assume-aligned-loads`) or `--fuzz --cases 10000 --seed 0x5eedcafe`. Differential receipts reproduced for `CalculateChecksum`, `__divsi3`, `__udivsi3`, `__modsi3`, `GetItemHoldEffect`, `SanitizeItemId`. Drop the alignment option for the lossless search counterexample; use `--mutant` for the other three. Local profile, live query excerpts and verification logs are under `target/retypd-datalog/{final,live,verification}`; none are required for an offline build.

## Retypd scaling and analyst inspection (from `9df15a6754`)

| Commit | Change | Offline tests passed / ignored |
|---|---|---:|
| `9b6d65d116` | Share inherited component sketches and bounded witnesses; keep own observations authoritative. Eager-materialization oracle and 35-call × 60-field budget control. | 743 / 17 |
| `64f12acded` | ABI-only post-call SP alignment and dead writes; biased switch normalization; distinguish unknown continuation reads from empty and local from transitive unresolved edges. | 754 / 20 |
| `806b6d5d49` | Normal-return must-overwrite transfer, bounded constant-argument schemes, disjoint phase timing and bounded canonical body spool. | 771 / 21 |
| `ef1811b4e6` | Group/filter direct, pointee and possible strided witnesses, matched-index live enrichment, hardware/symbol names, slice membership and closed-pipe handling. | 786 / 21 |

**Full Emerald: 337 → 42 failures, but 94.162 → 126.819 s and 483,460 → 580,796 KiB peak RSS.** None of the 42 hits the field-sketch cap. Variance closure (51.185 s) is now the largest measured sub-stage. The canonical `CalculateBaseDamage` remains 2,751 ops; in the explicit ABI-private Mem2Reg + L3 view without assumed aligned loads it fell from 2,042 to 971 ops, with zero dead PC/NZCV writes or promoted-spill rotates. [PROFILE.md](../PROFILE.md#3-re-profile-shared-sketches-guarded-summaries-and-bounded-witnesses) gives the per-view counts, cold-query times, retained limits, failed sites and reproduction commands.

Two real distinctions worth preserving in a briefing:

```text
GetMonData2 @0x0806a52e: table origin=0x806a538 stride=+4B; index 0..33
AgbMain@0x80003a4/ctx1 via direct (proved) at 0x800042c/ctx1 continuation-reads=[]
caller-dead outputs (among known callers only): [1]
```

The first is a bound on the biased index, not a struct offset relative to an integer. The second is about `ReadKeys.r1` among known callers; a failed caller instead prints `continuation-reads=unknown`. An index loaded via `--index FILE` supplies evidence only, not executable summaries or proof of closed discovery. Neither the clean view nor guarded interface specialization weakens lossless L0/L1.

### Verified on the profiled tree

Both locked offline workspace gates passed at every stage; final Rust result **786 passed, 21 ignored**, strict Clippy exit 0. Cargo emits existing lint-inheritance *manifest* warnings from the sibling SAT workspace. The sole workspace `#[allow(unsafe_code)]` is still the Cranelift invocation boundary. No ROM, emulator or prover is needed for the non-ignored tests.

| Opt-in check | Observed result |
|---|---|
| Lean kernel | 15 passed, including axiom audit and negative controls for SP alignment/rotation, dead writes, normal-return overwrite and guarded specialization. These prove transfer principles; not a machine-checked proof of the entire Rust analyzer. |
| Z3 registry | 140 named rules checked; invalid guards and inequivalent controls detected. |
| Unicorn | GBA: 10,240 sequences + 29 real fixture runs (egglog); MIPS64 BE: 167; x86-64: 916. |
| Native / live mGBA | 12 native/eval/Unicorn loops, 4 unmapped controls, both linked AOT ABIs. Eight mGBA windows: 137 steps; branch `0x08000604` replayed with destinations `0x08000606` and `0x08000630`. Not a claim about all hardware paths. |
| Inspectors | N64 example: 10 passed. Real `CalculateBaseDamage` spill/defender check: 1 passed using the matched ELF + ROM, not a skip. Both release inspectors exited successfully through `head`. |
| `verify_spec` | Exact SAT: two camera routines and the aligned, bounded search. Both 1-bit camera mutants, the checksum off-by-one and the lossless odd-address search produced counterexamples. Six helpers × 10,000 seeded differential cases passed and regenerated the checked-in receipt manifest byte-for-byte; differential passes are not UNSAT proofs. |

```sh
export CARGO_NET_OFFLINE=true UV_OFFLINE=1
cargo test --locked --workspace
cargo clippy --locked --all-targets -- -D warnings
cargo test --locked -p ir-lean -- --ignored
cargo test --locked -p arch-mips --example inspect_n64
POKEEMERALD_DIR="$(realpath ../Github/pokeemerald)" cargo test --locked -p emerald-save --test damage_alignment -- --ignored
uv run tools/verify_rules.py
uv run tools/diff_gba.py --egglog --require-real-fixtures
uv run tools/diff_mips.py
uv run tools/diff_x86.py
uv run tools/diff_native.py --aot
uv run tools/diff_mgba.py --real --output-dir target/retypd-scaling/verification/mgba-traces
V=target/release/examples/verify_spec
for f in GetCameraCoords SetCameraCoords; do "$V" --demo "$f" --real --sat --proof-dir "target/proof-$f"; done
"$V" --demo GetBackgroundEventAtPosition --real --assume-aligned-loads --sat --proof-dir target/proof-search
for f in CalculateChecksum __divsi3 __udivsi3 __modsi3 GetItemHoldEffect SanitizeItemId; do
  "$V" --demo "$f" --real --fuzz --cases 10000 --seed 0x5eedcafe --export-summary target/reproduced/project
done
cmp project/facts/summaries.jsonl target/reproduced/project/facts/summaries.jsonl
```

Negative controls: add `--mutant --counterexample FILE` to the camera or checksum demo (omit `--export-summary`), or remove `--assume-aligned-loads` from the exact search and add `--counterexample FILE`; expect exit 1.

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

Later fixes address post-commit review findings; the hashes above identify the feature introductions, not isolated versions to use instead of HEAD.

## Compiler-idiom and ISA rule packs

`saturate` and `saturate_with_facts` still use only `core`. The opt-in `RulePacks`
presets add `idioms` and one architecture pack; each matcher runs only on pure
SSA, not on memory events. `analyze_with_entry_stack_alignment` is a separate
ABI assumption, not a side effect of selecting ARM rules. The differential
runners do **not** make that assumption.

Release inspector instruction counts (excluding terminators, same canonical
input, no assumption on incoming SP):

| Input | Canonical | Core + definition facts | ISA + idioms + definition facts |
|---|---:|---:|---:|
| CalculateBaseDamage | 2751 | 2624 | 2604 |
| GetBackgroundEventAtPosition | 102 | 98 | 96 |
| CalculateChecksum | 47 | 42 | 42 |
| ReadKeys | 95 | 89 | 89 |
| SM64 boot, 16 functions combined | 1468 | 1456 | 1456 |

Reproduce with `inspect_module --real --symbol NAME --max-functions 1 --format text`
or `inspect_n64 --rom "$SM64_ROM" --max-functions 16 --format text`.
No additional op-count reduction was observed on the checksum, keypad, or SM64
boot sample. A match count by itself does not demonstrate a smaller extracted DAG.

## Private stack and indexed layouts

`--view canonical` retains discovery L1; `--view guided` uses definition facts
only. `--view clean` adds the selected ISA/idiom packs, local CSE of total
expressions, and (in ABI-private mode) the ABI's entry SP alignment. `--mem2reg`
also requires mapped, nonfaulting, **unobserved** private stack RAM: this is
not an event-trace or final-stack-image equivalence. Store-to-load webs use
parallel SSA edge arguments; ambiguous, overlapping, incoming, mixed-endian,
or potentially faulting slots are not promoted. Surviving events retain their
own source bundles, not those of the instructions removed before them.

| Emerald, one-function inspection | Canonical ops / memory ops / brief bytes | Clean ops / memory ops / brief bytes | Clean + private stack ops / memory ops / brief bytes |
|---|---:|---:|---:|
| CalculateBaseDamage | 2751 / 250 / 192606 | 2573 / 250 / 179946 | 2450 / 161 / 169705 |
| ReadKeys | 95 / 30 / 10703 | 86 / 30 / 10435 | 84 / 28 / 10370 |

`CalculateBaseDamage` loses 62 reads and 27 writes under the private-stack
contract. `ReadKeys` loses a single spill pair, not a dramatic size reduction:
its MMIO and other nonprivate memory accesses remain. Top-level damage layouts
on the same canonical L1 fell from 25 to 17, including the formerly repeated
signed-byte variants of the two argument structures. The promoted dataflow
has 21 shapes; number of capability shapes need not decrease with instruction
count. Promotion can erase the *load witness* identifying a return-address
scratch register; possible outputs on the promoted view are conservative.

Actual grouped field starts: `0x831c898 + 12*i { +0:u8, +1:u8, +2:u8, +6:u8 }`
and `0x8329d2e + 2*i { +0:u8, +1:u8 }` (byte widths, not a signedness proof).
The old `+33702923` shape at `0x8069626` was **not a stride-one access** in
this ROM: its recovered address is `0x2024404 + 7 + 28*i`, and `0x806962a`
uses the same base with displacement 26. The confirmed coordinate group starts
at `0x202440b`; byte-indexed fixtures separately exercise true stride one.
Groups are access descriptions, not inferred object extents.

```sh
cargo run --release --locked -p emerald-save --example inspect_module -- --real --symbol CalculateBaseDamage --max-functions 1 --format brief --view clean --mem2reg
cargo run --release --locked -p arch-mips --example inspect_n64 -- --fixture --format brief --view clean --mem2reg
cargo test --locked -p emerald-save --test damage_spill -- --ignored --nocapture
```

## Streaming index and project overlay

The whole-image driver catalogs direct calls and explicit target hints, drops
the discovery bodies, and reloads one callee-first SCC at a time. A caller
gets a fresh instantiation of its callee's projected type scheme and rebased
effects. Region failure is recorded; failed callees supply no success scheme.
Detailed SSA, constraints and per-block ranges are transient. The call graph,
compact records and still-needed callee schemes are **not** constant-space.
Caller-dead means *unused on the analyzed continuations of known callers*;
it never rules out an unknown caller, callback or external entry.

`--real --index-all` enumerates typed ROM functions from the ELF, enforcing
mode, code/data mappings and known symbol extents. `--symbol` instead indexes
the reachable cluster rooted at that symbol. Raw images require authorized
entry/code; an N64 boot analysis does not claim coverage of compressed overlays.
Snapshots contain no ROM or SSA. `.jsonl` is uncompressed; other suffixes
use a reproducible gzip stream of the same versioned records and checked
trailer. Timing goes in a separate `--profile-out` file. No emulator, decoder
or solver is invoked by `--query-index`.

The editable example is `crates/ir-analysis/tests/fixtures/project/`:
`manifest.json` binds ISA, ABI and image SHA-1; `facts/` holds entries,
candidate targets with origin, annotations, and spec references. Human labels
cannot change observed widths, make hints exhaustive, or supply immutable
bytes absent from the trusted image. Annotation disagreements remain visible.

```sh
cargo build --locked --release -p emerald-save --example inspect_module
i=target/release/examples/inspect_module
"$i" --real --symbol AgbMain --max-functions 32 --index-all --index-out /tmp/main.index --profile-out /tmp/main.profile.json
"$i" --query-index /tmp/main.index --stats --top-globals 5
p=crates/ir-analysis/tests/fixtures/project
"$i" --rom "$p/image.gba" --project "$p" --index-all --index-out /tmp/fixture.index
"$i" --query-index /tmp/fixture.index --global-struct 02000000 --who-touches 02000001..02000004
```

In the 32-function `AgbMain` smoke run, 32 bodies were analyzed, 21 retained
unresolved effects/transfers, and 54 of 91 direct call sites targeted bodies
outside the cap. `ReadKeys` alone reported three observed global layouts and
one pointer cell, not 24,636 inferred objects: the latter number is the ELF
data-label count. Full-image measurements are reported separately.

## Compositional helper contracts

The checked-in [`project/`](../project/) contains six actual Emerald verifier
receipts, their specs and the image identity; no ROM bytes. Inspection checks
the image, address/mode, target extent and bytes, spec, and sealed typed
contract. These hashes detect stale inputs, **not** deliberate forgery. An
exact receipt records CNF/DRAT identities; inspection does not rerun SAT or
check the proof. The six Emerald receipts are **differential**, not exact.

Each helper passed 10,000 native comparisons (`seed=0x5eedcafe`), including
the actual nested Thumb transfers. On this matched ROM, zero divisors execute
`__div0` and return zero. `INT_MIN / -1` returns `INT_MIN`; its remainder is
zero. The first 144 divide cases cross the numerator and divisor edge values
independently. The item tests include every valid item ID, and the checksum
tests every byte length 0 through 4096. Receipts spell out test-only anchors
(including LR, SP and buffer address) separately from ABI projection assumptions.

| CalculateBaseDamage, one reported function | Canonical | Clean + private stack | L3 on clean + private stack |
|---|---:|---:|---:|
| Division-helper calls | 37 | 37 | 0 |
| Total executable calls | 55 | 55 | 18 |
| Blocks | 281 | 281 | 217 |
| Instructions | 2751 | 2450 | 2042 |
| Ordinary memory operations | 250 | 161 | 161 |
| Top-level shapes | 17 | 21 | 21 |
| Annotated brief bytes | 192606 | 169705 | 159885 |

This image has **33 signed and four unsigned calls**, not 31. The projected
body now contains e.g. `%7: bv32 = sdiv %108, 100:bv32`. Removing a call is
not permission to preserve scratch registers. A separate bounded canonical
scan (26 bodies here) established which incoming ABI arguments the remaining
callees can consume before overwrite: `CountAliveMonsInBattle` uses `r0`;
`ShouldGetStatBadgeBoost` uses `r0,r1`. Unknown calls and opaque observations
remain conservative. Two `GetItemHoldEffect` sites retain executable `Call`
and use the bound stateful interface in L2, including ROM reads. The other
16 residual sites have no bound contract. If a necessary register result is
unmodeled or a guard can fail, the original boundary remains. None of this is
a whole-function proof of `CalculateBaseDamage`, nor a trace-equivalent
replacement for a callee touching private stack.

```sh
cargo build --locked --release -p emerald-save --example verify_spec --example inspect_module
for f in __divsi3 __udivsi3 __modsi3 SanitizeItemId GetItemHoldEffect CalculateChecksum; do
  target/release/examples/verify_spec --demo "$f" --real --fuzz --cases 10000 --seed 0x5eedcafe --export-summary /tmp/emerald-verified
done
target/release/examples/inspect_module --real --symbol CalculateBaseDamage --max-functions 1 --view clean --mem2reg --project project --use-summaries --format brief
```

## Whole-ROM results and verification

The canonical sweep indexed **all 15,858 Emerald ELF function symbols**:
15,856 distinct executable roots after two alias pairs, plus 57 direct-edge
entries (some shared epilogues). In **94.162 s** it produced 15,576 analyses
and 337 explicit budget failures at **483,460 KiB** peak RSS. The compressed
index is **1,750,448 bytes**; the four requested cold-process cross-reference
queries took **124–153 ms** without lifting. `CB2_Overworld` and its 357
discovered entries took 1.158 s and 167,856 KiB peak, versus the earlier
reported 956 MB. SM64 boot: 25 entries, 25 analyses, 11 unsupported sites
(CACHE/COP0); this is not coverage of DMA-loaded overlays.

[PROFILE.md](../PROFILE.md) has the reproduction command, exclusive stage
timings, top-ten outliers, memory attribution limits, actual global fields
and witnesses, and the independent engineering review. Retypd took
62.553 s (66.4%); 326 of the 337 failures exhausted field-sketch capacity.
Only 6,440 index records are free of unresolved transfers/calls/body
diagnostics. The index does **not** infer a closed-world C return type for
`ReadKeys`: see the disassembly and `r1` may-use explanation in the profile.

| Milestone from `c24ecded61` | Offline workspace passed | Ignored | Strict Clippy |
|---|---:|---:|---|
| Rewrite packs | 665 | 16 | passed |
| Private stack, layouts, clean view | 684 | 17 | passed |
| Streaming index and project | 709 | 17 | passed |
| Compositional summaries | 731 | 17 | passed |
| Whole-ROM profiling and resource bounds | 736 | 17 | passed |

Final opt-in verification (not dependencies of the offline workspace tests):

```sh
CARGO_NET_OFFLINE=true cargo test --locked --workspace
CARGO_NET_OFFLINE=true cargo clippy --locked --all-targets -- -D warnings
cargo test --locked -p ir-lean -- --ignored
cargo test --locked -p arch-mips --example inspect_n64
uv run tools/verify_rules.py
uv run tools/diff_gba.py --egglog --require-real-fixtures
uv run tools/diff_mips.py
uv run tools/diff_x86.py
uv run tools/diff_native.py --aot
uv run tools/diff_mgba.py --real
```

Lean 4.35.0: 12 kernel tests passed, including all **140** pack variants,
the abstract domain and positive/negative invariant certificates. Z3 checked
all 140 rules and rejected the negative controls; the Rust SAT rule validator
passed in the offline suite. N64 inspector: 7 example tests passed. Unicorn
matched GBA on 10,240 sequences plus 29 real fixture executions, MIPS on 167
sequences, and x86 on 916. Native differential: 12 loop runs, four precise
faults, two linked C AOT invocations. Live mGBA: 12 verified windows, 162
steps, 81 CPU bus actions, 1,076 DMA actions, two IRQ transitions and 53
audited native inline hits, including replay of the alternate keypad edge.

`verify_spec` returned exact UNSAT for both camera routines and the bounded
aligned search. The two one-bit camera mutants, off-by-one checksum and
lossless odd-address search each produced a counterexample. Rerunning the
six 10,000-case native contracts above reproduced the checked-in receipt
manifest byte-for-byte; the final `CalculateBaseDamage` summary run still
had 2,042 instructions and 18 executable calls. Differential receipts are
not UNSAT certificates.

## Checked analysis, queryable machine code and spec verification

**What is certified.** `c737117108` checks the actual Rust analyzer at each concrete terminator, not just individual transfer formulas: all `Binary`/`Unary` operations at bv1–bv4, widened Boolean guards, self-operands, parallel phis, and 288 seeded CFGs (216 with loops). Independent SAT miters compare fact-guided and canonical branching DAGs at bv1–bv8. Executable register, arithmetic, and comparison dispatch now makes the operation class explicit. The audit also fixed lost constant stack displacements through extract/trunc/zero-extension.

`3eda9126a8` exports the **actual Rust terminator snapshots** together with the verified AST. Lean's `checkCertificate_sound` proves coverage for all reachable terminators, with parallel rebinding and arbitrarily many backedges. It uses only `propext` and `Quot.sound` in Lean 4.35.0. Kernel controls reject a falsely dead `bv1 and` arm, a one-too-small bound and a strict order on reachable equal values. This certifies the exported instance against the Lean semantics, not the Rust compiler, the lifter, or every future analyzer output. Unsupported operations admit arbitrary results at the declared widths; calls, machine jumps and trap exits are outside the checker fragment. The executable validator can reject a correct invariant: at most 256 candidate values per fresh word or established cutpoint interval and 32,768 candidate instantiations per check. The separate `CutpointObligations` interface has no enumeration limit. The wide induction control really uses a bv32 phi and arithmetic, with count in `[0,7]`; the checksum/search kernel controls are reduced cores, not certifications of entire ROM routines.

```sh
export CARGO_NET_OFFLINE=true
cargo test --locked -p ir-analysis --test soundness_oracle
cargo test --locked -p ir-sat --test fact_optimize_soundness
cargo run --quiet --locked -p ir-lean --example export -- --certificate < function.ir > /tmp/function.lean
(cd crates/ir-lean && lean /tmp/function.lean)
cargo test --locked -p ir-lean -- --ignored
```

**Measured Emerald precision (`68d272a522`).** The original lossless lifter is still `Gba`. Only `--assume-aligned-loads` obtains the separate naturally-aligned analysis view; hardware trace replay does not adopt it.

| Default static inspection, same ELF and ROM | Before | After |
|---|---:|---:|
| Validator / checksum / event search L1 blocks | 65 / 7 / 18 | 47 / 4 / 8 |
| Residual indirect exits / recognized ABI returns | 6 / 0 | 0 / 6 |
| Save / camera-field top-level shapes | 11 / 10 | 9 / 9 |
| Save / camera-field ordinary global clusters | 12 / 3 | 2 / 1 |
| Save / camera-field separately identified immutable read sites | 0 / 0 | 24 / 2 |
| `inspect_module --real`, prebuilt debug / release (seconds) | 1.478 / 0.242 | 1.868 / 0.278 |

These are whole-report wall times, build excluded, one isolated run per mode; **no aggregate speedup was observed**. Six ABI returns bypass the indirect solver, but the report also runs type, value, effect, slice and saturation analyses. `ReadFlash` is still an unavailable external in the default curated module. An immutable literal is conditional on the supplied bytes and a matching full, aligned access; the read is still an ordered event. Unmatched/possibly mutable reads remain ordinary effects.

The two six-field sector shapes did **not** differ in strong tags on this binary. Before the fix, 12 original nodes in `Shape#3` were `bv32`, and 10 instantiated summary ports in `Shape#10` had *unknown width*. Both groups had `{Integer, Pointer}` with primary classification `Pointer`. Projecting and reinstantiating known port widths put all 22 in one six-field shape. A structured pointer's scalar uses no longer color its pointee partition; different known pointer widths and different field payloads still distinguish shapes. Scalar conflicts remain available with witnesses.

Both real compacted loop headers are `bb1` (formerly `bb3`). `CalculateChecksum`'s index `%200 <u %198` compares against the **word count**, not `%57` (`i+1`); it also bounds the independently strength-reduced stride-4 load. All three stride-12 event row accesses have `%380 <u %381`. This is a per-access ordering, not a recovered allocation length. The validator's loaded sector ID is not either induction variable. ABI return-scratch `r1` is no longer a possible result of the Thumb `pop {r1}; bx r1` exits. `CalculateChecksum` preserves `r4,sp`; non-bookkeeping writes to preserved registers can still be may-effects.

**Queryable inspection (`967c956e31`).** Sizes are for complete annotated briefs versus the default NDJSON dossier *without* its optional IR row. Emerald symbol runs use a one-function discovery cap; unavailable callee bodies remain explicit. Tokenizer: `o200k_base`, ordinary encoding with `tiktoken==0.12.0` (measurement only).

| Query | Brief bytes | Dossier bytes | Brief tokens | Dossier tokens |
|---|---:|---:|---:|---:|
| CalculateBaseDamage | 195327 | 561286 | 97005 | 178628 |
| ReadKeys | 10527 | 42434 | 4991 | 13013 |
| GetBackgroundEventAtPosition | 11040 | 30793 | 5062 | 9360 |
| CalculateChecksum | 5981 | 16910 | 2572 | 5080 |
| GetSaveValidStatus | 30880 | 97739 | 14902 | 31445 |
| SM64 boot, 16-function cap | 126368 | 387077 | 55665 | 114853 |

The real briefs are **2.79–4.03× smaller in bytes**, not the aspirational 5–8×. They still define every SSA value and retain every analyzed L1 instruction. `CalculateBaseDamage` alone has 281 blocks and 2,751 instructions; the value-analysis allowance now accounts for the cost of full environment sweeps, with a hard cap of 32 million work units. Thumb, ARM, x86 and O32 fixture briefs matched byte-for-byte across separate processes.

Excerpts of actual static briefs (the `@` addresses are event witnesses, not inferred PCs for neighboring pure operations):

```text
  ABI live-in (r0:ptr<Shape#0>:bv32, r1:ptr<Shape#1>:bv32, r2:?:bv32, r3:?:bv32) -> possible results (r0:?:bv32)
    %129: bv32 = read_mem[bv32, le, align=1] 0x080695cc:bv32  // @0x80695b6/1; immutable [0x80695cc] => 0x20244e0 (successful read)
    %5: bv16 = read_mem[bv16, le, align=1] 0x04000130:bv32  // @0x80005e8/1; MMIO "KEYINPUT" [0x4000130]
    %112: bv16 = read_mem[bv16, le, align=1] %101  // @0x809d13e/1; strided %52+12*%380 mod bv32; index-bounds=0..254; index <u %381
```

The first two lines are from `CalculateBaseDamage`; the third from `ReadKeys` (101-site generic-bus forward slice); the fourth from `GetBackgroundEventAtPosition`. The SM64 boot view recognizes, for example, `0xffffffff80246338/0 @0xffffffff80246394/0: machine-return (proved under ABI)`. No ROMs are shipped.

```sh
cargo build --locked --release -p emerald-save --example inspect_module -p arch-mips --example inspect_n64
for f in CalculateBaseDamage ReadKeys GetBackgroundEventAtPosition CalculateChecksum GetSaveValidStatus; do
  for fmt in brief dossier; do
    target/release/examples/inspect_module --real --symbol "$f" --max-functions 1 --format "$fmt" > "/tmp/$f.$fmt"
  done
done
target/release/examples/inspect_module --real --symbol ReadKeys --max-functions 1 --slice mmio --format brief
target/release/examples/inspect_module --real --entry 0809d11c --thumb --assume-aligned-loads --slice return --format brief
target/release/examples/inspect_n64 --rom "$SM64_ROM" --max-functions 16 --format brief
uv run --python 3.13 --no-project --with tiktoken==0.12.0 python -c 'import sys,tiktoken; s=open(sys.argv[1]).read(); print(len(s.encode()),len(tiktoken.get_encoding("o200k_base").encode_ordinary(s)))' /tmp/CalculateChecksum.brief
```

### Binary versus specification

`ir_sat::spec::{exact,differential,replay}` share one explicit interface: initial register domains, immutable/ordinary/monitored bytes, optional write-only MMIO sinks, parameter bindings, output mappings, preserved registers, and expected exit. The two sides get the same inputs but independent mutable state. Exact checking asks for an input where either side fails to complete **or** the observations differ; a reachable cutoff is inconclusive, never an UNSAT proof. A successful result carries the Tseitin DIMACS formula and a non-incremental text DRAT proof. That proof certifies the supplied CNF; the lifter, encoding and interface-to-CNF translation are not thereby kernel-verified. Differential checking JIT-compiles both sides and does **not** substitute a test count for a proof. Saved counterexamples replay in `ir-eval`.

| Real Emerald function | Contract and observed result |
|---|---|
| `GetCameraCoords`, `SetCameraCoords` | **Exact UNSAT**, separately, for fixed valid disjoint pointers, all coordinate halfwords, final X/Y, ordered halfword stores, and preserved SP. Both one-bit mutants replayed with X=Y=0: first store `0` in the binary vs `1` in the spec. |
| `CalculateChecksum` (`0x08153164`) | Canonical L1 from the lossless lift, 4 KiB aligned buffer, byte lengths `0..4096`, modulo-32 sum, `r4` and SP preserved. **10,000 differential cases in 50 ms** (release, including both JIT compilations, case generation and observation comparison; excludes ELF loading/lifting). Seed `0x5eedcafe`. The off-by-one mutant failed at case 1: 4,096 `ff` bytes, binary `0xfbff`, mutant `0xfc00`. |
| `GetBackgroundEventAtPosition` (`0x0809d11c`) | **Exact UNSAT** on the explicitly alignment-checked view for 0–3 rows with arbitrary X/Y/elevation, returning the first eligible row or null, preserving `r4..r7` and SP. In a separate odd-pointer domain, lossless L0 returns null and the sequential spec returns `0x02001201`. The odd `LDRH` reads the aligned-down halfword `0x349a` and rotates the zero-extended word by 8; the spec reads `0x1234`. The tested row has zero elevation and query `(0x1234,0x5678,7)`. This is not a counterexample to the aligned theorem. |

The camera miters each simplified to one **empty input clause** (`p cnf 64 1`); this was independently confirmed from the artifacts. The local `drat-trim` printed `trivial UNSAT` / `s VERIFIED` but returned status 1 on those two trivial inputs. The nontrivial search miter had 2,634 variables and 6,553 clauses; `drat-trim` returned status 0 and `s VERIFIED` (237 core lemmas, 51,803 resolution steps). No unconstrained guest pointer, arbitrary callee, or real device behavior is implied by these contracts. The checked aligned verifier lift enforces the CPU address alignment **before** GBA bus round-down.

```sh
cargo build --locked --release -p emerald-save --example verify_spec
v=target/release/examples/verify_spec
for f in GetCameraCoords SetCameraCoords; do
  "$v" --demo "$f" --real --sat --proof-dir "/tmp/$f-proof"
  "$v" --demo "$f" --real --sat --mutant --counterexample "/tmp/$f.json"  # expected exit 1
  "$v" --demo "$f" --real --mutant --replay "/tmp/$f.json"              # expected exit 1
done
"$v" --demo CalculateChecksum --real --fuzz --cases 10000 --seed 0x5eedcafe
"$v" --demo CalculateChecksum --real --fuzz --cases 10000 --seed 0x5eedcafe --mutant --counterexample /tmp/checksum.json
"$v" --demo CalculateChecksum --real --mutant --replay /tmp/checksum.json
"$v" --demo GetBackgroundEventAtPosition --real --sat --assume-aligned-loads --proof-dir /tmp/search-proof
../sat_solver/tools/bin/drat-trim /tmp/search-proof/miter.cnf /tmp/search-proof/proof.drat
"$v" --demo GetBackgroundEventAtPosition --real --sat --counterexample /tmp/odd.json
"$v" --demo GetBackgroundEventAtPosition --real --replay /tmp/odd.json
"$v" --guest-ir guest.ir --spec candidate.ir --contract interface.json --sat --proof-dir /tmp/miter
```

Omit `--real` for the checked-in relocation-free fixture; `--help` describes the JSON contract and the ELF/raw-ROM selectors. Exit 1 denotes a concrete difference; invalid input or inconclusive verification exits 2. CLI/fixture tests are part of ordinary offline `cargo test --locked --workspace`.

**Verification from `44e3657843`.** Each stage passed `CARGO_NET_OFFLINE=true cargo test --locked --workspace` and `cargo clippy --locked --all-targets -- -D warnings`. Counts (passed/ignored), in order: **591/7**, **591/15**, **617/16**, **626/16**, **656/16**. The only Rust unsafe allowance remains `ir-cranelift/src/lib.rs:211`. Normal dependency edges remain acyclic: the Lean exporter and SAT verifier consume `ir-analysis`, not vice versa. The two Cargo manifest warnings about lint inheritance belong to the sibling SAT workspace.

Final opt-in checks: **12** Lean 4.35.0 tests passed, including all 94 registry identities, abstract-domain theorems, Rust/evaluator crosschecks, and eight certificate controls. The Z3 oracle checked **94** rules and detected its counterexample and infeasibility controls. GBA matched **10,240** randomized sequences and **29** real fixture runs (seed `0xa7d1`); MIPS matched **167** (seed `0x5eed4300`); the CFG-change x86 sweep matched **916** (seed `0x5eed8664`). Native/IR/Unicorn matched 12 loops and four unmapped-read controls; both linked AOT C invocations passed. Fresh mGBA captures verified 12 windows, 162 steps, 81 CPU bus actions, 1,076 DMA actions, two IRQ boundaries and 53 audited inline hits, and independently confirmed the `override-keys=000` counterfactual. These are replay observations, not exhaustive hardware proofs.

```sh
export CARGO_NET_OFFLINE=true
cargo test --locked --workspace
cargo clippy --locked --all-targets -- -D warnings
cargo test --locked -p ir-lean -- --ignored
uv run tools/verify_rules.py
uv run tools/diff_gba.py --egglog --require-real-fixtures
uv run tools/diff_mips.py
uv run tools/diff_x86.py
uv run tools/diff_native.py --aot
uv run tools/diff_mgba.py --real
```

## Witness-grounded simplification, discovery and hardware replay

**Keep the evidence classes separate.** A mask exported at an SSA definition holds for every execution of that definition. An inequality at a successor is local to that path. An O32 stack recovery is conditional on the declared ABI. A transfer seen 100 times in mGBA is still only an observation; it cannot close a residual jump.

### Static deductions

The guarded registry has **94 rewrites**. Ten consume facts for zero shift/rotate counts, AND/OR masks and narrowing/extension round trips. The engine imports actual known-zero/known-one masks; disjoint and out-of-width mask checks are distinct from the caller's obligation that the bits are true. `ValueAnalysis` supplies only definition-block masks, not guesses about pointers or SP alignment. A `bv1` AND used as a branch condition is not an ordering comparison: treating it as one used to discard a reachable arm.

| Linked function | Canonical L1 ops | Unconditional egglog + cleanup | Definition-fact egglog + cleanup |
|---|---:|---:|---:|
| GetSaveValidStatus | 379 | 366 | 366 |
| CalculateChecksum | 47 | 42 | 42 |
| GetCameraCoords | 29 | 29 | 29 |
| mask-mips | 12 | 11 | 11 |
| O32 switch fixture, entry | 184 | 182 | 171 |

These are instructions, not terminators or speedups. The three Emerald functions had **no incremental reduction** from masks under these assumptions. Two separately lifted ARM and Thumb aligned-load cases did lose their ARM7 rotate; the unaligned bus behavior was not changed. The O32 fixture no longer attributes a `−2147479040` field to the scaled selector. The literal is the table base; the selector is not a struct pointer. Genuine negative fields and the three-entry, stride-4 ROM table survive.

Lean 4.35.0 checked all guarded identities and generic mask transfers (including carry propagation), interval/guard restrictions and descending meets. The axiom audit rejects `sorryAx` and non-foundational axioms. The reduction lemmas assume matching extrema; this is **not** a kernel verification of Rust's endpoint search, CFG worklist, egglog engine or extraction. `tools/verify_rules.py` independently checks the executable registry and rejects counterexample and vacuity controls.

The relational analysis tracks ordered/equality facts, intersects at joins and forgets relations on widening or exhausted work. A unit increment transports a strict bound to a non-strict bound only in an ordering in which wrap was ruled out. A displayed bound is at the access, **not an array length**. The Emerald validator still has nine scoped stack webs, and its sector ID can still be `0xff0000ff` on an odd halfword load. The guard on the separate loop counter is not evidence that the ID is below 14.

`ir-sat` consumes the scalar and relational facts, not vice versa. Acyclic entry-to-site projections include predecessor guards, parallel phi bindings and checked immutable table cells. Mutable memory is not implicitly a table; private spill forwarding requires the explicit plain-stack contract. SAT models contribute concrete witnesses only for exact projections under the stated contract. An interrupted query retains its sound outer bound; it is **never** UNSAT. The indirect resolver blocks context and PC together and requires a final UNSAT query before publishing a complete result. On the two three-function Emerald static clusters, returns remained unresolved (four save diagnostics including the external flash routine; three camera/field diagnostics).

For SM64's normalized image `9bef1128717f958171a4afac3ed78ee2bb4e86ce`, the 16-function cap reached 16 functions, 31 top-level shapes, 12 global clusters and 33 diagnostics. With a cap of 32: 25 functions, 85 shapes, 12 clusters and 29 diagnostics. Function `0xffffffff80328730` had three local FPR/FCSR accesses and **zero** floating arithmetic ops. The boot mapping supplies instruction bytes, not a proof of immutable RDRAM or coverage of DMA overlays. O32 effect expressions distinguish wrapping word addition before sign extension from 64-bit addition afterward.

### Live GBA evidence

Standalone C linkage only, using the existing `libmgba.so` (`0.11-9210-134f58970`) and the flags of its actual CMake target. **No mGBA patch**. Capture opened the ROM read-only, with no user save. The Rust importer requires neither the emulator nor the ROM. It checks ordered physical data transactions, instruction states, external DMA/IRQ boundaries and independent final memory snapshots. The claim is parity with this emulator on the captured windows, not a cycle proof against physical silicon.

On Emerald SHA-1 `f3ae088181bf583e55daf962a92bb46f4f1d07b7`, A was pressed on frame numbers `1 mod 30`, released otherwise. The twelve-window hybrid run checked 162 instructions, 81 CPU bus actions, 1,076 DMA actions, two IRQ entries and 53 audited inline RAM hits. Sampled execution reached `Task_NewGameBirchSpeech_Init` at `0x080307b0`, frame 502. L0, canonical PreciseFaults, guarded egglog L1 and the instrumented native run agreed on ordered accesses and exit/CPU/RAM. A **separate, uninstrumented** fast JIT agreed on exit/CPU/RAM and ordered cold fallbacks; its inline accesses do not emit host callbacks.

| Observed hardware action | Guest instruction | Grounded slice (generic-bus may-dependence) |
|---|---|---|
| KEYINPUT, read16 `0x03fe` on menu frame 421 | `ReadKeys`, `0x080005e8` | Forward, 97 sites |
| BG1VOFS, write16 `0` | `CopyBufferedValueToGpuReg`, `0x08001074` | Backward, 18 sites |
| DMA3SAD, write32 `0x02037b14` | `TransferPlttBuffer`, `0x080a19dc` | Backward, 21 sites |
| SOUNDCNT_H, write16 `0xa90e` | `SoundInit`, `0x082e0520` | Backward, 37 sites |

The DMA3 register writes are CPU instructions; the 512 subsequent palette writes are **external DMA**, not 512 invented `WriteMem` sites. Eleven of eleven selected CPU hardware events correlated to a unique surviving memory site. The same `_call_via_r0` transferred to title `0x080aab2c` and menu `0x0802f6b0`; `_call_via_r1` transferred to `Task_HandleMainMenuInput` at `0x0803024c`. These are three independently witnessed function entries, not proved calls or an exhaustive dispatch table. The return into the interior of `RunTasks` (`0x080a9172 → 0x080a9112`) stayed observation-only.

**Live concolic control.** Only the low ten bits of one ordered KEYINPUT reply were symbolic. At Thumb BEQ `0x08000604`, active-low `0x03fe` (A) fell through to `0x08000606`. SAT produced active-high `override-keys=000` (release all; KEYINPUT `0x03ff`), predicting `0x08000630`. An independent boot, identical frame schedule, trigger, starting CPU and RAM, but with that exact keypad override, took `0x08000630` in mGBA. Both captures passed strict replay. This flips the sampled `ReadKeys` branch; it is not a proof about all menu states.

Capture rejects unobservable BIOS HLE operations (e.g. SWI CpuSet), unsupported EEPROM/latch cases and unsupported memory semantics rather than filling gaps. The BIOS `SUBS pc,lr,#4` at `0x00000198` was observable as a synchronous IRQ return; replay of that privileged opcode is outside the present lifter. There is no claim of an OAM CPU-store slice through HLE CpuSet.

### Reading the dossier

`--dossier` emits newline-delimited JSON (`custom-ir.dossier.v1`), with a new header for each address space/module. The header carries the image, decode limits, ABI, memory/frame contracts and analyzed IR layer. Window sites, canonical discovery sites and optimized witness sites are not interchangeable. Fields can have an IR witness but no guest PC. Structural shapes are not alias identities. Rows with bounded displays report omissions; `not_projected`, `partial`, and `complete` SAT samples are different results.

The eight hardware inputs in the command below produced **13 functions, 31 edges, 35 shapes and 37 diagnostics**. Of 29 scalar samples, 13 completed, two used their query budget and 14 were not projected. None tightened the pre-existing scalar bounds in that sample. The offline correlated-return test does tighten `bv8 [0,255]` to `[0,0]` with witness `0`. No caller needs a solver to read the generated records.

Selected JSON projections from the hardware and O32 fixture dossiers, respectively:

```jsonl
{"source":{"context":1,"pc":"0x82e70d4"},"target":{"context":1,"pc":"0x803024c"},"transfer":"observed_function_entry","certainty":"observed","residual_exhaustive":null}
{"kind":"stack_web","function":{"context":0,"pc":"0xffffffff80001000"},"web_id":1,"offset":-16,"width_bits":32,"live_blocks":[10,12,13,14,15,17],"write":{"pcs":[{"context":0,"pc":"0xffffffff80001020"}],"site":{"block":10,"inst":2,"kind":"inst"}}}
```

In the O32 dossier, the other web at the same offset has its store at `0xffffffff80001010`. `Shape#1` has read-only fields at `+0:bv32`, `+4:bv16`, `+6:bv8` and a write-only `+8:bv32`. The switch dispatch is reported as an immutable-ROM/interval projection, not as SAT or trace evidence. In the 32-cap SM64 dossier the boot entry has 98 canonical and unconditional ops versus 86 guided ops.

**Verification from `aaf27191a8`.** The six offline workspace runs passed **487, 506, 535, 553, 564 and 583** tests, respectively (seven opt-in tests ignored in each). `cargo clippy --locked --all-targets -- -D warnings` passed at every stage. All three opt-in Lean kernel tests passed; the independent Z3 oracle accepted 94 rules and rejected the negative controls. The final fact-guided GBA sweep matched **10,240 randomized sequences and 29 real fixture runs** (seed `0xa7d1`); MIPS64 big-endian matched **167** (seed `0x5eed4300`). The native oracle matched 12 loops and four unmapped-read controls across ARM, Thumb, x86 and MIPS; both AOT C invocations passed. The Thumb and O32 fixture CLI dossiers compared byte-for-byte equal across separate executions. The only Rust `allow(unsafe_code)` remains the existing Cranelift invocation boundary.

### Reproduce the measurements

```sh
export CARGO_NET_OFFLINE=true
cargo test --locked --workspace
cargo clippy --locked --all-targets -- -D warnings
cargo test --locked -p ir-lean -- --ignored
uv run tools/verify_rules.py
uv run tools/diff_gba.py --egglog --require-real-fixtures
uv run tools/diff_mips.py
uv run tools/diff_native.py --aot
cargo test --locked -p ir-analysis --test compiled mask_mips -- --nocapture

# Independent boots and strict replay. Use a fresh directory; nothing is overwritten.
traces=$(mktemp -d)
uv run tools/diff_mgba.py --real --output-dir "$traces"
cargo run --release --locked -p emerald-save --example solve_mgba -- \
  "$traces/menu-keys.trace" "$traces/menu-keys-counterfactual.trace"

# Compact machine-readable dossiers; no guest bytes distributed.
cargo run --release --locked -p emerald-save --example inspect_module -- --dossier --fixture thumb
cargo run --release --locked -p emerald-save --example inspect_module -- --dossier --real
cargo run --release --locked -p emerald-save --example inspect_module -- --dossier --hardware \
  ../Github/pokeemerald "$traces"/{sound-init,title-keys,title-callback,title-ppu,palette-dma,menu-keys,menu-callback,menu-task}.trace
cargo run --release --locked -p arch-mips --example inspect_n64 -- --dossier --fixture
for n in 16 32; do
  cargo run --release --locked -p arch-mips --example inspect_n64 -- \
    --dossier --rom '/home/dennis/Desktop/Super Mario 64 (USA).n64' --max-functions "$n"
done
```

For a different capture, `python3 tools/capture_mgba.py --help` describes the ROM, CMake build directory, frame/PC/step bounds, key ranges and at-trigger override. Only capture needs `libmgba`; capture and the opt-in AOT C harness need a host C compiler. The offline workspace uses Cargo's cached Rust dependencies and the supplied `../sat_solver` source, but no guest compiler, ROM, dynamic emulator library, Python, Unicorn, Lean or Z3.

## Handoff: choosing the right boundary

- **Memory.** `canonicalize` and `optimize` use `MemoryContract::Normal`: the address, width, value and order of each ordinary memory access are observable, but CPU registers are not inspected or replaced by RAM. Choose `canonicalize_with_contract` / `optimize_with_contract` with `PreciseFaults` when a fault handler inspects the register bank. It commits dirty registers before each access without discarding still-valid reads. Devices, explicit traps, barriers, and calls remain observation/clobber boundaries under both contracts. Use `ir_core::smt::equivalence_with_contract` with the same contract; a proof under Normal is not a precise-fault proof.
- **GBA replay.** Execute ARM7TDMI L0 with `arch_gba::bus::GbaBus` around the physical host. The IR presents a CPU-width request at the original effective address. The adapter aligns normal bus accesses and implements the 8-bit save window and its mirror. The CPU still performs load rotation, signed extension and multiply carry in IR. A host that needs MMIO to change registers must expose that as a device or trap boundary; arbitrary register changes behind ordinary memory are outside both contracts.
- **Analysis.** Direct callees are processed before callers; mutually recursive functions share an SCC region. External call sites instantiate interface constraints and relevant witnesses, not copies of SSA bodies. Modular displacement facts participate in solving and variance. In a cyclic displacement graph, widening keeps boundary evidence rather than claiming infinitely many distinct fields. A generic variable rotate is not a pointer copy: the recognized special case is the little-endian word-load idiom with the very same effective address.
- **FP faults and values.** `nan=first_negative` preserves input NaN payloads while using a negative default NaN for invalid operations with no NaN input. Scalar SSE uses it for infinities and NaNs. A synchronous FP fault sends one `Event::Trap` before either result is bound; an accepting handler gets `Exit::Trap(reason)`, not a fabricated FP result. Rejection by the host is still an error. For text, e.g. `trap[fp_rounding_mode]` and `barrier[fence]`, named reasons are distinct from numeric architecture codes.
- **Address identity.** Select an architecture/address space before indexing by `(ContextId, Pc)`; ARM state and x86 long mode may both have context `0`. `Lifted::direct_call` comes from the original decode. `cfg::link_with_provenance` preserves bundles for surviving L0 sites, including rewritten branches; it does not invent provenance for synthetic operations. Large mnemonic-IR immediates use hexadecimal, e.g. `0x08000006:bv32`.

The handoff integration passed 201 Rust tests with the two optional Z3 CLI tests also run separately, and Clippy with warnings denied. The 15 translation cases include a deliberate missing precise-fault snapshot and a stale post-call register; Z3 found both counterexamples. A fresh differential smoke run matched 64 randomized GBA sequences plus all 29 real fixture executions, and 132 x86 sequences. On the checkout's `GetBackgroundEventAtPosition` (`0x0809d11c`) the analysis reported a word pointer load at `r0+4` and five word stack slots from `SP−20` through `SP−4`, with no byte-sized shadow slots.

Post-review regressions cover a caller and callee reading the same field through an unchanged register, and two loop backedges that share their first induction step. Exact register versions preserve the former; the latter widens on actual path recurrence rather than shortest-path rank. The follow-up passed all 51 analysis tests. Field enumeration is bounded: an acyclic graph can itself have exponentially many displacements, so exceeding the projection budget returns an error rather than publishing a partial sketch.

The 62-node loop that exhausted the budget at `ae38d6445f` is now a regression test. Its 20 copy diamonds and one `+4` return produce exactly the byte fields at `+0` and `+4`. The solver reuses a completed projection across branches while the ancestors that limited it are still active. A separate two-arm test checks the converse: once a blocking ancestor leaves, the other arm can expose a previously unreachable `+12` field. The projection budget is unchanged.

The regression also covers bidirectional copy diamonds before and after a choice of `+4` or `+8` at the same recurrence point. When all internal affine edges leave one node in projection order, the solver can visit the copy region without tracking ancestors: a second shift must revisit that node. Multi-source cycles retain path-sensitive widening and can still require distinct traversal contexts. Their blocker bookkeeping merges sets at frame exit rather than rescanning the active stack on every backedge.

## Read-only memory views

`ir_passes::fold_readonly_memory(&l1, &[(base, bytes)])` specializes uses of read results, **not the callbacks**. L0, default L1, precise faults and ordered traces are unchanged. Each matching range must be a true immutable byte image on the chosen bus; do not include MMIO, cartridge GPIO, EEPROM or save windows. Only constant, naturally aligned accesses satisfying the IR alignment and wholly contained in one slice qualify. Unaligned ARM7 rotations remain the bus and CPU's responsibility. L2's `constant_accesses` reports exact addresses and typed payloads per site, not a guessed alias class for equal constants.

On this pokeemerald `GetCameraCoords`, folding changed 25 SSA values to 22 and 1 constant memory site to 2. The newly visible load of `0x03005d8c` yields a pointer with unsigned 16-bit fields at `+0` and `+2`. `uv run tools/diff_gba.py --fold-readonly --require-real-fixtures --cases 0` checks the full trace; it observed 11 executed literal replacements across `CalcCRC16` cases and one in `GetCameraCoords`.

## Measured rewrite expansion

`cargo run --locked -p ir-passes --example rewrite_corpus` measures the three compiled C fixtures and, when available, five named functions from the unstripped Emerald ELF. Use `--case NAME --dump` to inspect optimized IR and all per-rule egglog match counts, including zeros. ARM mapping symbols exclude inline data from the code. Counts exclude terminators; depth follows pure SSA operands, stopping at constants, events and block/function parameters. ROM folding is off.

The corpus meter rejects recognized direct calls and symbols with unlinked code windows: it does not publish an intraprocedural prefix as a whole-function measurement. All eight functions below linked completely.

| Function | Canonical L1 ops | 80-rule ops | 84-rule ops | Max depth: canonical / 80 / 84 |
|---|---:|---:|---:|---|
| recover (ARM) | 39 | 39 | 39 | 5 / 5 / 5 |
| recover (Thumb) | 46 | 46 | 46 | 6 / 6 / 6 |
| recover (x86-64) | 202 | 200 | 188 | 14 / 14 / 14 |
| GetBackgroundEventAtPosition | 102 | 102 | 98 | 9 / 9 / 9 |
| GetCameraCoords | 32 | 32 | 32 | 8 / 8 / 8 |
| CalcCRC16 | 81 | 77 | 71 | 4 / 4 / 3 |
| CalcCRC16WithTable | 73 | 70 | 66 | 10 / 9 / 9 |
| CountTrailingZeroBits | 36 | 34 | 33 | 5 / 5 / 4 |

Across these functions, optimized IR fell from 600 to 573 operations. The x86 fixture contains 12 tests of whether sign-extending a truncated word recovers its original value. `signed-narrow-fits` replaces these with a biased unsigned range check. The other new rules collapse equal-distance shift pairs to a mask (11 matches) and prove shifted-out sign or slice bits zero (4 and 2 matches). Total engine matches rose from 263 to 338; matches are not instructions saved. The existing 128-op region limit, six-round limit and 8,192-tuple stopping threshold are unchanged. No general associative expansion or concat splitting was added. These are static IR measurements, not native execution speedups.

## x86 canonical-address specialization

`X86` remains the lossless lifter, including the distinction between stack-segment and general-protection faults. Use `arch_x86::assume_canonical_memory()` on a **separate** lift when all bytes of each data access are known canonical. This does not imply the address loaded by RET is a valid instruction address. Use `assume_canonical_memory_and_control_targets()` only when that second guarantee also holds. A host that needs to observe noncanonical-address exceptions, including the register snapshot before a fault, must use the checked lift.

Compare the two views with `cargo run --locked -p ir-passes --example rewrite_corpus -- --case recover-x86 --dump`, with and without `--assume-canonical-addresses`. Both report the original L0 count.
Checked L1: 200 canonical ops → 186 optimized, 25 blocks. Under both assumptions: 44 → **43 ops in one block**, versus 188 optimized ops at `aac3892`. All nine windows link through RET; both versions pass the same field-type, spill, and return-slot assertions. The last arithmetic flags remain observable on return. Low reads bypass unused sign/zero-extension bits even across a memory event; the event stays put.

On the checked path, `simplify` moves total-pure dependency chains into their sole consuming trap block. Hot uses, distinct trap consumers, and edge arguments pin their definitions. `uv run tools/verify_equiv.py` found no counterexample to the sunk chain and found one when a hot return was incorrectly replaced.


## Pure-Rust SAT

`ir-sat` links the Rust `sat-cdcl` and `sat-types` libraries from the sibling `../sat_solver` checkout (tested revision `bbc576a`). They are build-time source dependencies, not subprocesses. Cargo's lockfile does not pin the contents of path dependencies. `cargo test --locked -p ir-sat` requires neither Z3 nor Python.

The bit-level representation uses little-endian bit vectors, complemented AIG edges, and one shared node per distinct AND. Each AND emits three Tseitin clauses. `Aig::encode` retains clauses for incremental assumption queries; `SatSolver` isolates the CDCL API. Only UNSAT proves a fixed-width identity; `Unknown` is an error, not success.

The rule validator instantiates the actual 84-rule registry, checks the match guard and RHS domain, and reports concrete inputs for a false identity. `equiv::equivalence_with_contract` compares acyclic exits, registers and ordered host observations; responses are fresh at each dynamic ordinal. Cycles and FP are errors, not proofs. `concolic::Concolic` instead follows concrete loops, shadows selected RAM bytes and inputs, and re-executes generated witnesses. Symbolic addresses are constrained to their observed values; RAM must be ordinary and nonaliasing. Uncovered branch and indirect-target search is bounded. An imported trace is evidence for its original input and must not be used as a host for a changed path.

## Native execution

`ir_cranelift::Native::compile(&l1)?.start(&args)?.run(&mut host, block_budget)` executes verified IR on the compiling CPU. Guest indirect transfers are **guest addresses**, not callable host pointers. `Exit::Call` suspends after sampling the continuation arguments; resume by calling `run` on the same machine after the callee. A budget counts entered blocks, not interpreter steps.

`compile_object` exports the four-argument `ir_entry` for a native C caller. `compile_object_with` keeps that ABI for zero windows; a positive `fast_regions` count adds a fifth argument pointing to that many immutable C descriptors (see its rustdoc). Objects contain no backing-buffer addresses. Fuel is carried across internal edges and is visible in `cells[0]` at callbacks and exits; AOT callbacks may update it.

`Native::compile_with` supports up to four flat memory windows per invocation. Use `run_fast` with a `FastMemoryEnv` exposing ordinary, callback-free bytes (`&[Cell<u8>]` for writable memory, `&[u8]` for ROM). A hit checks bounds, permission and guest alignment. `NaturalOnly` sends unaligned accesses to the bus even if the IR permits them. Unmapped, unsupported and device accesses still use `ir_eval::execute_op`; never advertise MMIO or a watched range as flat RAM. Plain `run` disables all windows even on a fast compilation, preserving complete `Recorder`/`Replay` traces. Guest addresses and transfer targets are never treated as native pointers.

`uv run tools/diff_native.py --aot` matched nine ARM, Thumb and x86 loop runs against Unicorn (1, 3 and 7 iterations per ISA), including a scalar SSE rounding tie. The native/evaluator comparison includes ordered host replies at both raw and optimized levels; Unicorn checks the guest-visible state and data accesses, not IR register callbacks. The C harness links and executes both `ir_entry` ABIs, including a fast read/write, a cold miss, and callback changes to fuel. Rust tests check exact exhaustion at loop and resume boundaries and compare memory hits, misses and errors against the evaluator.

## Emerald save-sector showcase

```sh
cargo test --locked -p emerald-save
cargo run --release --locked -p emerald-save -- --real --iterations 200
uv run tools/diff_save.py --real
```

Without `--real`, the binary and the Unicorn oracle use an offline Thumb fixture. `--checkout DIR` selects a specific unstripped ELF and its matching ROM. Missing images skip the opt-in case; an unrecognized or mismatched build is not replaced with the fixture.

The real entry is the first-slot predicate in `GetSaveValidStatus`, immediately **after** `ReadFlashSector`. The caller supplies one staged 4 KiB sector and the sector-location table. Execution includes the actual BL to `CalculateChecksum`, its stack-based return, both conditional rejects, and the update of the accepted-sector bitmask. This establishes acceptance of one sector, not the validity of an entire 14-sector slot. RAM and the counter are not inferred from the ROM; actual literal loads remain observable even after folding.

In the tested build, Thumb `CalculateChecksum` is at `0x08153164`, the sector path is `[0x08152eee, 0x08152f34)`, and `gReadWriteSector` is at `0x03006204`. Five ROM literal substitutions leave 156 optimized operations across 13 blocks including the checksum callee. The separate checksum has 42 operations and 7 blocks.

| Sector offset | Load | Retypd payload evidence | Source layout label |
|---|---:|---|---|
| `+0xff4` | 16 bits | weak unsigned extension; loaded before and after the call | ID |
| `+0xff6` | 16 bits | weak unsigned extension, equality comparison | checksum |
| `+0xff8` | 32 bits | unclassified bits, compared to `0x08012025`; **not** a pointer | signature word |
| `+0xffc` | 32 bits | no strong scalar classification | counter |

These are loads through the sector-pointer cell, not projected fields from unrelated loads. `CalculateChecksum` has 32-bit stack slots at entry SP−8 and SP−4 (one write and read each); the isolated validator path has none. L2 inferred a pointer in `r0` and an integer in `r1` at checksum entry.

The old signature `Pointer` tag was a solver bug, not an ARM interpretation of `0x08012025`. `ldr r1,[r0]` at `0x08152ef4` produces the signature (`bb0.i7`, `%14`); its bus rotation produces `%17`. `cmp` at `0x08152ef8` tests the word, and the signature-reject exit leaves it in `r1`. The checksum-reject exit instead leaves the sector pointer (`%83`, reloaded at `0x08152f14`) in `r1`. Both flow to the same possible ABI output. The genuine halfword demand at `0x08152f1a` (`bb3.i9`, sector `+0xff6`) traveled **as a possible field shape** through that shared output to `%17` and `%14`. `record_field` then stamped `Pointer` on nodes with no pointer demand. The fix separates shape inheritance from directional scalar evidence. No address, register or field-offset exception; no need to discard the actual sector pointer's dereference evidence.

**Release timings on the real ROM.** At `498ec2aa91`, 20 checksum runs took 6.107793 ms in the interpreter and 1.459254 ms in callback-only Cranelift (4.19×). The following are execution totals for **200 runs per backend** with the updated code. Each timed fast invocation includes window setup and validation, but excludes compilation, machine initialization, RAM cloning, trace recording and the final state comparison.

| Guest workload | Interpreter | Cranelift callbacks | Cranelift fast RAM | Fast vs. callbacks | Fast vs. interpreter |
|---|---:|---:|---:|---:|---:|
| 4 KiB `CalculateChecksum` | 53.230189 ms | 11.802284 ms | 0.312844 ms | 37.73× | 170.15× |
| Accepted sector predicate (3,968 data bytes) | 58.011159 ms | 12.018772 ms | 0.443415 ms | 27.11× | 130.83× |

Both current native columns use register-carried fuel; their ratio measures enabling the three memory windows, not a separate fuel-only speedup. EWRAM and IWRAM are writable, ROM is read-only, and all require natural alignment for inline accesses. Checksum returned `0xfdff`. Fast execution agreed with L0 and the evaluator on final registers, RAM and exit for checksum, acceptance and rejection. The separate callback-only run strictly replayed 1,045 checksum events and 1,030 accepted-predicate events.

**SAT synthesis:** starting with zero signature/checksum and a nonzero data byte, 64 input bits were symbolic (two payload bytes plus the two footer fields). Three concrete runs and prefix solves took **4.89 ms** together and covered 8/10 branch outcomes. One witness had signature `0x08012025`, checksum `0x8000` over the 3,968 data bytes, and payload bytes `a5 7f` at `+4`. L0, optimized evaluator, Cranelift and Unicorn accepted ID 1 (`r6=2`, `r8=7`); each one-bit footer corruption was rejected. The complete 4 KiB benchmark and the shorter in-format data checksum are different operations.

After the native memory and fuel changes, `cargo test --locked --workspace` passed 310 tests (5 optional Lean/Z3 tests ignored). `cargo clippy --locked --all-targets -- -D warnings`, `uv run tools/diff_save.py --real`, and `uv run tools/diff_native.py --aot` passed. Cargo separately warns that two external solver manifests do not inherit their own workspace lints.

## L2 module inspection

```sh
cargo run --locked -p emerald-save --example inspect_module -- --fixture
cargo run --locked -p emerald-save --example inspect_module -- --real
cargo test --locked -p emerald-save --test inspection_fixture
crates/ir-analysis/tests/fixtures/inspect-regenerate.sh --disassemble
```

`--fixture arm|thumb|x86` selects a single guest architecture. The checked-in images contain compiler-generated code and a short assembly leaf to force the same spill location to hold a pointer and a signed word. The six-way computed branch uses a table of code destinations, not a table of return values. On each ISA, the test follows all six targets, checks both lifetimes against instruction provenance, checks stride-8 records and checks word/halfword overlap in a shared global across functions. No compiler is needed to run it.

`--real [CHECKOUT]` uses the full function symbols and ELF ARM/Thumb/data mapping ranges, checks the ROM against the ELF, and excludes the Game Pak header/GPIO area from read-only folding. The save root discovered `ReadFlashSector` and `CalculateChecksum`, each called twice. `ReadFlash` is an explicit external; the three machine returns remain indirect. The second module has three roots: the camera get/set pair and `GetBackgroundEventAtPosition`. The caller supplies code permissions; the driver does not scan arbitrary ROM as instructions.

**Compiled ARM fixture, selected output lines.** Thumb also has two webs at SP−4; SysV x86-64 has a pointer web and an `s64` web at SP−8. The flags field is `bits16`, not `u16`: its load alone is not strong unsigned evidence.

```text
SP-0x4 bv32 web#0: ptr -> Shape#0; R1 W1; live b0
SP-0x4 bv32 web#1: s32; R1 W1; live b0
n46 (ptr -> Shape#2) +8*%134 (2 accesses): R +0x0 bv32 (s32) index bounds unknown at scan_entries: 0x800003c/ctx0, R +0x4 bv16 (bits16) index bounds unknown at scan_entries: 0x8000040/ctx0
0x800014c +4*%0 (1 accesses): R +0x0 bv32 (bits32) index [0..5] at dispatch: 0x80000b0/ctx0
```

**Real save module.** Six loads of the pointer cell at `0x03006204` contribute to one target layout. A callee-saved register holding the *address of the cell* is not a guarantee that its *contents* stay unchanged. These are witnesses from distinct loads:

```text
+0xff4 bv16 R4: bits16 at GetSaveValidStatus: 0x8152f02/ctx1, bits16 at GetSaveValidStatus: 0x8152f2e/ctx1, bits16 at GetSaveValidStatus: 0x8152f9e/ctx1, bits16 at GetSaveValidStatus: 0x8152fca/ctx1
+0xff6 bv16 R2: bits16 at GetSaveValidStatus: 0x8152f1a/ctx1, bits16 at GetSaveValidStatus: 0x8152fb6/ctx1
+0xff8 bv32 R2: bits32 at GetSaveValidStatus: 0x8152ef4/ctx1, bits32 at GetSaveValidStatus: 0x8152f90/ctx1
+0xffc bv32 R2: u32 at GetSaveValidStatus: 0x8152f24/ctx1, u32 at GetSaveValidStatus: 0x8152fc0/ctx1
```

At `a8fd1e851d` the full validator, unlike the predicate slice, used the counter in an unsigned comparison. It had nine coarse stack slots; the checksum leaf had two scoped word webs. Selected effect and slice output from that baseline:

```text
register-relative (1): entry r0+0x0+4*i (index bounds unknown) bv32 @bv32
WriteReg r6 at GetSaveValidStatus@0x8152ec8/ctx1 (IR b15:19): 151/444 IR ops (141 instructions + 10 terminators), 10/65 blocks
```

**Real camera/field module.** The camera routines share two observed halfword fields through a mutable pointer cell; neither field is forced signed or unsigned. `GetBackgroundEventAtPosition` separately uses a 12-byte record stride.

```text
[0x3005d8c] bv32 R2: ptr -> Shape#0 at SetCameraCoords: 0x8088b72/ctx1, ptr -> Shape#4 at GetCameraCoords: 0x8088b82/ctx1
  +0x0 bv16 R1: bits16 at GetCameraCoords: 0x8088b84/ctx1
  +0x0 bv16 W1: bits16 at SetCameraCoords: 0x8088b74/ctx1
  +0x2 bv16 R1: bits16 at GetCameraCoords: 0x8088b88/ctx1
  +0x2 bv16 W1: bits16 at SetCameraCoords: 0x8088b76/ctx1
n85 (ptr -> Shape#11) +12*%380 (3 accesses): R +0x0 bv16 (bits16) index [0..255] at GetBackgroundEventAtPosition: 0x809d13e/ctx1, R +0x2 bv16 (bits16) index [0..255] at GetBackgroundEventAtPosition: 0x809d144/ctx1, R +0x4 bv8 (bits8) index [0..255] at GetBackgroundEventAtPosition: 0x809d14a/ctx1
```

The baseline had 16 structural shapes for the save module, not 16 source structs. Some include checksum-loop projections alongside local fields. No RAM contents, field names, or external flash effects were assumed.

Workspace tests at the five milestones: **318, 343, 354, 386, 392 passed**; five optional Lean/Z3 tests ignored each time. Workspace Clippy passed after each milestone. The final example's two ROM-boundary tests also passed when run explicitly. `uv run tools/diff_save.py --real` matched checksum `0xfdff` on 4 KiB, accepted the SAT sector and rejected both one-bit footer corruptions in Unicorn.

**Reading the results.** Type demands propagate toward inputs and productions toward outputs. A plain zero-extension is weak evidence, not proof of unsigned use. Each claim retains up to four original sites. Guest addresses come from mapped sites only; promoted register writes and rewritten arithmetic can legitimately have only an IR location. Slices report may-dependence on a *successful occurrence* of the selected operation, not trace-equivalence or termination.

The bounded value analysis handles bitvectors through 64 bits; wider values are unknown. Array bounds describe the index at a load, **not** an array declaration or a proven number of iterations. The original exit-block-only SAT resolver used for these historical measurements has been replaced by the path-sensitive resolver in `ir-sat`; `ir-analysis` itself has no SAT dependency.

### ABI-private frames, narrowing and interior views

Measured with the `--real` command above, against the same full `GetSaveValidStatus` and callees:

| Metric | `a8fd1e851d` | After polish |
|---|---:|---:|
| Validator scoped webs / coarse slots | 0 / 9 | 9 / 0 |
| Stride-8 sector-table index (inclusive) | 0..4278190335 | 0..4278190335 |
| Save-module top-level shapes | 16 | 11 |

The index bound is **attainable**, not widening noise. The `ldrh` at `0x08152f02` (also `0x08152f9e`) takes the unvalidated ID from sector `+0xff4`. For an odd effective address and bus halfword `0xffff`, the ARM7 rotates the zero-extended word by 8, yielding `0xff0000ff`. `lsls #3` computes a wrapped byte offset `0xf80007f8`; the following `ldrh` indexes the caller's table. The later comparison to 13 guards the **loop counter**, not the loaded ID. Two budgeted descending passes can recover actual loop guards without manufacturing an ID check.

`AbiPrivateLocals` assumes ABI-conforming calls and no alias from unrelated stores to unescaped local storage. Use `StrictFlatMemory` for arbitrary code/hosts. At validator `b15:19` the generic-bus `r6` slice is still 151/444 operations; under the explicit plain-RAM/private-frame contract it is 145/444. Interior views affect presentation only: translated fields must exist on the unique root, with compatible directions and payloads. Ambiguous roots remain distinct.

## VR4300 big-endian instruction bundles

`arch-mips` lifts one word or a branch and its delay word. Predicates/targets are captured before the slot; links contain PC+8 before the slot runs. Likely branches skip the slot on the untaken edge. Each operation/terminator cites the originating four guest bytes. A nested transfer traps if its slot executes. The architectural trap boundary exposes the fault and registers; it does not simulate CP0 exception-vector entry, EPC/BD, a TLB or the N64 memory controller.

Word-result instructions sign-extend into 64-bit registers. Exceptional division supplies HI and LO through explicit `ReadInput` choices. Word merge accesses describe active big-endian byte lanes in one request, including three-byte transfers; no read-modify-write is invented for stores. Partial `LWR` preserves the old high half; full `LWR` sign-extends. O32 word pointer arithmetic is analyzed separately from native 64-bit addition, and the 16-byte outgoing argument home area is not private at calls.

`uv run tools/diff_mips.py` matched **167** sequences (`seed=0x5eed4300`) across Unicorn 2.1.4 MIPS64 big-endian, L0, canonical L1 and egglog L1. The oracle checks GPRs, HI/LO, PC, RAM and bundle order. Aligned scalar memory events are compared directly; lane operations compare register/byte effects, and delay-slot memory cases use boundary RAM snapshots because Unicorn memory hooks can change its delay-slot execution. Unicorn is not the oracle for arbitrary-upper-half partial `LWR`. Rust SAT and optional Z3 both accepted optimized branch-likely semantics and rejected a lost-annulment control.

**COP1 and native code.** Context 0 assumes CU1 enabled and FR=0 (even/odd pairs); context 1 has FR=1 (independent 64-bit FPRs). [NEC's VR4300 manual](https://static.wikitide.net/n64wiki/5/55/VR4300-Users-Manual.pdf) and [N64 hardware tests](https://github.com/lemmy-64/n64-systemtest/tree/196f5421173220eb2f63a7a99c64795dc0ea0698/src/tests/cop1) inform the FCSR masks, exception causes, NaN conventions, conversion limits and upper-word behavior. Transfer/MOV instructions do not interpret a subnormal bit pattern as arithmetic. Arithmetic distinguishes a catchable subnormal exception from the supported FS flush mode; directed flush can produce the signed minimum normal rather than zero. Unsupported mode/register combinations trap.

`cargo test --locked -p ir-cranelift --test mips_fp --test mips_ram` exercises FP values, flags and fault boundaries, plus a big-endian loop with dirty fast-window data read by cold callbacks and vice versa. `uv run tools/diff_native.py --aot` matched MIPS loops of 1, 3 and 7 iterations and the unmapped-load PC/state; both linked C ABI harnesses passed. `cargo run --locked -p ir-passes --example rewrite_corpus -- --case mask-mips` measured **28 → 12 → 11** ops (L0 → canonical → egglog); peak pure DAG depth **3 → 4 → 3**. The existing `narrow-shift-mask` rule matched once. No rewrite rules changed.

### MIPS module and N64 ROM inspection

```sh
cargo run --offline --locked -p arch-mips --example inspect_n64 -- --fixture
cargo test --offline --locked -p arch-mips --test inspection_exec --test inspection --test rom_image
cargo run --offline --locked -p arch-mips --example inspect_n64 -- --rom "$ROM" --max-functions 16
```

The offline fixture makes a real JAL, passes `&record->half` in its delay slot, calls a helper that reads a word, halfword and byte, then loops and dispatches through three big-endian table entries using `JR`. Slots for `$s0` and `$ra` are separate from the selector and helper result which reuse `SP−16`. The switch was not resolved by assuming every word is code: a branch on a widened Boolean refines the selector, bounded address projection enumerates the cells, and all target bytes must be available. Removing a cell leaves a residual indirect transfer.

Selected fixture output:

```text
0xffffffff80001000: 34 L1 blocks; callees [0xffffffff80001100]
    0xffffffff80001200+0 bv32 stride +4 index [0..2]
    entry $a0+20 bv32 stride +8 index [0..2]
  Stack: 4 scoped webs, 0 coarse slots
    SP-16 bv32 web#0: bits32; W1 R1 in 3 blocks
    SP-16 bv32 web#1: bits32; W1 R1 in 6 blocks
Shape#1 {
  +0 bv32 R: bits32
  +4 bv16 R: bits16
  +6 bv8 R: bits8
  +8 bv32 W: bits32
}
```

Only the two returns remain unresolved. The fixture's five selectors (`0, 1, 2, 3, −1`) produce `117, 127, −107, 97, 97`. L0, whole-function canonical and egglog L1, callback Cranelift and fast-RAM Cranelift agree on return, register state and final RAM. The zero-window JIT matches the evaluator's ordered callbacks; the fast JIT bypasses precisely the RAM callbacks. SAT proved the acyclic switch guard equivalent after optimization and produced selector `2` for a deliberately broken bound. This is not a SAT proof of the whole loop.

**Real ROM (local input, not distributed).** The file named `Super Mario 64 (USA).n64` has **v64** byte order by its header. After normalization: SHA-1 `9bef1128717f958171a4afac3ed78ee2bb4e86ce`, cart ID `SM`, region `0x45`, CRC1/CRC2 `635a2bff`/`8b022326` (header values, not recomputed). The first MiB starting at ROM offset `0x1000` was mapped for instruction fetch at the sign-extended header entry. `--entry` changes the analysis root, not that mapping.

```text
Call graph: 16 discovered functions
0xffffffff80246000: 22 L1 blocks; callees [0xffffffff802461cc, 0xffffffff80246338, 0xffffffff80322df0, 0xffffffff803237d0]
0xffffffff80322df0: 77 L1 blocks; callees [0xffffffff803274d0, 0xffffffff803274f0, 0xffffffff80327c80, 0xffffffff80327d10, 0xffffffff80327d58, 0xffffffff80327d68]
  Stack: 3 scoped webs, 1 coarse slots
    SP-20 bv32 web#0: bits32; W1 R1 in 46 blocks
Global observations: 12 clusters, 0 pointer cells
Discovery diagnostics: 33 (returns remain indirect)
```

The real run hit the 16-function bound. It reported unsupported instructions, indirect returns and unknown callee effects. Its 31 top-level shapes are observations, not identified game structs. At `aaf27191a8` the fixture also projected an absolute table address as a negative field on the index; `5779774a46` removed that projection without discarding the three-word table or legitimate negative displacements. The ROM driver does not assume runtime RDRAM is immutable or discover DMA-loaded overlays, compressed segments, RSP code or OS exception handlers. O32 private-stack results are conditional on the ABI isolation contract, not evidence that every external function was analyzed.

Workspace verification after each of these four commits: **411, 442, 463, 475** tests passed, respectively, and Clippy passed with warnings denied. The optional MIPS Z3 control ran separately; the ordinary workspace tests require neither Z3 nor Unicorn, an assembler, nor a ROM.

## Phase 7: interfaces and limits

- **Lean 4.** `ir_lean::export` verifies an IR function and emits its algebraic syntax as Lean data, with exact-width `BitVec` constants. Function names are data, not generated identifiers. Source spans and provenance remain side tables. `ir_lean::rules::proved_registry` emits proofs of every executable egglog rewrite. `IRRewrite.all_valid` contains one theorem per registry entry, quantified over all legal widths and inputs and subject to the actual match guards; it also proves any additional RHS width requirements. The opt-in kernel check audits its axioms. No Python, Z3, mathlib, or external SAT solver is required. This proves the translated word identities, not the Rust-to-Lean translator, e-graph implementation, extraction, or whole-pass soundness.
- **Execution backends.** `ir_eval::execute_op` executes one verified operation on concrete operands, appends the ordered results, and calls the same host and softfloat implementation as the interpreter. `ControlFlow::Break(reason)` means the host already received the synchronous trap; do not bind a result or deliver the trap again. This is a Rust reference fallback, not a C ABI, native-code emitter, or host-float fast path.
- **Concrete traces.** `ir_eval::trace::Recorder` observes actual host replies, including errors, without calling the host twice. `Replay` accepts an iterator of typed `Record`s. It rejects different requests and early EOF; call `finish()` to reject unread records and compare the machine's `Exit` separately. Choose the same IR level, initial arguments and side of the bus adapter. `Machine::step_with_branch` reports the concrete condition operand, selected edge and source `Site`, including branches whose two edges target the same block. It does not infer a symbolic path, inject interrupts, model DMA timing, or parse a vendor-specific emulator file.

The public borrowed `Event` remains an enum (variant imports work); `trace::Request` owns payloads only when retaining a record. The interpreter binds host read results directly, without allocating a scratch buffer for event-only code. Phase 7 verification included 174 affected-package Rust tests, Clippy with warnings denied, both opt-in Lean tests on Lean 4.35.0, and all four full Unicorn sweep modes described below.

```sh
cargo run --quiet -p ir-lean --example export < function.ir > Function.lean
cargo run --quiet -p ir-lean --example export -- --rules > Rewrites.lean
cargo run --quiet -p ir-lean --example export -- --proofs > Certified.lean
cargo test --locked -p ir-lean --test rules -- --ignored   # check all rewrites with Lean
cargo test --locked -p ir-lean -- --ignored   # opt-in: Lean 4
```

The tests run `lean` from `PATH`. With elan, `crates/ir-lean/lean-toolchain` selects the default; set `ELAN_TOOLCHAIN` to override it. Set `LEAN_BIN` to use a specific Lean executable directly, without requiring elan.

## Hardening round (from `73051a59c4`)

| Commit | Milestone | Offline passed / ignored |
|---|---|---:|
| `1efb806ebb` | Audit fixes and defensive bounds (below) | 822 / 22 |
| `4522ab7` | Five-oracle differential IR fuzzer (`ir-fuzz`) | 823 / 23 |
| `f9424f2` | `ir-analysis` split into `ir-analysis` / `ir-index` / `ir-report`; `smoke_ir` removed | 826 / 23 |
| `5198360` | One `custom-ir` binary (`ir-cli`); `--checkout` / `POKEEMERALD_DIR` | 841 / 23 |
| `4f032b5` | README, status map, `REPORT.md`, this history, two-tier CI; `custom-ir query --help` | 841 / 23 |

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

### Five-oracle differential fuzzer (first version)

`crates/ir-fuzz` generated verified functions from `(seed, case)`, cycling six
shapes (straight, diamond, bounded loop, memory, registers, call). Generation is
biased to `bv1`, widths 2-8, 16/32, 63/64/65, 17/33/96/127/128 (up to 192 via
`concat`); shift/rotate counts at, above and far beyond the width; division and
remainder by zero and `INT_MIN / -1`; `adc`/`sbb` carry and borrow; every
conversion, `select`, `extract`, `byte_select`, `lane_map` and comparison; phi
merges with randomly numbered blocks; loops of at most seven iterations; calls
resumed after the host changes registers; and little/big-endian, aligned and
unaligned memory over a JIT-mapped window and a callback-only window. Inputs
cover 0, 1, all ones, `INT_MIN`, `INT_MAX`, alternating bits and random values.

| Tier | Cases / inputs | Oracles (agreeing runs, as reported then) |
|---|---|---|
| Offline (`cargo test`, about 1.4 s) | 96 / 288 | `ir-eval` 288, Cranelift callbacks 288, Cranelift fast window 288, SAT exact 80, SMT-LIB2 emitted 213 |
| Deep (`IR_FUZZ_CASES=256 … -- --ignored`) | 256 / 768 | `ir-eval` 768, Cranelift 768 + 768, SAT exact 642, Z3 588 `unsat`, Lean 768 kernel-checked |

The stabilization round found these counts overstated: the digest folded only
the low and high 64 bits, Lean checked only the first exit of a run, Z3 repeated
each translation-validation query per input, and eligibility was not separated
from agreement. `REPORT.md` has the corrected matrix.

During development the deep tier also ran 400 cases (1,200 inputs, seed
`0x1234abcd`) with zero mismatches. It found no real semantic bug; the only
failure it reported was a harness bug (a call-only, event-free case classified
as pure), which was fixed. A deliberate mutation of `ir-eval`'s signed division
by zero was caught on the first offline case.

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

### Verification on `4f032b5`

Commands run with `CARGO_NET_OFFLINE=true` and
`POKEEMERALD_DIR=../Github/pokeemerald` where a ROM is needed.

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

```text
$ custom-ir inspect --real --symbol CalculateBaseDamage --max-functions 1 --format brief \
    --view clean --mem2reg --use-summaries --project project --index target/retypd-datalog/final/emerald-all.index
Brief "Emerald ELF query" — L3 projected from clean private-stack mem2reg L1; 1 analyzed / 1 discovered functions

$ custom-ir query emerald-all.index --callees SetBoxMonData
Callees of SetBoxMonData@0x806ad9c/ctx1
  direct (proved) -> CalculateBoxMonChecksum@0x8068c78/ctx1 at 0x806adf4/ctx1 continuation-reads=[0]

$ custom-ir inspect --real --checkout /nonexistent; echo $?
custom-ir inspect: missing pokeemerald.elf or pokeemerald.gba in /nonexistent
1
```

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

The full GBA differential compares 10,240 seeded sequences and 29 executions of real routines from `../Github/pokeemerald/pokeemerald.elf` at each pipeline level, including all GPRs, PC, NZCV/T, test RAM and ordered data accesses. The expanded x86 differential compares 916 sequences on Unicorn, L0 and optimized IR, including code-page reads and stack calls. For undefined flags it checks every defined bit before a guest CMP normalizes the flags, and checks the chosen input bits on the Rust side. `RET imm16` values above `0x7fff` have a Rust architectural regression because Unicorn 2.1.4 sign-extends the immediate. `verify_equiv.py` checks equivalent ARM/Thumb blocks and deliberate counterexamples. `verify_rules.py` consumes the **actual** egglog registry, checks guards and width-indexed identities, and rejects deliberately bad controls.

At the 84-rule milestone, `cargo test --locked` passed 242 tests; all five opt-in Lean/Z3 tests also passed when enabled. Workspace Clippy passed with warnings denied. Lean checked the aggregate 84-field certificate, Z3 accepted every registered identity and rejected the negative controls, and all 15 translation cases returned their expected results. Each full Unicorn sweep above completed with zero mismatches.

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
- **x86-64 is a subset**, not a general x86 process emulator. Scalar arithmetic, bitwise operations, masked shifts/rotates, CMOVcc/SETcc and flat near stack transfers are modeled. Architecturally unspecified flags are explicit ordered `read_input` choices, not guessed constants: supply a bv16 in RFLAGS bit positions or reject the instruction. The input is not MMIO and cannot modify CPU registers. Integer pushes/pops support 16- and 64-bit operands; near CALL and RET use 64-bit targets and RET can discard an immediate byte count. Direct calls carry analysis metadata; indirect calls and returns remain machine jumps. No segment stack manipulation, far transfers or CET shadow stack. Unsupported operations and unsupported MXCSR configurations/operands trap. The Unicorn corpus avoids relying on newly raised SSE sticky flags in Unicorn; Rust goldens exercise them.
- L1 assumes independent, initialized, infallible architectural register cells, not MMIO hidden inside register callbacks. The bitvector SMT checker supports acyclic CFGs including external call/resume with arbitrary register clobbering. It rejects cyclic CFGs and FP instead of proving weakened substitutes. Interpretation covers loops; FP has separate differential and flag tests.
- **L2 is evidence, not a C declaration.** This is a finite [Retypd-style](https://arxiv.org/abs/1603.05495) solver for observed labels. Supply entry symbols, an ABI and an allowed decode window; the module driver follows calls and bounded computed jumps. Unresolved returns, missing external callees and exhausted bounds are diagnostics. An ABI output is a possible register result, not a C prototype. Raw shape alternatives, candidate global clusters and scalar conflicts do not prove alias identity, object boundaries or source-language types.
- The checked-in C benchmark and relocation-free machine bytes exercise nested pointers, signed and unsigned byte fields, and a word spill at entry SP−4 on ARM, Thumb and x86-64 SysV. The fixture contains exact regeneration commands; generating it is not part of `cargo test`.
