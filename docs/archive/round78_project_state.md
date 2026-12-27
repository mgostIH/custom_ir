# What custom_ir checks, and what it leaves open

Two routines return zero. One flips bit 0 of the last byte in a 32-byte output
buffer. Comparing `rax` misses the bug. Comparing the final buffers finds an
input that reproduces it. That is the distinction behind most of this project:
**which program, on which inputs, under which assumptions, with which outputs
observed?** The two routines are in `examples/08_simd_equivalence/kernels.s:4-42`.
The runner checks the proof and the replay in `examples/run_all.sh:552-591`.

This is the Linux x86-64 alpha at **`1f5e76b4`**. Source locations below use that
commit, before the Round 78 wording edits moved lines. Paths start at the
repository root. Paths starting with `../sat_solver` use the commit in
`sat_solver.rev:1`. The [README](../README.md) is the quick start. The
[offline reference](wiki/index.html) covers commands, file formats and limits.
The [open issues](#errors-mismatches-and-blind-spots-discovered) include two
ways to replace an archive or cache unexpectedly.

## Start with an image, not a proof

From the main checkout, with Rust 1.100.0, Git, a native toolchain and a clean
sibling `../sat_solver` at the pinned revision:

```sh
sh tools/check_solver_pin.sh
cargo build --locked --release -p ir-cli --bin custom-ir
ir=./target/release/custom-ir
"$ir" --version
"$ir" inspect --fixture thumb --format brief --summary-only
"$ir" verify --demo GetCameraCoords --sat --require exact-total --format json
```

The version line is `custom-ir 0.1.0 (IRPB v8, schema V34, qidx v15)`. The brief
shows discovery and says it omitted L1 blocks. `verify` uses a separate embedded
Thumb ELF and a specification. It should report `proved_equivalent`, `Total`,
`Closed` and exit 0. Add `--mutant` to select the wrong specification and obtain
a counterexample (exit 1). The test does not use a game checkout.

Sources: `rust-toolchain.toml:1-3`, `tools/check_solver_pin.sh:1-13`,
`crates/ir-cli/src/lib.rs:170-177,259-271`, `crates/ir-cli/tests/cli.rs:226-230`,
`crates/ir-cli/src/verify/demo.rs:21-22,49-66`,
`crates/ir-cli/src/verify.rs:65-100`, `crates/ir-cli/src/verify/evidence.rs:76-145`.

### Two repositories, different dependency rules

`Cargo.toml:1-21` lists 25 workspace crates and sets the default Rust lint
policy. `crates/ir-cli/Cargo.toml:10-37` links the analysis, proof, presentation
and runtime paths in the same executable. A query does not invoke a solver
merely because the CLI links one. The executable still needs the sibling at
build time. Cargo path dependencies are not Git fetches.

- `sat_solver.rev:1` pins `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`.
  `tools/check_solver_pin.sh:5-13` checks HEAD and cleanliness. `--print` only
  validates and prints the expected SHA. CI checks out the two repositories
  side by side, fetches locked dependencies and runs Clippy and tests offline
  (`.github/workflows/ci.yml:31-62`).
- `crates/ir-sat/Cargo.toml:6-17` imports four sibling libraries. `sat-types`
  supplies literals, formulas and DIMACS I/O. `sat-cdcl` searches Boolean clauses.
  `sat-smt` builds word-level terms and handles bit vectors, arrays, functions
  and floating point. `sat-testkit` supplies small reference problems and
  proof-checking utilities. See `../sat_solver/crates/sat-types/src/lib.rs:8-16`,
  `../sat_solver/crates/sat-cdcl/src/lib.rs:19-22`,
  `../sat_solver/crates/sat-smt/src/lib.rs:18-42` and
  `../sat_solver/crates/sat-testkit/src/lib.rs:5-11`.
- The other sibling crates are separate entry points: `sat-cli` reads DIMACS or
  SMT-LIB, `sat-ipasir` exposes a C interface, and `sat-bench` checks external
  solver results. `custom-ir` does not spawn those tools for a normal proof.
  See `../sat_solver/crates/sat-cli/src/main.rs:1-9`,
  `../sat_solver/crates/sat-ipasir/src/lib.rs:1-6`,
  `../sat_solver/crates/sat-bench/src/main.rs:1-7` and `crates/ir-sat/src/lib.rs:1-33`.
- `tools/check_workspace_policy.py:14-47,683-690` keeps the index and report
  dependency trees free of `ir-sat`, `sat-cdcl`, `sat-smt` and `ir-cranelift`.
  `ir-image` uses analysis types but cannot import the index or proof stack.
  The adapters depend directly on `ir-protocol`, not the workbench. The three
  audited Rust boundaries are the Cranelift invocation, Linux OS calls and mGBA
  FFI. The policy does not cover every dependency or make native execution safe.

The [crate catalog](wiki/crates.html) links the local manifests. Its line counts
use tracked Rust files at the two revisions above, including inline tests in
`src/`. They are not coverage measurements.

## From bytes to a function

`ir-image` admits an ELF64, PE32+, N64 image or GBA cartridge. An address that
can be decoded does not necessarily name immutable data. In particular, static
dispatch evidence and bytes the evaluator may fold into numeric constants have
separate views. ELF and PE own their mapped segments, including zero fill and
fixups. A project can restrict the code ranges. It cannot authorize execution
of an unmapped byte. `BoundTarget` checks the digest, ISA and, where available,
static base before joining an index to an execution target.

Sources: `crates/ir-image/src/lib.rs:1-57,193-222,345-365`,
`crates/ir-image/src/elf.rs:212-239`, `crates/ir-image/src/pe.rs:187-219`,
`crates/ir-workbench/src/workspace/binding.rs:209-225`,
`crates/ir-cli/src/target.rs:39-76,102-140`.

`lifters/arch-common` supplies the machine profile, register bank, calling
convention and instruction-window interface. A PC includes a context. The
lifter returns an IR body, provenance and transfer metadata, not just a string
of assembly. The architecture must identify a call before the analysis view
attaches a continuation. See `crates/lifters/arch-common/src/lib.rs:45-64,132-143,208-217,372-429`
and `crates/ir-analysis/src/view.rs:117-160`.

| Target | What the loader and lifter do | Source |
|---|---|---|
| GBA ARM7TDMI | `arch-gba` selects ARM or Thumb. A paired Thumb BL differs from a suffix that consumes a prior link register. `gba-image` binds cartridge bytes to a matching ELF for symbols and mode. `inspect --real DIR` expects `pokeemerald.elf` and `pokeemerald.gba`; without a directory use `--checkout DIR` or `POKEEMERALD_DIR`. For a raw ROM supply an entry and mode or use project roots. | `crates/lifters/arch-gba/src/lib.rs:286-360`, `crates/gba-image/src/lib.rs:19-74`, `crates/ir-cli/src/inspect.rs:853-893`, `crates/ir-cli/src/inspect/real.rs:96-104`, `crates/ir-cli/src/inspect/rom.rs:82-103` |
| N64 VR4300 | `arch-mips` lifts big-endian control transfers with delay slots, including conditional annulment. The O32 boot mapping normalizes Z64, V64 and N64 byte order and adjusts the entry for CIC. It maps up to 1 MiB from offset `0x1000`, not a decompressed game. RDRAM is mutable unless the caller declares immutable ranges or payload. | `crates/lifters/arch-mips/src/lib.rs:1-8,142-204,237-267`, `crates/ir-image/src/n64.rs:7-9,57-76,124-179,206-214`, `crates/ir-cli/src/n64.rs:80-88,916-959` |
| x86-64 ELF64 | SysV calling convention. The index gathers mapped starts from functions, the entry, exports, constructors and unwind records. An ordinary unqualified inspection instead tries the entry. `--symbol` or `--entry` avoids that ambiguity. | `crates/ir-image/src/elf.rs:431,1668`, `crates/ir-cli/src/inspect/executable.rs:97-114,377-383,409,559-590` |
| x86-64 PE32+ | Win64 calling convention. The inspector uses PE roots and distinguishes local exports from forwarders. The index can use additional relocated table and leaf evidence. Loading an EXE or DLL does not run its imports. | `crates/ir-image/src/pe.rs:187-219,816-828,1237-1243`, `crates/ir-cli/src/inspect/executable.rs:467-498,560-576`, `crates/ir-cli/src/inspect/index.rs:562-609` |

### SSE, AVX, AVX2 and FMA3

Rounds 72 and 73 expanded a user-mode subset. `arch-x86` recognizes particular
legacy and VEX encodings, not a whole ISA extension by mnemonic. Unsupported
instructions can decode successfully and still become `Unimplemented` traps.
Analysis views can assume 48-bit canonical dynamic spans and near targets. A
canonical address alone does not make a memory access valid.

- `ymmN = concat(ymmNh, xmmN)`. `xmm0` through `xmm15` are the low 128-bit
  cells (IDs 32–47). `ymm0h` through `ymm15h` are independent 128-bit high
  cells (IDs 48–63). This does not add ABI argument slots. Win64 preserves the
  low halves of XMM6 through XMM15, not their YMM high halves.
- A legacy XMM write preserves the upper half. A VEX.128 register destination
  clears it. A VEX.256 write replaces both halves. Storing the vector to memory
  does not clear the source. Some shuffle operations work per 128-bit lane,
  others across lanes. FMA3 uses `FpKind::Fma` with one rounding.
- `--assume-default-mxcsr` assumes `(MXCSR & !0x603f) == 0x1f80` at modeled
  floating-point instructions. Exceptions are masked, DAZ and FTZ off,
  reserved bits clear. The rounding mode and sticky flags are **not** pinned
  to reset values. In a pinned comparison use `--init-reg mxcsr:0x1f80` as well.

Sources: `crates/lifters/arch-common/src/registers.rs:54-94`,
`crates/lifters/arch-common/src/lib.rs:421-429`, `crates/lifters/arch-x86/src/lib.rs:42-96,169-244`,
`crates/lifters/arch-x86/src/vector.rs:3-5,108-145`,
`crates/lifters/arch-x86/src/vex.rs:1-11,545-579,705-731` and
`crates/ir-cli/src/compare.rs:1192-1209`.

### What the four levels mean

1. **L0: machine effects.** `ir-core` describes bit-vector operations, ordered
   register and memory events, block parameters and exits. A separate provenance
   table connects original, derived and synthetic sites to source bytes. The
   verifier checks widths, definitions, dominance, registers and control edges.
   That verifies IR structure, not the lifter's interpretation of an opcode.
   See `crates/ir-core/src/ast.rs:61-76,121-258`, `crates/ir-core/src/provenance.rs:1-48,80-90`,
   `crates/ir-core/src/verify.rs:621-697` and `crates/ir-core/src/verified.rs:201-242`.
2. **L1: linked SSA.** `ir-passes` promotes registers, simplifies expressions
   and folds eligible reads from immutable bytes. The observation contract says
   when the host can see register changes and whether reads can fail. The
   canonical contract uses total reads and exit commits. The instruction view
   uses fallible reads, precise faults and instruction commits. A host that
   inspects registers on a fault must not silently use the first view instead.
   See `crates/ir-core/src/observation.rs:119-142`, `crates/ir-passes/src/lib.rs:1-48`,
   `crates/ir-passes/src/saturate.rs:1-58` and `crates/ir-analysis/src/view.rs:72-112`.
3. **L2: evidence.** `ir-analysis` discovers functions under explicit bounds,
   recovers stack coordinates and effects, and propagates value and Retypd-style
   type constraints. A field accessed at two widths is evidence about uses, not
   a recovered C declaration. `guided` and `clean` prepare independent views.
   `--mem2reg` requires `AbiPrivateLocals`: the exact private slots are plain,
   nonfaulting RAM without observable aliases or external inspection. A bare
   IR export cannot carry that extra contract. See `crates/ir-analysis/src/lib.rs:1-49,239-262`,
   `crates/ir-analysis/src/discover.rs:1-39,105-138`, `crates/ir-analysis/src/frame.rs:191-218`,
   `crates/ir-analysis/src/view.rs:14-65` and `crates/ir-cli/tests/cli.rs:22-32`.
4. **L3: calls under a contract.** Argument and continuation liveness can
   simplify an ABI-private presentation copy. This does not authorize replacing
   the callee in a proof. Admission must bind the interface to the original
   call and account for its entry conditions, exits, dependencies and effects.
   See `crates/ir-analysis/src/l3.rs:1-33`, `crates/ir-workbench/src/claim.rs:1-24,234-267`
   and `crates/ir-sat/src/receipt/admit.rs:1-53,74-102`.

## Interpreted and native execution

`ir-eval` is the reference interpreter. Its `MachineEnv` receives ordered
register, memory, input, trap, barrier and device events. A host error ends the
run. A call suspends the machine until the host resumes the continuation.
`eval` can supply concrete entry registers, writable `--mem ADDR=HEX` bytes,
a snapshot or a standalone IR function. Standalone IR has no implicit guest
ABI or image. `opt --validate` checks enabled transformations against their
inputs, not against the original binary. `learn` builds an experimental machine
from a reset contract, selected state and input cells, observations and helpers.
Changing those choices changes the experiment.

Sources: `crates/ir-eval/src/lib.rs:32-88`, `crates/ir-eval/src/pure.rs:44-66`,
`crates/ir-eval/src/softfloat/mod.rs:1-3`, `crates/ir-cli/src/eval/cli.rs:93-151,225-296`,
`crates/ir-cli/src/eval/single.rs:89-105,214-225`, `crates/ir-cli/src/standalone.rs:7-44`,
`crates/ir-cli/src/opt.rs:96-158,303-362` and `crates/ir-cli/src/learn.rs:793-925,1207-1264`.

### Cranelift: what takes the fast path

`ir-cranelift` compiles verified IR. `start` supplies arguments. `run` spends
fuel on entered blocks, not machine instructions, and can suspend at a call.
Native code and host callbacks share a representation; an unsupported native
lowering need not mean an unsupported IR operation.

| Path | Selection and fallback | Source |
|---|---|---|
| Multi-limb | Values occupy 64-bit limbs. Through 256 bits, native cases include extracts, concatenation, extension, truncation, select, bitwise operations, equality, shifts, add and subtract. Wide multiplication, division, ordered comparisons and rotates go through the callback. | `crates/ir-cranelift/src/ops.rs:12,56-105` |
| SIMD | `LaneMap` accepts selected lane operations on 8-, 16-, 32- and 64-bit lanes. The lowerer may use scalar work or 128-bit vectors. The 128-bit `ByteSelect` swizzle needs the corresponding host support, including SSSE3 on x86-64. An AVX2 guest operation need not map to a single host AVX2 instruction. | `crates/ir-cranelift/src/ops.rs:14-55,106-123` |
| Cross-block SSA | Call-free, fully reachable functions with fewer than 1,024 block-parameter limbs in every block may keep up to 512 escaping, nonconstant limbs in SSA variables. A separate guard limits visible parameter limbs to 65,535 and reserves space for fuel. | `crates/ir-cranelift/src/lower.rs:58-112,338-360` |
| FastMemory | `run_fast` can borrow up to four disjoint, nonwrapping ranges. A hit bypasses address translation and memory callbacks. Require identity addressing, the same backing on slow paths and no logging, watchpoints or MMIO. The generated guards test the entire 8-, 16-, 32-, 64-, 128- or 256-bit span, required alignment and write permission. Misses use the host. Ordinary `run` disables these windows. | `crates/ir-cranelift/src/memory.rs:6-23,65-80,116-154`, `crates/ir-cranelift/src/lower/memory.rs:19-59,165-204` |
| Floating point | The dedicated callback handles up to four operands and two results, each at most 64 bits, through `ir_eval::pure::eval_pure`. It preserves software semantics and trap handling rather than using ambient host FP settings. Other operations can use general dispatch. | `crates/ir-cranelift/src/lib.rs:48-106,176-245,286-326` |

`ir-fuzz` regenerates a case from its seed and index. Its oracles check eligible
runs, including JIT fast windows and callbacks. Offline SMT-LIB checks use
`sat-smt`. Extended runs add Z3 and Lean. The Lean oracle skips float and device
cases. A passing count applies only where the oracle ran, not to the entire IR.
`gba-replay` instead starts from a captured mGBA step. `emerald-save` has
separate save-window layout checks and input-solving code. Its real-image
path checks particular lifted routines and literal values, not every possible
build of the game.

Sources: `crates/ir-fuzz/src/lib.rs:1-16`, `crates/ir-fuzz/tests/oracles.rs:1-25,498-553,581-598`,
`crates/gba-replay/src/lib.rs:1-3,123-143,204-228`, `crates/emerald-save/src/lib.rs:1-3`
and `crates/emerald-save/src/image.rs:118-187,214-248`.

## From one lift to an image-wide query

```sh
work=$(mktemp -d)
"$ir" inspect --fixture thumb --index-all --index-out "$work/thumb.gz"
"$ir" query "$work/thumb.gz" --write-query-cache "$work/thumb.qidx"
"$ir" query "$work/thumb.gz" --cache "$work/thumb.qidx" --stats
```

`ir-index` stores a V34 summary archive, not a dump of executable bodies. The
header records the semantic contract. Function rows, objects, annotations,
exports, linked dispatch data and optional reuse records follow. The builder
keeps a call catalog and processes strongly connected components after their
callees. `--jobs` controls independent work. The CLI can supply a bounded SAT
resolver during discovery, but the query crate itself does not link the solver.

- `--index-out` writes plain newline-delimited JSON for `.jsonl`, gzip otherwise.
  `--index-reusable` saves component records. `--reuse-index FILE` checks
  component inputs before reusing prior work. `--index-exports` and
  `--link NAME=INDEX` let one executable consume export summaries from another.
  Runtime contract packs can instead bind declared behavior to import names.
  Those declarations are assumptions, not a check of the library's bytes.
- A QIDX v15 cache accelerates repeated queries of **one exact archive**. Its
  `IRQIDX` prefix and directory identify the source by SHA-256. A requested
  function body is checked against its digest before decoding. Reading only
  cached statistics need not read all bodies. Digests do not authenticate the
  producer. A cache cannot stand in for the archive.
- `Exhaustive` excludes additional targets under the recorded contract.
  `Corroborated` does not. `Open` records an unresolved site. A captured slot
  value can survive a call that changed the original object. `CapturedTarget`
  preserves the read, transfer, path and crossings; it is not evidence that a
  live vptr stayed fixed. Secondary RTTI membership cannot close a receiver family.
- Use `query INDEX --unmodeled` for local instruction gaps. `why` can explain an
  indirect site; `bbN` needs the owning function, and `--verify` there needs a
  v2 trace. `diff` compares saved evidence, not operations or instruction bytes.
  A type-only change need not count as a changed function. `scorecard` reports
  metrics and can replace its output file, not its input index.

Sources: `crates/ir-index/src/lib.rs:78-108,426-438,589-605`,
`crates/ir-index/src/whole.rs:1-4,56-80`, `crates/ir-cli/src/inspect/index.rs:378-402,440-459,511-550`,
`crates/ir-index/src/driver.rs:282-314,1219-1242`, `contracts/runtime/make_project.py:226-294`,
`crates/ir-index/src/session.rs:73-112`, `crates/ir-index/src/session/snapshot.rs:1-37`,
`crates/ir-index/src/installed.rs:44-103,580-600`, `crates/ir-index/src/whole/codeptr/receiver.rs:321-347,856-864`,
`crates/ir-cli/src/query.rs:13-20,86-136`, `crates/ir-cli/src/why/indirect.rs:33-53`,
`crates/ir-cli/src/diff.rs:830-895,1053-1114` and `crates/ir-cli/src/scorecard.rs:29-46`.

### Reports and workspace state

`ir-report` renders briefs, dossiers, slices and pseudocode. Text and structured
pseudocode use a `PseudoPlan`. The JSON renderer calls `verify_accounting`
before writing `accounting_verified: true`. That checks the disposition of the
selected body's operations, not equivalence to the guest. Missing effect data
or a locally unmodeled function can force strict output without proof
annotations. Inspect each function's `strict` value.

`ir-workbench` binds analysis, replay and proofs to a particular workspace.
An overlay revision records display edits. Undo advances the revision; it does
not move the counter back. A hypothesis records an observation. An assumption
proposal can be saved without accepting it. The typed workspace acceptance path
currently admits workspace-wide `default_mxcsr`. Changing an accepted premise
requires matching semantic artifacts. `workspace refresh` publishes supplied
artifacts; it does not rerun discovery or prove that a stale archive is current.

Sources: `crates/ir-report/src/brief.rs:25-45`, `crates/ir-report/src/pseudo/plan.rs:197-237,445-511`,
`crates/ir-report/src/pseudo/json.rs:130-148,182-190,345-422`, `crates/ir-workbench/src/lib.rs:5-21`,
`crates/ir-index/src/overlay/stores.rs:64-91,123-155`, `crates/ir-workbench/src/workspace/tx.rs:1012-1113,1174-1244`,
`crates/ir-workbench/src/workspace/refresh.rs:20-51,330-354` and `crates/ir-cli/src/workspace.rs:133-230`.

### Three different meanings of revision

1. Overlay revisions order edits to names and notes.
2. A static image revision describes **bytes relative to a base**. `patch init`
   writes a JSON object with `format_version: 1`, optional `name`, `base_sha1`,
   `target`, `static_base`, `revision_id` and `edits`. An edit has `addr`,
   `original_hex`, `replacement_hex` and optional `label`. `--addr` is a guest
   virtual address, decimal unless prefixed with `0x`. Edits must change bytes,
   match the originals, preserve length and not overlap. Limits: 4,096 edits,
   64 KiB of spans, 256 bytes per label and 2 MiB per file. An empty set means
   `base`. Otherwise a SHA-256 ID covers the base identity, target, placement
   and ordered edits, not their labels. `patch export` writes a new binary.
3. `code_generation` counts runtime code changes. Reverting the bytes does not
   erase an intervening mutation or recover the earlier evidence level.

Sources: `crates/ir-image/src/patch.rs:14-16,89-124,148-195,258-303,444-451`,
`crates/ir-workbench/src/workspace/patches.rs:24-58,88-113`, `crates/ir-cli/src/patch.rs:309-399,482-516`,
`crates/ir-protocol/src/contract.rs:99-126` and `examples/run_all.sh:477-543`.

## What the proof commands establish

`ir-sat` checks fixed-width IR. Its Boolean adapter converts DIMACS literals,
uses temporary assumptions where allowed and requires a complete SAT model.
Proof-logging searches start a fresh text DRAT sink before clauses are added.
A work-tick limit is not a time in milliseconds. `sat-smt` can simplify,
enumerate small domains or bit-blast and refine its encoding. It validates
models against the original assertions. `Unknown` is not UNSAT. An SMT result
need not include a separately checked DRAT proof.

Sources: `crates/ir-sat/src/solver.rs:1-68,81-124`, `crates/ir-sat/src/spec.rs:620-646`
and `../sat_solver/crates/sat-smt/src/solver.rs:1-12,98-145,393-410`.

- `check` asks about a site, a value or a dependency. `challenge` checks an
  observation without assuming it true. Use `--require-reachable` when a
  property at an unreachable site should not count as success. For both, 0
  means holds, 1 refuted or a required site unreachable, 2 unknown or error.
  `why` explains evidence rather than adding a proof.
  See `crates/ir-cli/src/check/request.rs:103-155`,
  `crates/ir-cli/src/challenge.rs:15-26,408-444`, `crates/ir-cli/src/lib.rs:293-318`
  and `crates/ir-workbench/src/claim.rs:138-204`.
- `verify` binds a program, specification and interface. `Total` includes
  termination; `Partial` does not. `Closed` has no unresolved proof premises
  beyond the declared domain. `Conditional` lists premise IDs.
  `--require exact-total` rejects samples, partial proofs and conditional results.
  `exact-total-conditional` allows conditional total proofs. A passing fuzz run
  is empirical. `--counterexample FILE` and `--replay FILE` share a witness
  format that checks view, register uniqueness and memory layout. See
  `crates/ir-cli/src/verify.rs:65-100,650-682,754-769`,
  `crates/ir-cli/src/verify/evidence.rs:76-145` and `crates/ir-cli/src/verify/contract.rs:619-718`.
- A v5 receipt is a checked interface with dependency evidence. `--export-summary`
  and `--callee-summary` allow composition. Reopening checks original call
  terminators and dependencies; packaged code is not substituted for the
  acquired machine image. Use fresh output directories: `verify` can retire a
  previous manifest before the new result is known. See
  `crates/ir-cli/src/verify/export.rs:24-46`, `crates/ir-sat/src/receipt/admit.rs:1-52,74-102`,
  `crates/ir-cli/src/verify.rs:133-142` and `crates/ir-cli/src/verify/proofs.rs:72-111`.
- `proof lemma` checks equations under typed assumptions. `proof frame` can
  test whether memory facts survive calls without mutating the index.
  `proof propose` validates proposed evidence. A valid proposal is not an
  admitted proof or a trace converter. See `crates/ir-cli/src/proof.rs:335-458,538-579,714-797`,
  `crates/ir-workbench/src/frames.rs:1-4,65-92` and `crates/ir-cli/src/proof/proposal.rs:294-355,390-399`.

### Comparison has three different questions

A shared `--reach`, `--assert` or `--bounds` compares **two independent checks**.
`Agreement` does not assert equal behavior. `DifferentOuterBounds` can mean the
analyzer obtained different enclosures of the same reachable values. In the
ordinary relational mode, inputs match by parameter position, register identity,
RAM address and host-read ordinal and width. Return behavior, ordered events
and final public RAM are different observations. See
`crates/ir-workbench/src/claim/comparison.rs:20-66,87-119`,
`crates/ir-sat/src/compare.rs:1-24` and `crates/ir-cli/src/compare.rs:884-944`.

**Pinned machine comparison** is a third path. Either `--ram` or `--init-reg`
selects it without `--axioms`. Use two explicit x86-64 ELF64 subjects, even
when both symbols are in the same file. The pinned path does not accept
receipt sides, event observation, `--canonical-inputs`, `--zero-extend`, table
options or `--check-callee-saved`. With site axioms the comparison is limited
to return observations. The underlying checker shares pure functions by
premise ID and distinguishes independent entropy from shared channels.

```sh
cc -nostdlib -no-pie -e scalar_add8 examples/08_simd_equivalence/kernels.s -o "$work/add.elf"
"$ir" compare --left-elf "$work/add.elf" --left-symbol scalar_add8 \
  --right-elf "$work/add.elf" --right-symbol avx2_add8 \
  --ram 0x100000:32 --ram 0x200000:32 --ram 0x300000:32 \
  --init-reg rdi:0x100000 --init-reg rsi:0x200000 --init-reg rdx:0x300000 \
  --init-reg mxcsr:0x1f80 --assume-default-mxcsr --observe ram --format json
```

- Each `ADDR:BYTES` uses a hexadecimal address and a positive decimal length.
  Initial bytes are symbolic and shared. In this mode the spans must be
  canonical, nonwrapping and disjoint from one another, the private stack and
  immutable spans of **either** image. Matching read-only spans may be included
  within a separate 32 KiB ceiling and the remaining mapped-byte budget.
- Pin a register once with `REG:HEX`, at most 64 bits, never `rsp`. The checker
  also seeds registers read by the unsimplified IR, including both halves of a
  YMM register used in a zeroing idiom. The stack starts at `0x70000008`.
  The default 256-byte frame puts entry `rsp` at `0x70000108`; the next eight
  bytes contain return token `0x409000`. A custom frame must be at least 16
  bytes and rounds up to a multiple of 16. The default total mapped-byte
  limit is 65,536, including the frame and return slot.
- Here `--observe ram` compares final bytes in the selected spans plus explicit
  `--register` observations. It does **not** add `rax` or an ordered write log.
  The return mode defaults to `rax` in the absence of explicit registers.
- Success gives `Equivalent`, `trust: Conditional` and `scope: machine_pinned_ram`.
  Replace `avx2_add8` with `avx2_add8_buggy` to obtain `Divergent` and
  `failure_kind: ReplayedCounterexample` (exit 1). An `AbstractCountermodel`
  alone yields `Unknown` (exit 2). The demonstration checks that exact distinction.

Sources: `crates/ir-cli/src/compare.rs:903-933,1000-1058,1061-1114,1115-1211,1216-1294,1295-1326,1353-1418`,
`crates/ir-sat/src/spec.rs:620-646`, `crates/ir-sat/src/spec/axioms.rs:27-83`,
`crates/ir-workbench/src/claim/comparison.rs:49-66` and `examples/run_all.sh:552-591`.

### Lean checks declarations or a theorem you supply

```sh
cc -nostdlib -no-pie -e int_mix examples/09_lean_export/kernel.s -o "$work/mix.elf"
"$ir" export-lean --elf "$work/mix.elf" --symbol int_mix --name intMix \
  --with-semantics --out "$work/Mix.lean"
lean "$work/Mix.lean"
```

`ir-lean` verifies IR before emitting a definition. It rejects replay observers
and havoc. The CLI emits one or two definitions, by default from the canonical
view. The clean view and private-stack promotion can introduce assumptions.
`--out` replaces a file. Without it, output goes to stdout. The **last command**
above runs Lean. Without an added theorem it checks declarations only.

`--with-semantics` adds a partial interpreter. `runFunction` returns the first
exit. `runSegment` also makes a call continuation available. Fuel exhaustion,
faults, FP or unsupported events can yield `none`. A trap notification is
recorded and execution continues; a trap exit terminates the segment. Demo 09
adds a theorem for `rdi = 10`, `rsi = 3`, entry `rsp = 0x70000008` and the
return token `0x409000`. The two `leal` instructions give `10 + 2×3 + 4×10 + 7 = 63`.
Lean accepts `by decide` for the expected jump, registers and empty trap list,
then rejects `rax = 64`. This example's entry stack pointer is not the pinned
comparison's default entry pointer.

Sources: `crates/ir-cli/src/export_lean.rs:63-111,118-168,184-205,303-349`,
`crates/ir-lean/src/lib.rs:1-22,85-103`, `crates/ir-lean/src/semantics.lean:86-142,231-253,284-312`,
`examples/09_lean_export/kernel.s:1-10` and `examples/run_all.sh:596-637`.

## Runtime, traces and agent sessions

`ir-protocol` defines IRPB v8, a 12-byte header, a 16 MiB frame bound and
capabilities for observation, mutation, reversal, hardware watchpoints,
interruption and threads. The version byte must match. `ir-runtime` implements
an in-process machine over verified IR and captured memory, checkpoint rollback,
execution comparison and a branch-aware event journal. The journal tracks gaps,
branches, mappings and code revisions. A comparison can stop at an unmodeled
operation or a missing span rather than returning equality or inequality.

Sources: `crates/ir-protocol/src/transport/protocol.rs:127-178,848-849,910-911`,
`crates/ir-runtime/src/lib.rs:1-11`, `crates/ir-runtime/src/ir_eval_machine.rs:1-58,113-143`,
`crates/ir-runtime/src/journal.rs:38-134,187-219`, `crates/ir-runtime/src/rollback.rs:1-28`
and `crates/ir-runtime/src/engines/diff_exec.rs:5-45`.

| Adapter | Evidence and limits | Source |
|---|---|---|
| `ir-linux-adapter` | Launches a Linux x86-64 child under ptrace. Executable mappings and bytes can be checked at stops. An executable write can change the generation and mark the session diverged. | `crates/ir-linux-adapter/src/machine.rs:48-76,110-124`, `crates/ir-linux-adapter/src/sys.rs:455-484` |
| `ir-gdb-adapter` | Speaks GDB RSP over TCP. Before IRPB Hello, checks executable bytes against the bound local image. Normally samples up to 4 KiB at each end of a span and explicitly checks uncovered patch bytes. Matching samples do not certify the interior. Startup `--patch` changes expectations, not target memory. Reversal is not advertised. | `crates/ir-gdb-adapter/src/lib.rs:1-14`, `crates/ir-gdb-adapter/src/main.rs:281-307`, `crates/ir-gdb-adapter/src/attest.rs:14-20,635-755,785-802` |
| `ir-mgba-adapter` | A live build uses an mGBA CMake tree, `libmgba.so`, Make or Ninja flags and a C shim. An explicitly empty `MGBA_BUILD_DIR` disables the live link. Unchanged ROM can carry interval evidence. GPIO activity can reduce this to a stop check. Mutated ROM backing gives divergence. | `crates/ir-mgba-adapter/build.rs:88-106,169-246`, `crates/ir-mgba-adapter/src/machine.rs:636-663` |

`Diverged`, `Unverified`, `Sampled`, `VerifiedAtStop`, `VerifiedInterval` are
ordered from weakest to strongest. Combining levels takes the weaker result.
Only the last two allow attribution. A stopped QEMU target can match in full;
after exit the adapter cannot reread it. A complete event stream and an
unverified image can therefore coexist. See `crates/ir-protocol/src/contract.rs:58-110`
and `examples/run_all.sh:215-252`.

`ir-workbench` plans probes from indexed sites, selects an interval on a branch
and projects eligible events into `ir-trace` v2. Keep the original journal:
probe IDs, stop details, write bytes and some context do not fit. `trace-audit`
ignores direct-call edges when testing indirect evidence. Ambiguous rows are
not discrepancies. `trace-diff` compares two captures. Neither a trace nor a
proposal authorizes a proof. See `crates/ir-workbench/src/plan.rs:9-66`,
`crates/ir-workbench/src/evidence.rs:1-12,120-160`, `crates/ir-workbench/src/trace_export.rs:1-7,197-239`,
`crates/ir-cli/src/trace_audit.rs:123-129,450-477,543-546` and the [record guide](../tools/trace/README.md).

### CLI versus MCP

`ir-cli` dispatches 29 commands plus `help`. `elf` and `pe` select an inspector.
`query INDEX` and `inspect --query-index INDEX` overlap but are not identical:
the latter does not accept the standalone image scans. `help COMMAND` lists
syntax and side effects. An exit code is command-specific. In particular,
ordinary `inspect` and the `elf` and `pe` shortcuts do not use the same error
code. Verdict commands can finish their work after stdout closes.

Sources: `crates/ir-cli/src/lib.rs:184-322,325-369`, `crates/ir-cli/src/output.rs:12-42`
and `crates/ir-cli/src/query.rs:13-20,240-292,415-426`.

Start `"$ir" mcp --index "$work/thumb.gz"` for a query-only session. Use one
JSON-RPC object per line. Initialize, send `notifications/initialized`, list
tools and call a tool. `2025-11-25` is the server protocol version, not IRPB.
The registry has **68** names. `tools/list` is a view of that registry:

| Group | Names | Startup condition |
|---|---:|---|
| Existing analysis, proof, evaluation and query tools | 40 | Listed even when a required image or index is missing. Invocation can still fail. |
| Overlay, assumptions and workspace | 12 | Writable overlay. |
| Probe planning | 1 | Bound index. Does not launch a target. |
| Linux live tools | 3 | Supported Linux ELF with live permission. |
| Live sessions | 5 | Supported live target. |
| Patch revisions | 7 | Bound image. In-memory edits do not by themselves authorize persistent writes. |

`--writable-patches` requires a project or overlay. `--project` **with**
`--writable-overlay` also enables patch persistence. `--allow-live-runtime`
permits live process control. Do not grant it for a static query. Check both
the JSON-RPC `error` and `result.isError`. Parse `result.content[0].text`
as a second JSON object containing `metadata`, optional `patch`, `output`,
`truncated` and `original_bytes`. Use the tool's verdict, not just transport
success. The normal output cap is 64 KiB, configurable up to 4 MiB. Runtime
responses can drop fields before counting output bytes.

`compare_functions` is for inline IR. `proof_compare` uses a bound target or
base versus revision. MCP `export_lean` selects one or two functions from the
same bound image or revision. `with_semantics: true` requests the interpreter.
It returns text, not a file. Check for truncation before saving it.

Sources: `crates/ir-cli/src/mcp/registry.rs:10-34,72-89,133-219`,
`crates/ir-cli/src/mcp/mod.rs:78-80,298-330,455-481`, `crates/ir-cli/src/mcp/startup.rs:8-9,76-99,134-152,218-241`,
`crates/ir-cli/src/mcp/runtime.rs:50-111`, `crates/ir-cli/src/mcp/patch.rs:289-319,409-455`,
`crates/ir-cli/src/mcp/standalone.rs:30-34` and `crates/ir-cli/src/mcp/proof.rs:35-129`.
The [tool map](wiki/cli-mcp-examples.html#mcp) lists every name. The size
check uses the compact `result` object, not the JSON-RPC envelope, and caps
`--elf FILE --allow-live-runtime` at 55,000 bytes (`crates/ir-cli/tests/round76_prealpha.rs:189-199`).
With the demo 08 ELF, Round 78 listed **55 tools in 54,851 bytes**. The full
response was 54,885 bytes before the newline with request ID 2. Adding the
index and a writable overlay exposed all 68 tools. The size gate applies to
the first configuration only.

## What each demonstration tests

Use Linux x86-64, Bash, Python 3, `cc` and GNU-compatible binutils. Permit
tracing a child and install `qemu-x86_64` and Lean 4 for the full run. The
runner creates temporary inputs, runs local programs, opens loopback GDB
connections and removes the temporary directory. Missing optional tools can
otherwise produce a successful run with skips (`examples/run_all.sh:1-33,639-647`).

```sh
cargo build --locked --release -p ir-cli -p ir-linux-adapter -p ir-gdb-adapter
REQUIRE_ALL=1 ./examples/run_all.sh
```

| Example | Check | Runner source |
|---|---|---|
| `01_incremental_re` | Build an ELF index, import C declarations, apply and undo an overlay batch, then check pseudocode blocks and accounting. | `examples/run_all.sh:36-61` |
| `02_mba_verify` | Check mixed Boolean-arithmetic addition against a specification, then require a changed specification to fail. | `examples/run_all.sh:63-111` |
| `03_compositional_receipts` | Prove a helper, consume its receipt in a caller, check at least two eliminated call sites and their report annotations. | `examples/run_all.sh:113-198` |
| `04_live_dynamic_loop` | Plan open-site probes against an index, run a Linux child and audit the trace. | `examples/run_all.sh:200-212` |
| `05_gdb_remote_loop` | Contrast complete but unverified exit data with executable bytes verified at a QEMU stop. | `examples/run_all.sh:215-255` |
| `06_mcp_agent_loop` | Initialize a writable MCP session, check six advertised names, decompile, record a proposal and apply a display edit. | `examples/run_all.sh:259-318` |
| `07_patch_revision_loop` | Change 41 to 42, compare `rax` and callee-saved GPRs, inspect the revision through MCP, apply and revert in QEMU. The original ELF digest stays fixed; code generation reaches 2. | `examples/run_all.sh:321-389,477-548` |
| `08_simd_equivalence` | Check add and zero kernels, replay the one-byte mutation and show swapped NaNs yield `0x7fc00001` and `0x7fc00003` in the modeled x86 policy. | `examples/run_all.sh:552-594`, `examples/08_simd_equivalence/kernels.s:20-90` |
| `09_lean_export` | Export a function and interpreter, then check one theorem and reject its negative control. Without Lean this is an export-only skip. | `examples/run_all.sh:596-637` |

## Certification, distribution and frozen results

These are separate checks. `tools/cert_round.py:118-141,847-955` builds indexes
with profiles, checks candidate hashes across worker counts and compares a
candidate against a baseline. The fast path can use four workers instead of
one for large targets. `--full-serial` requests one versus twelve throughout.
The opt-in lifter-expansion audit allows a semantic comparison across some
block-ID changes; it is not a byte-parity result. `--dry-run` still validates
external project inputs (`tools/cert_round.py:1006-1030`). Round 79 updated
`tools/cert_round.py` to pin cache writes to a locked directory descriptor,
reject symlinked or non-regular cache paths/locks, and refuse to overwrite a
mismatched manifest unless `--allow-cache-replace` is passed (failed audits
use atomic create-only `os.link`).

`versions.toml:5-45` records twelve sections: index **V34**, **QIDX v15**,
**IRPB v8**, receipts v5, trace and overlay v2, hypotheses, assumptions,
workspace build, accepted premises, pseudo-JSON and patch sets v1. The receipt
section also carries `custom-ir-receipts-v5`, `custom-ir-proof-dag-v5`,
`custom-ir-verify-v5` and the separate `custom-ir-proof-propose-v2` tag.
`tools/check_workspace_policy.py:699-790` checks these against implementation
constants. The [format table](wiki/formats-versions.html) separates each file
from its version declaration.

The [packaging guide](wiki/readme-blueprint.html) uses Python 3.11+, Linux ELF
tools and a populated Cargo cache. `release_package.py --build` runs locked
offline Cargo for the CLI and three adapters with `MGBA_BUILD_DIR` empty. The
portable mGBA adapter is a stub. `--bin-dir` packages existing binaries. It
records the checkout state but cannot prove which sources produced those files.
The packager checks ELF paths, normalizes archive metadata and writes an inner
payload checksum list and an outer archive checksum. It records a dirty main
checkout rather than rejecting it. `--allow-non-git` can record unverified source
provenance. A license file is included only with `--license-file`.

`release_smoke.py` extracts to a temporary directory, validates the checksums,
manifest, binary set and ELF paths, and runs fixture commands, MCP, positive
and negative RAM comparisons and CLI/MCP Lean parity. It checks Linux execution
and uses a scripted GDB server, not QEMU. The mGBA check tests stub behavior or
linkage. Without `lean`, `export_only` can pass; look for `kernel_verified` if a
kernel check is required. CI packages the release output and runs this smoke
test before uploading it.

Sources: `tools/release_package.py:48-107,222-242,258-274,299-312,324-417,424-446`,
`tools/release_smoke.py:148-174,179-261,339-455,459-476,539-554,661-708,720-801`
and `.github/workflows/release.yml:45-84`.

### Frozen evidence supplied for this round

These figures are the certification handoff, not a new certification of the
Round 78 working tree. The paths above identify what the checks measure.

- **Rounds 75 and 76:** certified commit `a3f31c3c`. Release binaries were
  built from `dc17faf4`; `a3f31c3c` was test-only. All **21/21** V34 archives
  matched Round 73 byte for byte. All **4/4** live `trace-audit` v2 runs were
  clean. Emerald QIDX v15 SHA-256:
  `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a`.
- `Cargo.lock` gained one internal edge, `ir-cli -> ir-lean`; **184/184**
  external tuples were unchanged. The live host used Lean **4.37.1**, with
  **17/17** ignored `ir-lean` checks passing. The crate's separate
  `crates/ir-lean/lean-toolchain:1` requests `leanprover/lean4:v4.35.0`.
- **Round 77:** `1f5e76b4` changed no Rust code. The required demo run passed
  **9/9**, and the tools tests passed **84/84**. The tested archive was
  `/tmp/r75_76-a3f31c3c-dist/custom-ir-alpha-r76-linux-x86_64.tar.gz`,
  **37,019,571 bytes**, SHA-256
  `060e6633d141ba21de6313a5b4aababc44c3b335b1e03dc25ab676fad6de296b`.
  Smoke reported `compare_ram_positive=Equivalent`,
  `compare_ram_negative=Divergent_exit_1_replayed`, `export_lean=kernel_verified`
  and `mcp_export_lean_parity=true`.

## Errors, Mismatches, and Blind Spots Discovered

### Fixed in Round 78

These corrections change documentation, help, descriptions, diagnostics and the
assertions that depend on them. The locations identify the **old** wording or
the code that determines the corrected explanation.

| Problem | Correction and evidence at `1f5e76b4` |
|---|---|
| Old release facts appeared as current. | Replaced the README's mixed historical and live instructions, all wiki article headers, search summaries and the planning-only page. The old wiki listed 28 commands, 64 tools, seven demos and IRPB v7 (`docs/wiki/index.html:78-79,125,140`, `docs/wiki/cli-mcp-examples.html:78,93,112`, `docs/wiki/readme-blueprint.html:68-80`). Current sources: `crates/ir-cli/src/lib.rs:184-322`, `crates/ir-cli/src/mcp/registry.rs:133-219`, `examples/run_all.sh:639-647`, `versions.toml:22-24`. Older certification tables retain their original numbers. |
| The quick reference hid important choices. | Grouped root help, added examples and explained error codes, selectors, formats, units and file effects. Standalone `query` accepts leading `--index`, `--unmodeled` and image scans. The shared query parser does not imply identical MCP options (`crates/ir-cli/src/lib.rs:69-109`, `crates/ir-cli/src/query.rs:13-20,86-136,240-292,415-426`, `crates/ir-index/src/query/service.rs:17-34`). Updated the CLI-only schema coverage list. |
| Image and query wording could send a reader to the wrong option. | Explained conditional `--function` and `--addr` aliases, N64 mapping and output limits, entry syntax, audit range replacement, the high-side-only ROM table scan, evidence-based diff ranking and trace bases. The shared trace diagnostic formerly suggested only `--base` (`crates/ir-cli/src/inspect.rs:738-746`, `crates/ir-cli/src/disasm.rs:711`, `crates/ir-cli/src/n64.rs:79-84,916-959`, `crates/ir-index/src/audit.rs:397-404`, `crates/ir-cli/src/audit/rom_tables.rs:105-122`, `crates/ir-workbench/src/workspace/binding.rs:190-195`). |
| A version declaration looked like the patch file syntax. | Clarified JSON, address radix, new-file export, revision IDs and live write effects. Duplicate CLI initialization now suggests another name rather than unavailable `overwrite=true` (`crates/ir-cli/src/patch.rs:19-31,322-325`, `crates/ir-workbench/src/workspace/patches.rs:38-58,88-113,880`, `examples/07_patch_revision_loop/README.md:3`). |
| Proof and execution help overstated results or excluded a valid path. | Corrected the axioms-only claim, distinction between RAM and events, replay and reachability requirements, proposal scope, manifest invalidation, reset assumptions and Lean export. See `crates/ir-cli/src/compare.rs:37-63,923-932`, `crates/ir-cli/src/verify.rs:87-100,137`, `crates/ir-cli/src/check/cli.rs:75-105`, `crates/ir-cli/src/proof/proposal.rs:390-399`, `crates/ir-cli/src/export_lean.rs:17-24,118-168`, `crates/ir-cli/src/eval/cli.rs:93-151` and `crates/ir-cli/src/learn.rs:793-925`. |
| Runtime and trace wording hid operational risk. | Distinguished backend capabilities, stop versus interval evidence, creation versus replacement, preflight versus partial writes and adapter setup. Corrected the GDB `--probe-span` diagnostic and explained mGBA's build-time switch (`crates/ir-cli/src/runtime/mod.rs:127-179`, `crates/ir-cli/src/runtime/session.rs:1727-1758,1900-1985`, `crates/ir-cli/src/trace_import.rs:241-264`, `crates/ir-gdb-adapter/src/main.rs:52-63,131-135`, `crates/ir-mgba-adapter/build.rs:90-103`). |
| MCP descriptions confused capabilities with availability. | Revised all 68 descriptions and startup notes. Clarified binding, implicit project patch persistence, output truncation, proof versus export, MXCSR applicability and unchanged premise operations. The old text could report zero rebuilds needed without checking a prior change (`crates/ir-cli/src/mcp/mod.rs:38-74`, `crates/ir-cli/src/mcp/schema.rs:405,673`, `crates/ir-cli/src/mcp/overlay.rs:208,227`, `crates/ir-cli/src/mcp/startup.rs:134-152`). Tool names, property names and response shapes are unchanged. |
| Demo guides implied v7 transport or stronger checks than the runner performs. | Corrected demo 05's transport, demo 06's actual tool assertions, demo 07's JSON and live effects, and demo 09's export-only status (`examples/05_gdb_remote_loop/README.md:3`, `examples/06_mcp_agent_loop/README.md:3`, `examples/07_patch_revision_loop/README.md:3-10`, `examples/09_lean_export/README.md:5-13`). |

### Code issues and limits left for a behavior round

These are source findings from Round 78. Items #1, #3, #4, #6, #7 and the
`trace import` alias guard in #12 were fixed in Round 79 (see inline notes
below). D14 and D15 are discovery handoff labels, not repository IDs.

1. **D14: an unmapped nonzero implicit ELF entry reaches discovery.** *(Fixed in
   Round 79: `crates/ir-cli/src/inspect/executable.rs` rejects nonzero unmapped
   implicit ELF `e_entry` values before discovery while preserving shared
   libraries, zero-entry errors, `--symbol`, `--entry`, and `--index-all`.)*
   The loader
   computes `base + e_entry` (`crates/ir-image/src/elf.rs:431`). Explicit
   `--entry` checks `code_end` and the index filters its starts. The ordinary
   path keeps an entry when `pc != base` **or** the PC is executable, then pushes
   it without the explicit check (`crates/ir-cli/src/inspect/executable.rs:97-114,377-383,409,559-590`).
   Check the implicit nonzero root before ordinary discovery and suggest
   `--entry`, `--symbol` or `--index-all --index-out FILE`. Do not reject the
   whole ELF at load time. Preserve shared-library indexing, explicit roots and
   the zero-entry diagnostic in `crates/ir-cli/tests/round71_phase_b.rs:248-284`.
   In a temporary copy of demo 08 with `e_entry = 0xdeadbeef`, `inspect --elf`
   exited 0 with zero functions. Explicit `--entry 0xdeadbeef` exited 1.
   `--symbol scalar_add8` worked and `--index-all` found seven functions.
   A zero-entry control and a shared library both kept their no-entry errors
   and could still be indexed.
2. **D15: no `__libc_start_main` argument discovery.** The ELF roots are those
   enumerated in `crates/ir-cli/src/inspect/executable.rs:377-383,559-583`.
   There is no pass there recovering `main` from the startup call. This is a
   deferred feature, separate from validating `e_entry`. Select a symbol or
   known executable PC rather than assuming the entry is `main`.
   A stripped test ELF importing `__libc_start_main` illustrates the distinction.
   `--index-all` found the known `main` PC while the ELF retained unwind tables.
   Removing `.eh_frame` and `.eh_frame_hdr` with `objcopy` lost that root.
   Explicit `--entry` still worked in both files.
3. **A baseline cache can change owners in practice.** *(Fixed in Round 79:
   `tools/cert_round.py` guards existing manifests by `(binary_sha256,
   index_version, inputs_sha256)` unless `--allow-cache-replace` is set, rejects
   symlinked cache directories and non-regular `.cache.lock` files, pins writes
   to the locked `dir_fd`, and uses atomic no-clobber `os.link` on failed
   audits while preserving committed generations on unknown readback errors.)*
   A marked, nonempty
   directory passes the ownership check. A different `--baseline` binary SHA,
   schema or input fingerprint causes a cache miss, not a refusal. A new
   generation can then replace `manifest.json`, including on a failed
   lifter-expansion audit. The old generation's files remain but are no longer
   active. A temporary cache built with two different binary hashes reproduced
   the miss, manifest change and preservation of the first generation.
   `--save-candidate-cache` is a separate operation. Use one directory per
   baseline. A future fix should require explicit replacement or key the
   active manifest by identity. See `tools/cert_round.py:674-694,720-751,854-865,952-955,991-1000`.
4. **Managed index staging can publish to the final name too soon.** *(Fixed in
   Round 79: `crates/ir-cli/src/inspect/index.rs` stages into a private `0o700`
   directory pinned by FD with `CreateNew` writers via
   `PinnedOutput::from_dir_fd`, cleans up partial writes via
   `IndexOptions::publish_tracking`, reads premises through the pinned workspace
   parent, anchors project checks to the loaded directory FD and `(dev, ino)`
   identity, protects `manifest`, `facts`, `receipt_package`, and reserved
   workspace metadata across casefold directories, and writes `--profile-out`
   only after archive commit.)* File-backed
   inspection pins the final `--index-out`. In a directory with build provenance
   or accepted premises, the stage clones `IndexOptions` and changes only the
   path. The pin remains shared through `Arc<Mutex<...>>`. `publish` takes the
   pin before consulting the path. In a temporary directory with
   `workspace.build.json` and a preexisting destination, demo 08 replaced the
   destination with a gzip archive, then exited 1 because it could not open
   the missing stage. An independent profile write also follows archive
   publication. Use a fresh directory and check
   outputs after an error. Future code should pin the actual stage separately.
   See `crates/ir-cli/src/inspect.rs:853-892,918-955`, `crates/ir-cli/src/inspect/index.rs:687-718,724-754`
   and `crates/ir-index/src/driver.rs:259-265,1219-1234,1253-1277`.
5. **Workspace assumptions need stronger binding.** CLI premise acceptance
   passes `None` for expected image digest and base through the unbound helper.
   The MCP path can supply those checks. `rebuild_required: false` on an
   unchanged CLI operation describes that operation, not a fresh check of the
   deployed archive. Check the image and workspace state first. See
   `crates/ir-cli/src/workspace.rs:412-424`, `crates/ir-workbench/src/workspace/refresh.rs:330-354`
   and `crates/ir-cli/src/mcp/overlay.rs:205-227`.
6. **Two advertised MCP input sets do not match their handlers.** *(Fixed in
   Round 79: removed CLI-only `axioms`/`left_axioms`/`right_axioms` from
   `compare_functions` and `ram`/`init_reg` from `proof_compare` in both
   `crates/ir-cli/src/mcp/schema.rs` and `serde` deserialization in
   `crates/ir-cli/src/compare.rs` so calls return `-32602`, and changed
   `assumption_add` provenance enum from `observed_hypothesis` to
   `observed-hypothesis`.)* Inline
   `compare_functions` advertises axioms. `proof_compare` advertises `ram` and
   `init_reg`. The machine path requires raw ELF sides, not inline IR or the
   bound variants these tools construct. Use the CLI for pinned comparisons.
   Separately, `assumption_add` advertises `observed_hypothesis` but deserializes
   `OverlayProvenance` in kebab case (`observed-hypothesis`). Omit the optional
   provenance for the agent default if appropriate. Changing the published
   schema needs a compatibility decision. See `crates/ir-cli/src/mcp/schema.rs:135,585,722-723`,
   `crates/ir-cli/src/mcp/overlay.rs:81-95,521-526`, `crates/ir-index/src/overlay.rs:91-100`
   and `crates/ir-cli/src/compare.rs:225-254,302-333,918-933,1018-1027`.
7. **Some CLI inputs can be ignored or consumed as values.** *(Fixed in Round
   79: `crates/ir-cli/src/compare.rs` rejects unprefixed image/target flags in
   two-sided mode outside patch comparisons, and `crates/ir-cli/src/export_lean.rs`
   rejects flag spellings as missing option values.)* Unprefixed
   machine selectors in a two-sided comparison are collected separately and
   can go unused without a patch. Use explicit `--left-*` and `--right-*`.
   Several `export-lean` options call `next()` without checking for the next
   flag. A missing `--out` value can therefore turn an option spelling into a
   filename. See `crates/ir-cli/src/compare.rs:759-815,824-872` and
   `crates/ir-cli/src/export_lean.rs:228-298`.
8. **Proof diagnostics and budgets have gaps.** `proof lemma` detects duplicate
   names only among proved lemmas. Its text output indexes missing fields and
   can print `null` while omitting an inconclusive reason. Check JSON. Composed
   replay accepts solver limits, but the native replay uses a block budget.
   With `verify --axioms`, early returns bypass ordinary obligation tracing.
   See `crates/ir-cli/src/proof.rs:350-361,430-461,777-789`,
   `crates/ir-cli/src/verify/cli.rs:298-312` and `crates/ir-cli/src/verify.rs:149-153,429-432,448-527,650-682`.
9. **Query and audit scope varies.** The typed `--touches` interface caps
   landmarks and hops at 16; the CLI deliberately has a looser budget. A
   strided write's `--index-range` replaces rather than intersects recorded
   bounds. The ROM table audit scans above the upper bound only. Do not treat
   it as an underflow check. See `crates/ir-index/src/query/service.rs:17-28`,
   `crates/ir-index/src/driver.rs:378-387,698-712,959-963`, `crates/ir-index/src/audit.rs:397-404`
   and `crates/ir-cli/src/audit/rom_tables.rs:105-122`.
10. **N64 entry context and help channels differ.** `disasm` accepts MIPS
    context 1 as well as 0. N64 boot inspection requires context 0. The
    `inspect --n64` delegation supplies a sink for diagnostics that direct
    `n64` can send to stderr, including dossier help. These are separate
    interface decisions, not evidence that FR=1 is a valid N64 boot root.
    See `crates/ir-cli/src/disasm.rs:227-251`, `crates/ir-cli/src/n64.rs:175-182,493-505,638-645`
    and `crates/ir-cli/src/inspect.rs:746-748`.
11. **Live backends do not implement identical flags or outcomes.** Linux
    probe and diverge ignore `--max-steps`; mGBA uses steps rather than the
    event count. Linux `diff-exec` can exit 0 after reporting a mismatch. GDB
    checks a return boundary, not a full differential execution, and uses the
    supplied transfer kind. mGBA adapter help still goes to stderr with exit 2.
    See `crates/ir-cli/src/runtime/mod.rs:496-520,610-678,686-730`,
    `crates/ir-cli/src/runtime/gdb.rs:1093-1188`, `crates/ir-gdb-adapter/src/machine.rs:381-453`
    and `crates/ir-mgba-adapter/src/main.rs:65-66,87-112`.
12. **Failure does not imply rollback.** *(`trace import` alias guard fixed in
    Round 79: `crates/ir-cli/src/trace_import.rs` validates in memory and checks
    aliasing against `--input`, image path, and `--real` `pokeemerald.{gba,elf}`
    before atomic publication via `PinnedOutput`. Live `apply_revision` and
    `closed: true` semantics remain open.)* `trace import` validates a temporary
    file then renames it over the output without an input-alias guard. A live
    `apply_revision` preflights bytes but writes in batches. A later error can
    leave earlier writes in place. Starting another session does not restore
    the target. `closed: true` can accompany `cleanup_error`; inspect `reaped`
    and `detach_ok`. See `crates/ir-cli/src/trace_import.rs:237-264` and
    `crates/ir-cli/src/runtime/session.rs:1727-1758,1801-1806,1900-1985,2133-2157`.

### Names to consider only with a migration plan

No public command, flag, MCP tool or wire field was renamed. These alternatives
would change callers, so they are proposals, not accepted spellings.

| Existing name | Candidate | Reason and source |
|---|---|---|
| MCP `compare_functions` / `proof_compare` | `compare_ir` / `compare_bound_functions` | Distinguish inline text from a bound image or revision (`crates/ir-cli/src/mcp/standalone.rs:30-34`, `crates/ir-cli/src/mcp/proof.rs:35-58`). |
| `workspace refresh` | `workspace publish` | The command republishes supplied artifacts, not a fresh analysis (`crates/ir-cli/src/workspace.rs:133-230`). |
| `workspace assumption` and MCP `assumption_add` | `workspace proposal` and `proposal_add` | Storing a proposal is not accepting a premise (`crates/ir-index/src/overlay/stores.rs:123-155`, `crates/ir-cli/src/mcp/overlay.rs:81-95,205-211`). |
| Overlay `--revision` | `--expected-rev` | A write precondition, not a request to read a past image (`crates/ir-cli/src/overlay.rs:19-43`, `crates/ir-workbench/src/workspace/tx.rs:1012-1113`). |
| Patch `--rom` | `--gba-rom` | Distinguish a GBA cartridge from `--n64` (`crates/ir-cli/src/patch.rs:19-29,284-308`). |
