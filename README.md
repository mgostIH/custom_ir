# custom_ir

A pure-Rust, multi-level binary IR for lossless lifting, verified simplification
and static analysis of machine code. The first real target is the Game Boy
Advance (ARM7TDMI: ARM and Thumb); VR4300 (N64, big-endian MIPS III) and an
x86-64 subset share the same core. `cargo test` needs no ROM, emulator, external
solver, prover or Python: SAT and SMT queries run in-process on the sibling
pure-Rust `sat_solver` checkout. Linux x86-64 runtime integration tests use
GCC to build small guest fixtures.

## The four levels

| Level | What it is | Guarantee |
|---|---|---|
| **L0** machine-faithful lift | Flat SSA micro-ops with explicit flags and ordered register, memory, device, trap and barrier events; byte provenance kept in a side table | Exact architectural replay against the same host (registers, flags, memory accesses, traps, event order; not cycle timing) |
| **L1** canonical SSA | Block parameters instead of phis, registers promoted to SSA, memory and MMIO still ordered events; equality saturation over 140 egglog rewrite rules | Every rule is checked by Z3 at concrete widths and by Lean; `canonicalize` runs the IR `verify`er on its result. SAT/SMT translation validation of L0→L1 is opt-in and scoped to acyclic bitvector CFGs: cyclic and floating-point functions are rejected, never weakened |
| **L2** evidence | Value ranges, stack frames and def-use webs, register/memory effects, a Retypd-style type solver, global layouts, and a streaming whole-ROM index | Additive side tables: L2 never rewrites L0/L1 |
| **L3** contract-bound summaries | A callee replaced by a verified summary only under an explicit, byte-matched project contract and receipt | A separate projection; the lossless levels are unchanged |

## Workspace

```mermaid
graph LR
  core[ir-core] --> eval[ir-eval]
  core --> common[arch-common]
  core --> fuzz[ir-fuzz]
  eval --> passes[ir-passes]
  common --> passes
  common --> gba[arch-gba]
  eval --> gba
  common --> others["arch-mips / arch-x86"]
  eval --> cranelift[ir-cranelift]
  passes --> analysis[ir-analysis]
  analysis --> index[ir-index]
  index --> report[ir-report]
  analysis --> sat[ir-sat]
  cranelift --> sat
  analysis --> lean[ir-lean]
  gba --> image[gba-image]
  gba --> replay[gba-replay]
  analysis --> replay
  cranelift --> replay
  report --> cli[ir-cli]
  index --> runtime[ir-runtime]
  runtime --> cli
  runtime --> adapter[ir-linux-adapter]
  runtime --> mgba[ir-mgba-adapter]
  sat --> cli
  image --> cli
  replay --> cli
  others --> cli
  sat --> save[emerald-save]
  image --> save
  replay --> save
```

`emerald-save` is a leaf: no crate depends on it. `ir-fuzz` itself needs only
`ir-core`; its oracle tests drive `ir-eval`, `ir-passes`, `ir-cranelift`,
`ir-sat` and `ir-lean` as dev-dependencies.

| Crate | Role |
|---|---|
| `ir-core` | AST, verifier, mnemonic-first text format, provenance, SMT-LIB2 exporter |
| `ir-eval` | Reference interpreter, `MachineEnv` host trait, softfloat |
| `ir-passes` | L0→L1 canonicalization, CSE/DCE, egglog saturation with per-ISA rule packs |
| `ir-analysis` | L2 core: values, frames, effects, Retypd solver, layouts, discovery, mem2reg, L3, project contracts |
| `ir-index` | Whole-program streaming analysis (`whole`), Schema V34 gzipped NDJSON index, QIDX v15 typed `StatsSummary` cache (`IRQIDX\x0f\0`), closed typed `QueryRequest`/`ValidatedQuery` API (unconditionally free of `ir-sat`/solver/JIT crates) |
| `ir-report` | Text briefs, NDJSON dossiers, slice focus, project overlays, borrowed `PseudoPlan` pseudocode planner/renderer |
| `ir-protocol` | Target-adapter wire contract, machine traits, `EventPayload`, `PartialState`, `ProbeSpec`, `CheckpointStore`, `EvidenceLevel`/`AttestationReport`/`ThreadInfo`, and `IRPB\x07` binary framing/codec (depends only on `arch-common` and `ir-core`) |
| `ir-image` | Verified ELF (including bounded `ir-image::dwarf` notes), PE, N64, and GBA byte loaders and admission behind sealed `StaticDispatchView` / `NumericView` |
| `ir-workbench` | Sealed machine claims (`ir-workbench::claim`), checked frame-crossing orchestration (`ir-workbench::frames`), `evidence` selection/proposals (`custom-ir-proof-propose-v2`), index/trace bridges, and evaluation status |
| `ir-runtime` | Pure safe Rust dynamic execution & observation engine: branch-aware `EventJournal`, `IrEvalMachine`, `diff_exec`/`find_divergence`, and rollback orchestration over `ir-protocol` (`IRPB\x07`) |
| `ir-linux-adapter` | Linux x86-64 live observation and mutation of a launched child; the `ptrace` and OS boundary is isolated in `sys.rs` |
| `ir-mgba-adapter` | Reversible GBA (ARM7TDMI) live observation, watchpoints, key schedules, and savestate/savedata checkpoints over mGBA; the C FFI boundary is isolated in `ffi.rs` and `c/mgba_shim.{h,c}` |
| `ir-gdb-adapter` | Pure-Rust (`#![forbid(unsafe_code)]`) GDB RSP client bridging TCP stubs (QEMU, hardware debuggers) to `IRPB\x07` with mandatory pre-`Hello` executable-byte attestation, watchpoints (`Z2`–`Z4`), `Z1` fallback, async `\x03` interrupt, and bounded thread enumeration |
| `ir-sat` | SAT/SMT over the sibling `../sat_solver` (`sat-cdcl`, word-level `sat-smt`): exact equivalence and contract verification with certificates, RAM translation validation, path projections, symbolic abstraction, indirect-target resolution, `check` (reachability and assertions), offline SMT-LIB2 solving |
| `ir-cranelift` | Native JIT/AOT from verified IR; isolates the native invocation boundary |
| `ir-lean` | Lean 4 export: syntax, operational semantics, rule proofs, analysis certificates |
| `ir-fuzz` | Seeded verified-IR generator and the five-oracle differential test |
| `ir-cli` | The `custom-ir` binary: `inspect`, `query`, `audit`, `eval`, `runtime`, `overlay`, `patch`, `trace-audit`, `trace-diff`, `read-bytes`, `search-image`, `verify`, `check`, `why`, `compare`, `learn`, `mcp`, `n64`, `elf`, `pe` |
| `arch-*` | Lifters: `arch-gba` (ARMv4T plus GBA bus), `arch-mips` (VR4300), `arch-x86` (x86-64 subset) |
| `gba-image` | Verified GBA cartridge images: ARM32 ELF admission, ROM/ELF byte agreement, executable ARM/Thumb ranges, `--checkout` resolution |
| `gba-replay` | mGBA trace replay through L0, canonical and fact-guided L1, and native code |
| `emerald-save` | Self-contained Emerald save-sector showcase and button-input solving (leaf crate) |

## Quickstart

```sh
# Offline gate (what CI tier 1 runs)
# CI checks out exactly this commit in the sibling sat_solver checkout.
sh tools/check_solver_pin.sh --print
sh tools/check_solver_pin.sh
# Pre-review shortcut: fast unit and invariant harnesses, MCP contract matrix,
# and runtime contracts. Omits standalone archive stress and solver proofs.
tools/fast_gate.sh
# Full certification:
cargo test --locked --workspace --no-fail-fast
cargo clippy --locked --workspace --all-targets -- -D warnings

# Inspect the embedded fixtures (no external files)
cargo run --release -p ir-cli --bin custom-ir -- inspect --fixture thumb --format brief
cargo run --release -p ir-cli --bin custom-ir -- n64 --fixture --format brief
cargo run --release -p ir-cli --bin custom-ir -- verify --demo GetCameraCoords --sat   # embedded ELF fixture
cargo run --release -p ir-cli --bin custom-ir -- check \
  --ir crates/ir-cli/src/verify/data/sanitize_item_id.ir --bounds bb0:%3 --assert 'bb0:%3 <= 376'
```

For live Linux x86-64 `runtime` commands, build the CLI and its sibling with
`cargo build --locked --release -p ir-cli -p ir-linux-adapter`. For live GBA
`runtime` commands (`--rom` / `--real`), also build `-p ir-mgba-adapter` with
`MGBA_BUILD_DIR` pointing at an mGBA CMake build directory. To select a
different adapter, use `--adapter PATH` or `CUSTOM_IR_PTRACE_ADAPTER` (in
that order). Live commands execute the supplied ELF, not a sandboxed copy.

### Proofs, samples and replay

Use `verify --format json --require exact-total` in automation. Exit 0 means
equivalence **and termination under the stated contract**. A partial inductive
proof, a fuzz pass and a concrete replay match do not pass that gate. An exported
receipt belongs to one image and function extent; the `.ir` specification can be
re-proved on another build. `verify --scaffold-contract --elf ELF --rom ROM
--symbol NAME` can suggest literal-pool `from_rom` entries and a private stack
window. These are editable starting values, not verified preconditions.
GBA contracts admit only physical EWRAM/IWRAM as byte-writable RAM. I/O writes
require an MMIO declaration; RAM mirrors, saves, cartridge GPIO and the EEPROM
window are not ordinary bytes. `from_rom` requires matched backing bytes.

`inspect --emit-ir` and `n64 --emit-ir` in text mode do not run type inference.
Use `--export-ir FILE` for a single parseable function. `check --format json`
reports path observations, not whole-function equivalence. Its `receipt_applications`,
`guards` and `retained_calls` distinguish replacing a call from proving its guard.
`--bounds return:r0` joins all explicit or frame-proved semantic return exits
(never falling back to a literal `return:` block label); choose `bbN` to
inspect one specific exit. For O32 use `check --n64 ROM --entry ADDR`;
quote operands such as `'return:$v0'` in the shell. Load checks keep their trap branches.

`custom-ir check --require-reachable` requires a replayed site witness in
addition to a successful proof. The report separates `verdict` from
`site_reachability`: a vacuous `proved` at an `unreachable` site still fails
the requirement (`reachability_requirement: not_met`). `custom-ir dep`
distinguishes value dependence (the observation differs on runs that both
reach it) from execution dependence (the selected input changes whether the
site is reached).

`custom-ir compare --left-ir a.ir --right-ir b.ir --format json` compares
verified L1, not file contents. For closed x86-64 discovery L1 use
`--left-elf FILE --left-symbol NAME` and corresponding right options, or
`--left-pe`/`--right-pe`. `--observe return` compares exits, including control
targets, trap reasons, first memory faults, returned values and selected `--register`
cells (default: first ABI result for binaries), plus trap notifications in host
order. A notification continues; a trap exit terminates. `events` adds ordered host
requests and snapshots; `ram` also compares final public RAM, including writes
before a trap. Match inputs by parameter position, register ID, byte address and
host-read `(ordinal, width)`. x86-64 comparisons include architectural exceptions
by default. `--canonical-inputs` instead requires canonical nonwrapping accesses
and near targets and cannot be combined with receipts. Loader immutable bytes override
RAM on each side; stores touching them fault. `--private-stack REG:BYTES:ALIGN`
hides a frame; `[SP-BYTES, SP+8)` must be nonwrapping, disjoint from both
immutable images and, for binaries, within one canonical half. Use
`--left-table` or `--right-table` for explicit immutable bytes. Symbolic
reads use exact loader and overlay bytes within the segment work budget.
See `help compare` for premises.
`Equivalent` requires complete paths (optionally after bounded loop
specialization and explicit `--zero-extend REG:BITS` entry premises enforced in
both SAT and replay) or lockstep induction. `Divergent` includes
one input and two concrete replays (printed with architectural register names
and hex values alongside exact JSON fields). Incomplete checks return `Unknown` (exit 2).
`--assert`, `--bounds` and `--reach` instead run independent `check` queries.
This byte-RAM host requires aligned, nonwrapping accesses but does not check
48-bit canonical addresses for memory or near targets. Stores skip immutable
bytes without faulting on immutability, updating the other bytes. Agreement
is not behavioral equivalence. `DifferentOuterBounds` reports unequal
enclosures, not necessarily different reachable values.

`check --project DIR` admits proved receipts and uses guarded bounds only where
the caller discharges the guard, without replacing the call. A reachable
observation can report `INDEPENDENT` when the selected input register is unread.

N64 boot memory is mutable by default. To assume only selected bytes immutable,
repeat `--immutable-boot-rodata START..END` with hexadecimal guest ranges, or
use `--project DIR` with `"immutable-boot-ranges"` in the manifest's `contracts`
and `"memory": [{"start": …, "end": …, "kind": "immutable"}]`. Supply integer
guest addresses in the sign-extended boot mapping; `end` is exclusive. This
assumption is about mapped RDRAM, not about the ROM file. The broader
`--immutable-boot-payload` also freezes boot-time copies of writable data.

`query INDEX --stats` prints the index census. Append `--top-globals N`
to include ranked objects and `--format json` to produce one JSON document.
MCP `index_stats` uses the same `top_globals` and `format` options (default
`text`). To cap query witnesses, use `--witness-limit N` or request all with
`--all-witnesses`; `--limit N` is specific to `--open-breakdown`. To cap
audit findings use `audit ... --max-results N`.

`query INDEX --indirect-sites` includes sites with no recovered destination.
`--open-only`, `--witness-limit`, and `--all-witnesses` restrict or expand the listing;
`--list-functions` enumerates indexed functions by entry address, and
`--open-breakdown` partitions open indirect sites into seven mutually exclusive
evidence buckets (text or `--format json`). Add `--by-loss` to group by transfer
shape, blocker, receiver kind, frontier ownership and exhausted budget. Use
`--limit N` per group or `--all-witnesses`; MCP `open_breakdown` accepts
`by_loss`, `witness_limit` and `all_witnesses`. CLI and MCP output match byte
for byte when untruncated. Even `all_witnesses` respects the MCP output cap
(default 64 KiB); check `truncated` before parsing JSON, or raise the server's
`--max-output-bytes` or use the CLI. A native return encoding is
not a proved return. Older indexes without encoding diagnostics keep those
sites under indirect jumps. `why INDEX --site 0xPC` shows the recorded first
rejection alongside the loss frontier. Snapshot evidence in a brief annotates
live machine sites; it is not a proof premise.
`--verbose` includes index assumptions. See [PROFILE §10](PROFILE.md#10-round-8-bounded-comparisons)
for a measured example of choosing a narrower contract.

In index schema V18, a computed call or frame-verified virtual tail jump
(`IndirectJump` leaving at the entry stack pointer with the return address in
place) through a dispatch slot, `*(*(obj + vptr) + slot)`, records the slot
displacement and, when known, the non-stack `vptr` displacement, printed as
`slot=+0x30 vptr=+0x0` (`vptr=?` when unknown or loaded from a stack slot). Its
candidates are the slot words that decode to a known entry, read from
read-only tables stored at that `vptr` displacement (at any displacement when
it is unknown) whose prefix of known entries or zeros reaches the slot, or from
metadata-headed fat-pointer trait vtables (`[drop_or_null, size, align,
method_0, ...]`, stored or passed as read-only table arguments, matching
method slots `>= 3` and `drop` slot `0` when `vptr != +0x0`); table scans
stop at recorded table starts. Retained witnesses, capped per site, name the
table, the storing function and the slot address. A negative or unaligned slot,
or a transfer without a fixed context, corroborates nothing
(`slot_extent_not_checkable`). When discovery's own proof closes a call site,
the row is `Exhaustive` and carries no unproved slot or writer metadata. The
join's own candidates are never exhaustive. A class whose constructor the index
does not contain can add targets. So can a pointer already adjusted to a base
subobject, which reads at another displacement than the constructor's store. A
table whose prefix runs through code the catalog never admitted, such as a leaf
method without unwind data, stops at that word.

Library indexes (`--index-exports`) also carry bounded dispatch
table prefixes for immutable table addresses written by exported routines.
With `--link`, a caller's known object initializer can supply the table used
at a specific indirect site. The resulting `linked-library` candidate names
the library's table and slot; it does not close the site or prove it executes.
An unresolved slot or conflicting initializer is not a linked target.

Whole-program indexing also runs a bounded backward demand
value-flow pass over transient canonical L1 summaries (`ir-analysis::codeptr::flow`
and `ir-index::whole::codeptr::flow`) to corroborate open dispatch sites from
constructor/factory return stamps, virtual-method `this` bindings, local/caller
stamps, parent→child fields, finite-stride elements, and immutable
initialized-word chains. `--link` carries bounded receiver and return stamps
with their installation witnesses. `why --indirect-site` identifies the
library and original export, store and table addresses. `query INDEX
--function NAME` pairs observed receiver table stores with inferred shapes;
these observations are not declarations of C types.

An exact, nonescaping pointer argument to a leaf helper can leave unrelated
stack slots private. Unknown extents and live return aliases do not qualify.
A singleton callback cell needs an accounted write set across the catalog
discovered from all loader roots, not a claim that every image byte was
decoded. Selected roots, explicit function limits, project overlays, unknown
stores and unresolved transfers disable this inference. Candidates assume
no external runtime registration override. All value-flow candidates are `Corroborated`,
never `Exhaustive`; they cannot exclude other runtime targets.

`why --indirect-site` distinguishes observations of mutable callback
writers from a closed image catalog. A callback may be grounded by the
same object passed to a setter and reader or by matching typed field
layouts, never just the callback's byte offset. It shows when a data pointer travels
separately from a method table, and which primary or secondary words survive
publication of a fresh object. `fresh_except_escaped_to` lists the publication
cells and intervening calls. A `buffer_offset` identifies a slot relative to
the pointer loaded from the cell. An unknown alias, drain, or unresolved use ends
that derivation. None of these observations excludes other targets.

Runtime packs are opt-in declarations,
not proofs of runtime bytes: `noreturn` ends the normal continuation and
`FreshRegion` describes bounded allocation results. `make_project.py
--include-local-symbols --elf ELF` opts into binding unambiguous local runtime
symbols. ABI reports distinguish banked FP/vector lanes from other register
effects; a possible clobber is not a definite result.

### Interactive binary analysis

- `query --find` searches indexed and demangled names, including PE imports
  and RTTI objects. Use `--xrefs` for references to a target, `--refs-from` for
  references from a function, and `--call-sites` for known direct calls and
  their recorded arguments. `query INDEX --batch --keep-going --batch-format
  jsonl` retains the session across request errors.
- `read-bytes` reports initial mapped image bytes and decoded previews; it
  does not read live process memory.
- `eval` runs sandboxed IR with explicit inputs. Use `--entry TARGET` or
  `--symbol TARGET` for a single machine run. Repeat `--mem ADDR=HEX` to
  supply writable bytes at hexadecimal guest addresses (256 regions, 1 MiB
  total). The synthetic stack and return remain in place. Overlaps with
  code or other mappings are rejected, and gaps stay unmapped. This option
  cannot be combined with snapshots, seeds, batch runs or `--ir`.
  MCP `eval_function` accepts `entry` as an address or symbol name and
  `memory` as an array of the same inline `ADDR=HEX` strings, never paths.
  The same region and byte limits apply.
  For `eval_snapshot`, an optional `entry` checks the captured entry point;
  it does not redirect execution.
  `eval --eval-call-sites`
  evaluates indexed call sites in a batch; combine it with `--write-overlay`
  to save presentation findings. `--snapshot TRACE --snapshot-id ID` replays
  an `ir-trace` v2 snapshot (optional `--reg` overrides, failing closed on
  unmapped reads and stale code overlap); `--seed FILE` replays a SAT seed
  emitted by `check --reach --emit-seed` (also supported inline in MCP). Snapshot base is adopted by default;
  use `--base auto` explicitly or supply a base to override. `--stop-at`
  observes an intermediate PC; `--smt-concretize` attempts to resolve
  symbolic outputs. A stopped or unmodeled run is not a return.
- `opt` applies standalone L1 passes (`--simplify`, `--cse`, `--saturate`,
  `--smt-prune`) and emits `ir`, `pseudo`, or `ir-json`. `custom-ir opt --validate`
  reports per-pass translation validation under ordered
  host-event semantics, including unsupported comparisons. Saturation
  reports why it stopped. `eval --ir` runs standalone L1 in a bounded
  sandbox without a guest image or a return sentinel.
- `custom-ir challenge` checks a register observation at the selected
  instruction's pre-effect phase. Counterexamples are verified by replay;
  open control flow can make the result unknown.
- `custom-ir audit INDEX` runs whole-binary semantic property audits (also
  exposed over sandboxed MCP): `--outlier-callers` (statistical call-site
  constant-argument outliers), `--arithmetic-anomalies` (bounded SAT dead
  conditional edges and replay-verified reachable `div0`), `--rom-table-targets`
  (bounded OOB dispatch-table scans for writable RAM landings), and
  `--blast-radius --function SELECTOR` (stride-preserving global write overlap
  and downstream readers). Use `--site 0xPC/ctxN` to restrict the writes.
  Only completed writes contribute overlaps. Check the separate unbounded,
  unmapped, unsupported, interrupted and not-attempted counts before
  interpreting an empty result. Pointer cells identify storage, not pointees.
- `custom-ir query INDEX --field-deps TARGET --offset +0xN` lists exact field
  and bounded element starts first. Possible unbounded modular matches have
  their own section (`possible_unbounded` in JSON).
- `custom-ir n64 PATH` and `custom-ir n64 --n64 PATH` inspect the same boot
  payload. A 32-bit entry PC is sign-extended; `/ctx0` is optional.
- `custom-ir why` explains analysis decisions, including guarded return
  facts, SMT proofs, L3 refusals, and `--indirect-site --trace FILE` dynamic
  witness integration. It reports the projection, bounds
  evidence, and pruning policy behind the explanation.
- `learn` learns finite-state machines from lifted code across ELF, PE, GBA,
  and N64 images (`o32`, `aapcs`, `sysv`, and `win64`). It supports stack
  and link returns, and state in RAM or register cells; a symbolic result
  is scoped to the declared machine and reset contracts.
- `overlay init` creates a sidecar; `overlay import-c`, `overlay import-dwarf`,
  and `overlay import-trace` (tagging dynamic observations strictly as
  `"observed-hypothesis"`, never proof premises) bring in declarations and
  hypotheses. Pass `--overlay` to apply names, types and notes as presentation
  data, not proof premises.
- `trace-diff --include TRACE... [--exclude TRACE...] [--min-hits N] [--index INDEX]`
  isolates observed functions, PCs, transfers, receiver probes and memory ranges.
  With `--index`, each matched function also lists its static `--field-deps`
  effects, writers, global accesses and call counts, including unsourced calls.
  Use `why --indirect-site --trace FILE --verify` to check nominations against
  recorded static premises, and `query INDEX --layout SELECTOR --trace FILE`
  for observed-runtime field activity and optional `--snapshot FILE` values.
  See [trace semantics and MCP inputs](tools/trace/README.md#comparing-captures-checking-nominations-and-inspecting-live-fields).
- `trace-audit INDEX TRACE` compares `image_sha1`-bound `ir-trace` v2 runtime
  edges, vptr samples, and call samples against indexed `indirect_sites` under
  strict existential (`W ⊆ T ⊆ U`) semantics, separating `newly_witnessed_open`
  inventory gaps from true `DISCREPANCY` exclusions of closed/proved sets. Thin
  starter shims live in `tools/trace/` (`linux_trace.py`, `mgba_trace.lua`,
  `mgba_to_ir_trace.py`, `win64_frida.js`). The Linux adapter supports
  graceful `--max-stops` flushing with `truncated=true`, opt-in `--keep-aslr`,
  and `tools/trace/linux_trace.py --pointer-chase-depth` to follow aligned
  pointers from entry registers and captured pages for up to two hops within
  snapshot bounds. Pointer chasing is opt-in.
- `inspect --format pseudo` renders structured, contract-scoped pseudocode
  (eliding ABI-dead flags, balanced private spills and synthetic PC bookkeeping
  under its disclosed ABI premise, with `--pseudo-strict` preserved as the 1:1
  verbatim L1 audit view). Opt-in `--smt-prune` runs bounded `sat-smt`
  dead-branch pruning and proved-constant annotation on exact projections;
  `--trace FILE` overlays existential `observed-trace` hit counts and RTTI
  witnesses. `--format ir-json` exports deterministic machine-readable L1 IR
  JSON (`ir_json_version: 1`), attaching indirect-site evidence to blocks.
  Multi-return calls render dataflow-derived multi-register outputs, and
  frame-ready open virtual tails lower as tail calls when sound.
  Compact indirect calls show statically corroborated singleton targets
  inline and reference shared contract notes in the function header.
  `--root-only` limits printed bodies to the requested roots; field-budget
  fallback retains lifted IR and effects with partial types. Round 66 adds
  sound non-strict compression (`FP0` policy hoisting, `sse_status`/`sse_complete`,
  `insert_low8`/`insert_low32`, exact `post`/`in` call interning, visible
  retained-state `push_return`/`commit` summaries), flat pseudo windows
  (`--around-pc`, `--blocks`, `--radius-blocks`, `--limit-blocks`, incl. N64 CLI
  and MCP), and slice-to-pseudo projection (`--slice-to`/`--slice-from --format pseudo`). MXCSR-control
  guards are separate from unmodeled instructions; `--assume-default-mxcsr`
  omits those guards under the default-control precondition.
  Use `--slice-to` for a backward slice or `--slice-from` for a forward
  slice, as text or JSON. Use `--specialize` to discover internal constants,
  optionally repeating `--specialize REG=VAL` for known entry registers.
  Specialization preserves precise fault snapshots and uses `eval`'s immutable
  ELF/PE mappings rather than static import bindings.
  Non-strict ABI pseudo may omit ordinary fault snapshots and dead flags;
  `--pseudo-strict` shows the precise residual. `--closed-image` enables
  symbolic stack and flat byte-RAM forwarding, assuming exact local calls
  and fault-free, unobservable immutable reads. For N64, opt into immutable
  boot bytes with `--immutable-boot-payload`; replay with `eval --ir` and
  `--include-initial-data`. Cartridge replay takes `eval --real PATH --ir FILE`.
  Keep the emitted `0xPC/ctxN` site annotations with the IR: replay uses
  the instruction set at each call and fault, including ARM/Thumb transitions.
  Regenerate older PC-only exports before replay.
  ELF/PE `--inline-leaves` splices verified leaf paths with proved return
  targets, retaining calls with unresolved frame bounds or opaque data.
  The ABI premise excludes image aliases in the 4 KiB below entry SP.
  `--include-initial-data` admits writable bytes only at entry.
  In `opt` and specialization, `--probe` (included in `--saturate`) proposes
  word identities by sampling and rewrites only on a sat-smt UNSAT proof.
  MCP `specialize_function` accepts optional `regs`, `strict` and `inline_leaves`;
  both it and `opt_ir` accept `probe`. Use `why --indirect-site`
  (and MCP `explain_why` with `kind: "indirect_site"`) to inspect flow evidence and loss frontiers on
  open indirect call/jump sites.
- `mcp` serves a retained Schema V34 archive or QIDX v15 session over stdio.
  Configure `--index`, optional `--cache`, the guest image, optional
  `--project` receipts, and optional `--trace` sidecar at startup. Sandboxed
  analysis accepts zero request-supplied filesystem paths. Tools include
  `check_reach`, `check_bounds`, `check_assert`, `check_depends_on`,
  `decompile_pseudo` (with opt-in `smt_prune`), `export_ir`, `eval_snapshot`,
  `slice_function`, `specialize_function`, `open_breakdown`, `opt_ir`, `eval_ir`,
  `compare_functions` (inline `left_ir`, `right_ir`, optional `options`), and
  `learn_machine`. Index-backed responses carry compact metadata (`contracts_sha256`
  and `contracts_count`); full contract prose is exposed via `initialize`, `index_stats`,
  or opt-in `include_contracts: true`, while inline-IR `check_*` calls return `metadata: null`.
  The bound session also supports optimization validation,
  observation challenges, and analysis explanations with CLI output parity.
  `decompile_pseudo`, `export_ir`, `slice_function` and `specialize_function`
  accept `assume_default_mxcsr`, `root_only` (default `true`) and `max_functions`
  (for parity with `inspect --max-functions N`). Except for specialization,
  these tools accept `view` (`canonical`, `guided`, or `clean`).
  `mem2reg: true` implies `view: "clean"` with private stack promotion
  and excludes `strict: true` and explicit non-clean views. GBA and N64
  also accept `assume_aligned_loads: true`.
  MCP `selector` and `target` are aliases with parity.
  Overlay writes require opt-in `--writable-overlay`; it
  enables `annotate_symbol`, `define_struct` and `add_site_note` against the
  bound sidecar.

`query INDEX --function NAME` accepts scoped Rust v0 (`_R...`) selectors.
Decoded paths include inherent and trait methods, while the output retains
the original symbol. The query prints two kinds of register facts under
separate headings. *Return values* are proved at every modeled return of the
function, for any caller (or only for calls that establish a stated link
mode). *Known-caller arguments* describe what known direct call sites hold in
each input register: evidence about those sites, never a premise, and silent
about unknown callers. A row marked `unmodeled-instruction` has, in its body or
below it, an instruction the lifter could not translate: it describes the
modeled instructions only and proves nothing kept across a call to it.
`--transitive-effects NAME` walks proved direct calls and reports the subtree,
what it did not follow, and the globals touched locally and below;
`--call-paths FROM TO` lists the shortest proved direct call chains, and a
missing path is not a proof of unreachability. `--max-depth N` bounds both.
`query INDEX --unknown-causes` says why rows have unknown memory effects:
per recorded cause (an address with no place form, a chain past three
loads, a region or export limit, an unresolved transfer, and so on), the
number of distinct flagged rows that reach a row with that cause through
recorded direct calls, and the roots with the most such rows. It is
reachability over the call graph, not a proof about any one call.

`query INDEX --explain-unknown NAME` explains one row (text, or `--format
json`): its recorded local causes per direction, its recorded direct callees
that carry an unknown flag (with their own causes and call sites), direct call
targets with no row in the snapshot, and one shortest recorded call path to
each reachable row with a cause. Since schema V14 a row also records up to
four sites per direction of its own causes (block, operation or call, and the
instruction's address), which `--explain-unknown` and `--function` list.

*Return origins* in the same record say where a returned address points,
relative to the function's entry state: null, a global or an element of a
table, an entry register, or a word loaded from a cell or through a pointer
(three path segments at most). A segment written `(+0x4)+` stands for one or
more loads through the same cell displacement, as a walk of a linked list
leaves; rows also list such regular-path may-accesses of their summary. An
element may be bounded: a progression of at most 64 KiB from its place, where
the value analysis bounds the index. A register that only ever returns
constants is left to its return values. *Return remainders* name a result
that is an unsigned remainder by an entry register, so a caller passing a
nonzero divisor learns the bound. *Out-writes* name fields `[entry r0 +0x8]`
that every modeled return leaves written, with the stored value's bounds or
the places it points at; each holds where the field's address is a multiple
of its size in plain RAM (one address per byte, keeping what is written).
Under `--index-private-stack-values`, a caller that lends a private frame slot
to such a callee may read the field back; rows doing so are
`guarded-effects`, and (V14) of their local accesses only those whose address
may rest on such a reload carry the private-stack caveat. `custom-ir diff A.index B.index --summary` totals what
changed between two snapshots: rows gaining or losing each flag, facts (including
indirect-site dispatch slots when both snapshots carry them), `via_call`
witnesses, matched-row structural type-signature totals (`input_types`,
`output_types`, `shapes`, summarized without counting toward
`changed_functions`), and the most changed functions.

Discovery takes a constant jump to another root, or to an address the
decoder refuses, as a tail call when it leaves with the entry stack pointer
and the return address in place under the frame contract: a call whose
continuation returns. The index header states this rule. Live reports and the
index judge the same entries, so they agree on which jumps are tail calls. On
x86-64 a jump through a linkage stub's bound slot is a tail call of the import.

A callee may be summarized for a range of entry values a call site proves
(an argument masked to 16 bits, say), besides exact constants; the caller's
row is then marked `range-specialized-effects`, and the callee's own row
stays the summary for any caller. `--global-struct` and `--who-touches` take
`--selector-breakdown`: the scalar constants known direct callers pass in the
ABI's argument registers to the functions touching each field, observed
evidence unpaired with individual accesses and not exhaustive. Groups without
address-sized constants come first, then those not truncated to a byte or
halfword, then those with the fewest nonconstant call sites.

`query INDEX --field-accesses SELECTOR [--offset +0x4] [--writes-only]`
lists observed sites for a global, pointer cell, dispatch table or function.
`--field-writers SELECTOR` is shorthand for `--field-accesses SELECTOR --writes-only`.
Use `fn:NAME` or `global:NAME` to disambiguate exact names, including hex-looking names.
Append `:rN` to a function to select an input register explicitly. `direct`
names the operation itself; `via-dispatcher` names a known direct caller
whose **same call site** supplied constants satisfying the recorded branch
tests. Unknown selectors retain the conditional direct operation but do not
qualify as dispatcher routes. This is not an execution proof or
an exhaustive list. `--layout SELECTOR` groups fields with observed widths,
Retypd hints, table installations and sample readers/writers. A nested stamp
can also be a secondary table; these observations do not declare a C type.
`truncated` flags an incomplete field or slot inventory anywhere in the image.

Repeat `--touches LANDMARK` to find entries within `--hops N` indexed calls
(default two) of **every** landmark. Use an entry, symbol, hardware register,
address, `START..END` or `START..=END` byte range, or `SELECTOR+0x4` field.
A field binding costs its actual call hops. Other callers of the same accessor
do not inherit that binding.
Results include shortest call-site paths (indirect candidates are conditional), ranked by total then maximum
distance. `--trace FILE` requires an observed candidate entry PC, not an
observed path. All three queries accept `--format text|json`. MCP exposes
`query_field_accesses`, `query_layout` and `query_touches` (one to sixteen
`landmarks`, at most sixteen `hops`); only startup can supply a trace.

A project whose manifest lists `"declared-callee-contracts"` may declare in
`facts/contracts.jsonl` what a function does, for a host or firmware call the
lifter cannot model: one object per function with `address` `[context, pc]`,
an `evidence` label (at most 1 KiB; a project holds at most 4,096 of these
objects), the registers it `reads`, `writes` and `must_write`,
`memory_reads` and `memory_writes` (`"none"`, `"unknown"`, or `{"ranges": [...]}`
of `{"register", "start", "end"}` offsets, `{"walk": register}` or absolute
`{"start", "end"}` bytes), and `returns` bounds (`{"register", "max"}` or
`{"register", "remainder_by"}`). `"noreturn": true` declares a function that
never comes back; it then names no written register and no return bound, and
a caller's path ends at the call. Every register not in `writes`, the stack
pointer included, comes back as passed; a written register without a bound
holds `havoc`, any value, which nothing executes or proves through. The
index, and live `inspect` and `n64` reports given the same project, analyze
that body in place of the lifted one and mark every row resting on it
`declared-contract`: an assumption of the project, checked against nothing
in the image. Where the ABI's return pops the stack (x86-64), a returning
declared body pops it too; live inspection refuses declared bodies there. A
declared absolute range is one access at a bounded index.

Checked compositional callee receipts use the **v5** package
formats — `custom-ir-receipts-v5`, `custom-ir-proof-dag-v5`, and
`custom-ir-verify-v5` — admitted and rechecked by `ir_sat::receipt` (rebuilding
obligations, eager CNF/DRAT checks, SMT UNSAT re-verification, exhaustive
enumeration, and inductive proof DAGs on every reopen). Legacy
`facts/summaries.jsonl` receipts and hash-only seals are rejected rather than
upgraded. **Schema V34**, **QIDX v15** (`IRQIDX\x0f\0`), **IRPB v7**, and
**`custom-ir-proof-propose-v2`** are clean cutovers with zero legacy shims;
`InstalledMode::CapturedTarget` witnesses (including bound `linked_import`
crossings) and negative-`vptr` `secondary_rtti` witnesses are strictly
corroborating (`observed_vptr_stability = false` on `CapturedTarget`, never
excluding).

### Real Emerald ROM

Real runs read `pokeemerald.elf` and `pokeemerald.gba` (SHA-1
`f3ae088181bf583e55daf962a92bb46f4f1d07b7`). Use `--real DIR` or
`--real --checkout DIR` with `inspect`, `check`, `eval`, `audit`, `mcp`,
`learn`, `read-bytes` or `verify` (including `--scaffold-contract`).
`--real` alone takes the directory from `$POKEEMERALD_DIR`. Conflicting
directories or missing images are errors, never silent skips.

```sh
export POKEEMERALD_DIR=../Github/pokeemerald
cargo build --release -p ir-cli
custom-ir() { target/release/custom-ir "$@"; }

custom-ir inspect --real --index-all --index-out emerald.index --profile-out emerald.profile.json
custom-ir inspect --real --symbol CalculateBaseDamage --max-functions 1 --format brief \
  --view clean --mem2reg --use-summaries --project project --index emerald.index
custom-ir query emerald.index --global-struct gSaveBlock1Ptr --offset +0x490 --witness-limit 5
custom-ir query emerald.index --callees SetBoxMonData
custom-ir query emerald.index --find Encrypt          # function and object names
custom-ir query emerald.index --function Random       # one record: signature, accesses, transfers
custom-ir query emerald.index --failures             # failed records grouped by reason
custom-ir query emerald.index --indirect-tables gMain   # code-pointer tables/fields indirect calls load from, with callers
custom-ir query library.index --indirect-tables --format json --witness-limit 2
custom-ir inspect --real --symbol CalculateMonStats --max-functions 1 --format brief \
  --summary-only --index emerald.index               # evidence without L1 blocks
custom-ir verify --demo GetCameraCoords --real --sat --proof-dir proof/
custom-ir verify --demo CalculateChecksum --real --fuzz --cases 10000
custom-ir verify --demo __divsi3 --real --inductive --max-ticks 4000000000   # loop invariants, all 2^64 inputs
custom-ir verify --demo __modsi3 --real --inductive --max-ticks 4000000000 --entry-range r0=0:0x1fffffff
custom-ir verify --demo __udivsi3 --real --inductive --invariant multiplicative --max-ticks 4000000000
custom-ir verify --demo __udivsi3 --real --inductive --houdini --max-ticks 4000000000   # Houdini completes the core relation
custom-ir verify --demo __udivsi3 --real --inductive --max-ticks 4000000000 --export-summary project
custom-ir verify --demo SanitizeItemId --real --export-summary items
custom-ir verify --demo GetItemHoldEffect --real --callee-summary items   # proof of the caller over the receipt
custom-ir verify --demo GetItemHoldEffect --real --callee-summary items --proof-dir drat/   # every refutation DRAT-checked
custom-ir verify --elf $POKEEMERALD_DIR/pokeemerald.elf --rom $POKEEMERALD_DIR/pokeemerald.gba \
  --symbol SanitizeItemId --spec sanitize.ir --contract sanitize.json --sat --export-summary items   # non-demo receipt
custom-ir check --real --symbol SetSelectedMon --private-stack --callee-summary project --reach bb0
custom-ir check --real --symbol Div --sink trap                         # can each trap be reached?
custom-ir check --real --symbol CallCallbacks --private-stack --sink indirect   # incl. `bl _call_via_r0`
custom-ir check --real --symbol SanitizeItemId --private-stack --depends-on 'bb2:%136:reg0[16+16]'
custom-ir check --real --symbol Random --ram --depends-on 'bb0:r0:mem:0x020249c0:4'   # INDEPENDENT
custom-ir inspect --real --index-all --index-sat-indirect --index-out emerald.index   # SAT-closed switch tables
custom-ir check --real --symbol SanitizeItemId --emit-ir     # bbN / %N numbering, ABI register names
custom-ir check --real --symbol SanitizeItemId --reach bb1 --assert 'bb2:%136 <= 0x178'   # exit 0
custom-ir check --real --symbol GetMenuCursorDimensionByFont --bounds bb0:%37   # ROM-table bounds
```

`custom-ir check` decides reachability (`--reach bbN`), bounds (`--bounds
bbN:%V`) and assertions (`--assert 'bbN:%V OP C'` or `'bbN:%V OP %W'`; OP
unsigned `== != < <= > >=` or signed `s< s<= s> s>=`, C a decimal or hex
integer, negative for signed or equality comparisons) at a block terminator over
every normal execution from entry, using the bounded SAT/SMT path projection
with the image's immutable bytes as ROM tables. A value may also be a register
(`regN`, or `r0`…`r12`, `sp`, `lr`, `pc`, flags with `--real`): the value it holds
at the terminator, from the block's last write (or unoverwritten read) or its
single non-call predecessors; otherwise the query fails naming the register.
Exit status: 0 when every query is reachable, bounded or proved; 1 when one is
unreachable or has a counterexample (printed with both compared values and its
entry registers); 2 when one is unknown or on an error. An unknown names its
reason: the budget that ran out (`tick limit`, `gate limit`, …), unsupported
semantics, a loop on an entry-to-site path, or an imprecise path (only a call or
another unmodeled operation satisfies it; the first such site is named). A
witness requires concrete replay. `--inline-depth N` stops at 512
blocks / 8192 instructions (`call retained: expansion budget`).

`check --synthesize` tries additional loop invariants on residual `--assert`,
`--reach` and `--bounds` queries. A failed cut-state proof can suggest inputs
for an entry replay, but unsuccessful replay never proves unreachability.
If an unresolved machine transfer could re-enter the lifted code, `check`
reports universal claims as `unknown` with local evidence scoped to the lifted
CFG. This also applies to summary preconditions, with or without synthesis.
Replayed witnesses remain valid.
Loop bounds are outer bounds, not evidence that an endpoint occurs. Use
`why --bounds SITE:VALUE --synthesize` for the checked clauses and proof steps.
With `--format json`, `observations[].tactics` lists outcomes in search order;
`check --tactic-telemetry FILE` with `--synthesize` writes those records to a new
JSONL file. The corresponding MCP tools accept `synthesize: true` and return
the same steps inline; requests cannot name a telemetry file.

Loops can be proved from invariants at cut-point blocks instead of unrolling:
`verify --demo … --inductive` uses built-in annotations of the division helpers,
and a contract file's `"loops"` annotate any guest (`custom-ir help verify`).
Initiation, one-step consecution, a decreasing measure and the postcondition are
each one `sat-smt` query. Without a measure at every cut point the verdict is
`PROVED PARTIAL`; a failed obligation prints the interpreter's replay of its step
and exits 2, and is a counterexample only when a whole run from its entry inputs
mismatches.

`verify --houdini` synthesizes loop invariants: concrete runs discard generic
candidate clauses (constants, bounds, orders, equalities, `|x|`, offsets,
shifted values, sums, xors), and the inductive checker drops the rest until the
conjunction is inductive. A failed exit proof can prompt additional affine
or product clauses derived from consecutive visits. With `--inductive` it completes the given annotations;
alone it annotates the loop headers itself. `--trace-obligations` prints the ten
slowest obligation queries with their ticks, gates and refinements.

An exact proof with termination can be exported as a summary receipt
(`--export-summary DIR`; a narrowed `--entry-range` becomes its precondition), for a
real `--demo` or for `--elf/--rom/--symbol` with a spec and contract: each
restriction of the contract becomes a caller precondition, is shown unread, or
refuses export by name. A contract's `read_only` region may copy `"from_rom": N`
bytes of the image's immutable sections instead of listing them.
Export first checks that the proved guest does not depend on the entry SP and
return address the contract fixed, and refuses otherwise.
`check --callee-summary DIR` substitutes such receipts at direct same-mode calls,
refuses fuzz receipts, keeps a call whose continuation reads an unmodeled
output, and reports a precondition it cannot prove statically as holding, may
fail (with a witness) or unknown at the guarded original call.
Exact receipts may discharge non-private reads only for sealed immutable bytes
of the same image at the same guest addresses. A caller proof must also declare
those bytes fixed and read-only. Unknown reads, non-private writes, RAM reads
and potentially trapping spec loads do not qualify.
`verify --callee-summary DIR` proves a real function with the receipts
substituted. Two SAT queries come first: no contract input reaches a guarded
fallback call (else `SUMMARY PRECONDITION MAY FAIL` with a replayed witness,
exit 2), and no access touches an erased callee stack window. Contracts that
observe what the receipts do not preserve are refused; the proof covers the ABI
projection only. With `--proof-dir DIR` every obligation and miter refutation is
written as CNF/DRAT, checked by the in-repo checker, and bound by
`proof-manifest.json`, which is written last.
In v2, `contract_sha1` hashes the UTF-8 compact JSON `contract` object with
sorted object keys, no ASCII escaping and array order preserved. Hash the
effective contract in the verdict, not the input template: `from_rom` has been
expanded and checked loop annotations are included. Receipt entries pair a
`[context, pc]` address with a digest.

`check --sink trap|device|indirect|block:bbN` decides, for each such site,
whether it is reachable (replayed witness) or not, and reports its operands'
complete value sets (up to 8) or unsigned extrema; with `--real`, `indirect` also
covers direct calls to pure register trampolines (`bl _call_via_r0`). `check --depends-on
BLOCK:%V:INPUT` compares two runs that differ only in `INPUT` (a register, a bit
range `regN[LO+COUNT]`, a parameter or `mem:ADDR:BYTES`): `INDEPENDENT (proved:
value independent on jointly reaching runs)` is a proof, `UNREACHABLE` means no run
reaches the block, `DEPENDENT` comes with both runs replayed. Fixed-address bytes are
shared between the runs only under `--ram` (ordinary byte RAM, implied by
`--private-stack`); each run then tracks its own stores, and a call, device event,
input callback or store to an unencoded address makes later fixed-address loads
unknown.

`custom-ir help COMMAND` lists every option.

### Linux x86-64 executables

`custom-ir elf PATH` (the same as `inspect --elf PATH`) and `check --elf PATH`
read an ELF64 x86-64 executable under a loader model the index header
records: `PT_LOAD` segments at their link addresses, a position-independent
executable at `--base` (default `0x555555554000`); the dynamic relocations of
`PT_DYNAMIC` applied (RELA, JMPREL, packed RELR; a REL table or an unmodeled
relocation type refuses the image); each strong import bound to an address
of its own above the image; weak, IFUNC, TLS and copy slots and `PT_DYNAMIC`
bytes excluded from immutable memory. Static analysis takes lazy PLT slots
as bound and treats the remaining read-only bytes and loader-managed
`PT_GNU_RELRO` bytes through the last full page as immutable, even under
partial RELRO. Concrete `eval` only maps RELRO by default for ELF images
with an interpreter and eager binding, excluding external imports and
other unverified bytes. Roots are the function symbols, the entry point,
init/fini arrays and the unwind table's function starts, so a stripped
executable keeps its functions; linkage stubs are named `NAME@plt`. A call to
an import is a direct external edge, and its effects stay unknown. Scalar SSE
arithmetic requires the default MXCSR controls (exceptions masked, DAZ and FTZ
off) and otherwise traps as unmodeled; `--assume-default-mxcsr` assumes them
at every such instruction instead, records the assumption in the header and
report title, and keeps rounding and sticky flags dynamic. For `verify` and
behavioral `compare` on ELF and PE, this makes the proof conditional, including
nested calls. Reopen receipt packages with the same MXCSR option. A call preserves
the FS base (the thread pointer), not the GS base.

```sh
custom-ir elf ./a.out --index-all --index-out a.index
custom-ir query a.index --unknown-causes
custom-ir elf ./a.out --symbol parse_packet --max-functions 2 --format brief --index a.index
custom-ir check --elf ./a.out --symbol count_active_slots --bounds return:rax
IR_BENCHMARKS_DIR=../ir_benchmarks cargo test --locked -p ir-cli --test x86_benchmarks -- --ignored
```

### Windows x86-64 PE32+ images

`custom-ir pe PATH` (the same as `inspect --pe PATH`) and `check --pe PATH`
read a PE32+ x86-64 EXE or DLL under the Win64 ABI (`x86/win64`: arguments in
RCX, RDX, R8, R9, a 32-byte home area, XMM6 to XMM15 callee-saved): sections
at the preferred image base or `--base` with the base relocations applied,
the `.pdata` function starts with chained unwind entries kept with their
parent, the exports (forwarders tagged, not decoded), and each import slot
bound to an address of its own named `dll!symbol` or `dll!#ordinal`. A call
through an import slot, directly or through a `jmp [rip+slot]` thunk, is a
direct external edge. The loader refuses what it does not model. Use
`--assume-default-mxcsr` for code dominated by scalar SSE.

`query --indirect-tables [SELECTOR]` shows located tables and fields, then
corroborated dispatch slots. Select by table base or slot address. A complete
target set applies only to its transfer site, never to an entire vtable.
The dispatch section pairs targets only with retained writers or linked table
words, distinguishing calls from jumps. It counts unattributed targets once
per selected site, even when that site witnesses several tables. Coalesced
installations are repeats of a placement, not missing targets. The report
counts omitted placements, incomplete scans and capped target sets separately.
Witness limits affect examples, not counts; `--all-witnesses` removes the display cap.

### Linking indexes of several images

ELF and PE indexes include export names by default. `query --find` and
`--function` also recognize folded names and local ELF text aliases, including
with a query cache. Local aliases are not exports. To use a library with
`--link`, build it with `--index-exports`: this adds dispatch tables and
exported functions' effects, interfaces and return values for other images.
The index can also carry a bounded structural graph. A caller gets
a fresh instance; foreign witnesses retain their source image. An absent or
over-budget graph is not evidence that the callee places no requirements. A host
built with `--link NAME=LIBRARY.index` (repeatable; or `linked_libraries` in
its project manifest, `[{"name": NAME, "index": "relative/path"}]`) analyzes
its calls to that library's exports as those summaries. A PE import binds in
the DLL it names, an ELF import by symbol name in exactly one linked library
(a name a library defines at several versions is not exported). The library
must be indexed for the same ISA and ABI under the same frame, MXCSR and
private-stack contracts; it is never the host itself. Each library's own
addresses move to a window of their own (`0x7e00_0000_0000 + k·2^36`, one
window per library however many paths reach it), labelled with its name, so
its globals never alias the host's; an absolute region a summary names must lie
wholly inside the range that moves, or outside it, else it is unknown. Rows
resting on a linked summary are marked `linked-library`; they lend no
known-caller evidence, and indirect-site evidence found through them carries
the same condition. The header names each library with its SHA-1, the
imports bound and its window.

V15 distinguishes a **declared** remainder contract from a result derived
from the body, independently of whether it arrived through a link. On a
normal return the caller may use `result <u entry_divisor` only after proving
the divisor nonzero, matching widths and discharging any link-mode guard.
Older rows without this basis do not authorize the symbolic relation.

The default field view follows directed uses: it does not copy a subclass's
fields onto a parent or sibling. For analysis clients `solve_view` also offers
`Observed` (own and exact projections) and `RelatedCandidate` (exploratory).
A computed-call annotation in a field sketch describes an actual use:
`prepared` lists ABI lanes written there, `read-after` lanes read in the
immediate continuation before replacement. Neither is a formal signature;
the target may still be unknown.

```sh
custom-ir elf ./libfoo.so --index-all --index-exports --index-out libfoo.index
custom-ir elf ./a.out --link libfoo.so=libfoo.index --index-all --index-out a.index
custom-ir pe Game.exe --link engine.dll=engine.index --link audio.dll=audio.index --index-all --index-out game.index
```

### Runtime contract packs

`contracts/runtime/` holds opt-in declared-contract packs for common C, C++
and Rust runtime imports (`sysv.jsonl`, `win64.jsonl`): memory and string
primitives, allocators, and non-returning throw, abort and terminate helpers.
`make_project.py INDEX PACK PROJECT` binds a pack to an index's import labels
and writes a project; rows resting on it are marked `declared-contract`. A
pack states documented behavior for valid arguments, not a check of the
library's bytes; see its README.

For a successful, nonempty declared allocation, `why --indirect-site`
reports the allocator address, factory depth and minimum extent when a
freshness certificate preserves a table installation through the load.
The analysis follows single-instance paths, rejects pointer publication
and unbounded borrows, and checks nested writes against the table slot.
These targets remain corroborated, never exhaustive. An import-only
allocator pack with no code, memory or root restrictions retains the
loader's relocation checks and structural leaf discovery.

### Incremental index builds

`--index-reusable` also records what each strongly connected component's
analysis left behind. A later build with `--reuse-index OLD.index` replays the
records of components whose inputs digest the same (members' canonical bodies
and provenance, the build's options and contracts, the read-only image and
entry set, the specialization requests it sees and which of its callees'
variants are resident while it is analyzed, and the digests of callee
components and linked exports) and analyzes the rest, together with
everything they call (types and effect summaries are not recorded). The index
it writes is byte for byte the one a build with `--index-reusable` and without
the old index writes; where that cannot be guaranteed it is that build:
records of a build that evicted type variants (no current build does:
variants live as long as their generic scheme) replay only into the same build
(all of them, nothing analyzed), those of a build that ran out of trampoline
evaluations never, and a build that may exceed either budget is redone
without them (`reuse_fallback` in the profile, with `reused_sccs` and
`reanalyzed_sccs`). `reuse_misses` gives one reason per reanalyzed component:
body, contract, declaration, callee summary, specialization demand, or
global evidence changed; otherwise the record was unavailable for replay.
Records hold only for the same executable file and are trusted like the
index. Header prose does not affect replay. Per-component digests decide
what a changed receipt, declaration, or linked export affects. A component
whose digest is unchanged stays eligible for replay, within the run-wide
refusals above, unless a changed caller needs it
reanalyzed. `--jobs N` reads and writes the same records as a serial build.

```sh
custom-ir n64 --n64 game.n64 --project p --index-all --index-reusable --index-out v1.index
custom-ir n64 --n64 game.n64 --project p --index-all --reuse-index v1.index --index-out v2.index
```

### Parallel index builds

`--jobs N` (with `--index-all`) analyzes independent call-graph components on
up to `N` worker threads; `--jobs 0` takes one per available CPU, and the
default is 1. Catalog discovery, the specialization planner's body scan, the
alone-retries of a cycle whose joint analysis failed, N64 root discovery and
index compression also run in parallel, each on up to `N` threads. A
helper can briefly add a thread while a component starts. The index is byte
for byte the one `--jobs 1` writes:
* components merge in a serial build's callee-first order;
* per-component limits and the cross-component join do not depend on `N`;
* a build whose shared trampoline-evaluation budget ran out on several
  threads is redone on one.

`profile.json` differs in its `jobs` field, timings, memory high-water marks
and `parallel_fallback`. A compressed index is a sequence of gzip members of
up to 4 MiB of NDJSON each, at most 16 compressed at a time (`.jsonl` output
stays uncompressed). `zcat` and this reader decode the members as one
stream; on a file of several members, a reader that stops after the first
sees a truncated index. Peak memory generally grows with the thread count,
though not in every step; see
[PROFILE §23](PROFILE.md#23-round-21-parallel-index-builds).

```sh
custom-ir pe Game.exe --index-all --jobs 12 --index-out game.index
```

### Seekable index queries

Runtime projects generated from an index bind absolute addresses to its loader
base as well as the image SHA-1 and ABI. Regenerate them after rebasing.
Only `allocate` and `aligned_out` declarations with `exclusive: true` assert
that the sole visible pointer is the result or out-cell, with no copies in
other registers, home slots, or shared state. Fresh dispatch evidence is
corroborating only. Its `fresh_unaliased` premise excludes access through
unrelated numeric addresses or calls until escape; this is not a theorem of
flat memory. A confined publication additionally assumes
`derived_access_only_through_load`: through the dispatch-table load, only
derived pointers (including reloads of the listed cells) can access the
allocation. This excludes independent numeric access, for example through a
fixed-address arena. `why --indirect-site` records both premises and the
allocator origin. Do not rely on this corroboration for such arenas.

Indexes use Schema V34. Each function includes direct and transitive global
read/write footprints: exact or bounded strided spans within one memory region,
whole-region uncertainty, or unknown global access. Rebuild older indexes.
`custom-ir query INDEX --write-query-cache PATH` builds a
QIDX v15 sidecar (`IRQIDX\x0f\0`) bound to the archive's exact bytes, schema,
source-derived `ReadAuthority`, and typed `SemanticContract`. It does not rewrite
the archive. Use
`custom-ir query INDEX --cache PATH --function NAME` for a
targeted lookup or `custom-ir query INDEX --cache PATH --batch` for a
JSON-lines session. `WorkspaceSession` retains query state between requests;
archive, cached and batch queries share selection and rendering.
Older sidecars must be rebuilt. With `--find PATTERN --format json`, pass a
result's `id` directly to `--function`; `display` is the human-readable label.

### Index scorecards

`custom-ir scorecard INDEX [--per-function] [--output PATH]` extracts JSON
metrics without loading the image. `scorecard_version` versions the metric
definitions independently of the snapshot's wire schema. `index` identifies
the image and its schema, view, ABI, and row counts; `totals` is the sum of
per-function metrics. `--per-function` adds `functions`, sorted by address
then context, with `[context, pc]` entries, names, and the same metric keys.

`resolved_calls` counts direct call records (including external targets)
and exhaustive indirect call sites not already recorded as direct at the
same PC. The three indirect counts include both calls and jumps with a
recorded inventory entry. `corroborated_slots` counts partially evidenced
sites with a recorded dispatch slot, not unique offsets. Unknown effects,
unresolved local transfers, and failures count flagged functions. Out-writes
and return origins count records; type ports count typed input and output
registers separately. These are counts of recorded evidence, not estimates
of missing evidence.

Round 23 certification includes scorecards for the scaling sweep. Compare
recorded counts under the same evidence scope; a partially corroborated
dispatch slot is not a closed site.

### Formal and oracle checks (CI tier 2)

These need Lean 4 (elan, or `LEAN_BIN`), the `z3` CLI and `uv`; no ROM. The
SMT-LIB2 suites themselves run offline in tier 1 on `sat-smt`; Z3 is an
independent cross-check here.

```sh
cargo test --locked -p ir-lean -- --ignored          # Lean 4 kernel suite
cargo test --locked -p ir-core --test smt -- --ignored               # Z3 cross-check of the offline queries (3)
cargo test --locked -p arch-mips --test control -- --ignored         # Z3 delay-slot controls (1)
cargo test --locked -p arch-x86 --test native_differential -- --ignored   # lifter vs host x86-64 (needs as/objcopy)
cargo test --locked -p arch-mips --test qemu_differential -- --ignored    # lifter vs qemu-mips64 R4000 (MIPS binutils)
uv run tools/verify_rules.py                         # Z3 over all rewrite rules + pack registry check
uv run tools/verify_equiv.py                         # Z3 translation-validation cases (offline: ir-sat --test equiv_suite)
IR_FUZZ_CASES=256 cargo test --locked -p ir-fuzz --test oracles -- --ignored --nocapture
# in ../sat_solver: sat-smt against Z3 on random QF_AUFBV and QF_FP scripts
SAT_SMT_Z3=$(command -v z3) SAT_SMT_Z3_CASES=3000 cargo test --release -p sat-smt --test differential -- --ignored
SAT_SMT_Z3=$(command -v z3) SAT_SMT_Z3_CASES=3000 cargo test --release -p sat-smt --test fp_z3 -- --ignored
```

The differential fuzzer drives `ir-eval`, the Cranelift JIT (callback and fast
memory-window paths), the SAT bit-blaster, the SMT-LIB2 exporter (solved by
`sat-smt` offline, and also by Z3 in the deep test, which must agree), and the
Lean semantics on the same generated functions, including traps, the host input
stream and floating point (which the exact `sat-smt` check lowers bit for bit,
flags and traps included, while the AIG bit-blaster, the SMT-LIB2 exporter and
Lean do not model it; the report counts eligible and agreeing runs per oracle).
Z3 runs as one `z3 -in` process (`IR_FUZZ_Z3` overrides the executable). A
failure prints the seed, case and IR, plus the input of a concrete run and, for
SMT, the query kind (a translation-validation query covers every input);
reproduce it with `IR_FUZZ_SEED=… IR_FUZZ_CASES=…`.

### Manual / local sweeps

Not run in CI: they need Unicorn, a built mGBA, native toolchains or the matched
Emerald ELF/ROM. The ignored Rust tests read the checkout only from
`$POKEEMERALD_DIR`; `diff_gba.py` also takes `--elf`, `diff_mgba.py` and
`diff_save.py` also take `--checkout DIR`.

```sh
export POKEEMERALD_DIR=../Github/pokeemerald
uv run tools/diff_gba.py --egglog --require-real-fixtures   # Unicorn sweeps; also diff_mips.py, diff_x86.py
uv run tools/diff_native.py --aot                    # native JIT/AOT parity
uv run tools/diff_mgba.py --real                     # live mGBA capture and replay; --mgba-build DIR names a
                                                     # shared-core Unix Makefiles build other than the default
uv run tools/diff_save.py --real                     # SAT-built save sector checked in Unicorn
cargo test --locked -p emerald-save -- --ignored     # real-ROM damage_alignment, damage_spill
```

### The sibling SAT solver

`ir-sat` depends on `../sat_solver/crates/{sat-cdcl,sat-smt,sat-types}` by path.
The two repositories co-evolve locally; check out `sat_solver` next to this
workspace before building. Cargo's three lint-inheritance notices come from that
checkout.

## Glossary

| Term | Meaning |
|---|---|
| **web** | A def-use web of private stack bytes: the writes and reads of one slot that only reach each other. Non-escaping webs can be promoted (mem2reg) under the ABI-private-locals contract. |
| **sketch** | The Retypd type for one constraint-graph node: a finite tree of capabilities (loads, stores, fields at offsets) closed under the subtyping constraints. |
| **shape** | A recovered object layout: fields at byte offsets with widths and witnesses, possibly strided; a candidate, never a proof of a C type or object bounds. |
| **contract** | An explicit, named precondition an analysis or projection relies on (memory model, frame isolation, alignment, call-fact scope). Printed with every result that depends on it. |
| **receipt** | The sealed record that a summary was verified (an exact proof or a 10,000-case differential) for exact bytes in an exact image; required before L3 substitutes it. Detects drift, not forgery. |
| **via_call** | A field access witnessed through a nonrepeating direct call path of at most eight hops, citing both the issuing call and the leaf instruction; never counted as a local access. |
| **dossier** | Deterministic NDJSON (`custom-ir.dossier.v1`) of one analyzed module, keeping static candidates, proved facts, unknown effects and observed transfers distinct. |
| **brief** | The compact text report of a module or a focused slice, written for human and LLM review. |

## Fixture provenance

No ROM, BIOS or third-party executable is distributed. `crates/emerald-save`
runs by default on a hand-assembled Thumb fixture (`src/image/fixture.rs`) with
the same save-sector layout. `src/image.rs::check_real_layout` embeds the
expected Thumb halfwords of agbcc's `CalculateChecksum` and the
`GetSaveValidStatus` first-slot predicate (plus literal-pool values), so a
`--real` run is checked instruction for instruction against the matched
ELF/ROM before it is analyzed; any other build is rejected rather than
reinterpreted. The other test fixtures (`crates/ir-analysis/tests/fixtures`,
`crates/ir-cli/src/verify/data`) are relocation-free machine bytes or IR with
their regeneration commands.

## Further reading

- [Round 74 & Round 73 reports](REPORT.md#round-74-freeze-and-merge-merged-to-master-first) and [measurements](PROFILE.md#75--round-74--round-73): Alpha distribution engineering (`c4f76bf4`, `--audit-lifter-expansion`, `release_package.py`, `release_smoke.py`, `release.yml`, `build.rs`) + Split `ymm0h..15h` bank & unified VEX.128/VEX.256 AVX/AVX2/FMA3 (`98e463a5` prod / `85e0cf01` test-only, `0` lines changed in `versions.toml`, `Cargo.lock`, `sat_solver.rev`; `3,723` workspace tests incl. `72` doctests, `83/83` tool tests, `REQUIRE_ALL=1` `7/7` demos, `17/17` Lean, `44/44` fuzz, `441,336` legacy + `5,438+` AVX/AVX2/FMA3 native differential / `0` mismatches, `21/21` `j1/j4==j12`, `21/21` `cold==warm`, `4/4` live `trace-audit v2`, `13/21` exact R72→R73 parity, `0` lost `exhaustive`, `fmod.alone` `unmodeled_here` `73 → 43` / `-41.1%` / `400/414` YMM funcs clean, Emerald QIDX v15 bit-identical, clean-room portable tarball smoke `passed`) — Helium/Sol/Astra + blind-QA certified
- [Round 72 report](REPORT.md#round-72-freeze-and-live-certification) and [measurements](PROFILE.md#74--round-72): Unified x86-64 SIMD/VEX pipeline & Tier 1 modern x86-64 (`48b6384a`, `0` lines changed in `versions.toml` and `Cargo.lock` vs. `be2c796e`; `441,336` matched native differential runs / `0` mismatches, `3,716` workspace tests + `72` doctests + `REQUIRE_ALL=1` `7/7` demos + `17/17` Lean + `44/44` fuzz + `x64_modern_r72` `4/4`, `21/21` B.1 `j1/j4==j12`, `21/21` `cold==warm`, `4/4` live `trace-audit v2`, Emerald QIDX v15 bit-identical; `fmod.alone` `unmodeled_here` `143 → 70` / `-51%`, `0` true lost `exhaustive`, `+8` net new) — SSE2–SSE4.2, BMI1/BMI2, `movntps`/fences, `ptest`, `lock cmpxchg16b`, `repne scasb`, `lahf`/`sahf`, `popfq` guards, `IrEvalMachine` RFLAGS profile check, Helium/Sol/Astra + blind-QA certified
- [Round 71 report](REPORT.md#round-71-freeze-and-live-certification) and [measurements](PROFILE.md#73--round-71): Pre-v1.0 integrity hardening & truthful runtime (`8082d287` / `e3b8298d`, `0` lines changed in `versions.toml` and `Cargo.lock`; `21/21` exact byte-for-byte R70→R71 V34 parity, `4/4` live `trace-audit v2` clean, Emerald QIDX v15 bit-identical, `3,711` workspace tests + `72` doctests + `REQUIRE_ALL=1` `7/7` demos) — `PinnedOutput` atomic/alias-free writes, bounded two-pass ELF/GBA admission, 8 MiB worker stacks, Linux BP span/`MAP_SHARED`/`SignalStop`/reaping/`EventQueue`-atomic DSO refreshes, mGBA read-only memory-`VFile` saves, privilege-mode-keyed Thumb `BL` + cycle-based pre/post-IRQ snapshots, constant-scope GPIO attestation, static ELF `SHT_RELA` `IRELATIVE` holes, N64 CIC-6102/6103/6105/6106 fingerprinting, workspace staging & CLI/MCP polish, Helium/Sol/Astra (`0.98`) + blind-QA certified
- [Round 70 report](REPORT.md#round-70-freeze-and-live-certification) and [measurements](PROFILE.md#72--round-70): Live GDB safety (`IRPB v7 → v8`), stop truthfulness, patch continuity, zero-crate disassembly & Tier 1/2/3 cert cache (`db0a848c`, only `[irpb]` bumped in `versions.toml`, `Cargo.lock` `0` lines changed; `21/21` byte-for-byte R69↔R70 V34 parity, `4/4` live `trace-audit v2` clean, Emerald QIDX v15 bit-identical, `REQUIRE_ALL=1` `7/7` demos, `5m51s` Tier 1 cert+QIDX+examples vs. R69 `15m32s`) — live GNU `gdbserver` suite, `SignalStop(5)`/`run_deadline`/`G`-fallback safety, `raw_code_mutations` & PE/ELF/GBA relocation/GPIO guards, `apply_revision` 64 KiB batching & metadata transitions, atomic exclusive patch saves, zero-crate `disasm` (`iced-x86` `intel`), hull-removal soundness in `pseudo/render.rs`, MCP `disasm_around_pc`/`patch_load`/`patch_export` (`67` tools), Helium/Sol/Astra `9.5/10` + blind-QA certified
- [Round 69 report](REPORT.md#round-69-freeze-and-live-certification) and [measurements](PROFILE.md#71--round-69): Frozen-format consolidation, live headless runtime & patch reliability matrix (`977d812a`, all 12 `versions.toml` entries and `Cargo.lock` `0` lines changed; `21/21` explicit byte-for-byte R68↔R69 V34 parity, `0` warm misses, `4/4` live `trace-audit v2` clean, Emerald QIDX v15 bit-identical) — `Div` open-CFG soundness-preserving test, GBA `"cpsr"` hint, sticky diverged/handshake metadata suppression, MCP `revision_id` diagnostics, honest commentless dirty overlay rendering, `--check-callee-saved`, permanent live QEMU (`x86_64`/`mips` FR=1/`arm` Thumb), `qemu_patch_live`, headless Emerald `ir-mgba-adapter`, 4-format synthetic + real `patch_matrix`, MCP `patch_*` parity/capacity, adversarial XML/RSP/JSON hardening, Demo 07 (`REQUIRE_ALL=1` 7/7), exact-SHA offline clean-room build, Helium/Sol/Astra + blind-QA certified
- [Round 68 report](REPORT.md#round-68-freeze-and-live-certification) and [measurements](PROFILE.md#70--round-68): First-class binary patching (`ImageRevision`) & sub-second local re-analysis (`a8b7a050`, adds **`[patch_set] version = 1`**; Schema V34, QIDX v15, IRPB v7, and all 10 other formats frozen; `Cargo.lock` `0` lines changed; `21/21` byte-for-byte R67↔R68 V34 parity, `0` warm misses, `4/4` live `trace-audit v2` clean, Emerald QIDX v15 bit-identical) — canonical `PatchSet`/`ImageRevision`, structural loader/MMIO & dynamic-symbol guards, `patches/<name>.json` store with exclusive staging & `Overlay v2` dirty-site re-binding, `custom-ir patch` CLI + `--patch` / `compare --base-vs-patch`, 5 MCP `patch_*` tools (`64` total) + `revision_id` gating, and Stage A↔B GDB `--patch-static-base` / `apply_revision` attestation, Helium/Sol/Astra + blind-QA certified
- [Round 67 report](REPORT.md#round-67-freeze-and-live-certification) and [measurements](PROFILE.md#69--round-67): Runtime evidence honesty, mutation isolation & real-world GDB co-op (`5a9fca8c`, **IRPB v6 → v7**; Schema V34, QIDX v15, and all 10 other formats frozen; `Cargo.lock` `0` lines changed; `21/21` byte-for-byte R66↔R67 V34 parity, `0` warm misses, `4/4` live `trace-audit v2` clean, Emerald QIDX v15 bit-identical) — 5-tier `EvidenceLevel`, `CodeGeneration`, `VerifiedAtStop` Linux ptrace, PE `DIR64` & GBA GPIO-hole GDB attestation, watchpoints (`Z2`–`Z4`), `Z1` fallback, async `\x03` interrupt, bounded multi-thread RSP, MCP `--pe`/`--n64` GDB + `write_memory`/`write_regs`/`list_threads`/`select_thread`/`interrupt` (`allow_unverified: bool`), `IrEvalMachine` `modified_spans` guard, Helium/Sol/Astra + blind-QA certified
- [Round 54 report](REPORT.md#round-54-freeze-and-live-certification) and [measurements](PROFILE.md#56--round-54): Architectural consolidation across 24 workspace crates (`ed6e94c0`, clean **Schema V30 + QIDX v13 + IRPB v5 + `custom-ir-proof-propose-v2`** cutover, zero legacy shims, `184/184` external `Cargo.lock` tuples unchanged, `21` ordinary crates `unsafe_code = "forbid"`, `25/25` deletion gates PASS, `54/54` doctests incl. `42` compile-fail, `21/21` full-serial `j1 == j12` + `4/4` `dyn_*` exact R53↔R54 parity, `0` warm misses, `4/4` `trace-audit` v2 clean, live Linux & GBA IRPB v5 runtime & proof exercises PASS) — `arch-common` `MachineTarget`/`ReturnBoundary`/`LiftFacts` + MIPS FR0/FR1 fix, extracted `ir-protocol`/`ir-image`/`ir-workbench` with isolated adapter closures, `ir-core::observation` + `Op::Observe`, sealed `ir-workbench::claim`, `ir-index::summary` `ComponentSummary`/`PublishedSummary` split, branch-aware `EventJournal`, and two blind reviews
- [Round 53 report](REPORT.md#round-53-freeze-and-live-certification) and [measurements](PROFILE.md#55--round-53): R52 exam & code-quality cleanups + sound Emerald breakthroughs (`5b53b15`, strict **Schema V29 + QIDX v12 + IRPB v4** freeze, `0` `Cargo.lock` diff vs. R52, `20/20` non-GBA baseline + `4/4` non-reusable `dyn_*` byte-identical to R52 `de8bfcb`, `0` warm misses, `3,344` workspace tests / `0` failures, `16/16` + `1/1` doc tests, `17/17` Lean, `44`+`2 ignored` fuzz, `226×3` 3-seed `ir-index`, `113/113` MCP release, `4/4` `trace-audit` v2 clean) — typed `Axiom::ConditionalDispatch`, `.text.unlikely` cold-split `verify`, callee-body concrete replay, `--ram`/`--init-reg`/`--private-stack` residue, `mod_bucket --houdini` `undef_flags`, ARM/Thumb `SWI` → `Op::Barrier(BarrierReason::Arch(imm))` (**Emerald unmodeled `17` (`4,081` callers) → `0`**), verified intra-function Thumb `bl` long-branches + RAM-disjoint switch budget fast-miss (**`+46` `Exhaustive` switches `46/46` byte-audited, `+24` `MachineReturn`s `24/24` byte-audited, `0` regressions, `28` orphan `sub_1_*` entries removed**), conservative Track 4 `frame/token.rs` audit
- [Round 52 report](REPORT.md#round-52-freeze-and-live-certification) and [measurements](PROFILE.md#54--round-52): Closing the 4 exam seams & passing all 4 black-box proof challenges end-to-end (`de8bfcb`, strict **Schema V29 + QIDX v12 + IRPB v4** freeze, `0` `Cargo.lock` diff vs. R51, `21/21` baseline + `4/4` non-reusable `dyn_*` byte-identical to R51 `9cc7045` / R50 `a65ab79`, `0` warm misses, `0` soundness deltas, `3,336` workspace tests / `0` failures, `16/16` doc tests, `17/17` Lean, `44`+`2 ignored` fuzz, `226×3` 3-seed `ir-index`, `113/113` MCP release, `4/4` `trace-audit` v2 clean) — symbolic x86-64 `UNDEFINED_FLAGS` (`Contract::symbolic_undefined_flags`), GBA `pop {r1}; bx r1` in `gba_return_encoding` + `root_interwork`, zero-dep ELF64 `elf_basis` for `proof frame`, binary call-site `Axiom` / `ConditionalDispatch` with `Engine::dispatch_guards` target-set enforcement + single-snapshot `inspect --receipts`, Sol Max review (`r52-rev-sol`: 9 P1 + 4 P2 fixed), symbolic `run_step`/`run_masked_hook` `ConditionalDispatch` proofs on `proof_hard.elf`, and cross-compiler Emerald `agbcc` vs. GCC 15 `GetItemHoldEffect` equivalence
- [Round 51 report](REPORT.md#round-51-freeze-and-live-certification) and [measurements](PROFILE.md#53--round-51): Agentic Proof Workbench (Z3a), persistent interactive MCP runtime sessions (Z1), and strict black-box compositional proof challenges (`9cc7045`, strict **Schema V29 + QIDX v12 + IRPB v4** freeze, `0` `Cargo.lock` diff vs. R50, `21/21` baseline + `4/4` non-reusable `dyn_*` byte-identical to R50 `a65ab79`, `0` warm misses, `0` soundness deltas, `3,329` workspace tests / `0` failures, `16/16` compile-fail doctests, `17/17` Lean, `46/46` fuzz, `226×3` 3-seed `ir-index`, `113/113` MCP release, `4/4` `trace-audit` v2 clean) — bounded-retry `flock` + `LockGuard` drop unlock, `custom-ir proof <lemma|frame|propose|compare>` + MCP shims, x86-64 ELF64 `verify`/`--scaffold-contract`, GBA paired ELF/ROM `compare`, `inspect --receipts`, `runtime_session_*` persistent MCP loop with `install_transfer_probe` and observation-to-proposal bridge, two Sol Max reviews (`r51-rev1-sol`, `r51-rev2-sol`), and Emerald `agbcc` vs. GCC 15 `SanitizeItemId` equivalence proof
- [Round 46 report](REPORT.md#round-46-freeze-and-live-certification) and [measurements](PROFILE.md#48--round-46): Bottom-up whole-codebase consolidation with clean **Schema V28 + QIDX v11** cutover (`IRQIDX\x0b\0`, zero V27/v10 shims, `21/21` `j1 == j12` deterministic, `0` warm SCC misses, `21/21` exact per-site soundness parity vs. R45 `7009c23`, `3,202` workspace tests + `7` compile-fail doctests, `17/17` Lean, `46/46` fuzz, 3-seed `codeptr` `223/223`, `live trace-audit v2` `4/4`, `dyn_{easy,medium,hard}` `3/3`) — workspace `unsafe_code` policy gate, `VerifiedFunction<'f>`/`ResumeState<'e, 'f>` panic-free resume, typed coordinates/`TargetProfile`, non-executable `MachineAnnotation::DivisionCheck` + `SiteMap`, `BodyId`/`AnalyzedBody`, typed `AnalysisBudget`/`AnalysisError`, `ReturnVerdict`, owner-bound `Prescan`/`CallMasks`, `StridedLayout`, `ComponentDirectory`, stage-then-commit `PublicationBudget`, unified `QueryRequest`/`BoundTrace`/`CalleeView`, `EffectAvailability`/`PseudoIR`, `BoundTarget`/`ExecutionTarget`, single-source MCP registry + modular `audit/` and `tests/mcp/`, `ProjectionRequest`/`CheckedAnswer`/`ReplayedWitness`, SMT-backed `ProvedLemma`/`Abstraction`, and `serve_reversible` + budgeted `CheckpointStore` + lossless `EventJournal` + Astra 6.3 MAX post-test review fixes (`b00b531`, `2ae01ee`)
- [Round 44 report](REPORT.md#round-44-freeze-and-live-certification) and [measurements](PROFILE.md#46--round-44): Strict **Schema V27 + QIDX v10** freeze (`21/21` indexes 100% bit-for-bit identical to R43 `80aaf90`) — closed diagnostic/budget enums (`IndirectReason`, `BudgetKind`, `FlowRejection`, `RomTableGuard`), typed loader/table address newtypes (`Rva`, `VAddr`, `FileOffset`, `TableBase`, `SlotAddress`), unified `--real DIR` across all 8 CLI subcommands, per-function `audit` budgets / trap-guard skipping / `--divisions-only` (`SM64` `10 → 128` visited, `0` budget exhaustion, `2` real div-by-zero witnesses in `0.73s`), multi-cell tuple + Mealy `learn` + index-assisted `--scaffold` (`c_sys_easy` 2-cell TLV `259` states / `516` transitions symbolic, `g_st_*` `5` states / `63` transitions, `CLI == MCP` exact), and 6 sound `pseudo` clean-view rewrites (`tools/pseudo_scorecard.py`: `-7.0%` tokens, `-48.4%` block params, `SBB`/`Sign`/`Mask` → `0`, `9/9` `--pseudo-strict` SHA-256 byte-identical)
- [Round 43 report](REPORT.md#round-43-freeze-and-live-certification) and [measurements](PROFILE.md#45--round-43): Compile-time shell hardening (`GuestDataAddr`/`GuestCodePc`, canonical `--xrefs`, unified `NumericAdmission` fixing DefaultN64), full CLI↔MCP parity + permanent parser-probed `schema_coverage` gate, cross-ISA return-token proofs & affine `LinkLoans` (`+184` `MachineReturn` sites across x86-64/ARM/Thumb/MIPS, 100% machine-byte verified, causal first-rejection diagnostics, concrete `frame/oracle_tests.rs`), clean **Schema V27** 4-way dispatch completeness split (`libcocos2d` `-25.7%` unattributed pairs) + monotone `PlacementCollector`/`RefusalState` + sound `pseudo` cleanup (`SM64::0x80254f44` `284 → 110` lines, `4/4` `--pseudo-strict` SHA-256 parity) + reusable `tools/cert_round.py`, and move-only extraction of `validate.rs`, `codeptr/tests.rs`, and `pseudo/render/region.rs` (`-2,828` LOC from the 3 largest files)
- [Round 42 report](REPORT.md#round-42-freeze-and-live-certification) and [measurements](PROFILE.md#44--round-42): Permanent architectural fixes (clean single-version **Schema V26**, QIDX v10 unchanged) — typed `ReadonlyPurpose` & dual-view PE numeric admission (`sqlite3`/`libExtensions`/`libcocos2d` `numeric_admitted: true`, `libcocos2d::0x180089e40` synthetic `CallerRanges` cleaned, `libExtensions.linked` `-74.8%` size, `GeometryDash.linked` `-17.1%` cold wall time / `-25.1%` `j1` / `+103` `CallerRanges` / `-2` open), relational `compare` lifetime-scoped `ImmutableOverlay` + lazy-ROM accounting (`libcocos2d` `getPositionX` vs `getPositionY` `Divergent` in `0.082s`, `sqlite3_libversion` `0.031s`, `rust_hard::frame_dummy` `0.094s`), honest `--indirect-tables` (`corroborated_dispatch` groups, CLI == MCP) + lightweight default export names (`+46 KB` on `libcocos2d`) & unified alias lookup, and `eval --mem` (`emerald::Random` `r0=0x41c6`) + MCP `decompile_pseudo` `{view, root_only}` parity (`6/6`) + strictly sound `pseudo` C1/C2 precision (`abi_hard` `rip` `10 -> 3`, `6/6` `--pseudo-strict` SHA-256 parity)
- [Round 41 report](REPORT.md#round-41-freeze-and-live-certification) and [measurements](PROFILE.md#43--round-41): Option A consolidation (strict Schema V25 + QIDX v10 frozen, `21/21` bit-for-bit index parity vs. R40) — typed `ObservationDecision` & candidate-only host separation (`sqlite3_value_dup` `204 -> 0` spurious `host observes state`), shared `arch_common::Abi` flag/SP congruence policy (`Emerald::Task_ContinueTaskAfterMessagePrints` `7 -> 0` dead CPSR writes), truthful compact ELF readonly header (`obf_hard`, `4/4` `--pseudo-strict` SHA-256 parity), typed `AdmissionCapabilities` + `FieldCoordinate`/`MatchKind` (`gBattleMons +0x28` `8` exact + `7` `possible_unbounded`), region-indexed `audit --blast-radius` + `WriteOutcome` (`Cmd_subattackerhpbydmg` work-cap cliff -> `2/2` complete, `71` overlaps, `0` duplicates), unified `PcSelector`/CLI ergonomics, and hardened `tools/fast_gate.sh`
- [Round 40 report](REPORT.md#round-40-freeze-and-live-certification) and [measurements](PROFILE.md#42--round-40): Pre-verified surgical unlocks & CLI/presentation fixes (Schema V25 + QIDX v10 strictly frozen): hoisted ELF external GOT propagation (`rust_hard` `-28` open / `-18.2%`), transparent PE Load Config CFG dispatch forwarding (`fmod` `62/62` and `sqlite3` `3/3` sites off `W0`, plus `zlib1`/`libcocos2d`/`libExtensions` CFG wins), `.text` IAT jump-thunk callback initializers (`sqlite3` `-136` open / `-15.0%`), opt-in cross-receiver/positive-slot installed crossings (`GD+optin` `-207` open, `+208` installed sites) + R39 P2 R5 soundness closures, and B1–B5 CLI/MCP/presentation fixes (`why` selectors & hex PCs, `native_return_encoding` guidance, linked-DLL target formatting)
- [Round 39 report](REPORT.md#round-39-freeze-and-live-certification) and [measurements](PROFILE.md#41--round-39): Clean Schema V25 + QIDX v10 consolidation (`-2,796` P1 LOC, L3 `immutable.rs` retired on `0` unique witnesses, typed pre-join `reuse.rs`), witnessed installed-table return summaries (Default + Opt-in `--observed-vptr-stability`: `GD` `+1,069` / `+2,234` `Open -> Corroborated`, `214` Cocos / `21` Extensions / `142` GD producers, expanded Oracle 1A `oracle/returns.rs`), and cross-binary unlocks (`sqlite3` `-676` open / `-42.7%` via wide `bv128` table-copy witnesses, SM64 `no_diagnostic 323 -> 0`, `emerald` `_call_via_rN` trampoline corroboration, `+81` byte-verified `MachineReturn` recoveries across x86-64/ARM/MIPS)
- [Round 38 report](REPORT.md#round-38-freeze-and-live-certification) and [measurements](PROFILE.md#40--round-38): Concrete L1 Oracles 1A/1B (`0.37s`, `12/12` mutant kills), first-rejection observability (`--open-breakdown --by-loss` CLI == MCP, exact budget tags, V24/QIDX v9 frozen), sound root-cause fixes across return-slot preservation, generic affine FP recovery & per-query slice fuel (`-790` open, `+482` partial, `+321` `MachineReturn` across x86-64/ARM/MIPS, `255/255` x86-64 verified `0xC3`), and Pillar 4 independent simplification memos
- [Round 37 report](REPORT.md#round-37-freeze-and-live-certification) and [measurements](PROFILE.md#39--round-37): V24/QIDX v9, param/struct callback writers (`sqlite3` `-12`, `libcocos2d` `-7`, `fmod` `-6`, `GD + win64` `-256` open), sound dynamic-ELF numeric admission (`readonly` vs. `eval_readonly` + `static_only_reads` taint), warm-build recovery (`-34%` to `-63%` wall time, `-28%` to `-48%` archive size) + `tools/fast_gate.sh`, and region-structured `--format pseudo` (6/6 `--pseudo-strict` SHA-256 byte-identical, CLI == MCP parity)
- [Round 36 report](REPORT.md#round-36-freeze-and-live-certification) and [measurements](PROFILE.md#38--round-36): V23/QIDX v8, x86-64 `.rodata` jump tables & opt-in N64 boot-rodata, region-clipped `GlobalFootprint`, confined escape / mutable callback writers (`sqlite3` `-841` open) / secondary vtables / fat pointers, interprocedural `ReturnRange` & `CallerRanges` + whole-image `--field-deps`, dynamic `trace-diff` / `why --verify` / `--layout --trace` + inline corroborated `pseudo` PCs, and 6 fast (`1.03s`) reusable invariant harnesses
- [Round 35 report](REPORT.md#round-35-freeze-and-live-certification) and [measurements](PROFILE.md#37--round-35): V22/QIDX v7, sound allocator freshness & `win64.jsonl` PE leaf-vtable fix, whole-image `--field-accesses`/`--touches`/`--layout`, `RomTable` CRC-32 `compare` & `custom-ir audit`, and `ir-trace` v2 + `--emit-seed`/`eval --seed`
- [Round 34 report](REPORT.md#round-34-freeze-and-live-certification) and [measurements](PROFILE.md#36--round-34): V21/QIDX v6, `sat-smt` modular affine & prepared families, symbolic stack specialization + Probe-then-Prove, rolled-vs-unrolled `compare`, cross-DLL flow, bounded extents, and singleton global write accounting
- [Round 33 report](REPORT.md#round-33-freeze-and-live-certification) and [measurements](PROFILE.md#35--round-33): object-lifetime heap flow, tactic engine, polyvariant specialization, and `compare`
- [Round 29 report](REPORT.md#round-29-freeze-and-live-certification) and [measurements](PROFILE.md#31-round-29-certification-scaling-reuse-ab-and-kuna-comparison): L1 workbench, FSM learning, slicing, specialization, and CLI/MCP parity
- [Round 30 report](REPORT.md#round-30-freeze-and-live-certification) and [measurements](PROFILE.md#32--round-30): V20/QIDX v5, compact pseudocode, proof and replay surfaces, and certification
- [Round 23 report](REPORT.md#round-23-linked-dispatch-scoped-receipts-realigned-frames--seekable-queries--freeze-3742ce84dc58): V17 linked dispatch evidence, strict Win64 leaf roots, scoped receipts, dynamically realigned frames and seekable queries
- [Round 24 report](REPORT.md#round-24-guarded-checks-callback-evidence-and-banked-abi--freeze-167ec0e621): V18, QIDX v3, MCP and real-binary findings
- [Round 24 measurements](PROFILE.md#26-round-24-callback-evidence-and-retained-sessions): A/B, scaling, reuse, latency and runtime packs
- [`PLAN.md`](PLAN.md): the original plan with a status map
- [Round 23 measurements](PROFILE.md#25-round-23-exact-retypd-work-and-seekable-queries): baseline A/B, parallel scaling, incremental reuse and QIDX query latency
- [`docs/HISTORY.md`](docs/HISTORY.md): milestone-by-milestone history and metrics
