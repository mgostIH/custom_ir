# `ir-sdk` API Reference

`ir-sdk` is the typed, `#![forbid(unsafe_code)]` Rust API for `custom_ir`.
Every analysis, proof check, equivalence proof, concrete evaluation, concolic
search, patch impact query, Lean 4 export, and live runtime session flows
through typed handles that enforce target, revision, and evidence boundaries at
compile time.

## 1. Crate Features and Import

Import everything needed for common scripts with a single line:

```rust
use ir_sdk::prelude::*;
```

| Feature | Default | Enables |
|---|---|---|
| `live` | on | Interactive `Session<T, Linux \| Gdb \| Mgba>`, `Checkpoint`, `UntrustedProposal`, and launch/probe config types. |
| `lean` | on | Optional `ir-lean` export (`export_lean`, `export_lean_pair`, `LeanExportOptions`) and kernel checking (`check_with_lean_kernel`). |
| `gba-replay` | on | Verified mGBA trace replay and Emerald button-branch helpers inside `live::mgba`. |
| `cranelift` | off | Opt-in JIT parity helpers (`eval_with_cranelift_parity`, `eval_ir_with_cranelift_parity`). |

Core inspection, indexing, evaluation, concolic, checking, comparison, receipts,
and patching compile with `--no-default-features`.

## 2. Receiver-Oriented Operations

Start from a loaded [`Program<T>`] (`Code<T, Base>`) or a patched
[`Revision<T>`] (`Code<T, Patched>`). Functions are context-preserving
[`FuncRef<'a, T, K>`] handles that carry both the target marker `T`
([`Elf64`], [`Pe64`], [`Gba`], [`N64`]) and the revision state `K` ([`Base`] or
[`Patched`]).

| Receiver | Entry point | Result |
|---|---|---|
| [`Program<T>`] | `open_elf`, `from_elf_bytes`, `open_pe`, `open_gba`, `open_n64`, `from_n64_bytes` | Admitted base program (`Base`). |
| [`Program<T>`] | `apply_patch(PatchSet)` | Immutable [`Revision<T>`] (`Patched`); rejects empty patch sets. |
| [`Program<T>`] | `with_workspace(WorkspaceOptions, \|ws\| ...)` | Generation-scoped [`Workspace<'_, T>`] for writable overlays and base-only receipts. |
| [`Code<T, K>`] | `read_bytes_at(addr, ByteLen)`, `read_words_at(addr, ByteLen, WordFormat)` | Section-bounded [`ByteSlice`] or [`WordsPreview`]. |
| [`Code<T, K>`] | `search_text(pattern)` -> `.encoding(...)`, `.case(CaseSensitivity)`, `.scope(ScopeChoice)`, `.run()` | [`SearchReport`] (presentation/discovery aid only). |
| [`Code<T, K>`] | `function_at(ExecutionPc)`, `function_by_name(name)`, `function(pc)` (x86), `arm_function`/`thumb_function` (GBA), `fr0_function`/`fr1_function` (N64) | Context-preserving [`FuncRef<'a, T, K>`]. |
| [`FuncRef<'a, T, K>`] | `disasm()` -> `.before(n)`, `.after(n)`, `.max_bytes(n)`, `.include_l0()`, `.run()` | [`DisasmListing`] with delay-slot/context metadata. |
| [`FuncRef<'a, T, K>`] | `lift(LiftDiscipline)` -> `ir_listing()`, `cfg_summary()`, `pseudo_listing(PseudoStyle)` | [`LiftedFunction`] views preserving discipline. |
| [`FuncRef<'a, T, K>`] | `eval()` -> `.reg_u64(...)`, `.buffer(reg, ByteLen)`, `.inspect_mem(reg, ByteLen)`, `.run()` | Owned [`EvalResult`] with architectural checks. |
| [`FuncRef<'a, T, K>`] | `concolic()` -> `.sym_reg(...)`, `.sym_ram(GuestSpan)`, `.sink_trap()`, `.run()` | [`ConcolicReport`] with `ReplayStatus` and limitations. |
| [`FuncRef<'a, T, K>`] | `check()` -> `.reach(...)`, `.bounds(...)`, `.assert(...)`, `.run()` / `.run_one()` | Sealed [`CheckReport`] / [`CheckResult`]. |
| `FuncRef<'a, X86, K>` | `isa_safety(IsaCheckOptions)` | Sealed [`IsaSafetyVerdict`] (`NonVacuousDispatch` vs `NoGuardedSites`). |
| [`FuncRef<'a, T, K>`] | `compare(other)` -> `.observe_ram()`, `.private_stack(sp, StackLayout)`, `.run()` | Ordinary [`CompareOutcome`] with sealed [`CompareVerdict`]. |
| `FuncRef<'a, Elf64, Base>` | `compare_pinned(right)` -> `.init_reg(...)`, `.ram(GuestSpan)`, `.prepare()` -> `.run()` | [`PreparedPinned`] (pre-solve [`ComparisonContract`]) -> [`CompareOutcome`]. |
| [`Program<T>`] | `build_index(&prog, &opts)`, `build_linked_index(&prog, &links, &opts)` | Whole-program `Index` (`find_symbols`, `list_functions`, `callees_of`, `callers_of`). |
| Archive path | `open_index(path)`, `open_index_with_cache(src, cache)` | `WorkspaceSession` (for `query_xrefs(&mut session, target, overlay)` and `session.report_snapshot()`). |
| [`Code<T, K>`] | `materialize(producer)` -> `.output_span(GuestSpan)` / `.output_buffer(reg, ByteLen)`, `.memory(...)`, `.reg_u64(...)`, `.run()` | Sibling [`FrozenCode<T>`] (`SandboxEvaluated` origin, empty readonly view). |
| [`FrozenCode<T>`] | `from_bytes` (`ctx=0`) / `from_{arm,thumb}_bytes` (`Gba`) / `from_{fr0,fr1}_bytes` (`N64`), `function_at(ExecutionPc)`, `entry_function()` | [`FrozenFuncRef<'a, T>`] (`disasm`, `lift`, `check`, `compare`, `compare_against_program`). |
| [`Revision<T>`] | `analyze_patch_impact(&index, &revision)` | Sealed [`PatchImpact`] (`ExactUnderIndex` vs `Widened`). |
| `Session<T, B>` | `launch_linux`, `attach_gdb`, `launch_mgba` (feature `live`) | Backend-typed session; `apply_revision` is GDB-only, `observations()` borrows `&mut self`. |

Receipts are base-only: [`ReceiptSession::load_program`] takes
`(dir, &prog, MxcsrPolicy::...)` (accepting only [`Program<T>`] / [`Base`],
never raw booleans). [`CheckBuilder::with_receipts`] and ordinary
[`CompareRequest`]'s `.with_left_receipts` / `.with_right_receipts` /
`.with_receipts` take borrowed receipt sessions (`&ReceiptSession<'_>` or
`&ir_workbench::claim::receipts::Session<'_>`) and restrict to [`Base`] handles.

## 3. Compiled Recipes (`ir_sdk::prelude::*` + `std` Only)

### 3.1 Inspection and Text Search

```rust,no_run
use std::path::Path;
use ir_sdk::prelude::*;

fn inspect_and_search(elf: &Path) -> Result<()> {
    let prog = Program::<Elf64>::open_elf(elf)?;
    let func = prog.function_by_name("host_fill")?;
    let bytes = prog.read_bytes_at(func.pc(), ByteLen::new(16))?;
    let hits = prog
        .search_text("libfill.so")
        .encoding(EncodingChoice::Utf8)
        .case(CaseSensitivity::Sensitive)
        .scope(ScopeChoice::Readonly)
        .run()?;
    let listing = func.disasm().before(0).after(8).max_bytes(256).include_l0().run()?;
    let lifted = func.lift(LiftDiscipline::Numeric)?;
    let pseudo = lifted.pseudo_listing(PseudoStyle::BestEffort)?;
    println!("bytes={} hits={} insts={} pseudo_len={}", bytes.length, hits.total_matches, listing.instructions.len(), pseudo.text.len());
    Ok(())
}
```

### 3.2 Indexing and Atomic Presentation Annotations

```rust,no_run
use std::path::Path;
use ir_sdk::prelude::*;

fn index_and_annotate(elf: &Path, overlay: &Path) -> Result<()> {
    let prog = Program::<Elf64>::open_elf(elf)?;
    let func = prog.function_by_name("host_fill")?;
    let idx = build_index(&prog, &IndexBuildOptions::default())?;
    let entry = find_symbols(&idx, "host_fill")[0].entry;
    println!("functions={} callees={}", list_functions(&idx).len(), callees_of(&idx, entry).len());

    prog.with_workspace(WorkspaceOptions::writable_overlay(overlay), |ws| {
        let rev = ws.annotation_revision()?;
        let op = ws.function_annotation(func, "renamed_fill", None, OverlayProvenance::Analyst)?;
        let committed = ws.annotate(Some(rev), ConflictPolicy::Fail, &[op])?;
        println!("overlay_rev={}", committed.revision.get());
        Ok(())
    })
}
```

### 3.3 Concrete Evaluation

```rust,no_run
use std::path::Path;
use ir_sdk::prelude::*;

fn run_concrete_eval(elf: &Path) -> Result<()> {
    let prog = Program::<Elf64>::open_elf(elf)?;
    let func = prog.function_by_name("sum_bytes")?;
    let out = func
        .eval()
        .reg_u64(X86Reg::RSI, 4)?
        .buffer_bytes(X86Reg::RDI, [1u8, 2, 3, 4])?
        .run()?;
    assert!(out.stop.is_returned());
    println!("rax={:?}", out.register(X86Reg::RAX));
    Ok(())
}
```

### 3.4 Property Checks and ISA-Feature Dispatch Safety

```rust,no_run
use std::path::Path;
use ir_sdk::prelude::*;

fn run_checks(elf: &Path, rom: &Path) -> Result<()> {
    let prog = Program::<Elf64>::open_elf(elf)?;
    let func = prog.function_by_name("guarded")?;
    let result = func
        .check()
        .ordinary_ram()
        .private_stack()
        .reach("return")
        .run_one()?;
    let isa = func.isa_safety(IsaCheckOptions::default())?;
    println!("check={:?} isa={:?}", result.outcome(), isa);

    // `assume_aligned_loads()` is type-gated to N64 targets only.
    let n64 = Program::<N64>::open_n64(rom)?;
    let boot = n64_boot_info(&n64);
    let n64_res = n64.fr0_function(boot.effective_entry.pc)?.check().assume_aligned_loads().sink("trap").run_one()?;
    println!("n64={:?}", n64_res.outcome());
    Ok(())
}
```

### 3.5 Ordinary and Pinned-RAM Comparisons

```rust,no_run
use std::path::Path;
use ir_sdk::prelude::*;

fn run_comparisons(elf: &Path, dir: &Path) -> Result<()> {
    let prog = Program::<Elf64>::open_elf(elf)?;
    let left = prog.function_by_name("scalar_zero")?;
    let right = prog.function_by_name("avx2_zero")?;
    let stack = StackLayout::new(256, 16, 8);

    // Ordinary comparison (optionally backed by base-only receipts).
    let rcpt = ReceiptSession::load_program(dir, &prog, MxcsrPolicy::Checked)
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    let ordinary = left
        .compare(right)
        .private_stack(X86Reg::RSP, stack)
        .register(X86Reg::RAX)
        .with_left_receipts(&rcpt)
        .run()?;
    println!("ordinary={:?}", ordinary.verdict());

    // Pinned-RAM comparison on two unmodified Elf64 Base functions.
    let prepared = left
        .compare_pinned(right)
        .private_stack(X86Reg::RSP, stack)
        .ram(GuestSpan::new(0x50_0000, ByteLen::new(32)))
        .observe_mapped_ram()
        .register(X86Reg::RAX)
        .prepare()?;
    assert_eq!(prepared.expected_contract().observe, Observe::Return);
    let pinned = prepared.run()?;
    println!("pinned={:?}", pinned.verdict());
    Ok(())
}
```

### 3.6 Patch and Live Session (Feature `live`)

```rust,no_run
#[cfg(feature = "live")]
fn patch_and_checkpoint(
    elf: &std::path::Path,
    rom: &std::path::Path,
    patch: ir_sdk::prelude::PatchSet,
    mgba_cfg: &ir_sdk::prelude::MgbaLaunchConfig,
) -> ir_sdk::prelude::Result<()> {
    use ir_sdk::prelude::*;

    // GDB RSP (`ir-gdb-adapter`) supports live apply/revert (not `CAP_REVERSIBLE`).
    let prog = Program::<Elf64>::open_elf(elf)?;
    let rev = prog.apply_patch(patch)?;
    let spec = GdbTargetSpec::from_elf(&prog, elf.to_path_buf())?;
    // Use `Kill` on disposable targets so a non-`Applied` revert cannot detach with modified bytes.
    let mut gdb_cfg = GdbAttachConfig::new("127.0.0.1:1234");
    gdb_cfg.on_close = GdbClosePolicy::Kill;
    let mut gdb = Session::<Elf64, Gdb>::attach_gdb(&prog, &spec, &gdb_cfg)?;
    let require_applied = |label: &str, outcome: MutationOutcome| -> Result<()> {
        match outcome {
            MutationOutcome::Applied { .. } => Ok(()),
            MutationOutcome::NoOp { .. }
            | MutationOutcome::MetadataOnly { .. }
            | MutationOutcome::PreflightMismatch { .. }
            | MutationOutcome::Partial { .. }
            | MutationOutcome::Uncertain { .. } => {
                Err(SdkError::analysis(format!("{label} did not apply cleanly: {outcome:?}")))
            }
        }
    };
    require_applied("apply_revision", gdb.apply_revision(&rev)?)?;
    require_applied("revert_to_base", gdb.revert_to_base()?)?;
    let has_proposal = gdb.observations(SelectionRequest::default()).is_ok();
    println!("effective={} has_proposal={}", gdb.effective_digest(), has_proposal);

    // Headless mGBA supports session-owned reversible checkpoints.
    let gba = Program::<Gba>::open_gba(rom, None)?;
    let mut mgba = Session::<Gba, Mgba>::launch_mgba(&gba, rom, mgba_cfg)?;
    let ck = mgba.checkpoint()?;
    let _ = mgba.restore(&ck)?;
    Ok(())
}
```

### 3.7 Dynamic Code Materialization (Stage D1)

```rust,no_run
use std::path::Path;
use ir_sdk::prelude::*;

fn materialize_and_compare(elf: &Path, dst: u64, src: u64, cipher: &[u8], seed: u64, fixup: u64) -> Result<()> {
    let prog = Program::<Elf64>::open_elf(elf)?;
    let unpacker = prog.function_by_name("unpack_and_fixup")?;
    let ref_fn = prog.function_by_name("ref_compute")?;
    let frozen: FrozenCode<Elf64> = prog
        .materialize(unpacker)?
        .output_span(GuestSpan::new(dst, ByteLen::new(cipher.len())))
        .memory(src, cipher)
        .reg_u64(X86Reg::RDI, dst)?
        .reg_u64(X86Reg::RSI, src)?
        .reg_u64(X86Reg::RDX, cipher.len() as u64)?
        .reg_u64(X86Reg::RCX, seed)?
        .reg_u64(X86Reg::R8, fixup)?
        .run()?;
    let f = frozen.entry_function()?;
    let lifted = f.lift()?;
    let chk = f.check().ordinary_ram().reach("bb0").run_one()?;
    let cmp = f
        .compare_against_program(ref_fn)
        .private_stack(X86Reg::RSP, StackLayout::new(256, 16, 8))
        .register(X86Reg::RAX)
        .run()?;
    println!(
        "key={} insts={} status={} scope={:?} cmp={cmp:?}",
        frozen.key(),
        lifted.ir_listing().inst_count,
        chk.decision().status(),
        chk.conclusion().scope,
    );
    Ok(())
}
```

## 4. Named Registers, Coordinates, and Units

- **x86-64 ([`X86Reg`]):** `RAX`, `RCX`, `RDX`, `RBX`, `RSP`, `RBP`, `RSI`, `RDI`,
  `R8`..`R15`, `RIP`, `RFLAGS`, `CF`, `PF`, `AF`, `ZF`, `SF`, `OF`, `DF`,
  `FS_BASE`, `GS_BASE`, `MXCSR`, `XMM0`..`XMM15`, `YMM0H`..`YMM15H`.
- **GBA ([`GbaReg`]):** `R0`..`R12`, `SP`, `LR`, `PC`, and individual flag cells
  `N`, `Z`, `C`, `V`, `T` (there is no packed `CPSR` register cell).
- **N64 MIPS O32 ([`MipsReg`]):** `ZERO`, `AT`, `V0`, `V1`, `A0`..`A3`, `T0`..`T9`,
  `S0`..`S7`, `K0`, `K1`, `GP`, `SP`, `FP`, `RA`, `HI`, `LO`, `PC`, `F0`..`F31`, `FCSR`.
- **Dynamic IDs:** `from_id(reg_id)` validates membership in the target bank.
- **Coordinates ([`ExecutionPc`]):** Always preserve architectural context
  (ARM `ctx=0` vs Thumb `ctx=1` on GBA; FR0 `ctx=0` vs FR1 `ctx=1` on N64).
  `Workspace::function_annotation` emits canonical `pc_key` strings (`0xpc` for
  `ctx=0`, `0xpc/ctxN` for non-zero contexts like Thumb/FR1).
- **Units:** [`ByteLen`] wraps raw byte counts; [`GuestSpan`] pairs a start
  address with [`ByteLen`] (half-open `[start, end)` ranges such as
  `IndexBuildOptions::n64_immutable_rodata` use `std::ops::Range<u64>`);
  [`StackLayout`] encodes `(frame_bytes, alignment, entry_residue)`.
- **Policies:** [`MxcsrPolicy`], [`CalleePolicy`], [`CaseSensitivity`],
  [`PseudoStyle`], [`ReportFormat`], [`OverlayIdentityPolicy`],
  [`IsaEmitPolicy`], [`LeanModuleFormat`], and [`LeanModuleOrigin`] replace
  ambiguous positional booleans.

## 5. Verdicts, Contracts, and Error Handling

- **Closed vs. conditional equivalence:** [`CompareVerdict`] separates
  [`ClosedEquivalence`] (unconditional), [`ConditionalEquivalence`] (non-empty
  premises such as pinned RAM or receipts), [`ReplayedDifference`] (concrete
  divergent witness), and `Inconclusive` ([`CompareBlocker`]). Sealed proof
  tokens cannot be forged or deserialized with `serde_json::from_str`.
- **Pinned RAM observation contract:** `PinnedCompareRequest::observe_mapped_ram()`
  sets `expected_contract().observe == Observe::Return` with `observed_ram:*`
  entries recorded in `spec_constraints` — it does **not** implicitly observe
  `rax`. Add `.register(X86Reg::RAX)` explicitly to check return values.
- **Address guards:** Check statements record [`AddressGuardPolicy`]
  (`NotApplicable`, `Retained`, or `AssumeCanonicalMemoryAndControlTargets`)
  derived from actual lifting, including receipt-forced lossless lifts.
- **Concolic replay honesty:** [`ConcolicReport`] never mints proof tokens.
  Every triggered [`SearchLimitation`] stays in `incomplete` even when a goal
  is reached. [`ReplayStatus`] reports `NotRequested`, `TargetVerified`, or
  `Failed`. `GuestConcolicSpec::default()` enables `verify_winner: true`,
  whereas `StandaloneConcolicSpec::default()` defaults to `verify_winner: false`.
- **Patch impact:** [`PatchImpact`] separates `ExactUnderIndex` from `Widened`
  (carrying a non-empty `WideningReasons` slice).
- **Dynamic frozen snapshots (D1):** [`FrozenCode<T>`] is a sibling type (not
  [`CodeState`]) with no `.image()`, `Into<Program<T>>`, or `ReceiptSession`
  support. [`SnapshotKey`] commits bytes, VA, context, target, and policy (no
  session epochs); the immutable-data view is empty so self-loads never fold.
  [`FrozenDecision`] and [`FrozenCompareVerdict::Conditional`] never yield
  [`ProvedOnMachine`] or [`ClosedEquivalence`]: inspect
  [`FrozenCheckResult::conclusion()`] (`scope`, `domain`, `premises`),
  `FrozenDecision::status()` / `premise()` / `domain()`, and
  `FrozenConditionalEquivalence::premises()`; [`FrozenDivergence`] retains
  premises, origins, and entries on divergence. [`FrozenLift`] /
  `discover_snapshot` may retain `ResidualIndirect` until `check_snapshot` or
  `compare_snapshot` enforces control closure.
  [`SnapshotOrigin::from_trusted_sandbox_evaluation`] is a trusted-materializer
  boundary constructor (bound to `output_key`, non-`Deserialize`), not a
  cross-crate unforgeable capability; detached bytes record `DetachedBytes`.
- **Bounded emitted SysV leaf evidence (`D2a`, `ir_sdk::emit`):**
  [`emit::EmittedLeaf`] verifies bounded x86-64 SysV leaf snapshots (no calls,
  no memory writes, no non-return memory reads, `<= MAX_EMITTED_BYTES`) with
  exact extensional checks, differential sampling, and explicit-choice witness
  replay. Resulting evidence retains `AssumesFrozenFetchWindow` and cannot be
  promoted to `ProvedOnMachine`, `ClosedEquivalence`, or static index
  authority (enforced by 3 `compile_fail` doctests).
- **`pseudo` JSON v3 envelope (`PSEUDO_JSON_VERSION = 3`):** Shared across
  `render_pseudo_json` (`P`), `DecompFunc::to_json` (`F`), and `Zoom::to_json`
  (`Z`). Non-strict JSON is compact by default. Strict output retains its
  original indented, explicit-default encoding. `ir_report::pseudo` also exposes
  `render_pseudo_json_pretty` and `render_pseudo_json_compact`.
  - Non-strict `P`, `F`, `Z`: per-function `registers` maps decimal register IDs
    to architectural names. Missing expression `name`/`hint` and node `comment`
    mean `null`; missing `expanded` (including FP groups), `collapsed` and
    provenance site `external_owner` mean `false`; missing node `children`
    means `[]`. `result_elided: true` on a read omits only the unused result,
    not the memory event. IDs, `origins` and provenance links are not renumbered.
    Zoom JSON `external_defs` and `boundary_edges` describe raw dependencies;
    text lists only imports referenced by the displayed body.
  - Always present on `P`, `F`, `Z`: top-level `format`, `format_version`,
    `isa`, `abi`, `view`, `frame`, `memory`, `strict`, `functions`, nullable
    `type_analysis_notice`; per-function `subject`, `strict`,
    `presentation_revision`, `root`, `nodes`, `expressions`, `provenance`,
    `proof`, `assumptions`, `diagnostics`, `accounting_verified`, nullable `annotation`,
    `zoom` (`null` on `P`/`F`, object on `Z`), `boundary_edges` (`[]` on
    `P`/`F`, array on `Z`).
  - `P`, `F`, `Z`: only a clean view has top-level `clean`, with `packs`
    (rule-pack names) and `private_stack` (boolean). A transfer with recovered
    register state rather than a proved return signature has `return_state`:
    an array of `{register, value}` lanes, where `value` is an expression ID
    or `null` for the register's current value.
  - `P`, `F`, `Z`: FP operations have `operator`, `format`, and `policy`
    fields. Statement `fp_bookkeeping` names expandable groups; `discharge`
    records an elided immutable read's range, decoded word and observer
    authority. `assumptions.unobserved_immutable_reads` is false in strict
    mode. Diagnostics separate `kind` from nullable `detail`.
  - Plan-only decorations (present on `P`, absent on `F`/`Z`): nullable
    `overlay`, `params` array, nullable `capabilities` (input, output,
    parameter and return nodes with `tags`, `evidence` and `fields`),
    `proof_branches` and `site_receipt_annotations` arrays, statement
    `access` (memory ops only; `access.endian` and core `operation.endian`
    both use `"Little"` / `"Big"`, `strided` includes arithmetic and a
    nullable symbolic bound), and transfer nullable `dispatch` / `fp_predicate`.
  - `proof.status` is one of `Unattempted`, `Incomplete`, `Proved`,
    `Conditional`, or `Disproven` (with replayable `witness` required for
    `Disproven`). Deserialized `ProofAuthority` is never accepted as
    suppression authority.
  - `P`, `F`, `Z`: bounded `--smt-prune` records `proof.run` as `"complete"`,
    `"skipped"` or `"interrupted"`, even without a verified fact. Skip and
    interruption details are in `proof.scope`. An unattempted proof omits
    `run`; evidence without a bounded planner run uses `null`. Run outcome
    is independent of partial coverage and explicit premises (including
    `assume-canonical-memory-and-control-targets` on x86-64).
- **Live session evidence and admission:** `Session::observations` returns
  `Err(EvidenceError)` whenever code generation mutated, evidence diverged, or
  the image binding mismatched. `Checkpoint` is opaque and session-owned;
  `restore` rebuilds the effective image atomically while keeping
  `code_generation` monotonic so prior-branch observations stay refused.
  Headless mGBA launches enforce Linux `x86` / `x86_64` / `aarch64` race-free
  no-symlink regular-file admission on ROM, save, state, and keys inputs.

### 5.1 Original-IR Proof Scripts (`ir_sdk::verify::script`)

Build a [`verify::script::ProofPlan`] in one solver arena. The plan contains
terms, not callbacks. `check` and `check_with_replay` require a **separate
requested entry domain**: it must be satisfiable and imply every `requires`
and layout condition. Only a successful check yields a
[`verify::script::SealedTheorem`].

```rust
use ir_sdk::verify::script::*;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let entry = Address { context: ContextId(0), pc: 0x1000 };
    let body = Body::parse(MachineKind::X86SysVElf64, entry,
        "fn @id(%0:bv8) -> bv8 { entry: ret %0 }")?;
    let mut s = Solver::new();
    let mut plan = ProofPlan::new(&mut s, &body)?;
    let input = plan.entry().value(ValueId(0))?;
    let output = plan.exit().returns()[0];
    plan.ensures("identity", s.eq(output, input))?;

    let requested = s.tt();
    let before = s.stats();
    let proof = plan.check_with_replay(&mut s, requested, 1, 16)?;
    let work = s.stats().delta_since(&before);
    println!("{} fresh gates, {} CDCL ticks", work.fresh_gates, work.cdcl_ticks);
    proof.summary().require(TerminationStatus::Total, Scope::Conditional)?;
    let json = proof.canonical_json()?;
    plan.recheck(&mut s, requested, 1, &json)?;
    Ok(())
}
```

`Solver::stats()` snapshots cumulative work. `delta_since` subtracts counters
saturating at zero and keeps the latest decline and fallback reasons.
`gf2_packed_work` is part of `linear_work`. `last_check_telemetry()` covers
only the last solver query, not the whole plan. Neither affects certificates.

| Task | Entry point | Checked meaning |
|---|---|---|
| Select a body | `Body::lift(func, MxcsrPolicy::Checked)`, `Body::x86_bytes(kind, base, bytes, pc, budget)` | Reacquire a `Base` function or decode a contiguous byte mapping. Inspect `body.function()` for block IDs. `Body::parse`, `Body::supplied` and `Body::frozen_ir` are **IR only**, not image evidence. |
| Locate a machine block | `body.block_at(pc)`, `body.unique_instruction_block(bytes)`, `body.call_site_to(target_pc)` | Select an entry by PC or exact first instruction bytes, or a linked call by immediate target. Use the branch PC if MIPS entry provenance contains only delay-slot bytes. Requires exactly one machine match across contexts. Returns a `BlockId`, not proof evidence. |
| Specify memory | `plan.slice`, `reads`, `modifies`, `disjoint`, `sysv_layout` / `win64_layout` | Declare entry slices and permissions. Include the returned layout predicates in the intended domain. Stack helpers check alignment, non-wrap, home space and separation from buffers; `disjoint` separates buffer pairs. |
| Prove a return | `plan.canonical_return_token(&mut s)`, `plan.ensure_stack_return(&mut s)` | The former is an entry predicate for lossless x86. The latter requires an intact eight-byte LE token, context, SP + 8 and representable slot/post-SP/home space, **not** alignment, access permissions or a caller continuation. |
| State a range | `forall`, `bytes_eq`, `all_bytes`, `frame_outside`, `plan.for_all` | `[lo, hi)` is empty when `hi <= lo`. `bytes_eq` compares live RAM to an entry `slice.snapshot()`; byte guards are obligations. Frames accept `bv64` addresses including the last physical byte. `@proof/` is reserved. |
| Prove a loop | `plan.cut`, `point.assert`, `point.for_all`, `point.decreases` | Use `Unsigned::word` and `plus` / `times` / `minus` for non-wrapping lexicographic ranks. `plan.point` annotates a block without cutting. `ghost` / `ghost_map` initializers depend on entry; `point.update` assignments read the same pre-edge state. |
| Guide induction | `point.split_store`, `point.auto_instantiate`, `point.instantiate` | Split a ghost write at a **flow** block into a post-store key bound and `<`, `==`, `>` cases. That block cannot become a cut. Scanned RAM keys, like actual reads, trigger guarded instances at absolute addresses or offsets from each fact's `relative_to` base. |
| Compose | `plan.call_summary(site, &proof)`, `Universal::call_label(site, label)` | Bind an SDK-issued `SealedTheorem` in the same arena, not a raw `CheckedSummary`. Downstream hints use `@proof/call/{block}/{label}`. `partial()` cannot discharge a total caller. Flat RAM is a `Conditional` premise; inspect `summary().assumptions()`. |
| Project GF(2) state | `LinearMap::new`, `then`, `apply`, `AffineMap::apply_with_init` | Columns are low bit first. For `M(x xor init) xor c`, keep both XORs outside `M`. `solve_gf2_linear(&[(x, y), ...])` fits an **untrusted** `(M, c)` with sat-smt's packed `Gf2System`, without SAT fallback. Prove its equality on symbolic inputs, not samples. |

`check_with_replay` adds an interpreter step limit to the CFG edge budget.
Display `CheckError::Kernel(Error::Diagnostic(d))` for the failed edge, clause,
values, index and available hints. Only `EntryReplayedCounterexample` reports
a concrete entry violation. `Certificate` JSON is a comparison record, never
a proof token; `recheck` reruns the live plan and requires canonical bytes.
See `crates/ir-sdk/tests/verify_script.rs` for copy and two-loop proofs.

## 6. Capability Matrix and Examples

| Target | `eval` | `concolic` | `check` | `compare` | `compare_pinned` | `isa_safety` | `lean` | `live` |
|---|---|---|---|---|---|---|---|---|
| [`Elf64`] | yes | yes | yes | yes | `Base` only | yes | yes | `Linux`, `Gdb` |
| [`Pe64`] | yes | yes | yes | yes | no | yes | yes | `Gdb` |
| [`Gba`] | yes | yes | yes | yes | no | no | yes | `Mgba`, `Gdb` (`GdbTargetSpec::from_gba`) |
| [`N64`] | yes | yes | yes (`assume_aligned_loads`) | yes | no | no | yes | `Gdb` (`.z64`) |

Runnable examples under `crates/ir-sdk/examples/` (`cargo run --locked --offline -p ir-sdk --example <NAME>`):

- `01_inspect_and_annotate` — ELF64 inspection, indexing, and atomic overlay edits (`ir_sdk::prelude::*` + `std` only).
- `02_gd_noclip_and_patch_impact` — Win64 PE32+ linked indexing, empty-patch rejection, and widened `PatchImpact`.
- `03_checks_and_isa_safety` — x86-64 property checks and sealed CPUID/XGETBV ISA-feature dispatch safety.
- `04_simd_and_crc32c_equivalence` — AVX2 pinned RAM, sNaN MXCSR, zero-gate CRC32C/PCLMULQDQ, phased loops, receipts, callee-saved GPRs.
- `05_concolic_trap_and_patch` — AVX2/FMA eval, optional Cranelift parity, concolic trap discovery, seed binding, patch re-check.
- `06_lean_export` — Lean 4 module export and optional `lean` kernel check (`lean` feature).
- `07_n64_boot_ranges` — `.z64`/`.v64` normalization, FR0/FR1 contexts, delay slots, immutable boot-range verification.
- `08_live_patch_attestation` — mock GDB RSP patch/revert attestation and optional Linux `diff_exec` (`live` feature).
- `09_emerald_rtc_gameplay` — GBA `RtcEpoch`, `KeysSource`, save/state separation, and optional headless Emerald replay (`live` feature).
- `10_dynamic_materialize` — x86-64 stream-cipher unpacker materialization into `FrozenCode<Elf64>`, conditional comparison, GBA Thumb/N64 RDRAM contexts, and self-load non-folding check.
- `11_rle_roundtrip_proof` — x86-64 ELF copy, RLE encoder, decoder and both inline and two-call roundtrips with standalone symbolic replay (GCC 16 register allocation).
- `12_industrial_crc32_proof` — standalone CRC32C scalar/four-lane equivalence, streaming and combine, plus single-bit detection, Barrett projection and `ir-eval` cross-checks.
- `13_live_dynamic_unpacker` — observe RW → RX over IRPB v9, freeze code and a read-only constant in two spans, and check conditional RAX equivalence against a static reference (Linux x86-64, `live`, `ir-linux-adapter`, and `CC`).
- `14_overlapping_memmove` — standalone byte and REP MOVSB loop proofs and a local 16-byte vector lemma.
- `15_simd_utf8_equivalence` — standalone unbounded UTF-8 stream equivalence, finite cert-v2 regression cases and mutant replay.

- Note: stable `rustdoc` verifies `compile_fail` rejection; run
  `python3 tools/check_doctest_codes.py` to verify the annotated `E####`
  error codes in `src/lib.rs` directly against `rustc 1.100.0`.

Generate full HTML API documentation with:

```sh
RUSTDOCFLAGS="-D rustdoc::broken_intra_doc_links -D rustdoc::redundant_explicit_links" \
  cargo doc --locked --offline -p ir-sdk --all-features --no-deps
```
