//! Concolic exploration over guest images and standalone L1 IR using `ir-sat::concolic`.
//!
//! # Evidence Boundary
//!
//! Concolic exploration produces **replay-verified concrete witnesses**
//! ([`ConcolicCase`]), never sealed proof tokens. [`ConcolicReport`] intentionally
//! provides no conversion to `ClosedEquivalence` or `ProvedOnMachine`.
//!
//! Every [`SearchLimitation`] observed during exploration is recorded in
//! [`ConcolicReport::incomplete`] **even when a target goal is reached**, so
//! bounded, concretized, or non-trapping-FP runs are never presented as
//! exhaustive.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
    sync::Arc,
    time::Instant,
};

use ir_core::{
    ast::{Bits, BlockId, Function, RegId, Term, Width},
    provenance::{Address, Site},
};
use ir_eval::{Executable, Exit, MachineEnv, memory::Ram};
use ir_image::AdmittedImage;
use ir_sat::concolic::{Concolic, Config, Exploration, Inputs, Limits, TargetGoal};
use serde::{Deserialize, Serialize};

use crate::{
    error::{Result, SdkError},
    eval::{Guest, MAX_MEMORY_BYTES, MAX_MEMORY_REGIONS, MAX_REGS, cartridge_elf},
    options::{GuestSpan, ReplayStatus},
    program::CodeState,
    target::{Register, Target, X86Target},
    view::FuncRef,
};

mod host;
mod lift;
mod seed;

pub use host::{
    GuestHost, GuestLayout, MAX_CALLEES, MAX_SYM_RAM_REGION, MAX_SYM_RAM_TOTAL, MemRegion,
    RETURN_SENTINEL, SymRamSpec, isa_name, validate_memory_inputs,
};
pub use lift::{LiftedProgram, lift_program};
pub use seed::{
    MAX_INLINE_DEPTH as MAX_SEED_INLINE_DEPTH, SEED_PROVENANCE, SeedAlignment, SeedBinding,
    SeedBindingKind, SeedInitialData, SeedInputEntry, VerifiedSeed, build_and_verify_seed,
    publish_seed, replay_seed_on_code, replay_seed_on_subject, validate_seed, verify_seed_binding,
};

/// Maximum number of symbolic registers accepted per exploration.
pub const MAX_SYM_REGS: usize = 16;
/// Maximum number of symbolic RAM regions accepted per exploration.
pub const MAX_SYM_RAM_REGIONS: usize = 16;
/// Maximum bounded interprocedural callee dispatch depth.
pub const MAX_INLINE_DEPTH: usize = 4;
/// Maximum attempted concolic runs per exploration.
pub const MAX_RUNS: usize = 1024;
/// Maximum IR step fuel per attempted run.
pub const MAX_STEPS: usize = 100_000;
/// Maximum deterministic `sat-smt` tick budget per path analysis.
pub const MAX_TICKS: u64 = 200_000_000;
/// Maximum `sat-smt` gate allocation budget per analyzed run.
pub const MAX_GATES: usize = 2_000_000;
/// Maximum uncovered indirect targets enumerated per path.
pub const MAX_INDIRECT_TARGETS: usize = 64;

/// Limitation or modeling assumption observed during concolic exploration.
///
/// Every triggered limitation is preserved in [`ConcolicReport::incomplete`]
/// **even when [`ConcolicReport::outcome`] is [`ConcolicOutcome::Reached`]**.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SearchLimitation {
    /// Exploration stopped because `max_runs` was exhausted.
    RunLimitReached,
    /// At least one indirect jump hit its target limit or solver budget.
    IndirectIncomplete,
    /// At least one SMT query hit its tick or gate budget.
    SolverBudgetClipped,
    /// One or more candidate executions failed with host or solver errors.
    RunFailures,
    /// Branch flips or candidates were pruned by already-covered outcomes.
    CoveragePruned,
    /// A symbolic address, opaque payload, or indirect target was concretized.
    AddressOrPayloadConcretized,
    /// Floating-point guards assumed non-trapping execution.
    FpNonTrappingAssumed,
    /// A symbolic FP trap exit was pruned because non-trapping modes are unmodeled.
    FpTrapExitPruned,
    /// Symbolic ROM table reads were restricted to the seed table.
    RomTableRestricted,
    /// Symbolic ROM reads discarded alternatives across non-ROM address classes.
    RomAddressClassRestricted,
    /// Execution hit `TrapReason::Unimplemented` (analysis gap, not a guest trap).
    UnimplementedInstructionHit,
    /// A consistency-check root could not be concretely folded.
    ConsistencyCheckUnevaluated,
    /// Architecturally undefined x86 status flags were fixed to zero on read.
    X86UndefinedFlagsFixedZero,
}

impl SearchLimitation {
    /// All 13 defined limitation variants in canonical report order.
    pub const ALL: [Self; 13] = [
        Self::RunLimitReached,
        Self::IndirectIncomplete,
        Self::SolverBudgetClipped,
        Self::RunFailures,
        Self::CoveragePruned,
        Self::AddressOrPayloadConcretized,
        Self::FpNonTrappingAssumed,
        Self::FpTrapExitPruned,
        Self::RomTableRestricted,
        Self::RomAddressClassRestricted,
        Self::UnimplementedInstructionHit,
        Self::ConsistencyCheckUnevaluated,
        Self::X86UndefinedFlagsFixedZero,
    ];

    /// Stable snake_case identifier matching CLI JSON `incomplete_reasons`.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::RunLimitReached => "run_limit_reached",
            Self::IndirectIncomplete => "indirect_incomplete",
            Self::SolverBudgetClipped => "solver_budget_clipped",
            Self::RunFailures => "run_failures",
            Self::CoveragePruned => "coverage_pruned",
            Self::AddressOrPayloadConcretized => "address_or_payload_concretized",
            Self::FpNonTrappingAssumed => "fp_non_trapping_assumed",
            Self::FpTrapExitPruned => "fp_trap_exit_pruned",
            Self::RomTableRestricted => "rom_table_restricted",
            Self::RomAddressClassRestricted => "rom_address_class_restricted",
            Self::UnimplementedInstructionHit => "unimplemented_instruction_hit",
            Self::ConsistencyCheckUnevaluated => "consistency_check_unevaluated",
            Self::X86UndefinedFlagsFixedZero => "x86_undefined_flags_fixed_zero",
        }
    }
}

/// Collect every active [`SearchLimitation`] from exploration counters.
///
/// Called unconditionally regardless of whether a target goal was reached.
pub fn collect_limitations(
    exploration: &Exploration,
    undefined_flags_reads: u64,
) -> Vec<SearchLimitation> {
    collect_limitations_with_failure_count(
        exploration,
        exploration.failures.len(),
        undefined_flags_reads,
    )
}

/// Collect every active [`SearchLimitation`] using an explicit `failures_count`.
///
/// Useful for auditing limitation mapping without synthesizing opaque `Failure` values.
pub fn collect_limitations_with_failure_count(
    exploration: &Exploration,
    failures_count: usize,
    undefined_flags_reads: u64,
) -> Vec<SearchLimitation> {
    let s = exploration.solver_stats;
    let mut out = Vec::new();
    if exploration.run_limit_reached {
        out.push(SearchLimitation::RunLimitReached);
    }
    if !exploration.indirect_complete {
        out.push(SearchLimitation::IndirectIncomplete);
    }
    if s.clipped_queries > 0 {
        out.push(SearchLimitation::SolverBudgetClipped);
    }
    if failures_count > 0 {
        out.push(SearchLimitation::RunFailures);
    }
    if exploration.coverage_pruned > 0 {
        out.push(SearchLimitation::CoveragePruned);
    }
    if exploration.concretizations > 0 {
        out.push(SearchLimitation::AddressOrPayloadConcretized);
    }
    if exploration.fp_non_trapping_pins > 0 {
        out.push(SearchLimitation::FpNonTrappingAssumed);
    }
    if exploration.fp_trap_exit_pruned > 0 {
        out.push(SearchLimitation::FpTrapExitPruned);
    }
    if exploration.rom_table_restricted > 0 {
        out.push(SearchLimitation::RomTableRestricted);
    }
    if exploration.rom_address_class_restricted > 0 {
        out.push(SearchLimitation::RomAddressClassRestricted);
    }
    if exploration.unimplemented_traps > 0 {
        out.push(SearchLimitation::UnimplementedInstructionHit);
    }
    if exploration.consistency_unevaluated > 0 {
        out.push(SearchLimitation::ConsistencyCheckUnevaluated);
    }
    if undefined_flags_reads > 0 {
        out.push(SearchLimitation::X86UndefinedFlagsFixedZero);
    }
    out
}

/// High-level verdict of a concolic exploration run.
///
/// Reaching a target produces concrete witness cases ([`ConcolicCase`]), never
/// a proof token. [`Self::NotReached`] only reflects the bounded exploration
/// model and carries no conversion to `ClosedEquivalence` or `ProvedOnMachine`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ConcolicOutcome {
    /// A configured target goal was reached on a concrete execution.
    Reached,
    /// No target was configured; paths were explored for coverage.
    Explored,
    /// Target was not reached and at least one [`SearchLimitation`] occurred.
    Unknown,
    /// Target was not reached and no [`SearchLimitation`] was recorded.
    NotReached,
}

impl ConcolicOutcome {
    /// Stable lowercase identifier matching CLI JSON `verdict`.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Reached => "reached",
            Self::Explored => "explored",
            Self::Unknown => "unknown",
            Self::NotReached => "not_reached",
        }
    }
}

/// Target steering goal for concolic exploration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ConcolicTarget {
    /// Steer toward a guest PC (preserving ARM/Thumb or MIPS FR0/FR1 context).
    Pc(Address),
    /// Steer toward a block index inside the root function.
    Block(BlockId),
    /// Steer toward any trap hit (`Op::Trap`, `Term::TrapExit`, or pure trap).
    Trap,
}

/// Resource limits controlling a concolic exploration run.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ConcolicLimits {
    /// Total attempted runs (`1..=MAX_RUNS`).
    pub max_runs: usize,
    /// IR step fuel per run (`1..=MAX_STEPS`).
    pub max_steps: usize,
    /// Deterministic `sat-smt` tick budget per path analysis (`1..=MAX_TICKS`).
    pub max_ticks: u64,
    /// Gate allocation budget per analyzed run (`1..=MAX_GATES`).
    pub max_gates: usize,
    /// Maximum uncovered indirect targets per path (`0..=MAX_INDIRECT_TARGETS`).
    pub indirect_targets: usize,
}

impl Default for ConcolicLimits {
    fn default() -> Self {
        Self {
            max_runs: 64,
            max_steps: 10_000,
            max_ticks: 20_000_000,
            max_gates: 500_000,
            indirect_targets: 16,
        }
    }
}

impl ConcolicLimits {
    /// Validate every limit field against module maximums.
    pub fn validate(&self) -> Result<()> {
        if !(1..=MAX_RUNS).contains(&self.max_runs) {
            return Err(SdkError::invalid_argument(format!(
                "max_runs must be 1..={MAX_RUNS}"
            )));
        }
        if !(1..=MAX_STEPS).contains(&self.max_steps) {
            return Err(SdkError::invalid_argument(format!(
                "max_steps must be 1..={MAX_STEPS}"
            )));
        }
        if !(1..=MAX_TICKS).contains(&self.max_ticks) {
            return Err(SdkError::invalid_argument(format!(
                "max_ticks must be 1..={MAX_TICKS}"
            )));
        }
        if !(1..=MAX_GATES).contains(&self.max_gates) {
            return Err(SdkError::invalid_argument(format!(
                "max_gates must be 1..={MAX_GATES}"
            )));
        }
        if self.indirect_targets > MAX_INDIRECT_TARGETS {
            return Err(SdkError::invalid_argument(format!(
                "indirect_targets must be 0..={MAX_INDIRECT_TARGETS}"
            )));
        }
        Ok(())
    }
}

/// Concrete input assignment recorded for one concolic execution case.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ConcolicInputs {
    /// Concrete SSA parameter values (standalone IR only).
    pub params: Vec<Bits>,
    /// Concrete entry register values for symbolized registers.
    pub registers: BTreeMap<RegId, Bits>,
    /// Concrete initial byte values for symbolized RAM addresses.
    pub memory: BTreeMap<u64, u8>,
}

impl From<&Inputs> for ConcolicInputs {
    fn from(inputs: &Inputs) -> Self {
        Self {
            params: inputs.params.clone(),
            registers: inputs.registers.clone(),
            memory: inputs.memory.clone(),
        }
    }
}

/// Recorded trap site mapped back to guest PC when provenance is available.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConcolicTrap {
    /// Callee entry address owning the trap (`None` for the root function).
    pub function: Option<Address>,
    /// IR site of the trap.
    pub site: Site,
    /// Mapped guest instruction address, when provenance exists.
    pub pc: Option<Address>,
    /// Architectural or IR trap reason.
    pub reason: ir_core::ast::TrapReason,
}

/// Scoped indirect jump target discovered during exploration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConcolicIndirectTarget {
    /// Callee entry address owning the indirect jump (`None` for root).
    pub function: Option<Address>,
    /// IR site of the indirect transfer.
    pub site: Site,
    /// Observed concrete target address (including context).
    pub address: Address,
}

/// Diagnostic for one failed candidate run.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConcolicFailure {
    /// Candidate goal formatted for diagnostics.
    pub goal: String,
    /// Error message reported by the host or solver.
    pub error: String,
}

/// Why the algebraic solver last declined to decide a concolic query.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ConcolicLinearFallback {
    /// The algebraic fragment left open constraints.
    Open,
    /// An internal algebraic limit, distinct from the caller's tick budget.
    Limit,
    /// The caller's tick budget was exhausted.
    TickLimit,
    /// The solver was cancelled.
    Cancelled,
    /// The algebraic result did not pass validation.
    Validation,
}

/// Aggregate deterministic solver statistics across an exploration run.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct ConcolicSolverStats {
    /// Total solver queries issued.
    pub queries: u64,
    /// Queries returning SAT.
    pub sat: u64,
    /// Queries returning UNSAT.
    pub unsat: u64,
    /// Queries returning unknown.
    pub unknown: u64,
    /// Queries clipped by tick or gate limits.
    pub clipped_queries: u64,
    /// Total work charged: CDCL ticks, linear work, 4 per gate and 1 per exhaustive point.
    pub ticks: u64,
    /// SAT gates allocated.
    pub gates: u64,
    /// SAT conflicts encountered.
    pub conflicts: u64,
    /// SAT decisions made.
    pub decisions: u64,
    /// CDCL ticks included in `ticks`.
    #[serde(default)]
    pub cdcl_ticks: u64,
    /// Algebraic work included in `ticks`, even when the solver fell back.
    #[serde(default)]
    pub linear_work: u64,
    /// Algebraic solver rounds, including rejected attempts.
    #[serde(default)]
    pub linear_rounds: u64,
    /// Row operations (diagnostic only, not charged separately).
    #[serde(default)]
    pub linear_row_ops: u64,
    /// Column operations.
    #[serde(default)]
    pub linear_col_ops: u64,
    /// Matrix fill-in during elimination.
    #[serde(default)]
    pub linear_fill_in: u64,
    /// Modular arithmetic limb work.
    #[serde(default)]
    pub linear_limb_work: u64,
    /// Consequences exchanged between the modular and GF(2) solvers.
    #[serde(default)]
    pub linear_exchanges: u64,
    /// Algebraic bases built.
    #[serde(default)]
    pub linear_basis_builds: u64,
    /// Algebraic bases reused.
    #[serde(default)]
    pub linear_basis_reuses: u64,
    /// Words eliminated algebraically.
    #[serde(default)]
    pub linear_eliminated_words: u64,
    /// Bits eliminated algebraically.
    #[serde(default)]
    pub linear_eliminated_bits: u64,
    /// Queries refuted algebraically.
    #[serde(default)]
    pub linear_unsat: u64,
    /// Queries with an algebraic model.
    #[serde(default)]
    pub linear_sat: u64,
    /// Algebraic attempts that declined to decide a query.
    #[serde(default)]
    pub linear_fallbacks: u64,
    /// Most recent reason for declining across all analyzed runs.
    #[serde(default)]
    pub linear_last_fallback: Option<ConcolicLinearFallback>,
}

impl From<ir_sat::concolic::SolverStats> for ConcolicSolverStats {
    fn from(s: ir_sat::concolic::SolverStats) -> Self {
        use ir_sat::concolic::LinearFallback;

        Self {
            queries: s.queries,
            sat: s.sat,
            unsat: s.unsat,
            unknown: s.unknown,
            clipped_queries: s.clipped_queries,
            ticks: s.ticks,
            gates: s.gates,
            conflicts: s.conflicts,
            decisions: s.decisions,
            cdcl_ticks: s.cdcl_ticks,
            linear_work: s.linear_work,
            linear_rounds: s.linear_rounds,
            linear_row_ops: s.linear_row_ops,
            linear_col_ops: s.linear_col_ops,
            linear_fill_in: s.linear_fill_in,
            linear_limb_work: s.linear_limb_work,
            linear_exchanges: s.linear_exchanges,
            linear_basis_builds: s.linear_basis_builds,
            linear_basis_reuses: s.linear_basis_reuses,
            linear_eliminated_words: s.linear_eliminated_words,
            linear_eliminated_bits: s.linear_eliminated_bits,
            linear_unsat: s.linear_unsat,
            linear_sat: s.linear_sat,
            linear_fallbacks: s.linear_fallbacks,
            linear_last_fallback: s.linear_last_fallback.map(|reason| match reason {
                LinearFallback::Open => ConcolicLinearFallback::Open,
                LinearFallback::Limit(_) => ConcolicLinearFallback::Limit,
                LinearFallback::TickLimit => ConcolicLinearFallback::TickLimit,
                LinearFallback::Cancelled => ConcolicLinearFallback::Cancelled,
                LinearFallback::Validation => ConcolicLinearFallback::Validation,
            }),
        }
    }
}

/// One concrete execution case produced by concolic exploration.
///
/// Witnesses are non-authoritative concrete test cases, never proof tokens;
/// this type intentionally offers no conversion to `ClosedEquivalence` or
/// `ProvedOnMachine`.
#[derive(Clone, Debug)]
pub struct ConcolicCase {
    /// Zero-based run index inside the exploration.
    pub run_index: usize,
    /// Concrete input values executed in this run.
    pub inputs: ConcolicInputs,
    /// Raw exit reported by `ir_eval`.
    pub exit: Exit,
    /// Trap hit recorded on this run, if any.
    pub trap: Option<ConcolicTrap>,
    /// Whether this run reached the configured target goal.
    pub target_reached: bool,
    /// Honest outcome of independent concrete replay verification for this case.
    pub replay_status: ReplayStatus,
}

/// Owned report produced by guest or standalone IR concolic exploration.
///
/// Contains replay-verified concrete witnesses (`cases`) and every observed
/// [`SearchLimitation`] (`incomplete`), including limitations encountered on
/// runs whose outcome is [`ConcolicOutcome::Reached`].
///
/// This type carries **no** proof tokens and provides no conversion to
/// `ClosedEquivalence` or `ProvedOnMachine`.
#[derive(Clone, Debug)]
pub struct ConcolicReport {
    /// High-level exploration outcome.
    pub outcome: ConcolicOutcome,
    /// Recorded concrete witness cases (winning case when targeted, or explored cases).
    pub cases: Vec<ConcolicCase>,
    /// Every limitation observed during exploration, preserved even on `Reached`.
    pub incomplete: Vec<SearchLimitation>,
    /// Index of the winning run within the underlying exploration, if reached.
    pub winning_run: Option<usize>,
    /// Entry address for guest runs (`None` for standalone IR).
    pub entry: Option<Address>,
    /// Human-readable target label (`0xPC`, `bbN`, or `trap`), if targeted.
    pub target: Option<String>,
    /// Total attempted runs.
    pub runs: usize,
    /// Total failed candidate executions.
    pub failures_count: usize,
    /// Up to 16 sampled failure diagnostics.
    pub failures: Vec<ConcolicFailure>,
    /// True when `max_runs` stopped exploration.
    pub run_limit_reached: bool,
    /// True when indirect target enumeration finished without hitting limits.
    pub indirect_complete: bool,
    /// Count of branch flips pruned by coverage.
    pub coverage_pruned: u64,
    /// Count of symbolic FP trap exits pruned.
    pub fp_trap_exit_pruned: u64,
    /// Count of symbolic ROM reads restricted to the seed table.
    pub rom_table_restricted: u64,
    /// Count of symbolic ROM reads restricted across address classes.
    pub rom_address_class_restricted: u64,
    /// Count of `TrapReason::Unimplemented` hits.
    pub unimplemented_traps: u64,
    /// Count of unevaluated consistency check roots.
    pub consistency_unevaluated: u64,
    /// Count of architecturally undefined x86 flag reads fixed to zero.
    pub undefined_flags_reads: u64,
    /// Count of symbolic address/payload/target concretizations.
    pub concretizations: u64,
    /// Count of non-trapping FP guard pins.
    pub fp_non_trapping_pins: u64,
    /// Covered root branch outcomes.
    pub branches_covered: usize,
    /// Covered scoped branch outcomes (root + callees).
    pub scoped_branches_covered: usize,
    /// Total syntactic branch outcomes in the root function.
    pub root_branch_outcomes: usize,
    /// Scoped indirect jump targets discovered.
    pub indirect_targets: Vec<ConcolicIndirectTarget>,
    /// Unique trap hits observed across exploration.
    pub traps: Vec<ConcolicTrap>,
    /// Path where a verified seed file was atomically written, if requested.
    pub seed_file: Option<String>,
    /// Verified seed payload built for the winning witness, if emitted or requested.
    pub verified_seed: Option<VerifiedSeed>,
    /// Elapsed wall-clock time in milliseconds.
    pub elapsed_ms: f64,
    /// Aggregate solver statistics.
    pub solver: ConcolicSolverStats,
    /// Architectural register names captured for display formatting.
    pub reg_names: BTreeMap<RegId, &'static str>,
}

impl ConcolicReport {
    /// Return the winning witness case when `outcome == ConcolicOutcome::Reached`.
    pub fn winner(&self) -> Option<&ConcolicCase> {
        let idx = self.winning_run?;
        self.cases.iter().find(|case| case.run_index == idx)
    }

    /// Returns `true` when `limitation` was recorded during this run.
    pub fn has_limitation(&self, limitation: SearchLimitation) -> bool {
        self.incomplete.contains(&limitation)
    }
}

/// Non-generic specification for guest concolic exploration.
#[derive(Clone, Debug)]
pub struct GuestConcolicSpec {
    /// Resolved guest entry address.
    pub entry: Address,
    /// Entry register IDs to symbolize.
    pub sym_regs: BTreeSet<RegId>,
    /// Writable RAM ranges to symbolize.
    pub sym_ram: Vec<SymRamSpec>,
    /// Explicit initial register assignments (fix concrete or seed symbolic).
    pub regs: BTreeMap<RegId, Bits>,
    /// Writable memory regions (or initializers inside `sym_ram`).
    pub mem: Vec<(u64, Vec<u8>)>,
    /// Optional target steering goal.
    pub target: Option<ConcolicTarget>,
    /// Bounded interprocedural callee dispatch depth (`0..=MAX_INLINE_DEPTH`).
    pub inline_depth: usize,
    /// Exploration resource limits.
    pub limits: ConcolicLimits,
    /// Supply default x86 MXCSR controls (`0x1f80`) unless overridden.
    pub assume_default_mxcsr: bool,
    /// Map initial writable ELF/PE data as private RAM.
    pub include_initial_data: bool,
    /// Optional path to atomically emit a replay-verified seed v1 JSON file.
    pub emit_seed: Option<PathBuf>,
    /// Original unpatched base SHA-1 recorded in [`SeedBinding::base_digest`]
    /// when emitting a seed on a patched `Revision`.
    pub base_digest: Option<String>,
    /// Independently replay the winning run on a fresh concrete host.
    ///
    /// Defaults to `true` on [`GuestConcolicSpec::default`] (guest exploration
    /// verifies winners automatically unless [`ConcolicRequest::without_winner_verification`]
    /// is called). Contrast with [`StandaloneConcolicSpec::verify_winner`], which
    /// defaults to `false`.
    pub verify_winner: bool,
}

impl Default for GuestConcolicSpec {
    fn default() -> Self {
        Self {
            entry: Address {
                context: ir_core::ast::ContextId(0),
                pc: 0,
            },
            sym_regs: BTreeSet::new(),
            sym_ram: Vec::new(),
            regs: BTreeMap::new(),
            mem: Vec::new(),
            target: None,
            inline_depth: 0,
            limits: ConcolicLimits::default(),
            assume_default_mxcsr: false,
            include_initial_data: false,
            emit_seed: None,
            base_digest: None,
            verify_winner: true,
        }
    }
}

/// Typed concolic exploration builder bound to one [`FuncRef`].
pub struct ConcolicRequest<'a, T: Target, K: CodeState> {
    func: FuncRef<'a, T, K>,
    spec: GuestConcolicSpec,
}

impl<'a, T: Target, K: CodeState> FuncRef<'a, T, K> {
    /// Begin building a concolic exploration request for this function.
    pub fn concolic(&self) -> ConcolicRequest<'a, T, K> {
        let spec = GuestConcolicSpec {
            entry: self.address(),
            ..GuestConcolicSpec::default()
        };
        ConcolicRequest { func: *self, spec }
    }
}

impl<'a, T: Target, K: CodeState> ConcolicRequest<'a, T, K> {
    /// Symbolize architectural entry register `reg`.
    pub fn sym_reg(mut self, reg: T::Reg) -> Result<Self> {
        if !self.spec.sym_regs.contains(&reg.id()) && self.spec.sym_regs.len() >= MAX_SYM_REGS {
            return Err(SdkError::invalid_argument(format!(
                "at most {MAX_SYM_REGS} symbolic registers are allowed"
            )));
        }
        self.spec.sym_regs.insert(reg.id());
        Ok(self)
    }

    /// Symbolize writable guest RAM span `[span.start, span.start + span.len)`.
    pub fn sym_ram(mut self, span: GuestSpan) -> Result<Self> {
        let len = span.len.get();
        if self.spec.sym_ram.len() >= MAX_SYM_RAM_REGIONS {
            return Err(SdkError::invalid_argument(format!(
                "at most {MAX_SYM_RAM_REGIONS} symbolic RAM regions are allowed"
            )));
        }
        if len == 0 || len > MAX_SYM_RAM_REGION {
            return Err(SdkError::invalid_argument(format!(
                "symbolic RAM length must be 1..={MAX_SYM_RAM_REGION}"
            )));
        }
        span.start.checked_add((len - 1) as u64).ok_or_else(|| {
            SdkError::invalid_argument("symbolic RAM range overflows address space")
        })?;
        self.spec.sym_ram.push(SymRamSpec {
            start: span.start,
            len,
        });
        Ok(self)
    }

    /// Fix an initial architectural register (or seed it when also marked symbolic).
    pub fn reg(mut self, reg: T::Reg, value: Bits) -> Result<Self> {
        let width = reg
            .width()
            .ok_or_else(|| SdkError::target(format!("register {:?} has unknown width", reg)))?;
        if value.width() != width {
            return Err(SdkError::invalid_argument(format!(
                "register {:?} expects width {width}, got {}",
                reg,
                value.width()
            )));
        }
        if self.spec.regs.insert(reg.id(), value).is_some() {
            return Err(SdkError::invalid_argument(format!(
                "duplicate initial register {:?}",
                reg
            )));
        }
        Ok(self)
    }

    /// Convenience helper setting an integer register from a `u64` value.
    pub fn reg_u64(self, reg: T::Reg, value: u64) -> Result<Self> {
        let width = reg
            .width()
            .ok_or_else(|| SdkError::target(format!("register {:?} has unknown width", reg)))?;
        if width.bits() < 64 && (value >> width.bits()) != 0 {
            return Err(SdkError::invalid_argument(format!(
                "value {value:#x} does not fit register {:?} ({width})",
                reg
            )));
        }
        self.reg(reg, Bits::from_u64(width, value))
    }

    /// Map a writable memory region (or initializer bytes when contained in `sym_ram`).
    pub fn memory(mut self, addr: u64, bytes: impl Into<Vec<u8>>) -> Self {
        self.spec.mem.push((addr, bytes.into()));
        self
    }

    /// Steer exploration toward a specific guest PC.
    pub fn reach_pc(mut self, pc: Address) -> Result<Self> {
        if self.spec.target.is_some() {
            return Err(SdkError::invalid_argument(
                "specify only one concolic target",
            ));
        }
        self.spec.target = Some(ConcolicTarget::Pc(pc));
        Ok(self)
    }

    /// Steer exploration toward a block index inside the root function.
    pub fn reach_block(mut self, block: BlockId) -> Result<Self> {
        if self.spec.target.is_some() {
            return Err(SdkError::invalid_argument(
                "specify only one concolic target",
            ));
        }
        self.spec.target = Some(ConcolicTarget::Block(block));
        Ok(self)
    }

    /// Steer exploration toward any trap site.
    pub fn sink_trap(mut self) -> Result<Self> {
        if self.spec.target.is_some() {
            return Err(SdkError::invalid_argument(
                "specify only one concolic target",
            ));
        }
        self.spec.target = Some(ConcolicTarget::Trap);
        Ok(self)
    }

    /// Set the bounded interprocedural callee dispatch depth (`0..=MAX_INLINE_DEPTH`).
    pub fn inline_depth(mut self, depth: usize) -> Result<Self> {
        if depth > MAX_INLINE_DEPTH {
            return Err(SdkError::invalid_argument(format!(
                "inline_depth must be 0..={MAX_INLINE_DEPTH}"
            )));
        }
        self.spec.inline_depth = depth;
        Ok(self)
    }

    /// Override exploration resource limits.
    pub fn limits(mut self, limits: ConcolicLimits) -> Result<Self> {
        limits.validate()?;
        self.spec.limits = limits;
        Ok(self)
    }

    /// Override maximum attempted runs.
    pub fn max_runs(mut self, runs: usize) -> Self {
        self.spec.limits.max_runs = runs;
        self
    }

    /// Override maximum IR steps per run.
    pub fn max_steps(mut self, steps: usize) -> Self {
        self.spec.limits.max_steps = steps;
        self
    }

    /// Override maximum deterministic solver ticks per analysis.
    pub fn max_ticks(mut self, ticks: u64) -> Self {
        self.spec.limits.max_ticks = ticks;
        self
    }

    /// Override maximum SAT gates per analyzed run.
    pub fn max_gates(mut self, gates: usize) -> Self {
        self.spec.limits.max_gates = gates;
        self
    }

    /// Override maximum indirect targets enumerated per path.
    pub fn indirect_targets(mut self, count: usize) -> Self {
        self.spec.limits.indirect_targets = count;
        self
    }

    /// Map initial writable ELF/PE data as private RAM.
    pub fn include_initial_data(mut self) -> Self {
        self.spec.include_initial_data = true;
        self
    }

    /// Atomically publish a replay-verified seed v1 JSON file on a reached target.
    pub fn emit_seed(mut self, path: impl Into<PathBuf>) -> Self {
        self.spec.emit_seed = Some(path.into());
        self
    }

    /// Skip independent concrete replay verification of the winning witness.
    ///
    /// Leaving verification enabled (the default) checks that replaying the
    /// winner on a fresh concrete host reaches the target site/trap and
    /// records [`ReplayStatus::TargetVerified`] or [`ReplayStatus::Failed`];
    /// calling this method records [`ReplayStatus::NotRequested`].
    pub fn without_winner_verification(mut self) -> Self {
        self.spec.verify_winner = false;
        self
    }

    /// Run concolic exploration via the non-generic [`execute_concolic`] helper.
    pub fn run(mut self) -> Result<ConcolicReport> {
        let code = self.func.code();
        let image = code.image();
        if image.is_patched() && self.spec.base_digest.is_none() {
            self.spec.base_digest = Some(code.base.admitted().digest().to_owned());
        }
        execute_concolic(image, self.spec)
    }
}

impl<'a, T: X86Target, K: CodeState> ConcolicRequest<'a, T, K> {
    /// Supply default x86 MXCSR controls (`0x1f80`) unless overridden.
    pub fn assume_default_mxcsr(mut self) -> Self {
        self.spec.assume_default_mxcsr = true;
        self
    }
}

/// Non-generic specification for standalone L1 IR concolic exploration.
#[derive(Clone, Debug, Default)]
pub struct StandaloneConcolicSpec {
    /// Symbolic register IDs.
    pub sym_regs: BTreeSet<RegId>,
    /// Symbolic RAM regions.
    pub sym_ram: Vec<SymRamSpec>,
    /// Initial SSA parameter seeds (indexed `0..function.params.len()`).
    pub seed_params: Vec<Bits>,
    /// Initial register values (fix concrete or seed symbolic).
    pub regs: BTreeMap<RegId, Bits>,
    /// Writable memory regions or initializers inside `sym_ram`.
    pub mem: Vec<(u64, Vec<u8>)>,
    /// Optional target block or trap.
    pub target: Option<ConcolicTarget>,
    /// Exploration resource limits.
    pub limits: ConcolicLimits,
    /// Independently replay the winning run on a fresh concrete host.
    ///
    /// Defaults to `false` on [`StandaloneConcolicSpec::default`] (contrast with
    /// [`GuestConcolicSpec::verify_winner`], which defaults to `true`). Set to
    /// `true` to populate [`ReplayStatus::TargetVerified`] / [`ReplayStatus::Failed`].
    pub verify_winner: bool,
}

/// Type-erased pre-publish seed validation hook accepted by
/// [`execute_concolic_with_seed_validator`].
pub type SeedValidator<'a> = dyn Fn(&serde_json::Value) -> std::result::Result<(), String> + 'a;

/// Non-generic entry point for guest concolic exploration over an [`AdmittedImage`].
pub fn execute_concolic(image: &AdmittedImage, spec: GuestConcolicSpec) -> Result<ConcolicReport> {
    execute_concolic_inner(image, spec, None)
}

/// Non-generic guest concolic exploration that invokes `validator` on the
/// serialized seed v1 payload **before** publishing it to `spec.emit_seed`.
pub fn execute_concolic_with_seed_validator(
    image: &AdmittedImage,
    spec: GuestConcolicSpec,
    validator: &SeedValidator<'_>,
) -> Result<ConcolicReport> {
    execute_concolic_inner(image, spec, Some(validator))
}

fn execute_concolic_inner(
    image: &AdmittedImage,
    spec: GuestConcolicSpec,
    seed_validator: Option<&SeedValidator<'_>>,
) -> Result<ConcolicReport> {
    validate_guest_spec(&spec)?;
    let elf = cartridge_elf(image).map_err(SdkError::analysis)?;
    let guest = Guest::new(image, elf.as_ref()).map_err(SdkError::analysis)?;
    let cfg = guest
        .config(
            spec.limits.max_steps,
            crate::eval::GuestMappings {
                assume_default_mxcsr: spec.assume_default_mxcsr,
                include_initial_data: spec.include_initial_data,
            },
        )
        .map_err(SdkError::invalid_argument)?;

    for (&reg_id, bits) in &spec.regs {
        let reg = guest.lifter.register(reg_id).ok_or_else(|| {
            SdkError::target(format!("unknown architectural register {}", reg_id.0))
        })?;
        if reg.id == cfg.sp_reg || Some(reg.id) == cfg.link_reg || Some(reg.id) == cfg.pc_reg {
            return Err(SdkError::invalid_argument(format!(
                "conflicting or reserved input register {}",
                reg.name
            )));
        }
        if bits.width() != reg.width {
            return Err(SdkError::invalid_argument(format!(
                "register {} expects width {}, got {}",
                reg.name,
                reg.width,
                bits.width()
            )));
        }
    }
    for &reg_id in &spec.sym_regs {
        guest.lifter.register(reg_id).ok_or_else(|| {
            SdkError::target(format!("unknown architectural register {}", reg_id.0))
        })?;
    }

    let layout = GuestLayout::build(
        &guest,
        spec.entry,
        &cfg,
        spec.regs,
        spec.sym_regs,
        spec.mem,
        spec.sym_ram,
        true,
    )
    .map_err(SdkError::invalid_argument)?;
    let program =
        lift_program(image, &guest, spec.entry, spec.inline_depth).map_err(SdkError::analysis)?;
    program
        .check_writable_code_overlap(&layout)
        .map_err(SdkError::invalid_argument)?;

    let config = Config {
        registers: layout.sym_regs.clone(),
        ram: layout.ram_ranges.clone(),
        sign_extend_addresses: layout.sign_extended_pointers,
        record_traps: true,
        ..Config::default()
    };
    let mut engine = Concolic::new(&program.root.function, config)
        .map_err(SdkError::analysis)?
        .with_solver_limits(spec.limits.max_ticks, spec.limits.max_gates)
        .with_call_returns(program.call_returns.clone());

    let mut rom_budget = 4 * 1024 * 1024usize;
    let rom_regions: Vec<(u64, Arc<[u8]>)> = layout
        .immutable
        .iter()
        .filter_map(|r| {
            rom_budget = rom_budget.checked_sub(r.bytes.len())?;
            Some((r.start, Arc::from(r.bytes.as_slice())))
        })
        .collect();
    if !rom_regions.is_empty() {
        engine = engine
            .with_rom_regions(rom_regions)
            .map_err(SdkError::analysis)?;
    }
    if spec.inline_depth > 0 {
        engine = engine
            .with_callees(&program.callees, spec.inline_depth)
            .map_err(SdkError::analysis)?;
    }

    let (goal, target_label) = match spec.target {
        Some(ConcolicTarget::Block(block)) => {
            if block.0 as usize >= program.root.function.blocks.len() {
                return Err(SdkError::invalid_argument(format!(
                    "block bb{} is out of range",
                    block.0
                )));
            }
            (
                Some(TargetGoal::Block {
                    function: None,
                    block,
                }),
                Some(format!("bb{}", block.0)),
            )
        }
        Some(ConcolicTarget::Pc(pc)) => {
            let (goal, label) = program
                .resolve_reach_address(pc, false)
                .map_err(SdkError::target)?;
            (Some(goal), Some(label))
        }
        Some(ConcolicTarget::Trap) => (Some(TargetGoal::Trap), Some("trap".to_owned())),
        None => (None, None),
    };
    if let Some(ref goal) = goal {
        engine = engine.with_target(goal.clone());
    }

    let seed_inputs = layout.seed_inputs();
    let limits = Limits {
        fuel: spec.limits.max_steps,
        runs: spec.limits.max_runs,
        indirect_targets: spec.limits.indirect_targets,
    };
    let start = Instant::now();
    let exploration = engine
        .explore(seed_inputs, limits, |inputs| layout.spawn(inputs))
        .map_err(SdkError::analysis)?;
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;

    let winner_replay_status = if !spec.verify_winner {
        ReplayStatus::NotRequested
    } else if let Some(idx) = exploration.winning_run
        && let Some(ref goal) = goal
    {
        let win = &exploration.runs[idx];
        if replay_verify_guest(
            &program,
            &layout,
            &win.inputs,
            goal,
            winning_trap(win),
            spec.limits.max_steps,
        ) {
            ReplayStatus::TargetVerified
        } else {
            ReplayStatus::Failed
        }
    } else {
        ReplayStatus::NotRequested
    };

    let mut verified_seed = None;
    let mut seed_file = None;
    if let Some(path) = &spec.emit_seed {
        let win_idx = exploration
            .winning_run
            .ok_or_else(|| SdkError::analysis("emit_seed requires a reached target witness"))?;
        let win = &exploration.runs[win_idx];
        let seed_target = if matches!(spec.target, Some(ConcolicTarget::Trap)) {
            let trap = winning_trap(win)
                .ok_or_else(|| SdkError::analysis("winning trap run missing trap site"))?;
            let pc = program
                .pc_of_site(trap.function, trap.site)
                .ok_or_else(|| SdkError::analysis("cannot map trap site back to guest PC"))?;
            if pc.context.0 != 0 || matches!(image.bytes(), ir_image::ImageBytes::Gba { .. }) {
                format!("{:#x}/ctx{}", pc.pc, pc.context.0)
            } else {
                format!("{:#x}", pc.pc)
            }
        } else {
            target_label
                .clone()
                .ok_or_else(|| SdkError::invalid_argument("emit_seed requires a target"))?
        };
        let built = build_and_verify_seed(
            image,
            &guest,
            spec.entry,
            &layout,
            &seed_target,
            &win.inputs,
            spec.inline_depth,
            SeedAlignment::Unaligned,
            if spec.include_initial_data {
                SeedInitialData::Included
            } else {
                SeedInitialData::Omitted
            },
            spec.limits.max_steps,
            spec.base_digest.as_deref(),
        )
        .map_err(SdkError::analysis)?;
        if let Some(validator) = seed_validator {
            validator(&built.to_json_value()).map_err(SdkError::analysis)?;
        }
        publish_seed(path, &built.to_json_value())
            .map_err(|e| SdkError::io(path.display().to_string(), std::io::Error::other(e)))?;
        seed_file = Some(path.display().to_string());
        verified_seed = Some(built);
    }

    let mut reg_names = BTreeMap::new();
    for run in &exploration.runs {
        for &id in run.inputs.registers.keys() {
            if let Ok(name) = guest.reg_name(id) {
                reg_names.insert(id, name);
            }
        }
    }

    Ok(build_report(
        Some(&program),
        Some(spec.entry),
        target_label,
        &exploration,
        program.site_count_branches(),
        layout.undefined_flags_reads(),
        elapsed_ms,
        seed_file,
        verified_seed,
        winner_replay_status,
        reg_names,
    ))
}

/// Non-generic entry point for standalone L1 IR concolic exploration.
pub fn execute_concolic_ir(
    function: &Function,
    spec: StandaloneConcolicSpec,
) -> Result<ConcolicReport> {
    spec.limits.validate()?;
    if spec.sym_regs.len() > MAX_SYM_REGS {
        return Err(SdkError::invalid_argument(format!(
            "at most {MAX_SYM_REGS} symbolic registers are allowed"
        )));
    }
    if spec.regs.len() > MAX_REGS {
        return Err(SdkError::invalid_argument(format!(
            "at most {MAX_REGS} register bindings are allowed"
        )));
    }
    if spec.sym_ram.len() > MAX_SYM_RAM_REGIONS {
        return Err(SdkError::invalid_argument(format!(
            "at most {MAX_SYM_RAM_REGIONS} symbolic RAM regions are allowed"
        )));
    }
    validate_sym_ram(&spec.sym_ram)?;
    validate_memory_inputs(&spec.sym_ram, &spec.mem).map_err(SdkError::invalid_argument)?;
    validate_mem_caps(&spec.mem)?;

    let mut params = BTreeSet::new();
    for i in 0..function.params.len() {
        params.insert(i);
    }
    let mut seed_params = spec.seed_params;
    if seed_params.is_empty() {
        seed_params = function
            .params
            .iter()
            .map(|p| Bits::from_u64(p.width, 0))
            .collect();
    } else if seed_params.len() != function.params.len() {
        return Err(SdkError::invalid_argument(format!(
            "expected {} parameter seeds, got {}",
            function.params.len(),
            seed_params.len()
        )));
    } else {
        for (i, (val, param)) in seed_params.iter().zip(&function.params).enumerate() {
            if val.width() != param.width {
                return Err(SdkError::invalid_argument(format!(
                    "parameter seed {i} expects width {}, got {}",
                    param.width,
                    val.width()
                )));
            }
        }
    }

    let mut reg_widths: BTreeMap<RegId, Width> = BTreeMap::new();
    for block in &function.blocks {
        for inst in &block.insts {
            if let ir_core::ast::Op::ReadReg(id, width) | ir_core::ast::Op::WriteReg(id, width) =
                inst.op
            {
                if let Some(&prev) = reg_widths.get(&id)
                    && prev != width
                {
                    return Err(SdkError::invalid_argument(format!(
                        "standalone IR register r{} has conflicting widths {prev} and {width}",
                        id.0
                    )));
                }
                reg_widths.insert(id, width);
            }
        }
    }

    let mut initial_regs = spec.regs;
    for (&id, val) in &initial_regs {
        if let Some(&expected) = reg_widths.get(&id)
            && val.width() != expected
        {
            return Err(SdkError::invalid_argument(format!(
                "standalone IR register r{} expects width {expected}, got {}",
                id.0,
                val.width()
            )));
        }
    }
    let mut seed_regs = BTreeMap::new();
    for (&id, val) in &initial_regs {
        if spec.sym_regs.contains(&id) {
            seed_regs.insert(id, val.clone());
        }
    }
    for &id in &spec.sym_regs {
        seed_regs.entry(id).or_insert_with(|| {
            let width = reg_widths.get(&id).copied().unwrap_or(Width::B64);
            let zero = Bits::from_u64(width, 0);
            initial_regs.entry(id).or_insert_with(|| zero.clone());
            zero
        });
    }

    let mut ram_ranges = Vec::new();
    let mut memory = BTreeMap::new();
    let mut fixed_mem = Vec::new();
    for sym in &spec.sym_ram {
        let end = sym
            .start
            .checked_add((sym.len - 1) as u64)
            .ok_or_else(|| SdkError::invalid_argument("sym_ram range overflows address space"))?;
        ram_ranges.push(sym.start..=end);
        for i in 0..sym.len {
            memory.insert(sym.start + i as u64, 0u8);
        }
    }
    let mut all_ranges = ram_ranges.clone();
    for (start, bytes) in spec.mem {
        if bytes.is_empty() {
            continue;
        }
        let end = start
            .checked_add((bytes.len() - 1) as u64)
            .ok_or_else(|| SdkError::invalid_argument("memory range overflows address space"))?;
        let mut inside_sym = false;
        for range in &ram_ranges {
            let overlaps = start <= *range.end() && end >= *range.start();
            if overlaps {
                if *range.start() <= start && end <= *range.end() {
                    for (i, &b) in bytes.iter().enumerate() {
                        memory.insert(start + i as u64, b);
                    }
                    inside_sym = true;
                    break;
                }
                return Err(SdkError::invalid_argument(format!(
                    "memory {start:#x}..={end:#x} partially overlaps sym_ram {:#x}..={:#x}",
                    range.start(),
                    range.end()
                )));
            }
        }
        if !inside_sym {
            all_ranges.push(start..=end);
            fixed_mem.push((start, bytes));
        }
    }
    let standalone_ram_len = all_ranges
        .iter()
        .try_fold(0u64, |acc, r| {
            r.end().checked_add(1).map(|end| acc.max(end))
        })
        .ok_or_else(|| {
            SdkError::invalid_argument("standalone RAM range overflows address space")
        })?;
    let standalone_ram_len = usize::try_from(standalone_ram_len)
        .ok()
        .filter(|&n| n <= 64 * 1024)
        .ok_or_else(|| SdkError::invalid_argument("standalone RAM exceeds 64 KiB"))?;

    let config = Config {
        parameters: params,
        registers: spec.sym_regs,
        ram: all_ranges,
        symbolic_ram: Some(ram_ranges),
        record_traps: true,
        ..Config::default()
    };
    let mut engine = Concolic::new(function, config)
        .map_err(SdkError::analysis)?
        .with_solver_limits(spec.limits.max_ticks, spec.limits.max_gates);
    let (goal, target_label) = match spec.target {
        Some(ConcolicTarget::Block(block)) => {
            if block.0 as usize >= function.blocks.len() {
                return Err(SdkError::invalid_argument(format!(
                    "block bb{} is out of range",
                    block.0
                )));
            }
            (
                Some(TargetGoal::Block {
                    function: None,
                    block,
                }),
                Some(format!("bb{}", block.0)),
            )
        }
        Some(ConcolicTarget::Trap) => (Some(TargetGoal::Trap), Some("trap".to_owned())),
        Some(ConcolicTarget::Pc(_)) => {
            return Err(SdkError::invalid_argument(
                "standalone IR concolic accepts Block or Trap targets, not guest PCs",
            ));
        }
        None => (None, None),
    };
    if let Some(ref goal) = goal {
        engine = engine.with_target(goal.clone());
    }

    let seed = Inputs {
        params: seed_params,
        registers: seed_regs,
        memory,
        ..Inputs::default()
    };
    let limits = Limits {
        fuel: spec.limits.max_steps,
        runs: spec.limits.max_runs,
        indirect_targets: spec.limits.indirect_targets,
    };

    let make_host = |inputs: &Inputs| -> std::result::Result<StandaloneHost, String> {
        let mut ram = Ram {
            bytes: vec![0; standalone_ram_len],
            ..Ram::default()
        };
        for (start, bytes) in &fixed_mem {
            let idx = usize::try_from(*start).map_err(|_| "memory address overflow")?;
            let end = idx
                .checked_add(bytes.len())
                .filter(|&end| end <= ram.bytes.len())
                .ok_or("standalone fixed memory exceeds 64 KiB")?;
            ram.bytes[idx..end].copy_from_slice(bytes);
        }
        for (&addr, &b) in &inputs.memory {
            let idx = usize::try_from(addr).map_err(|_| "memory address overflow")?;
            let cell = ram
                .bytes
                .get_mut(idx)
                .ok_or("standalone RAM exceeds 64 KiB")?;
            *cell = b;
        }
        let mut regs = initial_regs.clone();
        for (&id, val) in &inputs.registers {
            regs.insert(id, val.clone());
        }
        Ok(StandaloneHost { ram, regs })
    };

    let start = Instant::now();
    let exploration = engine
        .explore(seed, limits, make_host)
        .map_err(SdkError::analysis)?;
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;

    let winner_replay_status = if !spec.verify_winner {
        ReplayStatus::NotRequested
    } else if let Some(idx) = exploration.winning_run
        && let Some(ref goal) = goal
    {
        let win = &exploration.runs[idx];
        if replay_verify_standalone(
            function,
            &win.inputs,
            goal,
            winning_trap(win),
            spec.limits.max_steps,
            make_host,
        ) {
            ReplayStatus::TargetVerified
        } else {
            ReplayStatus::Failed
        }
    } else {
        ReplayStatus::NotRequested
    };

    let branch_outcomes = function
        .blocks
        .iter()
        .filter(|b| matches!(b.term, Term::BranchIf { .. }))
        .count()
        * 2;

    Ok(build_report(
        None,
        None,
        target_label,
        &exploration,
        branch_outcomes,
        0,
        elapsed_ms,
        None,
        None,
        winner_replay_status,
        BTreeMap::new(),
    ))
}

struct StandaloneHost {
    ram: Ram,
    regs: BTreeMap<RegId, Bits>,
}

impl MachineEnv for StandaloneHost {
    fn event(&mut self, event: ir_eval::Event<'_>) -> std::result::Result<Option<Bits>, String> {
        match event {
            ir_eval::Event::ReadReg(id, width) => match self.regs.get(&id) {
                Some(val) if val.width() == width => Ok(Some(val.clone())),
                Some(val) => Err(format!(
                    "register r{} width mismatch: expected {width}, got {}",
                    id.0,
                    val.width()
                )),
                None => Err(format!("uninitialized register r{} ({width})", id.0)),
            },
            ir_eval::Event::WriteReg(id, val) => {
                self.regs.insert(id, val.clone());
                Ok(None)
            }
            ir_eval::Event::Trap(_) | ir_eval::Event::Barrier(_) => Ok(None),
            other @ (ir_eval::Event::ReadMem(..)
            | ir_eval::Event::WriteMem(..)
            | ir_eval::Event::ReadInput(..)
            | ir_eval::Event::DeviceRead(..)
            | ir_eval::Event::DeviceWrite(..)) => self.ram.event(other),
        }
    }
}

fn validate_guest_spec(spec: &GuestConcolicSpec) -> Result<()> {
    spec.limits.validate()?;
    if spec.sym_regs.len() > MAX_SYM_REGS {
        return Err(SdkError::invalid_argument(format!(
            "at most {MAX_SYM_REGS} symbolic registers are allowed"
        )));
    }
    if spec.sym_ram.len() > MAX_SYM_RAM_REGIONS {
        return Err(SdkError::invalid_argument(format!(
            "at most {MAX_SYM_RAM_REGIONS} symbolic RAM regions are allowed"
        )));
    }
    if spec.inline_depth > MAX_INLINE_DEPTH {
        return Err(SdkError::invalid_argument(format!(
            "inline_depth must be 0..={MAX_INLINE_DEPTH}"
        )));
    }
    if spec.regs.len() > MAX_REGS {
        return Err(SdkError::invalid_argument(format!(
            "at most {MAX_REGS} register bindings are allowed"
        )));
    }
    validate_mem_caps(&spec.mem)?;
    validate_sym_ram(&spec.sym_ram)
}

fn validate_sym_ram(sym_ram: &[SymRamSpec]) -> Result<()> {
    let mut total_sym = 0usize;
    for s in sym_ram {
        if s.len == 0 || s.len > MAX_SYM_RAM_REGION {
            return Err(SdkError::invalid_argument(format!(
                "symbolic RAM length must be 1..={MAX_SYM_RAM_REGION}"
            )));
        }
        total_sym = total_sym
            .checked_add(s.len)
            .filter(|&n| n <= MAX_SYM_RAM_TOTAL)
            .ok_or_else(|| {
                SdkError::invalid_argument(format!(
                    "symbolic RAM exceeds {MAX_SYM_RAM_TOTAL} total bytes"
                ))
            })?;
    }
    Ok(())
}

fn validate_mem_caps(mem: &[(u64, Vec<u8>)]) -> Result<()> {
    if mem.len() > MAX_MEMORY_REGIONS {
        return Err(SdkError::invalid_argument(format!(
            "at most {MAX_MEMORY_REGIONS} memory regions are allowed"
        )));
    }
    let mut remaining = MAX_MEMORY_BYTES;
    for (start, bytes) in mem {
        if bytes.is_empty() {
            continue;
        }
        remaining = remaining
            .checked_sub(bytes.len())
            .ok_or_else(|| SdkError::invalid_argument("memory exceeds the 1 MiB cap"))?;
        start
            .checked_add((bytes.len() - 1) as u64)
            .ok_or_else(|| SdkError::invalid_argument("memory range overflows address space"))?;
    }
    Ok(())
}

fn winning_trap(run: &ir_sat::concolic::Execution) -> Option<ir_sat::concolic::TrapHit> {
    run.trap
        .filter(|t| t.reason != ir_core::ast::TrapReason::Unimplemented)
        .or_else(|| {
            run.trap_events
                .iter()
                .copied()
                .find(|t| t.reason != ir_core::ast::TrapReason::Unimplemented)
        })
        .or(run.trap)
        .or_else(|| run.trap_events.first().copied())
}

fn replay_verify_guest(
    program: &LiftedProgram,
    layout: &GuestLayout,
    inputs: &Inputs,
    goal: &TargetGoal,
    expected_trap: Option<ir_sat::concolic::TrapHit>,
    max_steps: usize,
) -> bool {
    let Ok(mut host) = layout.spawn(inputs) else {
        return false;
    };
    let mut execs: BTreeMap<Address, Executable<'_>> = BTreeMap::new();
    for (&addr, func) in &program.callees {
        let Ok(exec) = Executable::new(func) else {
            return false;
        };
        execs.insert(addr, exec);
    }
    let Ok(root_exec) = Executable::new(&program.root.function) else {
        return false;
    };
    let Ok(root_machine) = root_exec.start(&inputs.params) else {
        return false;
    };
    struct ReplayFrame<'f> {
        scope: Option<Address>,
        return_to: Option<Address>,
        machine: ir_eval::Machine<'f>,
    }

    let mut stack: Vec<ReplayFrame<'_>> = vec![ReplayFrame {
        scope: None,
        return_to: None,
        machine: root_machine,
    }];
    let mut remaining = max_steps;
    let mut reached = false;
    let hit_site = |scope: Option<Address>, site: Site| match goal {
        TargetGoal::Trap => false,
        TargetGoal::Block { function, block } => {
            *function == scope && matches!(site, Site::Inst(b, _) | Site::Term(b) if b == *block)
        }
        TargetGoal::Site {
            function,
            site: target,
        } => *function == scope && site == *target,
        TargetGoal::Any(list) => list.iter().any(|g| match g {
            TargetGoal::Block { function, block } => {
                *function == scope
                    && matches!(site, Site::Inst(b, _) | Site::Term(b) if b == *block)
            }
            TargetGoal::Site {
                function,
                site: target,
            } => *function == scope && site == *target,
            TargetGoal::Trap | TargetGoal::Any(_) => false,
        }),
    };
    while let Some(mut frame) = stack.pop() {
        while remaining > 0 {
            remaining -= 1;
            let site_now = frame.machine.site();
            if let Some(site) = site_now {
                if hit_site(frame.scope, site) {
                    reached = true;
                    break;
                }
                if matches!(goal, TargetGoal::Trap) {
                    let Some(expected) = expected_trap else {
                        return false;
                    };
                    let func = match frame.scope {
                        None => program.root.function.as_ref(),
                        Some(addr) => match program.callees.get(&addr) {
                            Some(f) => f,
                            None => return false,
                        },
                    };
                    if let Site::Inst(b, idx) = site
                        && let Some(inst) = func
                            .blocks
                            .get(b.0 as usize)
                            .and_then(|blk| blk.insts.get(idx))
                        && let ir_core::ast::Op::Trap(reason) = inst.op
                        && frame.scope == expected.function
                        && site == expected.site
                        && reason == expected.reason
                    {
                        reached = true;
                        break;
                    }
                }
            }
            match frame.machine.step(&mut host) {
                Ok(ir_eval::Step::Advanced(_)) => {}
                Ok(ir_eval::Step::Exit(Exit::Trap(reason))) => {
                    if matches!(goal, TargetGoal::Trap) {
                        reached = expected_trap.is_some_and(|expected| {
                            frame.scope == expected.function
                                && site_now == Some(expected.site)
                                && reason == expected.reason
                        });
                    }
                    break;
                }
                Ok(ir_eval::Step::Exit(Exit::Return(_))) => break,
                Ok(ir_eval::Step::Exit(Exit::IndirectJump(target))) => {
                    if target.pc == RETURN_SENTINEL {
                        break;
                    }
                    if !stack.is_empty() && frame.return_to == Some(target) {
                        break;
                    }
                    if let Some(exec) = execs.get(&target)
                        && let Ok(next) = exec.start(&[])
                    {
                        stack.push(ReplayFrame {
                            scope: Some(target),
                            return_to: frame.return_to,
                            machine: next,
                        });
                    }
                    break;
                }
                Ok(ir_eval::Step::Exit(Exit::Call(target))) => {
                    if let Some(exec) = execs.get(&target)
                        && let Ok(next) = exec.start(&[])
                    {
                        let return_to = site_now.and_then(|site| {
                            program.call_returns.get(&(frame.scope, site)).copied()
                        });
                        stack.push(frame);
                        stack.push(ReplayFrame {
                            scope: Some(target),
                            return_to,
                            machine: next,
                        });
                        break;
                    }
                    break;
                }
                Err(_) => return false,
            }
        }
        if reached {
            return true;
        }
    }
    reached
}

fn replay_verify_standalone(
    function: &Function,
    inputs: &Inputs,
    goal: &TargetGoal,
    expected_trap: Option<ir_sat::concolic::TrapHit>,
    max_steps: usize,
    make_host: impl Fn(&Inputs) -> std::result::Result<StandaloneHost, String>,
) -> bool {
    let Ok(mut host) = make_host(inputs) else {
        return false;
    };
    let Ok(exec) = Executable::new(function) else {
        return false;
    };
    let Ok(mut machine) = exec.start(&inputs.params) else {
        return false;
    };
    let mut remaining = max_steps;
    while remaining > 0 {
        remaining -= 1;
        let site_now = machine.site();
        if let Some(site) = site_now {
            match goal {
                TargetGoal::Block {
                    function: None,
                    block,
                } if matches!(site, Site::Inst(b, _) | Site::Term(b) if b == *block) => {
                    return true;
                }
                TargetGoal::Trap => {
                    let Some(expected) = expected_trap else {
                        return false;
                    };
                    if let Site::Inst(b, idx) = site
                        && let Some(inst) = function
                            .blocks
                            .get(b.0 as usize)
                            .and_then(|blk| blk.insts.get(idx))
                        && let ir_core::ast::Op::Trap(reason) = inst.op
                        && expected.function.is_none()
                        && site == expected.site
                        && reason == expected.reason
                    {
                        return true;
                    }
                }
                TargetGoal::Block { .. } | TargetGoal::Site { .. } | TargetGoal::Any(_) => {}
            }
        }
        match machine.step(&mut host) {
            Ok(ir_eval::Step::Advanced(_)) => {}
            Ok(ir_eval::Step::Exit(Exit::Trap(reason))) => {
                return matches!(goal, TargetGoal::Trap)
                    && expected_trap.is_some_and(|expected| {
                        expected.function.is_none()
                            && site_now == Some(expected.site)
                            && reason == expected.reason
                    });
            }
            Ok(
                ir_eval::Step::Exit(Exit::Return(_))
                | ir_eval::Step::Exit(Exit::IndirectJump(_))
                | ir_eval::Step::Exit(Exit::Call(_)),
            ) => {
                return false;
            }
            Err(_) => return false,
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn build_report(
    program: Option<&LiftedProgram>,
    entry: Option<Address>,
    target: Option<String>,
    exploration: &Exploration,
    root_branch_outcomes: usize,
    undefined_flags_reads: u64,
    elapsed_ms: f64,
    seed_file: Option<String>,
    verified_seed: Option<VerifiedSeed>,
    winner_replay_status: ReplayStatus,
    reg_names: BTreeMap<RegId, &'static str>,
) -> ConcolicReport {
    let incomplete = collect_limitations(exploration, undefined_flags_reads);
    let outcome = if target.is_some() {
        if exploration.target_reached {
            ConcolicOutcome::Reached
        } else if !incomplete.is_empty() {
            ConcolicOutcome::Unknown
        } else {
            ConcolicOutcome::NotReached
        }
    } else {
        ConcolicOutcome::Explored
    };

    let map_trap = |t: ir_sat::concolic::TrapHit| ConcolicTrap {
        function: t.function,
        site: t.site,
        pc: program.and_then(|p| p.pc_of_site(t.function, t.site)),
        reason: t.reason,
    };

    let cases: Vec<ConcolicCase> = exploration
        .runs
        .iter()
        .enumerate()
        .map(|(idx, run)| ConcolicCase {
            run_index: idx,
            inputs: ConcolicInputs::from(run.inputs.as_ref()),
            exit: run.exit.clone(),
            trap: winning_trap(run).map(map_trap),
            target_reached: run.target_reached,
            replay_status: if exploration.winning_run == Some(idx) {
                winner_replay_status
            } else {
                ReplayStatus::NotRequested
            },
        })
        .collect();

    let traps = exploration
        .coverage
        .traps
        .iter()
        .copied()
        .map(map_trap)
        .collect();
    let indirect_targets = exploration
        .coverage
        .scoped_indirect
        .iter()
        .map(|&(function, ind)| ConcolicIndirectTarget {
            function,
            site: ind.site,
            address: ind.address,
        })
        .collect();
    let failures = exploration
        .failures
        .iter()
        .take(16)
        .map(|f| ConcolicFailure {
            goal: format!("{:?}", f.candidate.goal),
            error: f.error.clone(),
        })
        .collect();

    ConcolicReport {
        outcome,
        cases,
        incomplete,
        winning_run: exploration.winning_run,
        entry,
        target,
        runs: exploration.runs.len(),
        failures_count: exploration.failures.len(),
        failures,
        run_limit_reached: exploration.run_limit_reached,
        indirect_complete: exploration.indirect_complete,
        coverage_pruned: exploration.coverage_pruned,
        fp_trap_exit_pruned: exploration.fp_trap_exit_pruned,
        rom_table_restricted: exploration.rom_table_restricted,
        rom_address_class_restricted: exploration.rom_address_class_restricted,
        unimplemented_traps: exploration.unimplemented_traps,
        consistency_unevaluated: exploration.consistency_unevaluated,
        undefined_flags_reads,
        concretizations: exploration.concretizations,
        fp_non_trapping_pins: exploration.fp_non_trapping_pins,
        branches_covered: exploration.coverage.branches.len(),
        scoped_branches_covered: exploration.coverage.total_branches(),
        root_branch_outcomes,
        indirect_targets,
        traps,
        seed_file,
        verified_seed,
        elapsed_ms,
        solver: ConcolicSolverStats::from(exploration.solver_stats),
        reg_names,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replay_status_distinguishes_not_requested_verified_and_failed() {
        let f = ir_core::text::parse(
            "fn @trap_case(%x: bv32) -> bv32 {
               entry:
                 %c: bv1 = eq %x, 9:bv32
                 br_if %c, boom, ok
               boom:
                 trap[7]
                 trap_exit[7]
               ok:
                 ret 0:bv32
             }",
        )
        .expect("parse");

        // Disabled verification reports NotRequested even on a winning run.
        let unverified = execute_concolic_ir(
            &f,
            StandaloneConcolicSpec {
                target: Some(ConcolicTarget::Trap),
                verify_winner: false,
                ..Default::default()
            },
        )
        .expect("unverified run");
        assert_eq!(unverified.outcome, ConcolicOutcome::Reached);
        assert_eq!(
            unverified.winner().expect("winner").replay_status,
            ReplayStatus::NotRequested
        );

        // Enabled verification reports TargetVerified.
        let verified = execute_concolic_ir(
            &f,
            StandaloneConcolicSpec {
                target: Some(ConcolicTarget::Trap),
                verify_winner: true,
                ..Default::default()
            },
        )
        .expect("verified run");
        assert_eq!(
            verified.winner().expect("winner").replay_status,
            ReplayStatus::TargetVerified
        );

        // Mismatched expected trap reason or site fails independent replay.
        let inputs = Inputs {
            params: vec![Bits::from_u64(Width::B32, 9)],
            ..Inputs::default()
        };
        let wrong_reason = ir_sat::concolic::TrapHit {
            function: None,
            site: Site::Inst(BlockId(1), 0),
            reason: ir_core::ast::TrapReason::Arch(8),
        };
        assert!(!replay_verify_standalone(
            &f,
            &inputs,
            &TargetGoal::Trap,
            Some(wrong_reason),
            64,
            |_| Ok(StandaloneHost {
                ram: Ram::default(),
                regs: BTreeMap::new(),
            }),
        ));
        let wrong_site = ir_sat::concolic::TrapHit {
            function: None,
            site: Site::Inst(BlockId(0), 0),
            reason: ir_core::ast::TrapReason::Arch(7),
        };
        assert!(!replay_verify_standalone(
            &f,
            &inputs,
            &TargetGoal::Trap,
            Some(wrong_site),
            64,
            |_| Ok(StandaloneHost {
                ram: Ram::default(),
                regs: BTreeMap::new(),
            }),
        ));

        // build_report places Failed only on the winning run.
        let exploration = Concolic::new(
            &f,
            Config {
                parameters: [0].into_iter().collect(),
                record_traps: true,
                ..Config::default()
            },
        )
        .expect("engine")
        .with_target(TargetGoal::Trap)
        .explore(
            Inputs {
                params: vec![Bits::from_u64(Width::B32, 0)],
                ..Inputs::default()
            },
            Limits {
                fuel: 64,
                runs: 8,
                indirect_targets: 4,
            },
            |_| {
                Ok(StandaloneHost {
                    ram: Ram::default(),
                    regs: BTreeMap::new(),
                })
            },
        )
        .expect("explore");
        let win_idx = exploration.winning_run.expect("winning run");
        assert!(
            exploration.runs.len() >= 2,
            "expected non-winning + winning runs"
        );
        let report = build_report(
            None,
            None,
            Some("trap".to_owned()),
            &exploration,
            2,
            0,
            0.0,
            None,
            None,
            ReplayStatus::Failed,
            BTreeMap::new(),
        );
        for case in &report.cases {
            if case.run_index == win_idx {
                assert_eq!(case.replay_status, ReplayStatus::Failed);
            } else {
                assert_eq!(case.replay_status, ReplayStatus::NotRequested);
            }
        }
    }
}
