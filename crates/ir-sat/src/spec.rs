//! Compare a binary and a specification under an explicit, successful-run interface.
//! Unlisted registers are not zero inputs. Final values are compared only at declared
//! outputs and preserved registers; monitored stores are additionally ordered events.
//! Unsupported behavior or a resource limit is an error, never an equivalence verdict.
use std::collections::BTreeMap;
use ir_core::{ast::{Access, Bits, Endian, Function, RegId, Width}, provenance::Address};

pub mod axioms;
pub use axioms::{SiteAxiom, SiteAxiomPlan, validate_site_axiom_plan, validate_site_axiom_plans};
mod exact;
pub use exact::emitter;
pub use exact::preservation;
mod native;
pub mod parametric;
mod scope;
pub use scope::{EntryScope, ProofScope};
mod proof;
pub use exact::{HoudiniOptions, HoudiniStats, Reach, Synthesis, exact, exact_traced, exact_with_telemetry, reachable_access, reachable_call, synthesize};
pub use native::{ChoiceCrosswalkEntry, choice_crosswalk, differential, differential_with_register_cases, replay, replay_with_axioms_and_choices, replay_with_choices};
pub(crate) use native::entry_requires_hold;
pub(crate) use exact::{ExactError, check_entry, exact_checked, producer_bounds, solver_config};
pub(crate) use exact::inductive::{apply as apply_pure, pure_acyclic};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WordInit {
    /// Entire unsigned domain `[0, 2^width - 1]`.
    Full(Width),
    Fixed(Bits),
    /// Inclusive unsigned domain over equal-width endpoints (`lo < hi`, strictly
    /// narrower than the full width; singletons normalize to [`Self::Fixed`] and
    /// full domains normalize to [`Self::Full`]).
    Range { lo: Bits, hi: Bits },
}

fn bits_is_zero(b: &Bits) -> bool {
    b.to_le_bytes().iter().all(|&byte| byte == 0)
}

fn cmp_bits_unsigned(a: &Bits, b: &Bits) -> std::cmp::Ordering {
    debug_assert_eq!(a.width(), b.width());
    let mut ab = a.to_le_bytes();
    let mut bb = b.to_le_bytes();
    let len = ab.len().max(bb.len());
    ab.resize(len, 0);
    bb.resize(len, 0);
    ab.iter().rev().cmp(bb.iter().rev())
}

impl WordInit {
    pub fn width(&self) -> Width {
        match self {
            Self::Full(width) => *width,
            Self::Fixed(value) => value.width(),
            Self::Range { lo, .. } => lo.width(),
        }
    }

    pub fn full(width: Width) -> Self {
        Self::Full(width)
    }

    /// Construct a canonical register domain from inclusive unsigned endpoints.
    pub fn range(lo: Bits, hi: Bits) -> Result<Self, String> {
        let width = lo.width();
        if hi.width() != width {
            return Err(format!("mismatched range widths {width} vs {}", hi.width()));
        }
        if cmp_bits_unsigned(&lo, &hi).is_gt() {
            return Err(format!("reversed unsigned range {lo}..={hi}"));
        }
        if lo == hi {
            return Ok(Self::Fixed(lo));
        }
        let max = Bits::low_ones(width, width.bits());
        if bits_is_zero(&lo) && hi == max {
            return Ok(Self::Full(width));
        }
        Ok(Self::Range { lo, hi })
    }

    /// Validate that `self` is well-formed (equal widths, unsigned `lo <= hi`).
    /// Accepts non-canonical `Range` values at validation time so callers that
    /// construct struct literals directly are checked cleanly.
    pub fn validate(&self) -> Result<(), String> {
        match self {
            Self::Full(_) | Self::Fixed(_) => Ok(()),
            Self::Range { lo, hi } => {
                if lo.width() != hi.width() {
                    return Err(format!("mismatched range widths {} vs {}", lo.width(), hi.width()));
                }
                if cmp_bits_unsigned(lo, hi).is_gt() {
                    return Err(format!("reversed unsigned range {lo}..={hi}"));
                }
                Ok(())
            }
        }
    }

    /// Canonicalize any `Range` that represents a singleton or full width.
    pub fn canonical(self) -> Result<Self, String> {
        match self {
            Self::Full(w) => Ok(Self::Full(w)),
            Self::Fixed(b) => Ok(Self::Fixed(b)),
            Self::Range { lo, hi } => Self::range(lo, hi),
        }
    }

    /// Borrow the value that `canonical` would encode as `Fixed`, including
    /// singleton ranges supplied as struct literals.
    fn fixed_bits(&self) -> Option<&Bits> {
        match self {
            Self::Fixed(value) => Some(value),
            Self::Range { lo, hi } if lo == hi => Some(lo),
            Self::Full(_) | Self::Range { .. } => None,
        }
    }

    /// Exact inclusive `(lo, hi)` bounds as `Bits`.
    pub fn bounds(&self) -> (Bits, Bits) {
        match self {
            Self::Full(w) => (Bits::from_u64(*w, 0), Bits::low_ones(*w, w.bits())),
            Self::Fixed(b) => (b.clone(), b.clone()),
            Self::Range { lo, hi } => (lo.clone(), hi.clone()),
        }
    }

    /// Exact `u64` inclusive bounds when the register fits in 64 bits.
    /// Returns `None` for wider registers (never truncates).
    pub fn to_u64_bounds(&self) -> Option<(u64, u64)> {
        if self.width().bits() > 64 {
            return None;
        }
        let (lo, hi) = self.bounds();
        Some((lo.low_u64(), hi.low_u64()))
    }

    /// Whether `value` has the right width and lies in this unsigned domain.
    pub fn contains(&self, value: &Bits) -> bool {
        if value.width() != self.width() {
            return false;
        }
        match self {
            Self::Full(_) => true,
            Self::Fixed(b) => value == b,
            Self::Range { lo, hi } => {
                !cmp_bits_unsigned(value, lo).is_lt() && !cmp_bits_unsigned(value, hi).is_gt()
            }
        }
    }
}

/// One independent byte: `value | (fresh & free)`. Fixed bits and free bits must be disjoint.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Byte { pub value: u8, pub free: u8 }
impl Byte {
    pub const ANY: Self = Self { value: 0, free: 255 };
    pub const fn fixed(value: u8) -> Self { Self { value, free: 0 } }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RegionKind {
    /// Ordinary byte RAM. Only selected final values are observable.
    Ram,
    ReadOnly,
    /// Byte RAM whose writes are also externally visible in order.
    ObservedRam,
    /// A write-only output port, not emulated RAM. No read or final-memory observation.
    MmioWrite,
}
#[derive(Clone, Debug)]
pub struct Region { pub span: ByteSpan, pub bytes: Vec<Byte>, pub kind: RegionKind }

impl Region {
    pub fn absolute(base: u64, bytes: Vec<Byte>, kind: RegionKind) -> Result<Self, String> {
        Ok(Self { span: ByteSpan::absolute(base, bytes.len() as u64)?, bytes, kind })
    }

    pub fn absolute_base(&self) -> Result<u64, String> {
        Contract::resolve_frozen_span(&BTreeMap::new(), self.span, AddressRule::Flat64)
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Bus {
    /// Sequential bytes in the access's endianness; respect the IR alignment.
    #[default]
    Flat,
    /// GBA ordinary RAM/ROM data bus: naturally aligned-down physical transfers for
    /// little-endian 8/16/32-bit CPU events. `align=1` permits the hardware
    /// round-down; `align=natural` first checks the specialized lift's input
    /// precondition. Instruction rotations are IR, not host byte swaps.
    /// Validated contracts allow writable RAM only in physical EWRAM and IWRAM
    /// (not their mirrors), read-only bytes there or in cartridge ROM, and
    /// write-only monitoring in the I/O window. Other GBA windows are unsupported.
    Gba,
}
pub use ir_analysis::receipt::{AddressRule, Base, ByteSpan, wire::MemoryWord};

/// O32 words are signed pointers. A full-width operand, by contrast, must
/// already be in the CPU representation; never repair a malformed bv64.
pub(crate) fn cpu_address(rule: AddressRule, operand: &Bits) -> u64 {
    if rule == AddressRule::MipsSignExtended32 && operand.width() == Width::B32 {
        i64::from(operand.low_u64() as i32) as u64
    } else { operand.low_u64() }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Source { Constant(Bits), Register(RegId), Memory(MemoryWord) }
#[derive(Clone, Copy, Debug)]
pub enum Output { Return(usize), Register(RegId), Memory(MemoryWord) }
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum BinaryExit {
    #[default]
    Return,
    Indirect(Address),
    /// Authentic return through the live program's invocation-entry token.
    MachineReturn,
}

/// Same entry register bank and bytes on both sides, independent executions. Parameters
/// read raw *initial* RAM (no bus events), returns/RAM/register mappings read final state.
/// The spec must return; a guest machine return can instead have an exact expected PC/mode.
/// With `loops`, [`exact`] proves the binary inductively at those cut points instead of
/// unrolling its loops (see [`LoopAnnotation`]).
#[derive(Clone, Debug, Default)]
pub struct Contract {
    pub registers: BTreeMap<RegId, WordInit>,
    pub regions: Vec<Region>,
    pub binary_args: Vec<Source>,
    pub spec_args: Vec<Source>,
    pub outputs: Vec<(Output, Output)>,
    pub preserved: Vec<RegId>,
    pub binary_exit: BinaryExit,
    /// The original verified machine body, never a caller-supplied return descriptor.
    pub machine: Option<crate::receipt::Program>,
    pub binary_bus: Bus,
    pub spec_bus: Bus,
    pub loops: Vec<LoopAnnotation>,
    /// Optional pure entry precondition bound to this contract's domain.
    pub requires: Option<crate::receipt::Precondition>,
    /// Optional pure observation of the original invocation's entry and normal exit.
    pub postcondition: Option<crate::receipt::Predicate>,
    /// Original bodies plus proof-bound site projections. Never serialized as authority.
    pub calls: Option<std::sync::Arc<crate::receipt::CallPlan>>,
    /// Call-site `Axiom` / `ConditionalDispatch` bindings. Any proof using them is
    /// strictly `Conditional` (never `Closed`) and records every `PremiseId`.
    pub site_axioms: Option<std::sync::Arc<SiteAxiomPlan>>,
    /// Explicitly enable sound symbolic modeling of `arch_x86::UNDEFINED_FLAGS`
    /// (`Op::ReadInput(0, Width::B16)`). Kept `false` for supplied IR and non-x86 targets.
    pub symbolic_undefined_flags: bool,
}

/// One cut point of the binary: a block whose entry state the invariant describes.
/// The annotated blocks must cut every cycle the binary can take: edges that close a
/// cycle avoiding every cut point (found statically) are never unrolled, and taking one
/// from the entry or a cut point is an obligation of its own, [`Obligation::UncutCycle`]
/// (so syntactic cycles a contract makes infeasible, such as a lifter's dispatch of a
/// return to an internal continuation, need no cut point). [`exact`] then checks, each
/// with `sat-smt` from a symbolic state:
/// - initiation: every entry input reaching a cut point satisfies its invariant;
/// - consecution: from any state satisfying a cut point's invariant, every path to a
///   cut point satisfies that one's invariant (and decreases the measure);
/// - postcondition: every path from the entry or a cut point to the exit matches the
///   spec's observations, and no path fails (unsupported operation, invalid access,
///   wrong exit).
///
/// The state at a cut point is fresh: registers that a block reachable from a cut point
/// writes, block parameters and every value of such a block are unconstrained (only the
/// invariant constrains them), and so is writable memory when such a block writes
/// memory, subject to the entry-byte frame and active return slot. Other registers,
/// values computed before any cut point, and memory when
/// nothing after a cut point writes keep their entry-path terms (no later write can
/// change them). Observed stores are not supported.
#[derive(Clone, Debug)]
pub struct LoopAnnotation {
    /// Binary block index.
    pub header: usize,
    /// Must return 1 at every arrival.
    pub invariant: Predicate,
    /// Further conjuncts of the invariant, checked like it (for example clauses
    /// synthesized by [`synthesize`] next to a user's invariant).
    pub extra: Vec<Predicate>,
    /// Strictly decreases (in its order) from a cut point to the next one. With a
    /// measure at every cut point, termination is proved and the verdict is
    /// [`Verdict::ProvedEquivalent`]; otherwise [`Verdict::ProvedPartial`]. Every measure
    /// of a contract has the same width and order (concatenate for a lexicographic one).
    pub variant: Option<Measure>,
    /// Check this cut point's obligations once per case value of a small quantity (so
    /// value-dependent shifts and masks fold); the invariant must keep the value among
    /// the cases (checked too).
    pub split: Option<Split>,
}

/// A pure, acyclic IR function of cut-point values returning one `bv1`.
#[derive(Clone, Debug)]
pub struct Predicate { pub function: Function, pub args: Vec<CutValue> }

/// A pure, acyclic IR function of cut-point values returning one bit-vector, compared
/// signed or unsigned.
#[derive(Clone, Debug)]
pub struct Measure { pub function: Function, pub args: Vec<CutValue>, pub signed: bool }

/// The values of one cut-point value to check a cut point's obligations at, one query
/// each; the invariant must keep the value among them.
#[derive(Clone, Debug)]
pub struct Split { pub value: CutValue, pub cases: Vec<u64> }

/// Most cases one split may list.
pub const MAX_SPLIT_CASES: usize = 4096;

impl Split {
    /// Every value from `lo` to `hi`, inclusive (at most [`MAX_SPLIT_CASES`]).
    pub fn range(value: CutValue, lo: u64, hi: u64) -> Result<Self, String> {
        if lo > hi || hi - lo >= MAX_SPLIT_CASES as u64 {
            return Err(format!("a split range covers 1 to {MAX_SPLIT_CASES} values, not {lo}..={hi}"));
        }
        Ok(Self { value, cases: (lo..=hi).collect() })
    }
}

/// A value of the state at a cut point.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CutValue {
    /// A contract register's entry value.
    Entry(RegId),
    /// A register at the cut point.
    Register(RegId),
    /// The cut point block's parameter.
    Param(usize),
    /// A memory word at the cut point.
    Memory(MemoryWord),
    /// A memory word at entry.
    EntryMemory(MemoryWord),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Case { pub registers: BTreeMap<RegId, Bits>, pub memory: Vec<Vec<u8>> }
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Store { pub address: u64, pub access: Access, pub value: Bits }
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Observations {
    pub outputs: Vec<Bits>,
    /// Actual final guest bank on the binary side; required entry bank on the spec side.
    pub preserved: Vec<Bits>,
    pub stores: Vec<Store>,
}
/// One keyed undefined-flag choice (`ReadInput(0, bv16)`) recorded during
/// symbolic execution or concrete replay so witness replay reproduces it.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct ChoiceEntry {
    pub binary: bool,
    pub root_context: u32,
    pub root_pc: u64,
    pub call_path: Vec<(u32, u32)>,
    pub site_is_term: bool,
    pub site_block: u32,
    pub site_index: u32,
    pub visit: u32,
    pub width: u32,
    pub value: u16,
}

#[derive(Clone, Debug)]
pub struct Counterexample {
    pub inputs: Case,
    pub binary_outputs: Observations,
    pub spec_outputs: Observations,
    pub case: Option<usize>,
    pub undef_flags: Vec<ChoiceEntry>,
}

/// Which inductive obligation (see [`LoopAnnotation`]) a query checked.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Obligation {
    /// A path from the entry reaching a cut point without its invariant.
    Initiation,
    /// A path between cut points reaching one without its invariant.
    Consecution,
    /// A path between cut points that does not decrease the measure.
    Termination,
    /// A path to the exit whose observations differ from the spec's (or the spec fails).
    Postcondition,
    /// A path that neither reaches a cut point nor completes (unsupported operation,
    /// invalid access, wrong exit).
    Fault,
    /// A state satisfying the invariant whose split value is none of the cases.
    SplitRange,
    /// A path taking an edge that closes a cycle avoiding every cut point.
    UncutCycle,
}

/// A state at cut point `header`: its registers and memory bytes (in `Case` form) and
/// the block's parameters.
#[derive(Clone, Debug)]
pub struct CutState { pub header: usize, pub state: Case, pub params: Vec<Bits> }

/// The concrete outcome of running the failing step in the IR interpreter.
#[derive(Clone, Debug)]
pub enum StepReplay {
    /// The step reached a cut point, where the invariant evaluated to `invariant` and
    /// the measure (if any) moved from `measure_before` to `measure_after`.
    Arrived { header: usize, state: CutState, invariant: bool, measure_before: Option<Bits>, measure_after: Option<Bits> },
    /// The step completed with these observations (the spec's for comparison).
    Exited { binary: Observations, spec: Observations },
    /// The step ended unsuccessfully.
    Failed(String),
    /// The step exited with these observations, and the spec's replay of the entry
    /// inputs failed (a trap, a wrong exit, an invalid access, or its block budget).
    SpecFailed { binary: Observations, error: String },
    /// The step took the edge `from -> to`, closing a cycle that avoids every cut point.
    UncutCycle { from: usize, to: usize },
    /// The start state itself (split range obligation): its invariant value.
    Start { invariant: bool },
}

/// An obligation `sat-smt` found satisfiable, with a witness the interpreter replayed.
/// The witness satisfies the invariant of its start cut point but need not be
/// reachable: an invariant that is too weak fails here without a behavior difference.
/// (When a whole run from the witness's entry inputs mismatches, [`exact`] reports that
/// run as a [`Verdict::Counterexample`] instead.)
#[derive(Clone, Debug)]
pub struct InvariantFailure {
    pub obligation: Obligation,
    /// The entry inputs of the witness.
    pub inputs: Case,
    /// The cut point the failing step started from (`None`: the entry).
    pub from: Option<CutState>,
    /// The split case of the failing query.
    pub case: Option<u64>,
    pub replay: StepReplay,
}

/// One refuted obligation query.
#[derive(Debug)]
pub struct ObligationProof {
    /// Start cut point (`None`: the entry).
    pub from: Option<usize>,
    pub case: Option<u64>,
    pub certificate: Certificate,
}

/// The cost of one inductive obligation query, whatever its outcome (see
/// [`exact_traced`]): wall time and the solver work it added.
#[derive(Clone, Debug)]
pub struct ObligationTrace {
    pub obligation: Obligation,
    /// Start cut point (`None`: the entry).
    pub from: Option<usize>,
    pub case: Option<u64>,
    /// `unsat`, `sat` or the reason the query was inconclusive.
    pub outcome: String,
    pub micros: u128,
    /// CDCL ticks plus linear work, gates bit-blasted, divider and multiplier refinements of the
    /// `sat-smt` solver; not sampled (`counted` false) for DRAT-certified queries,
    /// whose CNF is blasted and solved separately.
    pub counted: bool,
    pub ticks: u64,
    pub gates: u64,
    pub div_refinements: u64,
    pub mul_refinements: u64,
}

/// An inductive proof: the cut points, whether termination was proved, and the
/// certificate of every query.
#[derive(Debug)]
pub struct InductiveProof {
    pub cuts: Vec<usize>,
    pub termination: bool,
    pub queries: Vec<ObligationProof>,
}
#[derive(Debug)]
pub struct Proof { pub dimacs: Vec<u8>, pub drat: Vec<u8> }
/// How an equivalence was established.
#[derive(Debug)]
pub enum Certificate {
    /// A text DRAT refutation of exactly the eagerly instantiated miter CNF, from a
    /// fresh proof-logging solve: checkable offline.
    Drat(Proof),
    /// Trusted `sat-smt` verdict from word-level rewriting alone or CDCL
    /// with theory lemmas. Not a replayable DRAT proof.
    SmtUnsat,
    /// `sat-smt` evaluated every point of a finite over-approximation of the inputs.
    Exhaustive { domain_size: u128 },
    /// Loop invariants at cut points, each obligation refuted on its own.
    Inductive(Box<InductiveProof>),
}
#[derive(Debug)]
pub enum Verdict {
    ProvedEquivalent { certificate: Certificate },
    /// Every input on which the binary completes matches the spec, by an inductive
    /// proof without termination measures: the binary may not terminate on some input.
    ProvedPartial { certificate: Certificate },
    Counterexample(Box<Counterexample>),
    /// An inductive obligation failed: the annotations do not prove the contract (the
    /// binary may still be correct).
    InvariantFailed(Box<InvariantFailure>),
    DifferentialPassed { cases: usize, elapsed_ms: u128 },
}
/// Outcome of the most recent single verification run attached to
/// [`EliminationTelemetry`]. Only `Equivalent` or `Partial` from a single
/// unmerged run (`run_count <= 1`) can authorize descriptive site annotations.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProofOutcome {
    Equivalent,
    Partial,
    NotProved,
}

/// Nonsemantic proof-cost and call-elimination telemetry. Excluded from all
/// proof, receipt, and index digests; safe to emit after execution for paired
/// force-original (A) vs. checked-elimination (B) comparisons.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct EliminationTelemetry {
    pub original_callee_activations: u64,
    /// Activations that evaluated the verified projection (including replanned attempts).
    pub projected_callee_activations: u64,
    /// Callee invocations that genuinely skipped entering the original body.
    pub eliminated_callee_activations: u64,
    pub guarded_original_activations: u64,
    pub elimination_refusals: BTreeMap<String, u64>,
    pub site_refusals: BTreeMap<(ir_core::provenance::Address, ir_core::ast::BlockId), BTreeMap<String, u64>>,
    pub site_original_activations: BTreeMap<(ir_core::provenance::Address, ir_core::ast::BlockId), u64>,
    pub terms_created: u64,
    pub reachable_terms: u64,
    pub gates: u64,
    pub clauses: u64,
    pub solver_ticks: u64,
    pub physical_store_bytes: u64,
    pub array_stores: u64,
    pub recheck_calls: u64,
    pub recheck_ticks: u64,
    pub recheck_micros: u128,
    pub applications: Vec<crate::receipt::ApplicationRecord>,
    /// Number of distinct proof runs merged into this accumulator.
    /// Descriptive site projection refuses multi-run merged telemetry (`run_count > 1`)
    /// so unrelated runs can never cross-attribute call-site notes.
    /// Exact `ir_key` digest of the producing root `binary` function for this
    /// single verification run (`None` on multi-run merged accumulators).
    pub caller_ir_key: Option<[u8; 32]>,
    pub run_count: u64,
    /// Outcome recorded by the producing verification run (when single-run).
    pub last_outcome: Option<ProofOutcome>,
}

impl EliminationTelemetry {
    pub fn record_refusal(&mut self, reason: &str) {
        let slot = self.elimination_refusals.entry(reason.to_owned()).or_insert(0);
        *slot = slot.saturating_add(1);
    }

    pub fn record_site_refusal(&mut self, caller: ir_core::provenance::Address, block: ir_core::ast::BlockId, reason: &str) {
        self.record_refusal(reason);
        let slot = self
            .site_refusals
            .entry((caller, block))
            .or_default()
            .entry(reason.to_owned())
            .or_insert(0);
        *slot = slot.saturating_add(1);
    }

    pub fn record_site_original_activation(&mut self, caller: ir_core::provenance::Address, block: ir_core::ast::BlockId) {
        self.original_callee_activations = self.original_callee_activations.saturating_add(1);
        let slot = self.site_original_activations.entry((caller, block)).or_insert(0);
        *slot = slot.saturating_add(1);
    }

    pub fn site_had_original_or_refusal(&self, caller: ir_core::provenance::Address, block: ir_core::ast::BlockId) -> bool {
        self.site_original_activations.get(&(caller, block)).copied().unwrap_or(0) > 0
            || self.site_refusals.get(&(caller, block)).is_some_and(|m| m.values().any(|&v| v > 0))
    }

    pub fn record_solver_stats(&mut self, terms: &sat_smt::Terms, stats: &sat_smt::Stats) {
        self.terms_created = self.terms_created.saturating_add(terms.len() as u64);
        self.gates = self.gates.saturating_add(stats.gates);
        self.solver_ticks = self.solver_ticks.saturating_add(stats.cdcl_ticks).saturating_add(stats.linear_work);
    }

    pub fn merge(&mut self, other: &Self) {
        self.original_callee_activations = self.original_callee_activations.saturating_add(other.original_callee_activations);
        self.projected_callee_activations = self.projected_callee_activations.saturating_add(other.projected_callee_activations);
        self.eliminated_callee_activations = self.eliminated_callee_activations.saturating_add(other.eliminated_callee_activations);
        self.guarded_original_activations = self.guarded_original_activations.saturating_add(other.guarded_original_activations);
        for (k, v) in &other.elimination_refusals {
            let slot = self.elimination_refusals.entry(k.clone()).or_insert(0);
            *slot = slot.saturating_add(*v);
        }
        for (site, reasons) in &other.site_refusals {
            let entry = self.site_refusals.entry(*site).or_default();
            for (k, v) in reasons {
                let slot = entry.entry(k.clone()).or_insert(0);
                *slot = slot.saturating_add(*v);
            }
        }
        for (site, count) in &other.site_original_activations {
            let slot = self.site_original_activations.entry(*site).or_insert(0);
            *slot = slot.saturating_add(*count);
        }
        self.terms_created = self.terms_created.saturating_add(other.terms_created);
        self.reachable_terms = self.reachable_terms.saturating_add(other.reachable_terms);
        self.gates = self.gates.saturating_add(other.gates);
        self.clauses = self.clauses.saturating_add(other.clauses);
        self.solver_ticks = self.solver_ticks.saturating_add(other.solver_ticks);
        self.physical_store_bytes = self.physical_store_bytes.saturating_add(other.physical_store_bytes);
        self.array_stores = self.array_stores.saturating_add(other.array_stores);
        self.recheck_calls = self.recheck_calls.saturating_add(other.recheck_calls);
        self.recheck_ticks = self.recheck_ticks.saturating_add(other.recheck_ticks);
        self.recheck_micros = self.recheck_micros.saturating_add(other.recheck_micros);
        let prev_runs = self.run_count;
        let inc_runs = if other.run_count > 0 {
            other.run_count
        } else if !other.applications.is_empty() || other.last_outcome.is_some() {
            1
        } else {
            0
        };
        if inc_runs > 0 {
            self.run_count = prev_runs.saturating_add(inc_runs);
            if prev_runs == 0 && inc_runs == 1 {
                self.caller_ir_key = other.caller_ir_key;
                self.last_outcome = other.last_outcome;
                self.applications = other.applications.clone();
            } else {
                // Multiple proof runs were merged into this aggregate accumulator:
                // clear single-run application records so unrelated proofs can never
                // cross-attribute call-site notes.
                self.caller_ir_key = None;
                self.last_outcome = None;
                self.applications.clear();
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct ExactLimits {
    pub max_blocks: usize,
    pub max_states: usize,
    pub max_gates: usize,
    /// Deterministic SAT work (CDCL ticks).
    pub max_ticks: u64,
    pub max_bytes: usize,
    /// Largest input domain `sat-smt` may enumerate on the CPU instead of solving.
    pub exhaustive_limit: u128,
    /// Prove with a DRAT certificate ([`Certificate::Drat`]): every theory lemma is
    /// instantiated up front and a fresh proof-logging solver refutes the CNF.
    pub drat: bool,
    /// The solver's term store (`sat_smt::Config::term_limit`); past it no obligation
    /// stands, not even one rewriting folded without a query.
    pub max_terms: u64,
    /// Force every callee invocation to execute its original body (measurement baseline A).
    pub force_original: bool,
}
impl Default for ExactLimits {
    fn default() -> Self {
        Self {
            max_blocks: 512, max_states: 4096, max_gates: 1_000_000, max_ticks: 1_000_000_000, max_bytes: 64 * 1024,
            exhaustive_limit: 1 << 20, drat: false, max_terms: sat_smt::Config::default().term_limit,
            force_original: false,
        }
    }
}
#[derive(Clone, Copy, Debug)]
pub struct DifferentialOptions { pub cases: usize, pub seed: u64, pub block_budget: u64 }
impl Default for DifferentialOptions {
    fn default() -> Self { Self { cases: 10_000, seed: 0x5eed_cafe, block_budget: 8192 } }
}

mod contract;
pub(crate) use contract::PhysicalComponent;
