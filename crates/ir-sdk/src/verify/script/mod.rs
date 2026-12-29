//! Untrusted original-IR proof scripts. Construction evaluates term builders once;
//! the checker receives typed data, never Rust predicates or an executor.
//!
//! A plan is not a theorem, and a comparison record is not a theorem.
//! ```compile_fail,E0308
//! use ir_sdk::verify::script::{ProofPlan, SealedTheorem};
//! fn consume(_: SealedTheorem) {}
//! fn forge(plan: ProofPlan<'_>) { consume(plan); }
//! ```
//! ```compile_fail,E0277
//! use ir_sdk::verify::script::{Certificate, SealedTheorem};
//! fn forge(dto: Certificate) -> SealedTheorem { dto.into() }
//! ```
//! A raw kernel summary does not carry SDK checker or body provenance.
//! ```compile_fail,E0308
//! use ir_sdk::verify::script::{BlockId, CheckedSummary, ProofPlan};
//! fn bind(plan: &mut ProofPlan<'_>, raw: &CheckedSummary) {
//!     let _ = plan.call_summary(BlockId(0), raw);
//! }
//! ```
//! The checked termination status is read-only, even on an owned summary.
//! ```compile_fail,E0615
//! use ir_sdk::verify::script::{CheckedSummary, TerminationStatus};
//! fn promote(mut partial: CheckedSummary) { partial.termination = TerminationStatus::Total; }
//! ```
//! The caller must provide an independent requested domain. There is no
//! unchecked path around entry satisfiability or coverage.
//! ```compile_fail,E0061
//! use ir_sdk::verify::script::{ProofPlan, Solver};
//! fn skip(plan: &ProofPlan<'_>, s: &mut Solver) { let _ = plan.check(s, 100); }
//! ```
//! ```compile_fail,E0599
//! use ir_sdk::verify::script::ProofPlan;
//! fn skip(plan: &mut ProofPlan<'_>) { plan.assume_true(); }
//! ```
//! ```compile_fail,E0277
//! use ir_sdk::verify::script::SealedTheorem;
//! fn import(json: &str) -> serde_json::Result<SealedTheorem> { serde_json::from_str(json) }
//! ```

mod body;
mod lemma;
mod linear;
mod memory;
mod monitor;
mod relation;
mod tactics;

pub use body::Body;
pub use lemma::{
    ArrayIndexWidth, AttemptBudget, CheckedTermLemma, DeclId, Direction, Exhaustion, ExprId,
    GuardedEquality, LemmaApplication, LemmaStatement, MachineBindings, MachineSlot, Peaks,
    RawExprArena, RawOp, RawSort, TheoremId, TypedParameter, Work,
};
pub use linear::{AffineMap, solve_gf2_linear};
pub use memory::{all_bytes, bytes_eq, frame_outside};
pub use monitor::{
    Consume, ConsumeProof, ObservationPolicy, StreamDomain, StreamInput, StreamMonitor, StreamPoint,
    StreamSpec,
};
pub use relation::{
    CheckedEquivalence, CheckedRefinement, CompositionError, EquivalenceProblem, SubjectKey,
    TerminationRequirement, compose_refinements,
};

pub use crate::{MxcsrPolicy, Register, X86Reg};
pub use arch_common::MachineTarget;
pub use ir_core::{
    ast::{self, BlockId, ContextId, Function, RegId, ValueId},
    provenance::{Address, Site},
};
use ir_sat::proof::{self, Procedure};
pub use ir_sat::{
    proof::{
        BridgeLimit, BvVal, Byte, CheckTelemetry, CheckedSummary, Classification, Clauses,
        Dependencies, Diagnostic, Error, EvidenceKind, Gf2PackedDecline, GhostState, Goal, Kind,
        Layout, LinearFallback, LinearMap, Map, Origin, ReplayWitness, Scope, Slice, Snapshot,
        Sort, State, Term, TerminationStatus, Terms, Universal, Unsigned,
    },
    receipt::MachineKind,
};
use ir_workbench::claim::script as issuer;
pub use issuer::{Certificate, Error as CheckError, THEOREM_CERT_PROFILE, THEOREM_CERT_VERSION};
use std::collections::BTreeMap;
use std::ops::{Deref, DerefMut};

/// Call evidence issued only by an SDK plan with the SDK's checker backend.
/// The summary and the serialized certificate are inspectable, not constructors.
#[derive(Debug)]
pub struct SealedTheorem(issuer::SealedTheorem);

impl SealedTheorem {
    pub fn summary(&self) -> &CheckedSummary {
        self.0.summary()
    }

    pub fn certificate(&self) -> &Certificate {
        self.0.certificate()
    }

    pub fn canonical_json(&self) -> Result<Vec<u8>, CheckError> {
        self.0.canonical_json()
    }
}

/// Cumulative solver work and latest decline reasons. Observational only:
/// neither snapshots nor per-query telemetry contribute to theorem identity.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SolverStats {
    /// Current term arena size, including terms built outside checks.
    pub terms: usize,
    pub fresh_gates: u64,
    pub cdcl_calls: u64,
    pub cdcl_ticks: u64,
    pub exhaustive_points: u128,
    pub gf2_attempts: u64,
    pub gf2_proofs: u64,
    pub gf2_packed_attempts: u64,
    pub gf2_packed_proofs: u64,
    /// Included in `linear_work`, not additional ticks.
    pub gf2_packed_work: u64,
    pub gf2_packed_last_decline: Option<Gf2PackedDecline>,
    pub linear_work: u64,
    pub linear_last_fallback: Option<LinearFallback>,
}

impl SolverStats {
    /// Saturating counter differences. Reasons are the latest seen by `self`,
    /// even if the corresponding decline predates `earlier`.
    pub fn delta_since(&self, earlier: &Self) -> Self {
        Self {
            terms: self.terms.saturating_sub(earlier.terms),
            fresh_gates: self.fresh_gates.saturating_sub(earlier.fresh_gates),
            cdcl_calls: self.cdcl_calls.saturating_sub(earlier.cdcl_calls),
            cdcl_ticks: self.cdcl_ticks.saturating_sub(earlier.cdcl_ticks),
            exhaustive_points: self
                .exhaustive_points
                .saturating_sub(earlier.exhaustive_points),
            gf2_attempts: self.gf2_attempts.saturating_sub(earlier.gf2_attempts),
            gf2_proofs: self.gf2_proofs.saturating_sub(earlier.gf2_proofs),
            gf2_packed_attempts: self
                .gf2_packed_attempts
                .saturating_sub(earlier.gf2_packed_attempts),
            gf2_packed_proofs: self
                .gf2_packed_proofs
                .saturating_sub(earlier.gf2_packed_proofs),
            gf2_packed_work: self.gf2_packed_work.saturating_sub(earlier.gf2_packed_work),
            gf2_packed_last_decline: self.gf2_packed_last_decline,
            linear_work: self.linear_work.saturating_sub(earlier.linear_work),
            linear_last_fallback: self.linear_last_fallback,
        }
    }
}

/// A shared term arena with a fixed checker backend. Author through [`Terms`];
/// no assertion stack, custom evaluator or proof callback is exposed.
pub struct Solver {
    inner: proof::Solver,
    arena: u64,
}

impl Default for Solver {
    fn default() -> Self {
        Self::new()
    }
}

impl Solver {
    pub fn new() -> Self {
        let inner = proof::Solver::new();
        Self {
            arena: inner.arena_id(),
            inner,
        }
    }

    /// Snapshot work across all queries, including failed checks.
    pub fn stats(&self) -> SolverStats {
        let total = self.inner.telemetry();
        let stats = self.inner.stats();
        SolverStats {
            terms: self.inner.len(),
            fresh_gates: total.fresh_gates,
            cdcl_calls: total.cdcl_calls,
            cdcl_ticks: total.cdcl_ticks,
            exhaustive_points: stats.exhaustive_points,
            gf2_attempts: total.gf2_attempts,
            gf2_proofs: total.gf2_proved,
            gf2_packed_attempts: total.gf2_packed_attempts,
            gf2_packed_proofs: total.gf2_packed_proofs,
            gf2_packed_work: total.gf2_packed_work,
            gf2_packed_last_decline: total.gf2_packed_last_decline,
            linear_work: total.linear_work,
            linear_last_fallback: stats.linear_last_fallback,
        }
    }

    /// The last solver query only. A single proof can issue many queries.
    pub fn last_check_telemetry(&self) -> &CheckTelemetry {
        self.inner.last_check_telemetry()
    }

    /// Per-query work limit. Exhaustion is inconclusive, never proof.
    pub fn set_tick_limit(&mut self, limit: Option<u64>) {
        self.inner.set_tick_limit(limit);
    }

    fn checker(&mut self) -> Result<&mut proof::Solver, CheckError> {
        // A replaced Terms store must never inherit another store's solver caches.
        if self.inner.arena_id() != self.arena {
            return Err(CheckError::Kernel(Error::InvalidTerm));
        }
        Ok(&mut self.inner)
    }
}

impl Deref for Solver {
    type Target = Terms;
    fn deref(&self) -> &Terms {
        &self.inner
    }
}
impl DerefMut for Solver {
    fn deref_mut(&mut self) -> &mut Terms {
        &mut self.inner
    }
}

fn label_ok(label: &str) -> Result<(), Error> {
    if label.starts_with("@proof/") {
        return Err(Error::DuplicateLabel(label.into()));
    }
    Ok(())
}

fn expect(s: &Terms, term: Term, sort: Sort) -> Result<(), Error> {
    if term.index() >= s.len() || s.sort(term) != sort {
        return Err(Error::InvalidTerm);
    }
    Ok(())
}

/// Build `forall j in [lo, hi). predicate(j)` with a fresh binder. An empty
/// range is true. Use [`Universal::relative_to`] to trigger on flat reads.
pub fn forall(
    s: &mut Terms,
    label: impl Into<String>,
    lo: Term,
    hi: Term,
    predicate: impl FnOnce(&mut Terms, Term) -> Result<Term, Error>,
) -> Result<Universal, Error> {
    let label = label.into();
    label_ok(&label)?;
    Universal::new(s, label, lo, hi, predicate)
}

/// An inert script over one original body. Checks take the caller's domain
/// separately from the script's proposed requirements and access layout.
pub struct ProofPlan<'a> {
    procedure: Procedure<'a>,
    roles: BTreeMap<BlockId, PointRole>,
}

// A successful split pins the block to flow: its proof obligations must
// never become premises, even through a later handle to the same block.
enum PointRole {
    Flow,
    Split,
    Cut,
}

impl<'a> ProofPlan<'a> {
    pub fn new(s: &mut Terms, body: &'a Body) -> Result<Self, Error> {
        let mut procedure = Procedure::new(s, &body.program)?;
        if let Some(key) = body.frozen {
            procedure.assume_environment(format!("frozen fetch window {key} (supplied IR only)"));
        }
        Ok(Self {
            procedure,
            roles: BTreeMap::new(),
        })
    }

    pub fn entry(&self) -> &State {
        self.procedure.entry()
    }
    pub fn exit(&self) -> &State {
        self.procedure.exit()
    }
    pub fn target(&self) -> MachineTarget {
        self.procedure.target()
    }

    /// Conjoin a requirement, not an assumption. The requested domain must imply it.
    pub fn requires(&mut self, s: &mut Terms, condition: Term) -> Result<&mut Self, Error> {
        expect(s, condition, Sort::Bool)?;
        self.procedure.requires = s.and2(self.procedure.requires, condition);
        Ok(self)
    }

    /// Opt out of termination proof. Does not change any already checked summary.
    pub fn partial(&mut self) -> &mut Self {
        self.procedure.termination = TerminationStatus::Partial;
        self
    }

    /// A deterministic initial expression of entry inputs. Omitted edge updates stutter.
    pub fn ghost(
        &mut self,
        s: &mut Terms,
        name: impl Into<String>,
        initial: Term,
    ) -> Result<&mut Self, Error> {
        self.procedure.ghost(s, name, initial)?;
        Ok(self)
    }

    /// Initialize a functional bit-vector map with a uniform default value.
    pub fn ghost_map(
        &mut self,
        s: &mut Terms,
        name: impl Into<String>,
        index_width: u32,
        default: Term,
    ) -> Result<&mut Self, Error> {
        if !(1..=64).contains(&index_width)
            || default.index() >= s.len()
            || !s.sort(default).is_bv()
        {
            return Err(Error::InvalidTerm);
        }
        let initial = s.const_array(index_width, default);
        self.ghost(s, name, initial)
    }

    /// Block-entry invariant and lexicographic measure; cuts must cover all cycles.
    pub fn cut(&mut self, s: &mut Terms, block: BlockId) -> Result<Point<'_>, Error> {
        let entry_ram = self.entry().ram();
        let role = self.roles.entry(block).or_insert(PointRole::Flow);
        if matches!(role, PointRole::Split) {
            return Err(Error::InvalidCut(block.0 as usize));
        }
        let inner = self.procedure.cut(s, block)?;
        *role = PointRole::Cut;
        Ok(Point {
            inner,
            block,
            role,
            entry_ram,
        })
    }

    /// Annotate a block without introducing an induction boundary. At a flow
    /// point, assertions are obligations, not hypotheses for subsequent steps.
    pub fn point(&mut self, s: &mut Terms, block: BlockId) -> Result<Point<'_>, Error> {
        Ok(Point {
            entry_ram: self.entry().ram(),
            inner: self.procedure.point(s, block)?,
            block,
            role: self.roles.entry(block).or_insert(PointRole::Flow),
        })
    }

    /// Bind one real call to an SDK theorem from this arena. Downstream hints
    /// name its postconditions with [`Universal::call_label`], even for repeated calls.
    pub fn call_summary(
        &mut self,
        site: BlockId,
        theorem: &SealedTheorem,
    ) -> Result<&mut Self, Error> {
        self.procedure.call(site, theorem.summary())?;
        Ok(self)
    }

    pub fn ensures(
        &mut self,
        label: impl Into<String>,
        predicate: Term,
    ) -> Result<&mut Self, Error> {
        let label = label.into();
        label_ok(&label)?;
        self.procedure.ensures.assert(label, predicate);
        Ok(self)
    }

    /// Add a bounded postcondition at every normal exit.
    pub fn for_all(&mut self, fact: Universal) -> Result<&mut Self, Error> {
        label_ok(fact.label())?;
        self.procedure.ensures.for_all(fact);
        Ok(self)
    }

    /// Require the original LE return token, context and post-RET SP. The kernel
    /// also checks slot/post-SP and home-space representability, not alignment,
    /// disjointness, read permissions or that the token is a linked continuation.
    pub fn ensure_stack_return(&mut self, s: &mut Terms) -> Result<&mut Self, Error> {
        self.procedure.ensure_stack_return(s)?;
        Ok(self)
    }

    /// Seal only after exact-domain induction. The edge budget counts all
    /// executed arms across segments, including reconverging paths.
    pub fn check(
        &self,
        s: &mut Solver,
        requested: Term,
        edge_budget: usize,
    ) -> Result<SealedTheorem, CheckError> {
        issuer::check(s.checker()?, requested, &self.procedure, edge_budget).map(SealedTheorem)
    }

    /// Also try the interpreter from the requested entry on failure. Display
    /// the error for the original VC and the independent replay, if any.
    pub fn check_with_replay(
        &self,
        s: &mut Solver,
        requested: Term,
        edge_budget: usize,
        replay_steps: usize,
    ) -> Result<SealedTheorem, CheckError> {
        issuer::check_with_replay(
            s.checker()?,
            requested,
            &self.procedure,
            edge_budget,
            replay_steps,
        )
        .map(SealedTheorem)
    }

    /// Reprove this live script and compare the entire canonical record.
    pub fn recheck(
        &self,
        s: &mut Solver,
        requested: Term,
        edge_budget: usize,
        bytes: &[u8],
    ) -> Result<SealedTheorem, CheckError> {
        issuer::recheck(bytes, s.checker()?, requested, &self.procedure, edge_budget)
            .map(SealedTheorem)
    }
}

/// Mutable annotations on a single block-entry template.
pub struct Point<'a> {
    inner: &'a mut proof::Point,
    block: BlockId,
    role: &'a mut PointRole,
    entry_ram: Term,
}

impl Point<'_> {
    pub fn state(&self) -> &State {
        self.inner.state()
    }

    pub fn assert(
        &mut self,
        label: impl Into<String>,
        predicate: Term,
    ) -> Result<&mut Self, Error> {
        let label = label.into();
        label_ok(&label)?;
        self.inner.clauses.assert(label, predicate);
        Ok(self)
    }

    pub fn for_all(&mut self, fact: Universal) -> Result<&mut Self, Error> {
        label_ok(fact.label())?;
        self.inner.clauses.for_all(fact);
        Ok(self)
    }

    /// Append most-significant-first natural-number rank components at a cut.
    pub fn decreases(&mut self, components: impl IntoIterator<Item = Unsigned>) -> &mut Self {
        self.inner.rank.extend(components);
        self
    }

    /// Parallel assignment over the pre-block state on outgoing arm `ordinal`
    /// (true = 0, false = 1). Assigning a slot twice on one arm is an error.
    pub fn update(
        &mut self,
        ordinal: usize,
        name: impl Into<String>,
        value: Term,
    ) -> Result<&mut Self, Error> {
        self.inner.update(ordinal, name, value)?;
        Ok(self)
    }

    /// Try a ground index under both range guards, like a native loop cursor.
    pub fn cursor(&mut self, index: Term) -> &mut Self {
        self.inner.cursor(index);
        self
    }

    /// Unlike a cursor hint, this demands a proof of both bounds for the
    /// named source fact on every outgoing edge.
    pub fn instantiate(&mut self, label: impl Into<String>, index: Term) -> &mut Self {
        self.inner.instantiate(label, index);
        self
    }
}
