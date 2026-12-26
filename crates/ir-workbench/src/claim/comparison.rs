use super::*;
use ir_sat::{
    compare::{self, Contract, Observe, Verdict},
    equiv::{RamExit, RamLimits},
    receipt::{Axiom, Program, RamPlan},
    spec::{
        Contract as SpecContract, ExactLimits, SiteAxiomPlan,
        axioms::{AxiomVerdict, compare_with_axioms},
    },
};

use ir_core::ast::{RegId, Width};
use ir_sat::receipt::PremiseId;
use std::collections::BTreeSet;

/// Subject provenance recorded in a [`ComparisonContract`].
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum SubjectScope {
    Ir,
    Machine,
    Originals,
    SpecAxiom,
}

/// Semantic assumption under which a [`ConditionalEquivalence`] holds.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ComparisonPremise {
    DefaultMxcsr,
    Canonical48,
    AlignedLoads,
    PrivateStack {
        sp: RegId,
        frame: u64,
        alignment: u64,
        residue: u64,
        single_canonical_half: bool,
    },
    ZeroExtend {
        reg: RegId,
        bits: u16,
    },
    SideOverlay {
        side: u8,
        sha1: String,
    },
    InitReg {
        reg: RegId,
        value: String,
    },
    PinnedRamSpan {
        base: u64,
        len: usize,
    },
    SpecConstraint(String),
    ReceiptPremise(PremiseId),
    SiteAxiom(PremiseId),
}

/// Exact contract metadata bound to a sealed relational comparison verdict.
/// [`RelationalVerdict::require_under`] checks full equality against this value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComparisonContract {
    pub subject_scope: [SubjectScope; 2],
    pub observe: Observe,
    pub canonical_48: bool,
    pub canonical_stack: bool,
    pub assume_default_mxcsr: bool,
    pub aligned_loads: bool,
    pub private_stack: Option<(RegId, u64, u64, u64)>,
    pub zero_extend: BTreeMap<RegId, u16>,
    pub entry_widths: BTreeMap<RegId, Width>,
    pub side_overlays: [Option<String>; 2],
    pub registers: BTreeSet<RegId>,
    pub init_regs: BTreeMap<RegId, String>,
    pub ram_spans: BTreeSet<(u64, usize)>,
    pub spec_constraints: BTreeSet<String>,
    pub spec_fingerprint: Option<String>,
    pub receipt_premises: BTreeSet<PremiseId>,
    pub site_axioms: BTreeSet<PremiseId>,
}

fn hash_side_overlay(side: &compare::Side<'_>) -> Option<String> {
    let spans = side.image.spans();
    if spans.is_empty() && side.table.is_none() {
        return None;
    }
    let mut buf = Vec::new();
    buf.extend_from_slice(b"custom-ir-side-overlay-v1\0");
    buf.extend_from_slice(&(spans.len() as u64).to_le_bytes());
    for &(base, bytes) in spans {
        buf.extend_from_slice(&base.to_le_bytes());
        buf.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        buf.extend_from_slice(bytes);
    }
    if let Some(table) = &side.table {
        buf.push(1);
        buf.extend_from_slice(&table.base.to_le_bytes());
        buf.extend_from_slice(&(table.bytes.len() as u64).to_le_bytes());
        buf.extend_from_slice(&table.bytes);
    } else {
        buf.push(0);
    }
    Some(super::format::digest_hex(&arch_common::image_sha1(&buf)))
}

fn subject_scope(body: ComparisonBody<'_, '_>) -> SubjectScope {
    match body {
        ComparisonBody::Ir(_) => SubjectScope::Ir,
        ComparisonBody::Machine(_) => SubjectScope::Machine,
        ComparisonBody::Originals(_) => SubjectScope::Originals,
    }
}

fn derive_spec_contract(
    left: &AxiomSubject,
    right: &AxiomSubject,
    contract: &SpecContract,
    r_plan: Option<&SiteAxiomPlan>,
    mut receipt_premises: BTreeSet<PremiseId>,
    site_axioms: BTreeSet<PremiseId>,
) -> ComparisonContract {
    let default_mxcsr_id = PremiseId::default_mxcsr();
    let assume_default_mxcsr = receipt_premises.remove(&default_mxcsr_id)
        || contract.machine.as_ref().is_some_and(|p| p.lift_policy().default_mxcsr);
    let mut init_regs = BTreeMap::new();
    for (&reg, init) in &contract.registers {
        match init {
            ir_sat::spec::WordInit::Full(_) => {}
            other => {
                init_regs.insert(reg, format!("{other:?}"));
            }
        }
    }
    let mut ram_spans = BTreeSet::new();
    let mut spec_constraints = BTreeSet::new();
    for region in &contract.regions {
        let len = region.bytes.len();
        let base = region.absolute_base().unwrap_or(0);
        match region.kind {
            ir_sat::spec::RegionKind::Ram => {
                ram_spans.insert((base, len));
            }
            ir_sat::spec::RegionKind::ObservedRam
            | ir_sat::spec::RegionKind::ReadOnly
            | ir_sat::spec::RegionKind::MmioWrite => {
                spec_constraints.insert(format!("region:{:?}:{base:#x}:{len}", region.kind));
            }
        }
    }
    let rule = contract.address_rule();
    spec_constraints.insert(format!("address_rule:{rule:?}"));
    if contract.binary_bus != ir_sat::spec::Bus::Flat || contract.spec_bus != ir_sat::spec::Bus::Flat {
        spec_constraints.insert(format!("bus:{:?}/{:?}", contract.binary_bus, contract.spec_bus));
    }
    if contract.requires.is_some() {
        spec_constraints.insert("requires".into());
    }
    if contract.postcondition.is_some() {
        spec_constraints.insert("postcondition".into());
    }
    if contract.symbolic_undefined_flags {
        spec_constraints.insert("symbolic_undefined_flags".into());
    }
    if !contract.loops.is_empty() {
        spec_constraints.insert(format!("loops:{}", contract.loops.len()));
    }
    if contract.calls.is_some() {
        spec_constraints.insert("contract_calls".into());
    }
    if !contract.outputs.is_empty() {
        spec_constraints.insert(format!("outputs:{}", contract.outputs.len()));
    }
    if !contract.preserved.is_empty() {
        spec_constraints.insert(format!("preserved:{}", contract.preserved.len()));
    }
    if contract.binary_exit != ir_sat::spec::BinaryExit::Return {
        spec_constraints.insert(format!("binary_exit:{:?}", contract.binary_exit));
    }
    if !contract.binary_args.is_empty() || !contract.spec_args.is_empty() {
        spec_constraints.insert(format!("args:{}/{}", contract.binary_args.len(), contract.spec_args.len()));
    }
    let mut fp_buf = Vec::new();
    fp_buf.extend_from_slice(b"custom-ir-spec-contract-v1\0");
    let fp_text = format!(
        "left={:?};right={:?};regs={:?};regions={:?};bargs={:?};sargs={:?};out={:?};pres={:?};exit={:?};bbus={:?};sbus={:?};rule={rule:?};loops={:?};req={:?};post={:?};calls={:?};undef_flags={};rplan={:?};machine={:?}",
        left.program().entry(),
        right.program().entry(),
        contract.registers,
        contract.regions,
        contract.binary_args,
        contract.spec_args,
        contract.outputs,
        contract.preserved,
        contract.binary_exit,
        contract.binary_bus,
        contract.spec_bus,
        contract.loops,
        contract.requires,
        contract.postcondition,
        contract.calls.as_ref().map(|c| c.premises().iter().collect::<Vec<_>>()),
        contract.symbolic_undefined_flags,
        r_plan.map(|p| p.sites.keys().collect::<Vec<_>>()),
        contract.machine.as_ref().map(|m| (m.machine(), m.entry(), m.boundary(), m.lift_policy())),
    );
    fp_buf.extend_from_slice(fp_text.as_bytes());
    let spec_fingerprint = Some(super::format::digest_hex(&arch_common::image_sha1(&fp_buf)));
    let observe = if contract.regions.iter().any(|r| r.kind == ir_sat::spec::RegionKind::Ram) {
        Observe::Ram
    } else if contract.regions.iter().any(|r| r.kind == ir_sat::spec::RegionKind::ObservedRam) {
        Observe::Events
    } else {
        Observe::Return
    };
    ComparisonContract {
        subject_scope: [SubjectScope::SpecAxiom, SubjectScope::SpecAxiom],
        observe,
        canonical_48: false,
        canonical_stack: false,
        assume_default_mxcsr,
        aligned_loads: false,
        private_stack: None,
        zero_extend: BTreeMap::new(),
        entry_widths: BTreeMap::new(),
        side_overlays: [None, None],
        registers: contract.registers.keys().copied().collect(),
        init_regs,
        ram_spans,
        spec_constraints,
        spec_fingerprint,
        receipt_premises,
        site_axioms,
    }
}

impl ComparisonContract {
    /// Contract with default return observation and zero extra assumptions for two machine subjects.
    pub fn closed(registers: BTreeSet<RegId>) -> Self {
        Self {
            subject_scope: [SubjectScope::Machine, SubjectScope::Machine],
            observe: Observe::Return,
            canonical_48: false,
            canonical_stack: false,
            assume_default_mxcsr: false,
            aligned_loads: false,
            private_stack: None,
            zero_extend: BTreeMap::new(),
            entry_widths: BTreeMap::new(),
            side_overlays: [None, None],
            registers,
            init_regs: BTreeMap::new(),
            ram_spans: BTreeSet::new(),
            spec_constraints: BTreeSet::new(),
            spec_fingerprint: None,
            receipt_premises: BTreeSet::new(),
            site_axioms: BTreeSet::new(),
        }
    }

    pub fn from_sat_contract(
        left: ComparisonBody<'_, '_>,
        right: ComparisonBody<'_, '_>,
        c: &Contract<'_>,
        aligned_loads: bool,
        mut receipt_premises: BTreeSet<PremiseId>,
    ) -> Self {
        let default_mxcsr_id = PremiseId::default_mxcsr();
        let removed_mxcsr = receipt_premises.remove(&default_mxcsr_id);
        let assume_default_mxcsr = c.assume_default_mxcsr || removed_mxcsr;
        let canonical_stack = c.private_stack.is_some() && c.canonical_stack;
        Self {
            subject_scope: [subject_scope(left), subject_scope(right)],
            observe: c.observe,
            canonical_48: c.canonical_48,
            canonical_stack,
            assume_default_mxcsr,
            aligned_loads,
            private_stack: c.private_stack.map(|p| (p.sp, p.frame, p.alignment, c.entry_stack_residue)),
            zero_extend: c.zero_extend.clone(),
            entry_widths: c.entry_widths.clone(),
            side_overlays: [hash_side_overlay(&c.sides[0]), hash_side_overlay(&c.sides[1])],
            registers: c.registers.clone(),
            init_regs: BTreeMap::new(),
            ram_spans: BTreeSet::new(),
            spec_constraints: BTreeSet::new(),
            spec_fingerprint: None,
            receipt_premises,
            site_axioms: BTreeSet::new(),
        }
    }

    /// Sorted, deduplicated semantic assumptions implied by this contract.
    pub fn premises(&self) -> Vec<ComparisonPremise> {
        let mut out = Vec::new();
        if self.assume_default_mxcsr {
            out.push(ComparisonPremise::DefaultMxcsr);
        }
        if self.canonical_48 {
            out.push(ComparisonPremise::Canonical48);
        }
        if self.aligned_loads {
            out.push(ComparisonPremise::AlignedLoads);
        }
        if let Some((sp, frame, alignment, residue)) = self.private_stack {
            out.push(ComparisonPremise::PrivateStack {
                sp,
                frame,
                alignment,
                residue,
                single_canonical_half: self.canonical_stack,
            });
        }
        for (&reg, &bits) in &self.zero_extend {
            out.push(ComparisonPremise::ZeroExtend { reg, bits });
        }
        for (idx, digest) in self.side_overlays.iter().enumerate() {
            if let Some(sha1) = digest
                && self.subject_scope[idx] == SubjectScope::Ir
            {
                out.push(ComparisonPremise::SideOverlay {
                    side: idx as u8,
                    sha1: sha1.clone(),
                });
            }
        }
        for (&reg, value) in &self.init_regs {
            out.push(ComparisonPremise::InitReg { reg, value: value.clone() });
        }
        for &(base, len) in &self.ram_spans {
            out.push(ComparisonPremise::PinnedRamSpan { base, len });
        }
        for constraint in &self.spec_constraints {
            out.push(ComparisonPremise::SpecConstraint(constraint.clone()));
        }
        for &id in &self.receipt_premises {
            out.push(ComparisonPremise::ReceiptPremise(id));
        }
        for &id in &self.site_axioms {
            out.push(ComparisonPremise::SiteAxiom(id));
        }
        out.sort();
        out.dedup();
        out
    }

    pub fn is_closed(&self) -> bool {
        self.premises().is_empty()
    }
}

/// Proof strategy that discharged a relational equivalence verdict.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RelationalProofKind {
    Complete,
    Specialized { residual_blocks: [Option<usize>; 2] },
    Lockstep { headers: [usize; 2], equalities: usize },
    PhasedLockstep { headers: [usize; 2], strides: [usize; 2], equalities: usize },
    AxiomCertificate(String),
}

/// Sealed proof token for unconditional behavioral equivalence (zero extra assumptions).
/// Cannot be constructed outside `ir_workbench::claim::comparison` or deserialized.
#[derive(Debug)]
pub struct ClosedEquivalence {
    contract: ComparisonContract,
    proof: RelationalProofKind,
}

impl ClosedEquivalence {
    fn mint(contract: ComparisonContract, proof: RelationalProofKind) -> Self {
        assert!(contract.is_closed(), "cannot mint ClosedEquivalence with non-empty premises");
        Self { contract, proof }
    }

    pub fn contract(&self) -> &ComparisonContract { &self.contract }
    pub fn proof(&self) -> &RelationalProofKind { &self.proof }
}

/// Sealed proof token for equivalence holding under non-empty explicit premises.
/// Cannot be constructed outside `ir_workbench::claim::comparison` or deserialized.
#[derive(Debug)]
pub struct ConditionalEquivalence {
    contract: ComparisonContract,
    premises: Vec<ComparisonPremise>,
    proof: RelationalProofKind,
}

impl ConditionalEquivalence {
    fn mint(contract: ComparisonContract, premises: Vec<ComparisonPremise>, proof: RelationalProofKind) -> Self {
        assert!(!premises.is_empty(), "ConditionalEquivalence requires at least one premise");
        assert_eq!(premises, contract.premises(), "ConditionalEquivalence premises must match contract");
        Self { contract, premises, proof }
    }

    pub fn contract(&self) -> &ComparisonContract { &self.contract }
    pub fn premises(&self) -> &[ComparisonPremise] { &self.premises }
    pub fn proof(&self) -> &RelationalProofKind { &self.proof }
}

/// Borrowed proof reference returned by [`RelationalVerdict::require_under`].
#[derive(Clone, Copy, Debug)]
pub enum EquivalenceRef<'a> {
    Closed(&'a ClosedEquivalence),
    Conditional(&'a ConditionalEquivalence),
}

impl<'a> EquivalenceRef<'a> {
    pub fn contract(self) -> &'a ComparisonContract {
        match self {
            Self::Closed(c) => c.contract(),
            Self::Conditional(c) => c.contract(),
        }
    }

    pub fn proof(self) -> &'a RelationalProofKind {
        match self {
            Self::Closed(c) => c.proof(),
            Self::Conditional(c) => c.proof(),
        }
    }

    pub fn premises(self) -> &'a [ComparisonPremise] {
        match self {
            Self::Closed(_) => &[],
            Self::Conditional(c) => c.premises(),
        }
    }
}

/// Replayed concrete difference between the two compared subjects.
#[derive(Debug)]
pub struct ReplayedDifference {
    first: String,
    faults: [Option<String>; 2],
    scope: &'static str,
    binary_outputs: Option<String>,
    spec_outputs: Option<String>,
    replay: Option<Box<ir_sat::equiv::RamCounterexample>>,
}

impl ReplayedDifference {
    pub fn first(&self) -> &str { &self.first }
    pub fn faults(&self) -> &[Option<String>; 2] { &self.faults }
    pub fn scope(&self) -> &'static str { self.scope }
    pub fn binary_outputs(&self) -> Option<&str> { self.binary_outputs.as_deref() }
    pub fn spec_outputs(&self) -> Option<&str> { self.spec_outputs.as_deref() }
    pub fn replay(&self) -> Option<&ir_sat::equiv::RamCounterexample> { self.replay.as_deref() }
}

/// Typed reason a relational comparison could neither prove nor concretely refute.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CompareBlocker {
    Unreplayed(String),
    AbstractCountermodel {
        reasons: Vec<String>,
        dispatched_target: Option<u64>,
    },
    Unsupported(String),
    BudgetExceeded(String),
    OpenControl(String),
    Unknown { kind: String, reason: String },
}

/// Error returned when a [`RelationalVerdict`] does not satisfy the caller's required proof contract.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CompareExpectationError {
    NotClosed { premises: Vec<ComparisonPremise> },
    ContractMismatch { expected: Box<ComparisonContract>, actual: Box<ComparisonContract> },
    Divergent { first: String },
    Inconclusive(CompareBlocker),
}

impl std::fmt::Display for CompareExpectationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotClosed { premises } => write!(f, "expected closed equivalence, got conditional proof ({} premise(s))", premises.len()),
            Self::ContractMismatch { .. } => f.write_str("equivalence contract differs from expected contract"),
            Self::Divergent { first } => write!(f, "comparison diverged at {first}"),
            Self::Inconclusive(blocker) => write!(f, "comparison inconclusive: {blocker:?}"),
        }
    }
}

impl std::error::Error for CompareExpectationError {}

/// Sealed verdict for relational behavioral comparisons.
#[must_use]
#[derive(Debug)]
pub enum RelationalVerdict {
    Equivalent(ClosedEquivalence),
    Conditional(ConditionalEquivalence),
    Divergent(ReplayedDifference),
    Inconclusive(CompareBlocker),
}

impl RelationalVerdict {
    pub fn exit_code(&self) -> u8 {
        match self {
            Self::Equivalent(_) | Self::Conditional(_) => 0,
            Self::Divergent(_) => 1,
            Self::Inconclusive(_) => 2,
        }
    }

    pub fn require_closed(&self) -> Result<&ClosedEquivalence, CompareExpectationError> {
        match self {
            Self::Equivalent(proof) => Ok(proof),
            Self::Conditional(proof) => Err(CompareExpectationError::NotClosed { premises: proof.premises().to_vec() }),
            Self::Divergent(diff) => Err(CompareExpectationError::Divergent { first: diff.first().to_owned() }),
            Self::Inconclusive(blocker) => Err(CompareExpectationError::Inconclusive(blocker.clone())),
        }
    }

    pub fn require_under<'a>(&'a self, expected: &ComparisonContract) -> Result<EquivalenceRef<'a>, CompareExpectationError> {
        match self {
            Self::Equivalent(proof) => {
                if proof.contract() == expected {
                    Ok(EquivalenceRef::Closed(proof))
                } else {
                    Err(CompareExpectationError::ContractMismatch {
                        expected: Box::new(expected.clone()),
                        actual: Box::new(proof.contract().clone()),
                    })
                }
            }
            Self::Conditional(proof) => {
                if proof.contract() == expected {
                    Ok(EquivalenceRef::Conditional(proof))
                } else {
                    Err(CompareExpectationError::ContractMismatch {
                        expected: Box::new(expected.clone()),
                        actual: Box::new(proof.contract().clone()),
                    })
                }
            }
            Self::Divergent(diff) => Err(CompareExpectationError::Divergent { first: diff.first().to_owned() }),
            Self::Inconclusive(blocker) => Err(CompareExpectationError::Inconclusive(blocker.clone())),
        }
    }
}

fn unwrap_sat_proof(proof: compare::Proof, premises: &mut std::collections::BTreeSet<PremiseId>) -> RelationalProofKind {
    match proof {
        compare::Proof::Conditional { premise, proof } => {
            premises.insert(premise);
            unwrap_sat_proof(*proof, premises)
        }
        compare::Proof::Complete => RelationalProofKind::Complete,
        compare::Proof::Specialized { residual_blocks } => RelationalProofKind::Specialized { residual_blocks },
        compare::Proof::Lockstep { headers, equalities } => RelationalProofKind::Lockstep { headers, equalities },
        compare::Proof::PhasedLockstep { headers, strides, equalities } => {
            RelationalProofKind::PhasedLockstep { headers, strides, equalities }
        }
    }
}

fn classify_blocker(kind: &'static str, reason: String) -> CompareBlocker {
    match kind {
        "open_cfg" => CompareBlocker::OpenControl(reason),
        "budget" | "limits" | "timeout" => CompareBlocker::BudgetExceeded(reason),
        "unsupported" => CompareBlocker::Unsupported(reason),
        "replay" | "unreplayed" => CompareBlocker::Unreplayed(reason),
        _ => CompareBlocker::Unknown { kind: kind.to_owned(), reason },
    }
}

/// Execute a relational comparison and return a sealed [`RelationalVerdict`].
pub fn compare_sealed<'a>(
    left: ComparisonBody<'a, '_>,
    right: ComparisonBody<'a, '_>,
    c: &mut Contract<'a>,
    limits: RamLimits,
) -> Result<(RelationalVerdict, compare::CompareStats), String> {
    let any_machine_mxcsr = matches!(left, ComparisonBody::Machine(s) if s.mxcsr)
        || matches!(right, ComparisonBody::Machine(s) if s.mxcsr);
    let aligned_loads = matches!(left, ComparisonBody::Machine(s) if s.aligned)
        || matches!(right, ComparisonBody::Machine(s) if s.aligned);
    if c.assume_default_mxcsr && !any_machine_mxcsr {
        return Err("assume_default_mxcsr requires a machine subject lifted with default MXCSR".into());
    }
    let (verdict, stats) = compare_measured(left, right, c, limits)?;
    let sealed = match verdict {
        Verdict::Equivalent(proof) => {
            let mut receipt_premises = BTreeSet::new();
            let kind = unwrap_sat_proof(proof, &mut receipt_premises);
            let contract = ComparisonContract::from_sat_contract(left, right, c, aligned_loads, receipt_premises);
            let premises = contract.premises();
            if premises.is_empty() {
                RelationalVerdict::Equivalent(ClosedEquivalence::mint(contract, kind))
            } else {
                RelationalVerdict::Conditional(ConditionalEquivalence::mint(contract, premises, kind))
            }
        }
        Verdict::Divergent(div) => {
            let compare::Divergence { first, faults, replay } = *div;
            RelationalVerdict::Divergent(ReplayedDifference {
                first,
                faults: faults.map(|f| f.map(|fault| format!("{fault:?}"))),
                scope: "relational_replay",
                binary_outputs: None,
                spec_outputs: None,
                replay: Some(Box::new(replay)),
            })
        }
        Verdict::Unknown { kind, reason } => RelationalVerdict::Inconclusive(classify_blocker(kind, reason)),
    };
    Ok((sealed, stats))
}

/// Execute a pinned-RAM or axiom-backed comparison and return a sealed [`RelationalVerdict`].
///
/// The verdict's [`ComparisonContract`] is derived strictly from `contract`, the
/// authenticated `left`/`right` subjects, `r_plan`, and the proved premise set —
/// callers never supply the contract metadata that gets sealed into the token.
pub fn compare_spec_sealed(
    left: &AxiomSubject,
    right: &AxiomSubject,
    contract: &SpecContract,
    r_plan: Option<Arc<SiteAxiomPlan>>,
    limits: ExactLimits,
) -> Result<(RelationalVerdict, Vec<Value>), String> {
    if let Some(machine) = &contract.machine {
        let auth = left.program();
        if machine.machine() != auth.machine()
            || machine.entry() != auth.entry()
            || machine.boundary() != auth.boundary()
            || machine.original().function() != auth.original().function()
        {
            return Ok((
                RelationalVerdict::Inconclusive(CompareBlocker::Unknown {
                    kind: "contract".into(),
                    reason: "contract.machine does not match authenticated left subject".into(),
                }),
                Vec::new(),
            ));
        }
    }
    let mut bound = BTreeSet::new();
    let mut all_descs = Vec::new();
    for (side, subject, plan) in [("left", left, contract.site_axioms.as_deref()), ("right", right, r_plan.as_deref())] {
        let Some(plan) = plan else { continue };
        authenticate_plan(subject.program(), plan, |entry| subject.relift(entry))?;
        describe_plan(plan, side, &mut all_descs)?;
        bound.extend(plan.sites.values().map(|site| site.premise()));
    }
    let expected_non_axiom = contract.proof_premises();
    let r_plan_saved = r_plan.clone();
    match compare_with_axioms(
        left.program().original().function(),
        right.program().original().function(),
        contract,
        r_plan,
        limits,
    )? {
        AxiomVerdict::ProvedConditional { certificate, premises } => {
            let mut expected_all = expected_non_axiom.clone();
            expected_all.extend(&bound);
            if expected_all != premises {
                return Ok((
                    RelationalVerdict::Inconclusive(CompareBlocker::Unknown {
                        kind: "premises".into(),
                        reason: "proof premises differ from authenticated site axioms and contract premises".into(),
                    }),
                    all_descs,
                ));
            }
            let derived = derive_spec_contract(
                left,
                right,
                contract,
                r_plan_saved.as_deref(),
                expected_non_axiom,
                bound,
            );
            let derived_premises = derived.premises();
            let kind = RelationalProofKind::AxiomCertificate(format!("{certificate:?}"));
            let verdict = if derived_premises.is_empty() {
                RelationalVerdict::Equivalent(ClosedEquivalence::mint(derived, kind))
            } else {
                RelationalVerdict::Conditional(ConditionalEquivalence::mint(derived, derived_premises, kind))
            };
            Ok((verdict, all_descs))
        }
        AxiomVerdict::ReplayedCounterexample(cex) => Ok((
            RelationalVerdict::Divergent(ReplayedDifference {
                first: "replayed_counterexample".into(),
                faults: [None, None],
                scope: "original_body_replay",
                binary_outputs: Some(format!("{:?}", cex.binary_outputs)),
                spec_outputs: Some(format!("{:?}", cex.spec_outputs)),
                replay: None,
            }),
            all_descs,
        )),
        AxiomVerdict::AbstractCountermodel { reasons, dispatched_target, .. } => Ok((
            RelationalVerdict::Inconclusive(CompareBlocker::AbstractCountermodel {
                reasons: reasons.iter().map(|r| format!("{r:?}")).collect(),
                dispatched_target: dispatched_target.map(|t| t.pc),
            }),
            all_descs,
        )),
    }
}

/// Derived before rendering. Detached JSON is never an input to comparison.
pub struct PropertySummary {
    outcome: Outcome,
    reach: SiteReachability,
    bounds: Option<(AbsVal, bool)>,
}
impl CheckResult {
    pub fn summary(&self) -> PropertySummary {
        PropertySummary {
            outcome: self.outcome(),
            reach: self.reachability().status(),
            bounds: self.bounds,
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
pub enum CompareVerdict {
    Equivalent,
    Agreement,
    Divergent,
    DifferentBounds,
    DifferentOuterBounds,
    BothFailed,
    LeftFailed,
    RightFailed,
    Unknown,
}

impl CompareVerdict {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Equivalent => "Equivalent",
            Self::Agreement => "Agreement",
            Self::Divergent => "Divergent",
            Self::DifferentBounds => "DifferentBounds",
            Self::DifferentOuterBounds => "DifferentOuterBounds",
            Self::BothFailed => "BothFailed",
            Self::LeftFailed => "LeftFailed",
            Self::RightFailed => "RightFailed",
            Self::Unknown => "Unknown",
        }
    }

    pub const fn exit_code(self) -> u8 {
        match self {
            Self::Equivalent | Self::Agreement => 0,
            Self::Unknown => 2,
            Self::Divergent
            | Self::DifferentBounds
            | Self::DifferentOuterBounds
            | Self::BothFailed
            | Self::LeftFailed
            | Self::RightFailed => 1,
        }
    }
}

/// Typed comparison result carrying its verdict separately from rendered JSON.
pub struct Comparison {
    pub verdict: CompareVerdict,
    pub report: Value,
}

impl Comparison {
    pub fn new(verdict: CompareVerdict, report: Value) -> Self {
        Self { verdict, report }
    }
}

fn unknown_comparison(kind: &str, reason: &str) -> Comparison {
    Comparison::new(CompareVerdict::Unknown, unknown(kind, reason))
}

fn unknown(kind: &str, reason: &str) -> Value {
    json!({"verdict":"Unknown","blocker":{"kind":kind,"reason":reason}})
}
pub fn compare_properties(kind: CheckKind, l: Option<&PropertySummary>, r: Option<&PropertySummary>) -> Comparison {
    let status = |side: &PropertySummary| match side.outcome {
        Outcome::Holds => Some(true),
        Outcome::Refuted => Some(false),
        Outcome::Unknown => None,
    };
    let (Some(a), Some(b)) = (l, r) else {
        return unknown_comparison("property", "at least one independent check was inconclusive");
    };
    match (status(a), status(b)) {
        (Some(_), Some(_))
            if !matches!(kind, CheckKind::Reach)
                && (a.reach != SiteReachability::Witnessed || b.reach != SiteReachability::Witnessed) =>
        {
            unknown_comparison("reachability", "both observation sites require concrete witnesses")
        }
        (Some(true), Some(true))
            if matches!(kind, CheckKind::Bounds) && a.bounds.map(|x| x.0) != b.bounds.map(|x| x.0) =>
        {
            if [a, b].iter().all(|row| row.bounds.is_some_and(|(_, exact)| exact)) {
                Comparison::new(CompareVerdict::DifferentBounds, json!({"verdict":"DifferentBounds"}))
            } else {
                Comparison::new(
                    CompareVerdict::DifferentOuterBounds,
                    json!({"verdict":"DifferentOuterBounds","note":"Unequal outer enclosures do not establish different reachable ranges."}),
                )
            }
        }
        (Some(true), Some(true)) => Comparison::new(CompareVerdict::Agreement, json!({"verdict":"Agreement"})),
        (Some(false), Some(false)) => Comparison::new(CompareVerdict::BothFailed, json!({"verdict":"BothFailed"})),
        (Some(false), Some(true)) => Comparison::new(CompareVerdict::LeftFailed, json!({"verdict":"LeftFailed"})),
        (Some(true), Some(false)) => Comparison::new(CompareVerdict::RightFailed, json!({"verdict":"RightFailed"})),
        _ => unknown_comparison("property", "at least one independent check was inconclusive"),
    }
}

/// RAM originals are relifted and preflighted as a unit. The RAM comparator
/// additionally checks SP and return-token recovery along feasible paths.
pub struct Originals(pub(super) RamPlan);
impl Originals {
    pub fn plan(&self) -> &RamPlan {
        &self.0
    }
}
#[derive(Clone, Copy)]
pub enum ComparisonBody<'a, 'i> {
    Ir(&'a Function),
    Machine(&'a MachineSubject<'i>),
    Originals(&'a Originals),
}
impl<'a> ComparisonBody<'a, '_> {
    fn calls(self) -> Option<&'a RamPlan> {
        if let Self::Originals(plan) = self {
            Some(&plan.0)
        } else {
            None
        }
    }
    pub fn function(self) -> &'a Function {
        match self {
            Self::Ir(f) => f,
            Self::Machine(s) => s.prepared.function(),
            Self::Originals(plan) => plan.0.original(),
        }
    }

    /// Runtime diagnostics follow the same machine-control checks as `compare`.
    /// They are not evidence and never affect the claim decision.
    pub fn compare_with_stats(
        self, right: ComparisonBody<'a, '_>, c: &mut Contract<'a>, limits: RamLimits,
    ) -> Result<(Verdict, compare::CompareStats), String> {
        compare_measured(self, right, c, limits)
    }
}

pub fn compare<'a>(
    left: ComparisonBody<'a, '_>,
    right: ComparisonBody<'a, '_>,
    c: &mut Contract<'a>,
    limits: RamLimits,
) -> Result<Verdict, String> {
    compare_measured(left, right, c, limits).map(|(verdict, _)| verdict)
}

fn compare_measured<'a>(
    left: ComparisonBody<'a, '_>, right: ComparisonBody<'a, '_>, c: &mut Contract<'a>, limits: RamLimits,
) -> Result<(Verdict, compare::CompareStats), String> {
    let calls = [left.calls(), right.calls()];
    let specialized = |body: ComparisonBody<'_, '_>| matches!(body, ComparisonBody::Machine(s) if s.canonical_inputs);
    // Both sides constrain one domain. A specialized peer could exclude
    // an exception encoded in the bound original even on canonical inputs.
    if (!c.canonical_48 || calls.iter().any(Option::is_some)) && (specialized(left) || specialized(right)) {
        let reason = if c.canonical_48 {
            "comparison with bound originals requires retained address guards on both sides"
        } else {
            "exception-inclusive comparison requires retained address guards"
        };
        return Ok((Verdict::Unknown { kind: "contract", reason: reason.into() }, compare::CompareStats::default()));
    }
    c.calls = calls;
    c.assume_default_mxcsr = matches!(left, ComparisonBody::Machine(s) if s.mxcsr)
        || matches!(right, ComparisonBody::Machine(s) if s.mxcsr);
    let (verdict, mut stats) = compare::compare_with_stats(left.function(), right.function(), c, limits);
    let blocker = |index: usize, side: ComparisonBody<'_, '_>| -> Result<Option<String>, String> {
        let reason = match side {
            ComparisonBody::Ir(_) => return Ok(None),
            ComparisonBody::Originals(plan) => {
                let Err(why) = plan.0.check_control() else { return Ok(None) };
                why.to_string()
            }
            ComparisonBody::Machine(s) => {
                let control = assess_control(s);
                if matches!(verdict, Verdict::Equivalent(_)) {
                    let stmt = BoundStatement::bind(
                        Subject::Machine(s), format!("paired {:?} {:?}", c.observe, c.registers),
                        vec![], Property::Equivalent, &[],
                    );
                    let decision = decide(stmt, "paired_projection", json!({}),
                        Evidence::Universal(Property::Equivalent), &control)?;
                    if matches!(decision, Decision::Machine(_))
                        || matches!(&decision, Decision::Conditional(cond) if cond.premises().all(|p| matches!(p, Premise::DefaultMxcsr)))
                    {
                        return Ok(None);
                    }
                } else if control.issue().is_none() {
                    return Ok(None);
                }
                control.issue().map_or_else(|| "conditional control".into(), |issue| issue.to_string())
            }
        };
        if let Verdict::Divergent(w) = &verdict {
            let runs = [&w.replay.left, &w.replay.right];
            let (run, other) = (runs[index], runs[1 - index]);
            // An unmatched event is evidence only on the side that actually
            // produced it. The shorter trace must have a certified end.
            if c.observe != Observe::Return && run.events.iter().enumerate().any(|(i, event)| {
                other.events.get(i) != Some(event) || run.host_state.get(&i) != other.host_state.get(&i)
            }) {
                return Ok(None);
            }
            if matches!(run.exit, RamExit::Fault | RamExit::Trap(_)) {
                return Ok(None);
            }
            if let ComparisonBody::Machine(s) = side
                && let Some(Site::Term(block)) = w.replay.exit_sites[index]
                && s.return_frame().is_ok_and(|f| machine_return(f, block))
            {
                return Ok(None);
            }
        }
        Ok(Some(reason))
    };
    let blocked = match blocker(0, left)? {
        Some(reason) => Some(reason),
        None => blocker(1, right)?,
    };
    if let Some(reason) = blocked {
        stats.projection_telemetry.discard_decisions();
        return Ok((Verdict::Unknown { kind: "open_cfg", reason }, stats));
    }
    Ok((verdict, stats))
}

/// Only a fresh lift from an admitted ELF can carry machine scope. Supplied
/// IR may use the SAT comparator directly, never this machine proof boundary.
/// ```compile_fail
/// use ir_workbench::claim::AxiomSubject;
/// fn forge(p: ir_sat::receipt::Program) -> AxiomSubject { p.into() }
/// ```
pub struct AxiomSubject {
    image: AdmittedImage,
    raw: Vec<u8>,
    program: Program,
}
impl AxiomSubject {
    pub fn elf(image: AdmittedImage, raw: Vec<u8>, entry: Address) -> Result<Self, String> {
        let ImageBytes::Elf(elf) = image.bytes() else { return Err("expected ELF image".into()) };
        if ir_image::hex_digest(arch_common::image_sha1(&raw)) != image.digest() {
            return Err("axiom image bytes differ from admitted image".into());
        }
        let program = receipts::x86_program(elf, &raw, entry, false, 4096).map_err(|why| why.to_string())?;
        Ok(Self { image, raw, program })
    }
    pub fn program(&self) -> &Program { &self.program }
    fn relift(&self, entry: Address) -> Result<Program, String> {
        let ImageBytes::Elf(elf) = self.image.bytes() else { return Err("expected ELF image".into()) };
        receipts::x86_program(elf, &self.raw, entry, false, 4096).map_err(|why| why.to_string())
    }
}

fn authenticate_plan(
    root: &Program,
    plan: &SiteAxiomPlan,
    mut relift: impl FnMut(Address) -> Result<Program, String>,
) -> Result<(), String> {
    let mut children = BTreeMap::new();
    for (&entry, supplied) in &plan.callee_bodies {
        let program = relift(entry)?;
        if entry != program.entry() || supplied.as_ref() != program.original().function() {
            return Err(format!("replay callee {entry:?} differs from admitted image"));
        }
        children.insert(entry, program);
    }
    let program = |owner| match owner {
        None => Ok(root),
        Some(entry) => children.get(&entry).ok_or("missing admitted callee owner"),
    };
    for (&(owner, block), &(resume, boundary)) in &plan.call_resumes {
        let caller = program(owner)?;
        if caller.boundary() != Some(boundary)
            || caller.machine_body().and_then(|b| b.calls.get(&block)).is_none_or(|call| call.resume() != resume)
        {
            return Err("replay return evidence differs from admitted call".into());
        }
    }
    for (&(owner, block), site) in &plan.sites {
        plan.check_machine_site(program(owner)?, owner, block)?;
        if let ir_sat::spec::SiteAxiom::ConditionalDispatch { targets, .. } = site {
            for (target, supplied) in targets {
                if plan.callee_bodies.get(target) != Some(supplied) {
                    return Err(format!("dispatch target {target:?} differs from authenticated replay body"));
                }
            }
        }
    }
    Ok(())
}

fn describe_plan(plan: &SiteAxiomPlan, side: &str, out: &mut Vec<Value>) -> Result<(), String> {
    let coord = |a: Address| json!({"context": a.context.0, "addr": format!("{:#x}", a.pc)});
    for (&(owner, _), site) in &plan.sites {
        let premise = site.premise();
        let (id, mut desc) = match &plan.premises[&premise] {
            Axiom::Pure(p) => (p.id, json!({"kind":"pure",
                "args":p.arguments.iter().map(|w| w.bits()).collect::<Vec<_>>(),
                "results":p.results.iter().map(|w| w.bits()).collect::<Vec<_>>()})),
            Axiom::Entropy(e) => (e.id, json!({"kind":"entropy", "width":e.width.bits(),
                "coupling":e.coupling,"status":e.status})),
            Axiom::ConditionalDispatch(d) => (d.id, json!({"kind":"conditional_dispatch",
                "targets":d.targets.iter().copied().map(coord).collect::<Vec<_>>()})),
            Axiom::External(_) => return Err("unsupported external call".into()),
        };
        desc["symbol_id"] = json!(super::format::digest_hex(id.key().bytes()));
        desc["premise_id"] = json!(super::format::digest_hex(premise.key().bytes()));
        desc["side"] = json!(side);
        desc["owner"] = json!(owner.map(coord));
        desc["site"] = coord(site.site());
        out.push(desc);
    }
    Ok(())
}

pub fn compare_axioms(
    left: &AxiomSubject,
    right: &AxiomSubject,
    contract: &SpecContract,
    r_plan: Option<Arc<SiteAxiomPlan>>,
    limits: ExactLimits,
) -> Result<Comparison, String> {
    let mut bound = std::collections::BTreeSet::new();
    let mut all_descs = Vec::new();
    for (side, subject, plan) in [("left", left, contract.site_axioms.as_deref()), ("right", right, r_plan.as_deref())] {
        let Some(plan) = plan else { continue };
        authenticate_plan(subject.program(), plan, |entry| subject.relift(entry))?;
        describe_plan(plan, side, &mut all_descs)?;
        bound.extend(plan.sites.values().map(|site| site.premise()));
    }
    if bound.is_empty() {
        return Ok(unknown_comparison("premises", "conditional comparison requires a bound call premise"));
    }
    match compare_with_axioms(
        left.program().original().function(),
        right.program().original().function(),
        contract,
        r_plan,
        limits,
    )? {
        AxiomVerdict::ProvedConditional { certificate, premises } => {
            if bound != premises {
                return Ok(unknown_comparison("premises", "proof premises differ from bound calls"));
            }
            let premise_ids: Vec<String> = premises
                .iter()
                .map(|p| super::format::digest_hex(p.key().bytes()))
                .collect();
            Ok(Comparison::new(
                CompareVerdict::Equivalent,
                json!({
                    "verdict": "Equivalent",
                    "trust": "Conditional", "status":"conditional", "scope":"machine",
                    "premises": "Conditional",
                    "premise_ids": premise_ids,
                    "axioms": all_descs,
                    "certificate": format!("{certificate:?}"),
                }),
            ))
        }
        AxiomVerdict::ReplayedCounterexample(cex) => Ok(Comparison::new(
            CompareVerdict::Divergent,
            json!({
                "verdict": "Divergent", "status":"witnessed", "scope":"original_body_replay",
                "witness_provenance": "ReplayedOriginalBodies",
                "failure_kind": "ReplayedCounterexample",
                "binary_outputs": format!("{:?}", cex.binary_outputs),
                "spec_outputs": format!("{:?}", cex.spec_outputs),
                "axioms": all_descs,
            }),
        )),
        AxiomVerdict::AbstractCountermodel {
            reasons,
            assignments,
            dispatched_target,
        } => Ok(Comparison::new(
            CompareVerdict::Unknown,
            json!({
                "verdict": "Unknown", "status":"unknown", "scope":"machine",
                "witness_provenance": "Abstract",
                "failure_kind": "AbstractCountermodel",
                "reasons": reasons.iter().map(|r| format!("{r:?}")).collect::<Vec<_>>(),
                "assignments": assignments.into_iter().map(|(k, v)| {
                    let text = match v.as_biguint() {
                        Some(u) => format!("0x{u:x}"),
                        None => format!("{:#x}", v.low_u64()),
                    };
                    (k, json!(text))
                }).collect::<serde_json::Map<_, _>>(),
                "dispatched_target": dispatched_target.map(|t| format!("{:#x}", t.pc)),
                "axioms": all_descs,
            }),
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_sat::{receipt::{MachineKind, PremiseId, PureSymbol, SymbolId}, spec::SiteAxiom};

    #[test]
    fn replay_checks_each_body_owner_resume_and_abi() -> Result<(), String> {
        let at = |pc| Address { context: ContextId(0), pc };
        let abi = &arch_common::abi::SYSV;
        let lift = |entry: Address| Program::linked(
            MachineKind::X86SysVElf64, abi, &ir_image::elf::analysis_lifter(false),
            entry.pc, &[0xe8, 0xfb, 0x0f, 0, 0, 0xc3], entry, &[entry, at(entry.pc + 5)],
        );
        let root = lift(at(0x1000))?;
        let child = lift(at(0x2000))?;
        let ax = Axiom::Pure(PureSymbol { id: SymbolId::new(1, 2), arguments: Box::new([]),
            results: Box::new([ir_core::ast::Width::B64]) });
        let premise = PremiseId::declaration(&ax);
        let mut plan = SiteAxiomPlan::default();
        plan.premises.insert(premise, ax);
        plan.callee_bodies.insert(child.entry(), Arc::new(child.original().function().clone()));
        for (owner, program) in [(None, &root), (Some(child.entry()), &child)] {
            let (&block, call) = program.machine_body().expect("machine").calls.first_key_value().expect("call");
            plan.call_resumes.insert((owner, block), (call.resume(), program.boundary().expect("boundary")));
            plan.sites.insert((owner, block), SiteAxiom::Pure {
                premise, site: call.source(), arg_regs: Box::new([]), result_regs: Box::new([abi.results[0]]),
                preserved: abi.callee_saved.into(), stack_pointer: Some(abi.stack_pointer),
                stack_adjust: i64::from(abi.call_return_stack_adjust),
            });
        }
        let check = |plan: &SiteAxiomPlan| authenticate_plan(&root, plan, lift);
        check(&plan)?;
        let mut forged = plan.clone();
        forged.callee_bodies.insert(child.entry(), Arc::new(root.original().function().clone()));
        assert!(check(&forged).is_err());
        let key = *plan.sites.last_key_value().expect("nested").0;
        let mut forged = plan.clone();
        forged.call_resumes.get_mut(&key).expect("resume").0.pc += 1;
        assert!(check(&forged).is_err());
        forged.call_resumes.remove(&key);
        assert!(check(&forged).is_err());
        for mutation in 0..4 {
            let mut forged = plan.clone();
            let SiteAxiom::Pure { site, result_regs, preserved, stack_adjust, .. } =
                forged.sites.get_mut(&key).expect("site") else { unreachable!() };
            match mutation {
                0 => site.pc += 1,
                1 => result_regs[0] = abi.stack_pointer,
                2 => *preserved = Box::new([]),
                _ => *stack_adjust = 0,
            }
            assert!(check(&forged).is_err());
        }
        Ok(())
    }

    #[test]
    fn sealed_contract_checks_closed_vs_conditional_and_exact_equality() {
        let regs = std::collections::BTreeSet::from([arch_common::registers::x86::RSP]);
        let closed_c = ComparisonContract::closed(regs.clone());
        assert!(closed_c.is_closed());
        let closed_tok = ClosedEquivalence::mint(closed_c.clone(), RelationalProofKind::Complete);
        let closed_v = RelationalVerdict::Equivalent(closed_tok);
        assert!(closed_v.require_closed().is_ok());
        assert!(closed_v.require_under(&closed_c).is_ok());

        let mut mxcsr_c = closed_c.clone();
        mxcsr_c.assume_default_mxcsr = true;
        assert!(!mxcsr_c.is_closed());
        assert_eq!(closed_v.require_under(&mxcsr_c).unwrap_err(), CompareExpectationError::ContractMismatch {
            expected: Box::new(mxcsr_c.clone()),
            actual: Box::new(closed_c.clone()),
        });

        let cond_tok = ConditionalEquivalence::mint(mxcsr_c.clone(), mxcsr_c.premises(), RelationalProofKind::Complete);
        let cond_v = RelationalVerdict::Conditional(cond_tok);
        assert!(matches!(cond_v.require_closed(), Err(CompareExpectationError::NotClosed { .. })));
        assert!(cond_v.require_under(&mxcsr_c).is_ok());
        assert!(matches!(cond_v.require_under(&closed_c), Err(CompareExpectationError::ContractMismatch { .. })));

        let mut aligned_c = closed_c.clone();
        aligned_c.aligned_loads = true;
        assert!(!aligned_c.is_closed());
        assert_eq!(aligned_c.premises(), vec![ComparisonPremise::AlignedLoads]);

        let mut dedup_mxcsr = closed_c.clone();
        dedup_mxcsr.assume_default_mxcsr = true;
        dedup_mxcsr.receipt_premises.insert(PremiseId::default_mxcsr());
        let mut fake_sat = Contract::default();
        fake_sat.registers = regs;
        fake_sat.assume_default_mxcsr = true;
        let ir = ir_core::text::parse("fn @id() -> () { entry: ret }").expect("ir");
        let mem = ir_passes::ReadOnlyImage::new(&[]).expect("mem");
        let subj = IrSubject::new(ir, None, &mem, false).expect("subj");
        let normalized = ComparisonContract::from_sat_contract(
            ComparisonBody::Ir(&subj.body.prepared.function()),
            ComparisonBody::Ir(&subj.body.prepared.function()),
            &fake_sat,
            false,
            BTreeSet::from([PremiseId::default_mxcsr()]),
        );
        assert_eq!(normalized.premises(), vec![ComparisonPremise::DefaultMxcsr]);

        // Unconstrained `canonical_stack` without `private_stack` is normalized away.
        fake_sat.assume_default_mxcsr = false;
        fake_sat.canonical_stack = true;
        let no_stack = ComparisonContract::from_sat_contract(
            ComparisonBody::Ir(&subj.body.prepared.function()),
            ComparisonBody::Ir(&subj.body.prepared.function()),
            &fake_sat,
            false,
            BTreeSet::new(),
        );
        assert!(!no_stack.canonical_stack && no_stack.is_closed());
    }
}
