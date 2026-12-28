use super::*;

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
    pub(super) fn mint(contract: ComparisonContract, proof: RelationalProofKind) -> Self {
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
    pub(super) fn mint(contract: ComparisonContract, premises: Vec<ComparisonPremise>, proof: RelationalProofKind) -> Self {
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
    binary_output_values: Option<Vec<ir_core::ast::Bits>>,
    spec_output_values: Option<Vec<ir_core::ast::Bits>>,
    replay: Option<Box<ir_sat::equiv::RamCounterexample>>,
}

impl ReplayedDifference {
    pub fn first(&self) -> &str { &self.first }
    pub fn faults(&self) -> &[Option<String>; 2] { &self.faults }
    pub fn scope(&self) -> &'static str { self.scope }
    pub fn binary_outputs(&self) -> Option<&str> { self.binary_outputs.as_deref() }
    pub fn spec_outputs(&self) -> Option<&str> { self.spec_outputs.as_deref() }
    /// Structured concrete outputs observed on the binary/left side when available.
    pub fn binary_output_values(&self) -> Option<&[ir_core::ast::Bits]> {
        self.binary_output_values.as_deref()
    }
    /// Structured concrete outputs observed on the spec/right side when available.
    pub fn spec_output_values(&self) -> Option<&[ir_core::ast::Bits]> {
        self.spec_output_values.as_deref()
    }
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

/// Execute a relational comparison for a frozen snapshot subject while keeping
/// [`compare_sealed`] and static comparison semantics completely unchanged.
pub(in crate::claim) fn compare_frozen_sealed<'a>(
    left: ComparisonBody<'a, '_>,
    right: ComparisonBody<'a, '_>,
    c: &mut Contract<'a>,
    limits: RamLimits,
    policy: SnapshotSidePolicy,
) -> Result<(RelationalVerdict, compare::CompareStats), String> {
    if let ComparisonBody::Machine(m) = right {
        if policy.default_mxcsr != m.mxcsr {
            return Err(
                "frozen snapshot and machine subject have mismatched default_mxcsr policies".into(),
            );
        }
        if policy.aligned_loads != m.aligned {
            return Err(
                "frozen snapshot and machine subject have mismatched aligned_loads policies".into(),
            );
        }
        if policy.is_x86 && policy.include_exceptions != !m.canonical_inputs {
            return Err(
                "frozen snapshot and machine subject have mismatched include_exceptions policies"
                    .into(),
            );
        }
    }
    c.canonical_48 = policy.is_x86 && !policy.include_exceptions;
    c.assume_default_mxcsr = policy.default_mxcsr;
    let (verdict, stats) =
        compare_measured_with_policy(left, right, c, limits, Some(policy))?;
    let sealed = match verdict {
        Verdict::Equivalent(proof) => {
            let mut receipt_premises = BTreeSet::new();
            let kind = unwrap_sat_proof(proof, &mut receipt_premises);
            let mut contract = ComparisonContract::from_sat_contract(
                left,
                right,
                c,
                policy.aligned_loads,
                receipt_premises,
            );
            contract.assume_default_mxcsr = policy.default_mxcsr;
            contract.aligned_loads = policy.aligned_loads;
            contract.canonical_48 = policy.is_x86 && !policy.include_exceptions;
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
                binary_output_values: None,
                spec_output_values: None,
                replay: Some(Box::new(replay)),
            })
        }
        Verdict::Unknown { kind, reason } => RelationalVerdict::Inconclusive(classify_blocker(kind, reason)),
    };
    Ok((sealed, stats))
}

/// Execute a relational comparison and return a sealed [`RelationalVerdict`].
pub fn compare_sealed<'a>(
    left: ComparisonBody<'a, '_>,
    right: ComparisonBody<'a, '_>,
    c: &mut Contract<'a>,
    limits: RamLimits,
) -> Result<(RelationalVerdict, compare::CompareStats), String> {
    let any_machine_mxcsr = left.assumes_default_mxcsr().unwrap_or(false)
        || right.assumes_default_mxcsr().unwrap_or(false);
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
                binary_output_values: None,
                spec_output_values: None,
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
    compare_spec_sealed_with_diagnostics(left, right, contract, r_plan, limits)
        .map(|(verdict, descs, _)| (verdict, descs))
}

/// Output of [`compare_spec_sealed_with_diagnostics`], separating the sealed
/// verdict from non-authoritative axiom descriptions and abstract assignments.
pub type SpecSealedOutcome = (RelationalVerdict, Vec<Value>, Option<BTreeMap<String, ir_core::ast::Bits>>);

/// Same as [`compare_spec_sealed`], additionally returning abstract countermodel
/// assignments as non-authoritative diagnostics for CLI rendering.
pub fn compare_spec_sealed_with_diagnostics(
    left: &AxiomSubject,
    right: &AxiomSubject,
    contract: &SpecContract,
    r_plan: Option<Arc<SiteAxiomPlan>>,
    limits: ExactLimits,
) -> Result<SpecSealedOutcome, String> {
    compare_spec_sealed_inner(left, right, contract, r_plan, limits, None, None)
}

pub(super) fn compare_spec_sealed_inner(
    left: &AxiomSubject,
    right: &AxiomSubject,
    contract: &SpecContract,
    r_plan: Option<Arc<SiteAxiomPlan>>,
    limits: ExactLimits,
    auth_left: Option<&AuthenticatedPlan>,
    auth_right: Option<&AuthenticatedPlan>,
) -> Result<SpecSealedOutcome, String> {
    left.check_peer(right, contract.site_axioms.is_some() || r_plan.is_some())?;
    if left.program.machine() == MachineKind::GbaAapcs && contract.binary_bus != ir_sat::spec::Bus::Gba {
        return Err("GBA pinned comparisons require the physical GBA bus".into());
    }
    if left.program.machine() == MachineKind::MipsO32N64 && contract.machine.is_none() {
        return Err("O32 pinned comparisons require a signed-pointer machine binding".into());
    }
    // Public prepared contracts can be edited or paired with another right subject.
    check_writable_code(left, right, contract)?;
    check_n64_region_aliases(left.program.machine(), contract)?;
    if left.mxcsr || right.mxcsr {
        let valid_mxcsr = matches!(
            contract.registers.get(&arch_common::registers::x86::MXCSR),
            Some(ir_sat::spec::WordInit::Fixed(bits))
                if bits.width() == Width::B32 && (bits.low_u64() & !0x603f) == 0x1f80
        );
        if !valid_mxcsr {
            return Err(
                "default-MXCSR comparison requires an explicit fixed 32-bit MXCSR matching MXCSR & !0x603f == 0x1f80".into(),
            );
        }
    }
    if contract.calls.is_some() {
        return Ok((
            RelationalVerdict::Inconclusive(CompareBlocker::Unsupported(
                "compare_spec_sealed does not accept unauthenticated contract.calls".into(),
            )),
            Vec::new(),
            None,
        ));
    }
    if contract.binary_bus != contract.spec_bus {
        return Ok((
            RelationalVerdict::Inconclusive(CompareBlocker::Unsupported(
                "compare_spec_sealed requires binary_bus == spec_bus".into(),
            )),
            Vec::new(),
            None,
        ));
    }
    if contract.binary_exit == ir_sat::spec::BinaryExit::MachineReturn {
        return Ok((
            RelationalVerdict::Inconclusive(CompareBlocker::Unsupported(
                "compare_spec_sealed does not support BinaryExit::MachineReturn in compare mode".into(),
            )),
            Vec::new(),
            None,
        ));
    }
    if !contract.loops.is_empty() || contract.requires.is_some() || contract.postcondition.is_some() {
        return Ok((
            RelationalVerdict::Inconclusive(CompareBlocker::Unsupported(
                "compare_spec_sealed does not support loops, requires, or postcondition".into(),
            )),
            Vec::new(),
            None,
        ));
    }
    if let Some(machine) = &contract.machine {
        let auth = left.program();
        let ret_meta_matches = match (machine.machine_body(), auth.machine_body()) {
            (Some(a), Some(b)) => a.ordinary_rets() == b.ordinary_rets(),
            (None, None) => true,
            _ => false,
        };
        if machine.machine() != auth.machine()
            || machine.entry() != auth.entry()
            || machine.boundary() != auth.boundary()
            || machine.lift_policy().default_mxcsr != left.mxcsr
            || machine.original().function() != auth.original().function()
            || !ret_meta_matches
        {
            return Ok((
                RelationalVerdict::Inconclusive(CompareBlocker::Unknown {
                    kind: "contract".into(),
                    reason: "contract.machine does not match authenticated left subject".into(),
                }),
                Vec::new(),
                None,
            ));
        }
    }
    let mut bound = BTreeSet::new();
    let mut all_descs = Vec::new();
    for (side, subject, plan, cached) in [
        ("left", left, contract.site_axioms.as_ref(), auth_left),
        ("right", right, r_plan.as_ref(), auth_right),
    ] {
        let Some(plan) = plan else { continue };
        if plan.sites.is_empty() {
            return Err(format!("{side} SiteAxiomPlan must bind at least one call site"));
        }
        // Skip re-authentication only when both the exact `Arc<SiteAxiomPlan>` pointer
        // and the full authenticated `AxiomSubject` identity match what
        // `prepare_pinned_comparison` already authenticated.
        let is_cached = cached.is_some_and(|c| {
            Arc::ptr_eq(&c.plan, plan) && c.subject == SubjectAuthKey::of(subject)
        });
        if !is_cached {
            authenticate_plan(subject.program(), plan, |entry| subject.relift(entry))?;
        }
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
                    None,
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
            Ok((verdict, all_descs, None))
        }
        AxiomVerdict::ReplayedCounterexample(cex) => Ok((
            RelationalVerdict::Divergent(ReplayedDifference {
                first: "replayed_counterexample".into(),
                faults: [None, None],
                scope: "original_body_replay",
                binary_outputs: Some(format!("{:?}", cex.binary_outputs)),
                spec_outputs: Some(format!("{:?}", cex.spec_outputs)),
                binary_output_values: Some(cex.binary_outputs.outputs),
                spec_output_values: Some(cex.spec_outputs.outputs),
                replay: None,
            }),
            all_descs,
            None,
        )),
        AxiomVerdict::AbstractCountermodel {
            reasons,
            assignments,
            dispatched_target,
        } => Ok((
            RelationalVerdict::Inconclusive(CompareBlocker::AbstractCountermodel {
                reasons: reasons.iter().map(|r| format!("{r:?}")).collect(),
                dispatched_target: dispatched_target.map(|t| t.pc),
            }),
            all_descs,
            Some(assignments),
        )),
    }
}
