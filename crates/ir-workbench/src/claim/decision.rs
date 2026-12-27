use super::*;

#[derive(Clone)]
pub(super) struct SubjectOwner(Arc<()>);
impl SubjectOwner {
    pub fn new(prepared: &PreparedFunction<'_, '_>) -> Self {
        Self(Arc::clone(prepared.owner()))
    }
    fn same(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

/// The observation and its domain are part of the proof, not annotations
/// supplied later by the consumer of a report.
pub struct BoundStatement {
    owner: SubjectOwner,
    query: String,
    sites: Vec<Site>,
    observation: Property,
    assumptions: Domain,
}
/// Whether architectural canonical-address / control-target exception guards
/// were retained during lifting of this subject.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum AddressGuardPolicy {
    /// Target architecture or standalone IR does not use x86-64 canonical-address guards.
    NotApplicable,
    /// Lossless lifting retained architectural canonical-address guards (including receipt-forced lifting).
    Retained,
    /// Specialized x86-64 analysis lift omitted guards assuming canonical memory and control targets.
    AssumeCanonicalMemoryAndControlTargets,
}

#[derive(Clone, Debug)]
pub struct Domain {
    pub ordinary_ram: bool,
    pub private_stack: bool,
    pub aligned_loads: bool,
    pub default_mxcsr: bool,
    pub address_guard_policy: AddressGuardPolicy,
    pub premises: Vec<Premise>,
}
impl BoundStatement {
    pub fn query(&self) -> &str {
        &self.query
    }
    pub fn sites(&self) -> &[Site] {
        &self.sites
    }
    pub fn observation(&self) -> Property {
        self.observation
    }
    pub fn assumptions(&self) -> &Domain {
        &self.assumptions
    }
    pub(super) fn bind(
        subject: Subject<'_, '_>,
        query: String,
        sites: Vec<Site>,
        observation: Property,
        ranges: &[(RegId, AbsVal)],
    ) -> Self {
        let mut premises = subject.machine().map(|s| s.premises.clone()).unwrap_or_default();
        if subject.machine().is_some_and(|s| s.mxcsr)
            && !premises.iter().any(|p| matches!(p, Premise::DefaultMxcsr))
        {
            premises.push(Premise::DefaultMxcsr);
        }
        if !ranges.is_empty() {
            premises.push(Premise::CallerRanges(ranges.to_vec()));
        }
        let assumptions = Domain {
            ordinary_ram: subject.prepared.ordinary_ram(),
            private_stack: subject.prepared.frame().is_some(),
            aligned_loads: subject.aligned(),
            default_mxcsr: subject.machine().is_some_and(|s| s.mxcsr),
            address_guard_policy: subject.address_guard_policy(),
            premises,
        };
        Self {
            owner: subject.owner().clone(),
            query,
            sites,
            observation,
            assumptions,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Property {
    Unreachable,
    Assertion,
    Bounds,
    LoopInvariant,
    Independent,
    UnreadRegister,
    SinkAbsence,
    SinkOperands,
    SinkInventory,
    ExcludedBranch,
    GuardComplement,
    Equivalent,
    Reachable,
    Counterexample,
    Dependent,
    Divergence,
}

pub struct ProvedOnLiftedCfg {
    statement: BoundStatement,
    proof: LocalProof,
}
struct LocalProof {
    method: &'static str,
    facts: Value,
}
struct ClosedControl(SubjectOwner);
struct ConditionalControl(SubjectOwner);
struct NonEmptyPremises {
    first: Premise,
    rest: Vec<Premise>,
}

pub struct ProvedOnMachine {
    local: ProvedOnLiftedCfg,
    closure: ClosedControl,
}
pub struct ConditionalClaim {
    local: ProvedOnLiftedCfg,
    premises: NonEmptyPremises,
    control: ConditionalControl,
}
pub struct WitnessClaim {
    statement: BoundStatement,
    replay: Vec<Witness>,
    scope: &'static str,
}
pub struct Inconclusive {
    reasons: NonEmptyReasons,
    local: Option<ProvedOnLiftedCfg>,
}
struct NonEmptyReasons(Failure);

#[derive(Debug)]
pub enum Failure {
    Control(ControlIssue),
    Solver(check::Unknown),
    Unsupported(String),
}
impl Failure {
    pub(super) fn record(&self) -> Value {
        let kind = match self {
            Self::Control(issue) => return issue.record(),
            Self::Solver(check::Unknown::Budget(_)) => "budget",
            Self::Solver(check::Unknown::Replay(_)) => "replay",
            Self::Solver(check::Unknown::Imprecise(_)) => "imprecise",
            Self::Solver(check::Unknown::Incomplete(_)) => "incomplete",
            Self::Solver(check::Unknown::Loop) => "loop",
            Self::Solver(check::Unknown::Unsupported) | Self::Unsupported(_) => "unsupported",
        };
        json!({"kind":kind,"detail":self.to_string()})
    }
}
impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Control(issue) => issue.fmt(f),
            Self::Solver(why) => why.fmt(f),
            Self::Unsupported(s) => f.write_str(s),
        }
    }
}
impl ProvedOnLiftedCfg {
    pub fn statement(&self) -> &BoundStatement {
        &self.statement
    }
    pub fn method(&self) -> &'static str {
        self.proof.method
    }
    pub fn facts(&self) -> &Value {
        &self.proof.facts
    }
}
impl ProvedOnMachine {
    pub fn local(&self) -> &ProvedOnLiftedCfg {
        debug_assert!(self.closure.0.same(&self.local.statement.owner));
        &self.local
    }
}
impl ConditionalClaim {
    pub fn local(&self) -> &ProvedOnLiftedCfg {
        debug_assert!(self.control.0.same(&self.local.statement.owner));
        &self.local
    }
    pub fn premises(&self) -> impl Iterator<Item = &Premise> {
        std::iter::once(&self.premises.first).chain(&self.premises.rest)
    }
}
impl WitnessClaim {
    pub fn statement(&self) -> &BoundStatement {
        &self.statement
    }
    pub fn witnesses(&self) -> &[Witness] {
        &self.replay
    }
    pub fn scope(&self) -> &'static str {
        self.scope
    }
}
impl Inconclusive {
    pub fn reason(&self) -> &Failure {
        &self.reasons.0
    }
    pub fn local(&self) -> Option<&ProvedOnLiftedCfg> {
        self.local.as_ref()
    }
}

pub enum Decision {
    Machine(ProvedOnMachine),
    Conditional(ConditionalClaim),
    Lifted(ProvedOnLiftedCfg),
    Witnessed(WitnessClaim),
    Unknown(Inconclusive),
}
impl Decision {
    pub fn status(&self) -> &'static str {
        match self {
            Self::Machine(_) | Self::Lifted(_) => "proved",
            Self::Conditional(_) => "conditional",
            Self::Witnessed(_) => "witnessed",
            Self::Unknown(_) => "unknown",
        }
    }
    pub fn issue(&self) -> Option<ControlIssue> {
        if let Self::Unknown(c) = self
            && let Failure::Control(issue) = c.reason()
        {
            Some(*issue)
        } else {
            None
        }
    }
    pub fn local(&self) -> Option<&ProvedOnLiftedCfg> {
        match self {
            Self::Machine(p) => Some(p.local()),
            Self::Conditional(c) => Some(c.local()),
            Self::Lifted(p) => Some(p),
            Self::Witnessed(_) => None,
            Self::Unknown(c) => c.local(),
        }
    }
}

pub(super) enum Evidence {
    Universal(Property),
    Replayed(Property, Vec<Witness>),
    Incomplete(Failure),
}

/// The only promotion boundary. Do not accept a projection verdict or an
/// externally supplied certificate. Check the live owner even in release.
pub(super) fn decide(
    statement: BoundStatement,
    method: &'static str,
    facts: Value,
    evidence: Evidence,
    control: &ControlAssessment<'_>,
) -> Result<Decision, String> {
    let unknown = |reason, local| {
        Decision::Unknown(Inconclusive {
            reasons: NonEmptyReasons(reason),
            local,
        })
    };
    let property = match evidence {
        Evidence::Incomplete(reason) => return Ok(unknown(reason, None)),
        Evidence::Replayed(property, replay) => {
            if replay.is_empty() || statement.observation != property {
                return Err("missing replay evidence".into());
            }
            let scope = if matches!(control, ControlAssessment::Standalone) {
                "lifted_cfg"
            } else {
                "original_body_replay"
            };
            return Ok(Decision::Witnessed(WitnessClaim {
                statement,
                replay,
                scope,
            }));
        }
        Evidence::Universal(property) => property,
    };
    if statement.observation != property {
        return Err("mismatched proof observation".into());
    }
    let local = ProvedOnLiftedCfg {
        statement,
        proof: LocalProof { method, facts },
    };
    let owner = match control {
        ControlAssessment::Standalone => return Ok(Decision::Lifted(local)),
        ControlAssessment::Open(issue) => return Ok(unknown(Failure::Control(*issue), Some(local))),
        ControlAssessment::Conditional(owner, premises) => {
            if premises.is_empty() || local.statement.assumptions.premises.is_empty() {
                return Err("missing control premises".into());
            }
            owner
        }
        ControlAssessment::Closed(owner) => owner,
    };
    if !local.statement.owner.same(owner) {
        return Err("machine control belongs to another live subject".into());
    }
    if let Some((first, rest)) = local.statement.assumptions.premises.split_first() {
        let premises = NonEmptyPremises {
            first: first.clone(),
            rest: rest.to_vec(),
        };
        Ok(Decision::Conditional(ConditionalClaim {
            local,
            premises,
            control: ConditionalControl((*owner).clone()),
        }))
    } else {
        Ok(Decision::Machine(ProvedOnMachine {
            local,
            closure: ClosedControl((*owner).clone()),
        }))
    }
}

pub struct ReachabilityResult {
    status: SiteReachability,
    required: bool,
    reason: Option<String>,
}
impl ReachabilityResult {
    pub fn status(&self) -> SiteReachability {
        self.status
    }
    pub fn requirement(&self) -> Option<&'static str> {
        self.required.then_some(match self.status {
            SiteReachability::Witnessed => "met",
            SiteReachability::Unreachable => "not_met",
            SiteReachability::Undetermined => "undetermined",
        })
    }
    pub fn reason(&self) -> Option<&str> {
        self.reason.as_deref()
    }
    pub(super) fn new(
        status: SiteReachability,
        required: bool,
        reason: Option<String>,
        control: &ControlAssessment<'_>,
    ) -> Self {
        if status == SiteReachability::Unreachable
            && let Some(issue) = control.issue()
        {
            return Self {
                status: SiteReachability::Undetermined,
                required,
                reason: Some(issue.to_string()),
            };
        }
        Self {
            status,
            required,
            reason,
        }
    }
    pub(super) fn apply(&self, outcome: Outcome) -> Outcome {
        if !self.required {
            return outcome;
        }
        match self.status {
            SiteReachability::Witnessed => outcome,
            SiteReachability::Unreachable => outcome.max(Outcome::Refuted),
            SiteReachability::Undetermined => Outcome::Unknown,
        }
    }
    pub(super) fn record(&self) -> Value {
        json!({"status":self.status.as_str(),"requirement":self.requirement(),"reason":self.reason})
    }
}

pub struct QueryTelemetry {
    pub(super) steps: Vec<TacticStep>,
    pub(super) work: (usize, u64),
}
impl QueryTelemetry {
    pub fn steps(&self) -> &[TacticStep] {
        &self.steps
    }
    pub fn work(&self) -> (usize, u64) {
        self.work
    }
}

pub struct CheckResult {
    pub(super) bounds: Option<(AbsVal, bool)>,
    pub(super) decision: Decision,
    pub(super) reachability: ReachabilityResult,
    pub(super) telemetry: QueryTelemetry,
    pub(super) outcome: Outcome,
    pub(super) machine: bool,
    pub(super) detail: String,
    pub(super) record: Value,
}
impl CheckResult {
    pub fn decision(&self) -> &Decision {
        &self.decision
    }
    pub fn conclusion(&self) -> CheckedConclusion {
        self.decision.conclusion(&self.reachability, self.machine)
    }
    pub fn reachability(&self) -> &ReachabilityResult {
        &self.reachability
    }
    pub fn telemetry(&self) -> &QueryTelemetry {
        &self.telemetry
    }
    pub fn outcome(&self) -> Outcome {
        self.outcome
    }
    pub fn detail(&self) -> &str {
        &self.detail
    }
    pub fn into_record(self) -> Value {
        self.record
    }
}
impl serde::Serialize for CheckResult {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.record.serialize(s)
    }
}

/// Build presentation data in its final scope. Universal facts are never
/// first installed on a machine record and then removed or renamed.
pub(super) fn record(decision: &Decision, reach: &ReachabilityResult, machine: bool) -> Value {
    record_with_reach(decision, reach.record(), machine)
}

pub(super) fn record_with_reach(decision: &Decision, reach: Value, machine: bool) -> Value {
    let scope = match decision {
        Decision::Witnessed(w) => w.scope(),
        Decision::Lifted(_) => "lifted_cfg",
        Decision::Machine(_) | Decision::Conditional(_) | Decision::Unknown(_) if machine => "machine",
        Decision::Machine(_) | Decision::Conditional(_) | Decision::Unknown(_) => "lifted_cfg",
    };
    let mut row =
        json!({"status":decision.status(),"scope":scope,"reasons":[],"lifted_cfg":null,"reachability":reach});
    if let Decision::Unknown(c) = decision {
        row["reasons"] = json!([c.reason().record()]);
        row["reason"] = c.reason().to_string().into();
    }
    if let Some(local) = decision.local() {
        let mut property = local.proof.facts.clone();
        property["kind"] = json!(local.statement.observation);
        let agp = json!(local.statement.assumptions.address_guard_policy);
        if matches!(decision, Decision::Unknown(_)) {
            row["lifted_cfg"] = json!({"status":"proved","property":property,"method":local.method(),"address_guard_policy":agp});
        } else {
            if let Some(facts) = local.facts().as_object() {
                row.as_object_mut().expect("record").extend(facts.clone());
            }
            row["property"] = property;
            row["address_guard_policy"] = agp;
        }
    } else if let Decision::Witnessed(w) = decision {
        row["address_guard_policy"] = json!(w.statement.assumptions.address_guard_policy);
    }
    if let Decision::Conditional(c) = decision {
        row["premises"] = c.premises().map(|p| match p {
            Premise::MatchedCallee { block,call,.. } => json!({"kind":"matched_callee_no_reentry","block":block.0,
                "machine_target":ir_analysis::Pc::from(call.original_target),"linked_target":ir_analysis::Pc::from(call.linked_target)}),
            Premise::CallerRanges(_) => json!({"kind":"caller_ranges"}),
            Premise::PrivateStack => json!({"kind":"private_stack"}),
            Premise::DefaultMxcsr => json!({"kind":"default_mxcsr","id":super::format::digest_hex(ir_sat::receipt::PremiseId::default_mxcsr().key().bytes())}),
        }).collect();
    }
    row
}

/// Explicit scope distinguishing machine-level proofs from lifted-CFG proofs
/// and concrete replays. Internal consumers must never conflate these under a
/// bare `"proved"` string.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ConclusionScope {
    Machine,
    LiftedCfg,
    OriginalBodyReplay,
    FrozenSnapshot,
}

impl ConclusionScope {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Machine => "machine",
            Self::LiftedCfg => "lifted_cfg",
            Self::OriginalBodyReplay => "original_body_replay",
            Self::FrozenSnapshot => "frozen_snapshot",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ConclusionStatus {
    Proved,
    Conditional,
    Witnessed,
    Unknown,
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub struct PremiseSummary {
    pub kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub struct LocalProofSummary {
    pub scope: ConclusionScope,
    pub proposition: Property,
    pub method: &'static str,
    pub query: String,
    pub sites: Vec<Site>,
    pub domain: DomainSummary,
    pub premises: Vec<PremiseSummary>,
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub struct DomainSummary {
    pub ordinary_ram: bool,
    pub private_stack: bool,
    pub aligned_loads: bool,
    pub default_mxcsr: bool,
    pub address_guard_policy: AddressGuardPolicy,
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub struct ReachabilitySummary {
    pub status: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub requirement: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

/// Structured, self-contained proof conclusion summary for workspace and
/// downstream consumers. Does NOT replace checked capability tokens (`Decision`).
#[derive(Clone, Debug, serde::Serialize)]
pub struct CheckedConclusion {
    pub status: ConclusionStatus,
    pub scope: ConclusionScope,
    pub proposition: Option<Property>,
    pub query: String,
    pub sites: Vec<Site>,
    pub domain: Option<DomainSummary>,
    pub premises: Vec<PremiseSummary>,
    pub observation_policy: &'static str,
    pub control_coverage: &'static str,
    pub proof_method: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub local_proof: Option<LocalProofSummary>,
    pub reachability: ReachabilitySummary,
    pub evidence_refs: Vec<String>,
}

impl Decision {
    pub fn conclusion(&self, reachability: &ReachabilityResult, machine: bool) -> CheckedConclusion {
        let status = match self {
            Self::Machine(_) | Self::Lifted(_) => ConclusionStatus::Proved,
            Self::Conditional(_) => ConclusionStatus::Conditional,
            Self::Witnessed(_) => ConclusionStatus::Witnessed,
            Self::Unknown(_) => ConclusionStatus::Unknown,
        };
        let scope = match self {
            Self::Witnessed(w) if w.scope() == "original_body_replay" => ConclusionScope::OriginalBodyReplay,
            Self::Witnessed(_) | Self::Lifted(_) => ConclusionScope::LiftedCfg,
            Self::Machine(_) | Self::Conditional(_) | Self::Unknown(_) if machine => ConclusionScope::Machine,
            Self::Machine(_) | Self::Conditional(_) | Self::Unknown(_) => ConclusionScope::LiftedCfg,
        };
        let observation_policy = match scope {
            ConclusionScope::Machine => "machine",
            ConclusionScope::LiftedCfg => "lifted_cfg",
            ConclusionScope::OriginalBodyReplay => "original_body_replay",
            ConclusionScope::FrozenSnapshot => "frozen_snapshot",
        };
        let control_coverage = match self {
            Self::Machine(_) => "closed",
            Self::Conditional(_) => "conditional",
            Self::Lifted(_) => "standalone",
            Self::Witnessed(_) => "replay",
            Self::Unknown(c) if matches!(c.reason(), Failure::Control(_)) => "open",
            Self::Unknown(_) => "undetermined",
        };
        let summarize_statement = |stmt: &BoundStatement| {
            let a = stmt.assumptions();
            let premises = a
                .premises
                .iter()
                .map(|p| {
                    let (kind, detail) = match p {
                        Premise::MatchedCallee { block, call, .. } => (
                            "matched_callee_no_reentry",
                            Some(format!("bb{}:machine={:#x}/ctx{}:linked={:#x}/ctx{}",
                                block.0, call.original_target.pc, call.original_target.context.0,
                                call.linked_target.pc, call.linked_target.context.0)),
                        ),
                        Premise::CallerRanges(_) => ("caller_ranges", None),
                        Premise::PrivateStack => ("private_stack", None),
                        Premise::DefaultMxcsr => ("default_mxcsr", None),
                    };
                    PremiseSummary {
                        kind,
                        id: p.premise_id().map(|id| super::format::digest_hex(id.key().bytes())),
                        detail,
                    }
                })
                .collect();
            (
                stmt.observation(),
                stmt.query().to_owned(),
                stmt.sites().to_vec(),
                DomainSummary {
                    ordinary_ram: a.ordinary_ram,
                    private_stack: a.private_stack,
                    aligned_loads: a.aligned_loads,
                    default_mxcsr: a.default_mxcsr,
                    address_guard_policy: a.address_guard_policy,
                },
                premises,
            )
        };
        let local_proof = match self {
            Self::Unknown(c) => c.local().map(|l| {
                let (proposition, query, sites, domain, premises) = summarize_statement(l.statement());
                LocalProofSummary {
                    scope: ConclusionScope::LiftedCfg,
                    proposition,
                    method: l.method(),
                    query,
                    sites,
                    domain,
                    premises,
                }
            }),
            Self::Machine(_) | Self::Conditional(_) | Self::Lifted(_) | Self::Witnessed(_) => None,
        };
        let statement = match self {
            Self::Machine(m) => Some(m.local().statement()),
            Self::Conditional(c) => Some(c.local().statement()),
            Self::Lifted(l) => Some(l.statement()),
            Self::Witnessed(w) => Some(w.statement()),
            Self::Unknown(_) => None,
        };
        let (proposition, query, sites, domain, premises) = if let Some(stmt) = statement {
            let (prop, q, s, d, p) = summarize_statement(stmt);
            (Some(prop), q, s, Some(d), p)
        } else {
            (None, String::new(), Vec::new(), None, Vec::new())
        };
        let proof_method = match self {
            Self::Machine(m) => Some(m.local().method()),
            Self::Conditional(c) => Some(c.local().method()),
            Self::Lifted(l) => Some(l.method()),
            Self::Witnessed(_) | Self::Unknown(_) => None,
        };
        let evidence_refs = match self {
            Self::Witnessed(w) => w.witnesses().iter().enumerate().map(|(i, _)| format!("replay:{i}")).collect(),
            Self::Unknown(c) => vec![format!("inconclusive:{}", c.reason())],
            Self::Machine(_) | Self::Conditional(_) | Self::Lifted(_) => proof_method.map(|m| vec![format!("method:{m}")]).unwrap_or_default(),
        };
        CheckedConclusion {
            status,
            scope,
            proposition,
            query,
            sites,
            domain,
            premises,
            observation_policy,
            control_coverage,
            proof_method,
            local_proof,
            reachability: ReachabilitySummary {
                status: reachability.status().as_str(),
                requirement: reachability.requirement(),
                reason: reachability.reason().map(str::to_owned),
            },
            evidence_refs,
        }
    }
}
