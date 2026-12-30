//! Entry quantifiers are hypotheses of the requested theorem, never of its
//! inhabitation check. All queries are temporary and retain their exact roots.

use super::{
    Clauses, ContextArena, Error, EvidenceKind, Goal, LiveExpr, Obligation, ObligationId,
    ObligationPlan, Origin, QueryPlan, QueryPurpose, Universal, WitnessKind,
    check::Accounting,
    logic::{self, Candidate, DomainQuery},
    segment::boolean,
};
use sat_smt::{Model, SolveResult, Solver, Term, Terms};
use std::{collections::BTreeSet, sync::Arc};

const SEED_SAT: &str = "inhabitation seed SAT";
const SEED_SCALAR: &str = "seed implies requested scalar";
const SEED_PREFIX: &str = "seed implies ";
const REQUIRED_SCALAR: &str = "required scalar and layout";

#[derive(Clone, Debug)]
pub struct EntryContract {
    arena: u64,
    pub(super) scalar: Term,
    universals: Vec<Universal>,
}

impl EntryContract {
    pub fn new(s: &Terms, scalar: LiveExpr) -> Result<Self, Error> {
        let scalar = scalar.term(s)?;
        boolean(s, scalar)?;
        Ok(Self {
            arena: s.arena_id(),
            scalar,
            universals: Vec::new(),
        })
    }

    pub fn for_all(mut self, fact: Universal) -> Self {
        self.universals.push(fact);
        self
    }

    pub fn scalar(&self, s: &Terms) -> Result<Term, Error> {
        if self.arena != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        Ok(self.scalar)
    }

    pub fn universals(&self) -> &[Universal] {
        &self.universals
    }

    fn validate(&self, s: &Terms, scope: &BTreeSet<Term>) -> Result<(), Error> {
        logic::validate(s, &[self.scalar(s)?], Some(scope))?;
        Clauses::validate_parts(s, Some(scope), &[], &self.universals)
    }

    pub(super) fn storage_bytes(&self) -> usize {
        self.universals.capacity() * size_of::<Universal>()
            + self
                .universals
                .iter()
                .map(Universal::storage_bytes)
                .sum::<usize>()
    }
}

/// A proposed quantifier-free subset of the requested domain. This is not
/// evidence until SAT and all independent implication queries have succeeded.
#[derive(Clone, Copy, Debug)]
pub struct InhabitationSeed(LiveExpr);

impl InhabitationSeed {
    pub fn new(s: &Terms, predicate: LiveExpr) -> Result<Self, Error> {
        boolean(s, predicate.term(s)?)?;
        Ok(Self(predicate))
    }

    pub fn predicate(self, s: &Terms) -> Result<Term, Error> {
        self.0.term(s)
    }
}

/// The procedure's own requirements and access layout are additional goals.
/// Triggers select guarded instances; they cannot add assumptions.
#[derive(Debug)]
pub struct ContractPlan {
    pub requested: EntryContract,
    pub required: EntryContract,
    pub inhabitation: InhabitationSeed,
    triggers: Vec<LiveExpr>,
}

impl ContractPlan {
    pub fn new(
        requested: EntryContract,
        required: EntryContract,
        inhabitation: InhabitationSeed,
    ) -> Self {
        Self {
            requested,
            required,
            inhabitation,
            triggers: Vec::new(),
        }
    }

    pub fn trigger(&mut self, s: &Terms, index: LiveExpr) -> Result<(), Error> {
        if !s.sort(index.term(s)?).is_bv() {
            return Err(Error::InvalidTerm);
        }
        self.triggers.push(index);
        Ok(())
    }
}

/// The SAT witness and the separate seed and coverage refutations. Sampled
/// induction-cut witnesses cannot construct this capability.
#[derive(Debug)]
pub struct CheckedInhabitation {
    seed: InhabitationSeed,
    plan: ObligationPlan,
}

#[derive(Clone, Copy)]
enum ContractQuery {
    SeedWitness,
    SeedImplication,
    Coverage,
}

impl CheckedInhabitation {
    pub fn seed(&self) -> InhabitationSeed {
        self.seed
    }
    pub fn plan(&self) -> &ObligationPlan {
        &self.plan
    }

    fn query(
        &mut self,
        s: &mut Solver,
        accounting: &mut Accounting<'_>,
        kind: ContractQuery,
        label: impl Into<String>,
        roots: &[Term],
    ) -> Result<Option<Model>, Error> {
        let context = self.plan.contexts.id(0)?;
        let id = ObligationId(context.arena, self.plan.obligations.len());
        let (purpose, evidence) = match kind {
            ContractQuery::SeedWitness => (
                QueryPurpose::Witness {
                    kind: WitnessKind::Entry,
                    obligation: id,
                },
                EvidenceKind::Satisfiable,
            ),
            ContractQuery::SeedImplication | ContractQuery::Coverage => (
                QueryPurpose::RejectAny(Box::new([id])),
                EvidenceKind::Solver,
            ),
        };
        self.plan.queries.push(QueryPlan::live(s, roots, purpose));
        self.plan.obligations.push(Obligation {
            id,
            context,
            from: Origin::Entry,
            to: 0,
            goal: Goal::Coverage(0),
            label: label.into(),
            evidence,
            assertion: LiveExpr::new(s, *roots.last().ok_or(Error::InvalidTerm)?),
            dependencies: Arc::default(),
        });
        super::telemetry::site(|| super::QuerySite {
            kind: match kind {
                ContractQuery::SeedWitness | ContractQuery::SeedImplication => {
                    super::QueryKind::Seed
                }
                ContractQuery::Coverage => super::QueryKind::Coverage,
            },
            from: Some(Origin::Entry),
            obligations: Box::new([id]),
            goals: Box::new([(0, Goal::Coverage(0))]),
            label: Some(self.plan.obligations[id.index()].label.clone()),
            ..super::QuerySite::default()
        });
        match accounting {
            Accounting::SolverLifetime(budget) => Ok(budget.query(s, roots)?),
            Accounting::Attempt(attempt) => match attempt.query(s, roots)? {
                SolveResult::Sat(m) => Ok(Some(m)),
                SolveResult::Unsat(_) => Ok(None),
                SolveResult::Unknown(r) => Err(Error::Solver(r)),
            },
        }
    }
}

impl ContractPlan {
    /// Reserve the exact query shape before allocating its vectors or issuing
    /// SAT(S). The proof remains live alongside the induction plan.
    pub(super) fn with_checked<T>(
        &self,
        s: &mut Solver,
        accounting: Accounting<'_>,
        scope: &BTreeSet<Term>,
        proposal: impl FnOnce(&mut Terms) -> Result<Term, Error>,
        induct: impl FnOnce(&mut Solver, Accounting<'_>) -> Result<T, Error>,
    ) -> Result<(T, EntryContract, CheckedInhabitation), Error> {
        let scalar = usize::from(self.inhabitation.predicate(s)? != self.requested.scalar(s)?);
        let implications = scalar + self.requested.universals.len();
        let coverage = 1 + self.required.universals.len();
        let count = 1 + implications + coverage;
        let contexts = ContextArena::new(&[None])?;
        let context_bytes = contexts.storage_bytes();
        let bytes = || {
            // One root for SAT, two for each seed implication, three for
            // each coverage query. Only refutations own boxed obligation IDs.
            context_bytes
                + count * (size_of::<Obligation>() + size_of::<QueryPlan<LiveExpr>>())
                + (1 + 2 * implications + 3 * coverage) * size_of::<LiveExpr>()
                + (count - 1) * size_of::<ObligationId>()
                + SEED_SAT.len()
                + scalar * SEED_SCALAR.len()
                + self
                    .requested
                    .universals
                    .iter()
                    .map(|u| SEED_PREFIX.len() + u.label().len())
                    .sum::<usize>()
                + REQUIRED_SCALAR.len()
                + self
                    .required
                    .universals
                    .iter()
                    .map(|u| u.label().len())
                    .sum::<usize>()
        };
        accounting.with_retained(bytes, |mut accounting| {
            if let Accounting::Attempt(attempt) = &mut accounting {
                attempt.reserve_nodes(s.len(), 0)?;
            }
            let mut evidence = CheckedInhabitation {
                seed: self.inhabitation,
                plan: ObligationPlan {
                    contexts,
                    obligations: Vec::with_capacity(count),
                    queries: Vec::with_capacity(count),
                },
            };
            let discharge = |s: &mut Solver, accounting: &mut Accounting<'_>| {
                self.discharge(s, accounting, scope, proposal, &mut evidence)
            };
            let required = match &mut accounting {
                Accounting::SolverLifetime(_) => discharge(s, &mut accounting),
                Accounting::Attempt(attempt) => {
                    let result = attempt.with_node_batch(s, |s, attempt| {
                        discharge(s, &mut Accounting::Attempt(attempt))
                    })?;
                    attempt.reserve_nodes(s.len(), 0)?;
                    result
                }
            }?;
            debug_assert_eq!(evidence.plan.storage_bytes(), bytes());
            Ok((induct(s, accounting)?, required, evidence))
        })
    }

    fn discharge(
        &self,
        s: &mut Solver,
        accounting: &mut Accounting<'_>,
        scope: &BTreeSet<Term>,
        proposal: impl FnOnce(&mut Terms) -> Result<Term, Error>,
        evidence: &mut CheckedInhabitation,
    ) -> Result<EntryContract, Error> {
        let seed = evidence.seed.predicate(s)?;
        logic::validate(s, &[seed], Some(scope))?;
        self.requested.validate(s, scope)?;
        let domain = self.requested.scalar;
        logic::domain(
            s,
            seed,
            |_| Ok(domain),
            |s, kind, roots| {
                let (kind, label) = match kind {
                    DomainQuery::Inhabited => (ContractQuery::SeedWitness, SEED_SAT),
                    DomainQuery::CoversRequested => (ContractQuery::SeedImplication, SEED_SCALAR),
                };
                evidence.query(s, accounting, kind, label, roots)
            },
        )
        .map_err(|e| {
            if e == Error::NarrowedDomain {
                Error::Unsupported("seed does not imply requested scalar".into())
            } else {
                e
            }
        })?;
        // In particular, do not instantiate even one requested fact here.
        for fact in self.requested.universals() {
            let (_, holds) = fact.introduce(s)?;
            let bad = s.not(holds);
            let mut label = String::with_capacity(SEED_PREFIX.len() + fact.label().len());
            label.push_str(SEED_PREFIX);
            label.push_str(fact.label());
            if evidence
                .query(
                    s,
                    accounting,
                    ContractQuery::SeedImplication,
                    label,
                    &[seed, bad],
                )?
                .is_some()
            {
                return Err(Error::Unsupported(format!(
                    "seed does not establish {}",
                    fact.label()
                )));
            }
        }
        self.required.validate(s, scope)?;
        let mut required = self.required.clone();
        let script = proposal(s)?;
        required.scalar = s.and2(required.scalar, script);
        let mut candidates = Vec::new();
        for trigger in &self.triggers {
            let index = trigger.term(s)?;
            logic::validate(s, &[index], Some(scope))?;
            candidates.push(Candidate::Cursor(index));
        }
        let fixed = candidates.len();
        for clause in std::iter::once(None).chain(required.universals().iter().map(Some)) {
            candidates.truncate(fixed);
            let (label, holds) = if let Some(fact) = clause {
                let (j, holds) = fact.introduce(s)?;
                candidates.push(Candidate::Cursor(j));
                (fact.label(), holds)
            } else {
                (REQUIRED_SCALAR, required.scalar)
            };
            logic::selected_indices(s, &[holds], &mut candidates);
            let known = logic::instances(s, self.requested.universals(), &candidates)?;
            let bad = s.not(holds);
            if evidence
                .query(
                    s,
                    accounting,
                    ContractQuery::Coverage,
                    label,
                    &[domain, known, bad],
                )?
                .is_some()
            {
                // A weakened ground premise may have spurious models. This is
                // failed inclusion, not a replayed machine counterexample.
                return Err(Error::NarrowedDomain);
            }
        }
        Ok(required)
    }
}
