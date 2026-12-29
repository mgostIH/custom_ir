//! Entry quantifiers are hypotheses of the requested theorem, never of its
//! inhabitation check. All queries are temporary and retain their exact roots.

use super::{
    Clauses, ContextArena, Error, EvidenceKind, Goal, LiveExpr, Obligation, ObligationId,
    ObligationPlan, Origin, QueryPlan, QueryPurpose, Universal, WitnessKind, Work,
    check::Accounting,
    logic::{self, Candidate, DomainQuery},
    segment::boolean,
};
use sat_smt::{Model, SolveResult, Solver, Term, Terms};
use std::{collections::BTreeSet, sync::Arc};

#[derive(Clone, Debug)]
pub struct EntryContract {
    arena: u64,
    pub(super) scalar: Term,
    universals: Vec<Universal>,
}

impl EntryContract {
    pub fn new(s: &Terms, scalar: Term) -> Result<Self, Error> {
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
        size_of_val(self.universals())
            + self
                .universals
                .iter()
                .map(|u| u.label().len())
                .sum::<usize>()
    }
}

/// A proposed quantifier-free subset of the requested domain. This is not
/// evidence until SAT and all independent implication queries have succeeded.
#[derive(Clone, Copy, Debug)]
pub struct InhabitationSeed(LiveExpr);

impl InhabitationSeed {
    pub fn new(s: &Terms, predicate: Term) -> Result<Self, Error> {
        boolean(s, predicate)?;
        Ok(Self(LiveExpr::new(s, predicate)))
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

    pub fn trigger(&mut self, s: &Terms, index: Term) -> Result<(), Error> {
        if index.index() >= s.len() || !s.sort(index).is_bv() {
            return Err(Error::InvalidTerm);
        }
        self.triggers.push(LiveExpr::new(s, index));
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
        kind: DomainQuery,
        label: &str,
        roots: &[Term],
    ) -> Result<Option<Model>, Error> {
        let context = self.plan.contexts.id(0)?;
        let id = ObligationId(context.arena, self.plan.obligations.len());
        let (purpose, evidence) = match kind {
            DomainQuery::Inhabited => (
                QueryPurpose::Witness {
                    kind: WitnessKind::Entry,
                    obligation: id,
                },
                EvidenceKind::Satisfiable,
            ),
            DomainQuery::CoversRequested => (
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
    pub(super) fn check(
        &self,
        s: &mut Solver,
        accounting: &mut Accounting<'_>,
        scope: &BTreeSet<Term>,
        proposal: impl FnOnce(&mut Terms) -> Result<Term, Error>,
    ) -> Result<(EntryContract, CheckedInhabitation), Error> {
        let start = s.len();
        if let Accounting::Attempt(attempt) = accounting {
            attempt.reserve_nodes(start, 0)?;
        }
        let result = self.discharge(s, accounting, scope, proposal);
        if let Accounting::Attempt(attempt) = accounting {
            attempt.charge_batch(Work {
                expression_nodes: (s.len() - start) as u64,
                ..Work::default()
            })?;
            attempt.reserve_nodes(s.len(), 0)?;
        }
        result
    }

    fn discharge(
        &self,
        s: &mut Solver,
        accounting: &mut Accounting<'_>,
        scope: &BTreeSet<Term>,
        proposal: impl FnOnce(&mut Terms) -> Result<Term, Error>,
    ) -> Result<(EntryContract, CheckedInhabitation), Error> {
        let seed = self.inhabitation.predicate(s)?;
        logic::validate(s, &[seed], Some(scope))?;
        self.requested.validate(s, scope)?;
        let mut evidence = CheckedInhabitation {
            seed: self.inhabitation,
            plan: ObligationPlan {
                contexts: ContextArena::new(&[None])?,
                obligations: Vec::new(),
                queries: Vec::new(),
            },
        };
        let domain = self.requested.scalar;
        logic::domain(
            s,
            seed,
            |_| Ok(domain),
            |s, kind, roots| {
                let label = match kind {
                    DomainQuery::Inhabited => "inhabitation seed SAT",
                    DomainQuery::CoversRequested => "seed implies requested scalar",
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
            let label = format!("seed implies {}", fact.label());
            if evidence
                .query(
                    s,
                    accounting,
                    DomainQuery::CoversRequested,
                    &label,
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
                ("required scalar and layout", required.scalar)
            };
            logic::selected_indices(s, &[holds], &mut candidates);
            let known = logic::instances(s, self.requested.universals(), &candidates)?;
            let bad = s.not(holds);
            if evidence
                .query(
                    s,
                    accounting,
                    DomainQuery::CoversRequested,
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
        Ok((required, evidence))
    }
}
