//! Open equations over the pre-rewrite DAG. No solver term, local hypothesis
//! or deserialized judgment is a constructor for either proof object.

use super::{
    CheckedSubstitution, DeclId, Error, ExprId, Goal, Origin, Procedure, QueryBudget, RawExprArena,
    RawKind, RawSort, Solver, State, Term, expr::fresh_arena, query,
};
use ir_core::ast::{BlockId, RegId, ValueId};
use sat_smt::{SolveResult, UnsatCert};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypedParameter {
    pub declaration: DeclId,
    pub sort: RawSort,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LemmaStatement {
    pub parameters: Box<[TypedParameter]>,
    pub premises: Box<[ExprId]>,
    pub lhs: ExprId,
    pub rhs: ExprId,
}

/// Live proof identity, allocated *after* all incoming proofs exist. It is not
/// a portable digest, and names are never resolved to proof identities.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct TheoremId {
    arena: u64,
    serial: u32,
}

/// ```compile_fail
/// use ir_sat::proof::{CheckedTermLemma, Judgment};
/// fn forge(j: Judgment) -> CheckedTermLemma { j.into() }
/// ```
#[derive(Debug)]
pub struct CheckedTermLemma {
    id: TheoremId,
    statement: LemmaStatement,
    derivation: UnsatCert,
    dependencies: Box<[TheoremId]>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Direction {
    Forward,
    Reverse,
}

/// A local sequent, not an unconditional rewrite. Every consumer must prove
/// the context, or use it within an enclosing sequent that already has it.
#[derive(Clone, Debug)]
pub struct LemmaApplication {
    lemma: TheoremId,
    substitution: Box<[(DeclId, ExprId)]>,
    context: Box<[ExprId]>,
    direction: Direction,
    conclusion: (ExprId, ExprId),
}

pub(super) fn clean(s: &Solver) -> Result<(), Error> {
    if !s.assertions().is_empty() {
        return Err(Error::AmbientAssertions);
    }
    Ok(())
}

/// Inspect syntax before even `x == x` can erase a hidden symbol. These
/// equations have no binder scope: a bounded clause must first instantiate
/// its index, not export a free occurrence of the binder as a parameter.
pub(super) fn scoped_order(
    raw: &RawExprArena,
    roots: &[ExprId],
    scope: Option<&BTreeSet<ExprId>>,
) -> Result<Vec<ExprId>, Error> {
    let order = raw.topological(roots)?;
    for &id in &order {
        match &raw.node(id)?.kind {
            RawKind::Bound(_) => return Err(Error::IndexCapture),
            RawKind::Declaration(name) if scope.is_some_and(|vars| !vars.contains(&id)) => {
                return Err(Error::UnboundVariable(name.clone()));
            }
            RawKind::Bool(_) | RawKind::Bv(_) | RawKind::Declaration(_) | RawKind::Apply(_) => {}
        }
    }
    Ok(order)
}

fn boolean(raw: &RawExprArena, roots: &[ExprId]) -> Result<(), Error> {
    for &id in roots {
        if raw.sort(id)? != RawSort::Bool {
            return Err(Error::InvalidTerm);
        }
    }
    Ok(())
}

fn inhabited(s: &mut Solver, premises: &[Term]) -> Result<(), Error> {
    if !premises.is_empty() && query(s, premises)?.is_none() {
        return Err(Error::EmptyDomain(Origin::Entry));
    }
    Ok(())
}

fn refute(s: &mut Solver, roots: &[Term]) -> Result<UnsatCert, Error> {
    match QueryBudget::default().check(s, roots) {
        SolveResult::Unsat(proof) => Ok(proof),
        SolveResult::Sat(_) => Err(Error::Refuted {
            from: Origin::Entry,
            goal: Goal::Assertion,
        }),
        SolveResult::Unknown(reason) => Err(reason.into()),
    }
}

impl LemmaStatement {
    /// A dependency is an already checked instance, never a caller-supplied
    /// equality. Its entire local context must be among this theorem's premises.
    pub fn prove(
        self,
        raw: &RawExprArena,
        s: &mut Solver,
        instances: &[LemmaApplication],
    ) -> Result<CheckedTermLemma, Error> {
        clean(s)?;
        let mut scope = BTreeSet::new();
        for p in &self.parameters {
            let id = p.declaration.expr();
            if raw.sort(id)? != p.sort || !scope.insert(id) {
                return Err(Error::InvalidTerm);
            }
        }
        if raw.sort(self.lhs)? != raw.sort(self.rhs)? {
            return Err(Error::InvalidTerm);
        }
        boolean(raw, &self.premises)?;
        let mut roots = self.premises.to_vec();
        roots.extend([self.lhs, self.rhs]);
        let mut dependencies = BTreeSet::new();
        for instance in instances {
            if instance.lemma.arena != s.arena_id()
                || !instance.context.iter().all(|p| self.premises.contains(p))
            {
                return Err(Error::InvalidContext);
            }
            dependencies.insert(instance.lemma);
            let (a, b) = instance.conclusion;
            roots.extend([a, b]);
            roots.extend(instance.substitution.iter().map(|&(_, v)| v));
        }
        let order = scoped_order(raw, &roots, Some(&scope))?;
        let lowering = raw.lower_bound(s, order, &[])?;
        let mut assumptions = self
            .premises
            .iter()
            .map(|&id| lowering.term(s, id))
            .collect::<Result<Vec<_>, _>>()?;
        inhabited(s, &assumptions)?;
        for instance in instances {
            let (a, b) = instance.conclusion;
            let (a, b) = (lowering.term(s, a)?, lowering.term(s, b)?);
            assumptions.push(s.eq(a, b));
        }
        let (left, right) = (lowering.term(s, self.lhs)?, lowering.term(s, self.rhs)?);
        let eq = s.eq(left, right);
        assumptions.push(s.not(eq));
        let derivation = refute(s, &assumptions)?;
        Ok(CheckedTermLemma {
            id: TheoremId {
                arena: s.arena_id(),
                serial: fresh_arena(),
            },
            statement: self,
            derivation,
            dependencies: dependencies.into_iter().collect(),
        })
    }
}

impl CheckedTermLemma {
    pub fn id(&self) -> TheoremId {
        self.id
    }
    pub fn statement(&self) -> &LemmaStatement {
        &self.statement
    }
    pub fn derivation(&self) -> &UnsatCert {
        &self.derivation
    }
    pub fn dependencies(&self) -> &[TheoremId] {
        &self.dependencies
    }

    /// Substitution is simultaneous: a replacement is opaque even when it
    /// contains another formal. Discharge `context => premises[theta]` before
    /// emitting either orientation of the instantiated equality.
    pub fn use_lemma(
        &self,
        raw: &mut RawExprArena,
        s: &mut Solver,
        pairs: &[(DeclId, ExprId)],
        context: &[ExprId],
        direction: Direction,
    ) -> Result<LemmaApplication, Error> {
        clean(s)?;
        let stmt = &self.statement;
        if self.id.arena != s.arena_id() || pairs.len() != stmt.parameters.len() {
            return Err(Error::InvalidTerm);
        }
        let substitution = CheckedSubstitution::new(raw, pairs)?;
        let keys: BTreeSet<_> = pairs.iter().map(|(key, _)| key.expr()).collect();
        if !stmt
            .parameters
            .iter()
            .all(|p| keys.contains(&p.declaration.expr()))
        {
            return Err(Error::InvalidTerm);
        }
        boolean(raw, context)?;
        let mut roots = context.to_vec();
        roots.extend(pairs.iter().map(|&(_, value)| value));
        scoped_order(raw, &roots, None)?;
        roots.clear();
        roots.extend([stmt.lhs, stmt.rhs]);
        roots.extend_from_slice(&stmt.premises);
        let mut actual = substitution.apply(raw, &roots)?;
        if !context.is_empty() || !stmt.premises.is_empty() {
            actual.extend_from_slice(context);
            let lowered = raw.lower(s, &actual[2..])?;
            let mut assumptions = context
                .iter()
                .map(|&id| lowered.term(s, id))
                .collect::<Result<Vec<_>, _>>()?;
            inhabited(s, &assumptions)?;
            for &guard in &actual[2..2 + stmt.premises.len()] {
                if !context.contains(&guard) {
                    let term = lowered.term(s, guard)?;
                    assumptions.push(s.not(term));
                    refute(s, &assumptions)?;
                    assumptions.pop();
                }
            }
        }
        let conclusion = match direction {
            Direction::Forward => (actual[0], actual[1]),
            Direction::Reverse => (actual[1], actual[0]),
        };
        Ok(LemmaApplication {
            lemma: self.id,
            substitution: pairs.into(),
            context: context.into(),
            direction,
            conclusion,
        })
    }
}

impl LemmaApplication {
    pub fn lemma(&self) -> TheoremId {
        self.lemma
    }
    pub fn substitution(&self) -> &[(DeclId, ExprId)] {
        &self.substitution
    }
    pub fn context(&self) -> &[ExprId] {
        &self.context
    }
    pub fn direction(&self) -> Direction {
        self.direction
    }
    pub fn conclusion(&self) -> (ExprId, ExprId) {
        self.conclusion
    }
}

/// Only actual architectural/SSA locations can introduce free declarations
/// when lowering an equation or a monitor. Ghost witnesses are not inputs.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum MachineSlot {
    Value(ValueId),
    Register(RegId),
    Ram,
}

pub type MachineBindings = BTreeMap<MachineSlot, DeclId>;

pub(super) fn bind(
    state: &State,
    bindings: &MachineBindings,
) -> Result<Vec<(DeclId, Term)>, Error> {
    bindings
        .iter()
        .map(|(&slot, &decl)| {
            let term = match slot {
                MachineSlot::Value(id) => state.value(id)?,
                MachineSlot::Register(id) => state.reg(id)?,
                MachineSlot::Ram => state.ram(),
            };
            Ok((decl, term))
        })
        .collect()
}

impl Procedure<'_> {
    /// Make the context and its consequence obligations on the real CFG.
    /// A client cannot smuggle a guard in as an assumed point fact.
    pub fn use_lemma(
        &mut self,
        s: &mut Solver,
        raw: &RawExprArena,
        block: BlockId,
        label: impl Into<String>,
        application: &LemmaApplication,
        bindings: &MachineBindings,
    ) -> Result<(), Error> {
        clean(s)?;
        if application.lemma.arena != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        let point = self.point(s, block)?;
        let pairs = bind(point.state(), bindings)?;
        let scope = bindings.values().map(|d| d.expr()).collect();
        let (left, right) = application.conclusion;
        let mut roots = application.context.to_vec();
        roots.extend([left, right]);
        let order = scoped_order(raw, &roots, Some(&scope))?;
        let lowered = raw.lower_bound(s, order, &pairs)?;
        let (left, right) = (lowered.term(s, left)?, lowered.term(s, right)?);
        let mut holds = s.eq(left, right);
        for &guard in &application.context {
            let term = lowered.term(s, guard)?;
            holds = s.and2(holds, term);
        }
        point.clauses.assert(label, holds);
        Ok(())
    }
}
