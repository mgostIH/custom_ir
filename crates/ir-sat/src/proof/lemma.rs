//! Open equations over the pre-rewrite DAG. No solver term, local hypothesis
//! or deserialized judgment is a constructor for either proof object.

use super::{
    AttemptBudget, CheckedSubstitution, DeclId, Error, ExprId, Goal, LiveExpr, Origin, Procedure,
    RawExprArena, RawKind, RawSort, Solver, State, Term, Work, budget::terms_over_limit,
    expr::fresh_arena,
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

/// Live block-entry instance of a sealed application. `consequence` always
/// keeps its guard, even if a script later discards the point obligations.
#[derive(Clone, Copy, Debug)]
pub struct GuardedEquality {
    lemma: TheoremId,
    block: BlockId,
    owner: LiveExpr,
    guard: LiveExpr,
    consequence: LiveExpr,
}

impl GuardedEquality {
    pub fn lemma(&self) -> TheoremId {
        self.lemma
    }
    /// The point's block and its procedure's arena-bound entry RAM identity.
    pub fn site(&self) -> (BlockId, LiveExpr) {
        (self.block, self.owner)
    }
    pub fn guard(&self) -> LiveExpr {
        self.guard
    }
    pub fn consequence(&self) -> LiveExpr {
        self.consequence
    }
}

pub(super) fn unlimited() -> AttemptBudget {
    AttemptBudget::new(Work::UNLIMITED, u64::MAX)
}

pub(super) fn clean(s: &Solver) -> Result<(), Error> {
    if !s.assertions().is_empty() {
        return Err(Error::AmbientAssertions);
    }
    if terms_over_limit(s) {
        return Err(sat_smt::Reason::TermLimit.into());
    }
    Ok(())
}

pub(super) fn reserve(s: &Solver, attempt: &mut AttemptBudget, nodes: usize) -> Result<(), Error> {
    clean(s)?;
    Ok(attempt.reserve_nodes(s.len(), nodes)?)
}

pub(super) fn lower_charged(
    raw: &RawExprArena,
    s: &mut Solver,
    order: Vec<ExprId>,
    bindings: &[(DeclId, Term)],
    prepaid: usize,
    attempt: &mut AttemptBudget,
) -> Result<super::Lowering, Error> {
    let before = s.len();
    let result = raw.lower_bound(s, order, bindings);
    let extra = s.len().saturating_sub(before).saturating_sub(prepaid);
    if extra > 0 {
        attempt.charge_batch(Work {
            expression_nodes: extra as u64,
            ..Work::default()
        })?;
    }
    reserve(s, attempt, 0)?;
    result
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

fn inhabited(s: &mut Solver, premises: &[Term], attempt: &mut AttemptBudget) -> Result<(), Error> {
    if premises.is_empty() {
        return Ok(());
    }
    super::telemetry::kind(super::QueryKind::Witness);
    match attempt.query(s, premises)? {
        SolveResult::Sat(_) => Ok(()),
        SolveResult::Unsat(_) => Err(Error::EmptyDomain(Origin::Entry)),
        SolveResult::Unknown(reason) => Err(reason.into()),
    }
}

fn refute(s: &mut Solver, roots: &[Term], attempt: &mut AttemptBudget) -> Result<UnsatCert, Error> {
    super::telemetry::kind(super::QueryKind::Lemma);
    match attempt.query(s, roots)? {
        SolveResult::Unsat(proof) => Ok(proof),
        SolveResult::Sat(_) => Err(Error::Refuted {
            from: Origin::Entry,
            goal: Goal::Assertion,
        }),
        SolveResult::Unknown(reason) => Err(reason.into()),
    }
}

pub(super) fn lemma_retained_bytes(
    parameters: usize,
    premises: usize,
    dependencies: usize,
) -> usize {
    size_of::<CheckedTermLemma>()
        + parameters * size_of::<TypedParameter>()
        + premises * size_of::<ExprId>()
        + dependencies * size_of::<TheoremId>()
}

impl CheckedTermLemma {
    pub(super) fn retained_bytes(&self) -> usize {
        lemma_retained_bytes(
            self.statement.parameters.len(),
            self.statement.premises.len(),
            self.dependencies.len(),
        )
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
        self.prove_with_budget(raw, s, instances, &mut unlimited())
    }

    pub fn prove_with_budget(
        self,
        raw: &RawExprArena,
        s: &mut Solver,
        instances: &[LemmaApplication],
        attempt: &mut AttemptBudget,
    ) -> Result<CheckedTermLemma, Error> {
        reserve(s, attempt, 0)?;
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
        let lemma_bytes = lemma_retained_bytes(
            self.parameters.len(),
            self.premises.len(),
            dependencies.len(),
        );
        attempt.reserve(
            Work::default(),
            super::Peaks {
                retained_bytes: lemma_bytes as u64,
                ..super::Peaks::default()
            },
        )?;
        let before_lower = s.len();
        reserve(s, attempt, order.len() + instances.len() + 2)?;
        let lowering = lower_charged(raw, s, order.clone(), &[], order.len(), attempt)?;
        let after_lower = s.len();
        let mut assumptions = self
            .premises
            .iter()
            .map(|&id| lowering.term(s, id))
            .collect::<Result<Vec<_>, _>>()?;
        inhabited(s, &assumptions, attempt)?;
        for instance in instances {
            let (a, b) = instance.conclusion;
            let (a, b) = (lowering.term(s, a)?, lowering.term(s, b)?);
            assumptions.push(s.eq(a, b));
        }
        let (left, right) = (lowering.term(s, self.lhs)?, lowering.term(s, self.rhs)?);
        let eq = s.eq(left, right);
        assumptions.push(s.not(eq));
        let _ = before_lower;
        let post_extra = s
            .len()
            .saturating_sub(after_lower)
            .saturating_sub(instances.len() + 2);
        if post_extra > 0 {
            attempt.charge_batch(Work {
                expression_nodes: post_extra as u64,
                ..Work::default()
            })?;
        }
        let derivation = refute(s, &assumptions, attempt)?;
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
        self.use_lemma_with_budget(raw, s, pairs, context, direction, &mut unlimited())
    }

    pub fn use_lemma_with_budget(
        &self,
        raw: &mut RawExprArena,
        s: &mut Solver,
        pairs: &[(DeclId, ExprId)],
        context: &[ExprId],
        direction: Direction,
        attempt: &mut AttemptBudget,
    ) -> Result<LemmaApplication, Error> {
        reserve(s, attempt, 0)?;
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
        let order = scoped_order(raw, &roots, None)?;
        let sides = [stmt.lhs, stmt.rhs];
        reserve(s, attempt, raw.topological(&sides)?.len())?;
        if !context.is_empty() || !stmt.premises.is_empty() {
            // Lower replacements and context together, then bind *only* the
            // formal occurrences in the guard templates. Nothing is interned
            // in the caller's raw DAG until every side condition has passed.
            let guards = raw.topological(&stmt.premises)?;
            let order_len = order.len();
            let guards_len = guards.len();
            reserve(s, attempt, order_len + guards_len + stmt.premises.len())?;
            let lowered = lower_charged(raw, s, order, &[], order_len, attempt)?;
            let mut assumptions = context
                .iter()
                .map(|&id| lowered.term(s, id))
                .collect::<Result<Vec<_>, _>>()?;
            inhabited(s, &assumptions, attempt)?;
            let replacements = pairs
                .iter()
                .map(|&(key, value)| Ok((key, lowered.term(s, value)?)))
                .collect::<Result<Vec<_>, Error>>()?;
            let instantiated = lower_charged(raw, s, guards, &replacements, guards_len, attempt)?;
            for &id in &stmt.premises {
                let term = instantiated.term(s, id)?;
                if !assumptions.contains(&term) {
                    assumptions.push(s.not(term));
                    refute(s, &assumptions, attempt)?;
                    assumptions.pop();
                }
            }
        }
        let app_bytes = size_of::<LemmaApplication>()
            + std::mem::size_of_val(pairs)
            + std::mem::size_of_val(context);
        attempt.reserve(
            Work::default(),
            super::Peaks {
                retained_bytes: app_bytes as u64,
                ..super::Peaks::default()
            },
        )?;
        reserve(s, attempt, 0)?;
        let actual = substitution.apply(raw, &sides)?;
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

    /// Congruence in the same context. Replace every exact occurrence of
    /// the oriented source once; never rewrite inside its replacement.
    /// The result proves `root = rewritten` without another solver query.
    pub fn rewrite(
        &self,
        raw: &mut RawExprArena,
        root: ExprId,
        attempt: &mut AttemptBudget,
    ) -> Result<Self, Error> {
        let (source, target) = self.conclusion;
        let order = scoped_order(raw, &[root], None)?;
        if !order.contains(&source) {
            return Err(Error::InvalidTerm);
        }
        let rewrite_bytes = size_of::<LemmaApplication>()
            + self.substitution.len() * size_of::<(DeclId, ExprId)>()
            + self.context.len() * size_of::<ExprId>();
        attempt.reserve(
            Work::default(),
            super::Peaks {
                live_nodes: 0,
                retained_bytes: rewrite_bytes as u64,
            },
        )?;
        attempt.reserve_nodes(0, order.len())?;
        let mut changed = BTreeMap::from([(source, target)]);
        for id in order {
            if id == source {
                continue;
            }
            let node = raw.node(id)?;
            let RawKind::Apply(op) = node.kind else {
                continue;
            };
            let mut args = [id; 3];
            let args = &mut args[..node.args().len()];
            for (dst, arg) in args.iter_mut().zip(node.args()) {
                *dst = changed.get(arg).copied().unwrap_or(*arg);
            }
            if args != node.args() {
                changed.insert(id, raw.apply(op, args)?);
            }
        }
        Ok(Self {
            conclusion: (root, changed.get(&root).copied().unwrap_or(root)),
            ..self.clone()
        })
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
    /// Close this instance at a machine site. Only the local context is a
    /// CFG obligation. Return the checked implication, not a second equality
    /// goal and not an unchecked assumption on later paths.
    pub fn use_lemma(
        &mut self,
        s: &mut Solver,
        raw: &RawExprArena,
        block: BlockId,
        label: impl Into<String>,
        application: &LemmaApplication,
        bindings: &MachineBindings,
    ) -> Result<GuardedEquality, Error> {
        self.use_lemma_with_budget(
            s,
            raw,
            block,
            label,
            application,
            bindings,
            &mut unlimited(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn use_lemma_with_budget(
        &mut self,
        s: &mut Solver,
        raw: &RawExprArena,
        block: BlockId,
        label: impl Into<String>,
        application: &LemmaApplication,
        bindings: &MachineBindings,
        attempt: &mut AttemptBudget,
    ) -> Result<GuardedEquality, Error> {
        reserve(s, attempt, 0)?;
        if application.lemma.arena != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        let owner = LiveExpr::new(s, self.entry().ram());
        let point = self.point(s, block)?;
        let pairs = bind(point.state(), bindings)?;
        let scope = bindings.values().map(|d| d.expr()).collect();
        let (left, right) = application.conclusion;
        let mut roots = application.context.to_vec();
        roots.extend([left, right]);
        let order = scoped_order(raw, &roots, Some(&scope))?;
        let order_len = order.len();
        reserve(s, attempt, order_len + application.context.len() + 2)?;
        let lowered = lower_charged(raw, s, order, &pairs, order_len, attempt)?;
        let after_lower = s.len();
        let (left, right) = (lowered.term(s, left)?, lowered.term(s, right)?);
        let equality = s.eq(left, right);
        let mut guard = s.tt();
        for &id in &application.context {
            let term = lowered.term(s, id)?;
            guard = s.and2(guard, term);
        }
        let consequence = s.implies(guard, equality);
        let extra = s
            .len()
            .saturating_sub(after_lower)
            .saturating_sub(application.context.len() + 2);
        if extra > 0 {
            attempt.charge_batch(Work {
                expression_nodes: extra as u64,
                ..Work::default()
            })?;
        }
        reserve(s, attempt, 0)?;
        if !application.context.is_empty() {
            point.clauses.assert(label, guard);
        }
        let equality = GuardedEquality {
            lemma: application.lemma,
            block,
            owner,
            guard: LiveExpr::new(s, guard),
            consequence: LiveExpr::new(s, consequence),
        };
        point.equalities.push(equality);
        Ok(equality)
    }
}
