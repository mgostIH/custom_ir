//! Immutable lexical ancestry and the allowed uses of scoped judgments.
//! A local hypothesis is not evidence that the hypothesis is true at entry.

use super::{
    BinderId, CheckedSubstitution, Error, ExprId, RawExprArena, RawKind, RawSort, expr::fresh_arena,
};
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct ContextId {
    pub(super) arena: u32,
    pub(super) index: usize,
}

#[derive(Debug)]
struct Scope {
    parent: Option<usize>,
    start: usize,
    end: usize,
}

#[derive(Debug)]
pub struct ContextArena {
    id: u32,
    scopes: Vec<Scope>,
}

impl ContextArena {
    /// A single root (zero). A cycle, including one detached from the root,
    /// cannot receive a DFS interval. Parents need not be in input order.
    pub fn new(parents: &[Option<usize>]) -> Result<Self, Error> {
        Self::freeze(fresh_arena(), parents)
    }

    pub(super) fn freeze(id: u32, parents: &[Option<usize>]) -> Result<Self, Error> {
        if parents.first() != Some(&None) {
            return Err(Error::InvalidContext);
        }
        let mut children = vec![Vec::new(); parents.len()];
        for (i, &parent) in parents.iter().enumerate().skip(1) {
            let parent = parent.ok_or(Error::InvalidContext)?;
            children
                .get_mut(parent)
                .ok_or(Error::InvalidContext)?
                .push(i);
        }
        let mut scopes: Vec<_> = parents
            .iter()
            .map(|&parent| Scope {
                parent,
                start: 0,
                end: 0,
            })
            .collect();
        let mut stack = vec![(0, false)];
        let mut time = 0;
        while let Some((i, leaving)) = stack.pop() {
            if leaving {
                scopes[i].end = time;
            } else {
                scopes[i].start = time;
                time += 1;
                stack.push((i, true));
                stack.extend(children[i].iter().rev().map(|&j| (j, false)));
            }
        }
        if time != parents.len() {
            return Err(Error::InvalidContext);
        }
        Ok(Self { id, scopes })
    }

    pub(super) fn storage_bytes(&self) -> usize {
        self.scopes.capacity() * size_of::<Scope>()
    }

    pub fn id(&self, index: usize) -> Result<ContextId, Error> {
        if index >= self.scopes.len() {
            return Err(Error::InvalidContext);
        }
        Ok(ContextId {
            arena: self.id,
            index,
        })
    }

    fn scope(&self, id: ContextId) -> Result<&Scope, Error> {
        if id.arena != self.id {
            return Err(Error::InvalidContext);
        }
        Ok(&self.scopes[id.index])
    }

    /// Parent slots in declaration order. Export the indices, not the
    /// process-local scope guard or traversal timestamps.
    pub fn parents(&self) -> impl ExactSizeIterator<Item = Option<usize>> + '_ {
        self.scopes.iter().map(|scope| scope.parent)
    }

    pub fn contains(&self, outer: ContextId, inner: ContextId) -> bool {
        let (Ok(a), Ok(b)) = (self.scope(outer), self.scope(inner)) else {
            return false;
        };
        (a.start..a.end).contains(&b.start)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Judgment {
    TermEq(ExprId, ExprId),
    CondEq {
        guard: ExprId,
        left: ExprId,
        right: ExprId,
    },
    Implies(ExprId, ExprId),
    DefExt(ExprId, ExprId),
    ProjExt(ExprId, ExprId),
    SatPreserving(ExprId, ExprId),
    Refutation(ExprId),
}

impl Judgment {
    fn map(self, mut f: impl FnMut(ExprId) -> Result<ExprId, Error>) -> Result<Self, Error> {
        Ok(match self {
            Self::TermEq(a, b) => Self::TermEq(f(a)?, f(b)?),
            Self::CondEq { guard, left, right } => Self::CondEq {
                guard: f(guard)?,
                left: f(left)?,
                right: f(right)?,
            },
            Self::Implies(a, b) => Self::Implies(f(a)?, f(b)?),
            Self::DefExt(a, b) => Self::DefExt(f(a)?, f(b)?),
            Self::ProjExt(a, b) => Self::ProjExt(f(a)?, f(b)?),
            Self::SatPreserving(a, b) => Self::SatPreserving(f(a)?, f(b)?),
            Self::Refutation(a) => Self::Refutation(f(a)?),
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Use {
    Forward,
    Reverse,
    UnderNegation,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProofNodeId {
    arena: u32,
    index: usize,
}

struct Fact {
    context: ContextId,
    judgment: Judgment,
    // None is premise-free; a root hypothesis is still an assumption.
    assumption: Option<ContextId>,
}

/// The table only admits backward proof edges. Binder scopes and proof
/// validity are checked independently: an in-scope term is not a premise.
pub struct ScopedFacts<'a> {
    id: u32,
    contexts: &'a ContextArena,
    raw: &'a mut RawExprArena,
    facts: Vec<Fact>,
    binders: HashMap<ExprId, (ContextId, bool)>,
}

impl<'a> ScopedFacts<'a> {
    pub fn new(contexts: &'a ContextArena, raw: &'a mut RawExprArena) -> Self {
        Self {
            id: fresh_arena(),
            contexts,
            raw,
            facts: Vec::new(),
            binders: HashMap::new(),
        }
    }

    pub fn next_id(&self) -> ProofNodeId {
        ProofNodeId {
            arena: self.id,
            index: self.facts.len(),
        }
    }

    fn get(&self, at: ContextId, id: ProofNodeId) -> Result<&Fact, Error> {
        if id.arena != self.id {
            return Err(Error::InvalidContext);
        }
        self.facts
            .get(id.index)
            .filter(|f| self.contexts.contains(f.context, at))
            .ok_or(Error::InvalidContext)
    }

    pub fn judgment(&self, at: ContextId, id: ProofNodeId) -> Result<Judgment, Error> {
        Ok(self.get(at, id)?.judgment)
    }

    fn check(&self, at: ContextId, judgment: Judgment) -> Result<(), Error> {
        self.contexts.scope(at)?;
        let expected = match judgment {
            Judgment::TermEq(a, _) => self.raw.sort(a)?,
            Judgment::CondEq { guard, left, right } => {
                if self.raw.sort(guard)? != RawSort::Bool
                    || self.raw.sort(left)? != self.raw.sort(right)?
                {
                    return Err(Error::InvalidTerm);
                }
                self.raw.sort(left)?
            }
            Judgment::Implies(..)
            | Judgment::DefExt(..)
            | Judgment::ProjExt(..)
            | Judgment::SatPreserving(..)
            | Judgment::Refutation(_) => RawSort::Bool,
        };
        let mut roots = Vec::with_capacity(3);
        judgment.map(|id| {
            if !matches!(judgment, Judgment::CondEq { .. }) && self.raw.sort(id)? != expected {
                return Err(Error::InvalidTerm);
            }
            roots.push(id);
            Ok(id)
        })?;
        for id in self.raw.topological(&roots)? {
            if matches!(self.raw.node(id)?.kind, RawKind::Bound(_))
                && !self
                    .binders
                    .get(&id)
                    .is_some_and(|&(scope, _)| self.contexts.contains(scope, at))
            {
                return Err(Error::IndexCapture);
            }
        }
        Ok(())
    }

    fn push(
        &mut self,
        context: ContextId,
        judgment: Judgment,
        assumption: Option<ContextId>,
    ) -> Result<ProofNodeId, Error> {
        self.check(context, judgment)?;
        let id = self.next_id();
        self.facts.push(Fact {
            context,
            judgment,
            assumption,
        });
        Ok(id)
    }

    pub fn assume(&mut self, at: ContextId, judgment: Judgment) -> Result<ProofNodeId, Error> {
        self.push(at, judgment, Some(at))
    }

    pub fn reflexive(&mut self, at: ContextId, value: ExprId) -> Result<ProofNodeId, Error> {
        self.push(at, Judgment::TermEq(value, value), None)
    }

    pub fn introduce(&mut self, at: ContextId, binder: BinderId) -> Result<(), Error> {
        self.contexts.scope(at)?;
        self.raw.node(binder.expr())?;
        if self.binders.contains_key(&binder.expr()) {
            return Err(Error::IndexCapture);
        }
        self.binders.insert(binder.expr(), (at, false));
        Ok(())
    }

    pub fn weaken(&mut self, at: ContextId, source: ProofNodeId) -> Result<ProofNodeId, Error> {
        let f = self.get(at, source)?;
        self.push(at, f.judgment, f.assumption)
    }

    /// Only equality is substitutive. Directional reductions stay directional
    /// and a conditional equality needs a visible proof of its exact guard.
    pub fn derive(
        &mut self,
        at: ContextId,
        source: ProofNodeId,
        usage: Use,
        guard: Option<ProofNodeId>,
    ) -> Result<ProofNodeId, Error> {
        let f = self.get(at, source)?;
        let mut assumption = f.assumption;
        let judgment = if let Judgment::CondEq {
            guard: g,
            left,
            right,
        } = f.judgment
        {
            let proof = self.get(at, guard.ok_or(Error::InvalidContext)?)?;
            let Judgment::TermEq(actual, value) = proof.judgment else {
                return Err(Error::InvalidContext);
            };
            if g != actual || self.raw.node(value)?.kind != RawKind::Bool(true) {
                return Err(Error::InvalidContext);
            }
            if let Some(scope) = proof.assumption
                && assumption.is_none_or(|outer| self.contexts.contains(outer, scope))
            {
                assumption = Some(scope);
            }
            Judgment::TermEq(left, right)
        } else {
            if guard.is_some() {
                return Err(Error::InvalidContext);
            }
            f.judgment
        };
        let conclusion = match (judgment, usage) {
            (j, Use::Forward) => j,
            (Judgment::TermEq(a, b), Use::Reverse) => Judgment::TermEq(b, a),
            (Judgment::TermEq(a, b), Use::UnderNegation) if self.raw.sort(a)? == RawSort::Bool => {
                Judgment::TermEq(
                    self.raw.apply(super::RawOp::Not, &[a])?,
                    self.raw.apply(super::RawOp::Not, &[b])?,
                )
            }
            _ => return Err(Error::InvalidContext),
        };
        self.push(at, conclusion, assumption)
    }

    pub fn instantiate(
        &mut self,
        at: ContextId,
        source: ProofNodeId,
        binder: BinderId,
        value: ExprId,
    ) -> Result<ProofNodeId, Error> {
        let f = self.get(at, source)?;
        let (judgment, assumption) = (f.judgment, f.assumption);
        let Some(&(scope, false)) = self.binders.get(&binder.expr()) else {
            return Err(Error::IndexCapture);
        };
        // A hypothesis introduced at the arbitrary index cannot itself be generalized.
        if !self.contexts.contains(scope, at)
            || assumption.is_some_and(|a| self.contexts.contains(scope, a))
        {
            return Err(Error::InvalidContext);
        }
        let instance =
            judgment.map(|body| CheckedSubstitution::instantiate(self.raw, binder, body, value))?;
        self.push(at, instance, assumption)
    }

    pub fn open_witness(&mut self, at: ContextId, binder: BinderId) -> Result<(), Error> {
        if self.contexts.scope(at)?.parent.is_none() {
            return Err(Error::InvalidContext);
        }
        self.introduce(at, binder)?;
        self.binders.insert(binder.expr(), (at, true));
        Ok(())
    }

    pub fn close_witness(
        &mut self,
        witness: BinderId,
        source: ProofNodeId,
    ) -> Result<ProofNodeId, Error> {
        let Some(&(scope, true)) = self.binders.get(&witness.expr()) else {
            return Err(Error::IndexCapture);
        };
        let parent = self.contexts.id(self
            .contexts
            .scope(scope)?
            .parent
            .ok_or(Error::InvalidContext)?)?;
        let fact = self.get(scope, source)?;
        if fact
            .assumption
            .is_some_and(|a| !self.contexts.contains(a, parent))
        {
            return Err(Error::InvalidContext);
        }
        self.push(parent, fact.judgment, fact.assumption)
    }
}
