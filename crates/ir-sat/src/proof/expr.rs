//! The pre-rewrite statement DAG. There is deliberately no `from_term`:
//! solver constructors can discard whole subexpressions, including binders.

use super::{BvVal, Error, Sort, Term, Terms};
use std::{
    collections::{HashMap, HashSet},
    num::NonZeroU16,
    sync::{
        Arc,
        atomic::{AtomicU32, Ordering},
    },
};

pub(super) fn fresh_arena() -> u32 {
    static NEXT: AtomicU32 = AtomicU32::new(1);
    NEXT.try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
        .expect("semantic arena identity space exhausted")
}

/// Array indices in the live SMT profile are exactly 1 through 64 bits.
/// ```compile_fail
/// use ir_sat::proof::RawOp;
/// use std::num::NonZeroU16;
/// let op = RawOp::ConstArray(NonZeroU16::new(65).expect("nonzero"));
/// ```
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct ArrayIndexWidth(NonZeroU16);

impl TryFrom<NonZeroU16> for ArrayIndexWidth {
    type Error = Error;

    fn try_from(width: NonZeroU16) -> Result<Self, Error> {
        if width.get() > 64 {
            return Err(Error::Unsupported("array index wider than 64 bits".into()));
        }
        Ok(Self(width))
    }
}

impl ArrayIndexWidth {
    pub fn get(self) -> u16 {
        self.0.get()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum RawSort {
    Bool,
    Bv(NonZeroU16),
    Array {
        index: ArrayIndexWidth,
        value: NonZeroU16,
    },
}

impl RawSort {
    pub fn bv(width: u16) -> Result<Self, Error> {
        Ok(Self::Bv(NonZeroU16::new(width).ok_or(Error::InvalidTerm)?))
    }

    pub fn width(self) -> Result<u16, Error> {
        if let Self::Bv(w) = self {
            Ok(w.get())
        } else {
            Err(Error::InvalidTerm)
        }
    }

    pub(super) fn solver_sort(self) -> Sort {
        match self {
            Self::Bool => Sort::Bool,
            Self::Bv(w) => Sort::BitVec(w.get().into()),
            Self::Array { index, value } => Sort::Array {
                index: index.get().into(),
                value: value.get().into(),
            },
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ExprId {
    arena: u32,
    index: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DeclId(ExprId);

impl ExprId {
    /// Dense, child-first node number within the supplied raw DAG. The
    /// process-local arena guard is deliberately not a portable identifier.
    pub fn index(self) -> u32 {
        self.index
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BinderId(ExprId);

impl DeclId {
    pub fn expr(self) -> ExprId {
        self.0
    }
}
impl BinderId {
    pub fn expr(self) -> ExprId {
        self.0
    }
}

/// The core used by the proof rules and by `word::lower` for pure IR.
/// Comparisons produce Bool, never the machine encoding bv1.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum RawOp {
    Not,
    And,
    Or,
    Xor,
    Implies,
    Eq,
    Ite,
    BvNot,
    BvNeg,
    BvAnd,
    BvOr,
    BvXor,
    Add,
    Sub,
    Mul,
    UDiv,
    SDiv,
    URem,
    SRem,
    Shl,
    LShr,
    AShr,
    Rol,
    Ror,
    Ult,
    Ule,
    Slt,
    Sle,
    Concat,
    Extract { hi: u16, lo: u16 },
    Zext(u16),
    Sext(u16),
    Select,
    Store,
    ConstArray(ArrayIndexWidth),
}

impl RawOp {
    fn result(self, args: &[RawSort]) -> Result<RawSort, Error> {
        use RawOp::*;
        use RawSort::{Array, Bool, Bv};
        let invalid = Error::InvalidTerm;
        match (self, args) {
            (Not, [Bool]) | (And | Or | Xor | Implies, [Bool, Bool]) => Ok(Bool),
            (Eq, [a, b]) if a == b => Ok(Bool),
            (Ite, [Bool, a, b]) if a == b => Ok(*a),
            (BvNot | BvNeg, [a @ Bv(_)]) => Ok(*a),
            (
                BvAnd | BvOr | BvXor | Add | Sub | Mul | UDiv | SDiv | URem | SRem | Shl | LShr
                | AShr | Rol | Ror,
                [a @ Bv(_), b],
            ) if a == b => Ok(*a),
            (Ult | Ule | Slt | Sle, [a @ Bv(_), b]) if a == b => Ok(Bool),
            (Concat, [a, b]) => RawSort::bv(a.width()?.checked_add(b.width()?).ok_or(invalid)?),
            (Extract { hi, lo }, [a]) if lo <= hi && hi < a.width()? => RawSort::bv(hi - lo + 1),
            (Zext(n) | Sext(n), [a]) => RawSort::bv(a.width()?.checked_add(n).ok_or(invalid)?),
            (Select, [Array { index, value }, Bv(i)]) if index.get() == i.get() => Ok(Bv(*value)),
            (Store, [a @ Array { index, value }, Bv(i), Bv(v)])
                if index.get() == i.get() && value == v =>
            {
                Ok(*a)
            }
            (ConstArray(index), [Bv(value)]) => Ok(Array {
                index,
                value: *value,
            }),
            _ => Err(invalid),
        }
    }

    fn lower(self, s: &mut Terms, a: &[Term]) -> Term {
        use RawOp::*;
        match self {
            Not => s.not(a[0]),
            And => s.and2(a[0], a[1]),
            Or => s.or2(a[0], a[1]),
            Xor => s.xor(a[0], a[1]),
            Implies => s.implies(a[0], a[1]),
            Eq => s.eq(a[0], a[1]),
            Ite => s.ite(a[0], a[1], a[2]),
            BvNot => s.bvnot(a[0]),
            BvNeg => s.bvneg(a[0]),
            BvAnd => s.bvand(a[0], a[1]),
            BvOr => s.bvor(a[0], a[1]),
            BvXor => s.bvxor(a[0], a[1]),
            Add => s.bvadd(a[0], a[1]),
            Sub => s.bvsub(a[0], a[1]),
            Mul => s.bvmul(a[0], a[1]),
            UDiv => s.bvudiv(a[0], a[1]),
            SDiv => s.bvsdiv(a[0], a[1]),
            URem => s.bvurem(a[0], a[1]),
            SRem => s.bvsrem(a[0], a[1]),
            Shl => s.bvshl(a[0], a[1]),
            LShr => s.bvlshr(a[0], a[1]),
            AShr => s.bvashr(a[0], a[1]),
            Rol => s.bvrol(a[0], a[1]),
            Ror => s.bvror(a[0], a[1]),
            Ult => s.bvult(a[0], a[1]),
            Ule => s.bvule(a[0], a[1]),
            Slt => s.bvslt(a[0], a[1]),
            Sle => s.bvsle(a[0], a[1]),
            Concat => s.concat(a[0], a[1]),
            Extract { hi, lo } => s.extract(a[0], hi.into(), lo.into()),
            Zext(n) => s.zext(a[0], n.into()),
            Sext(n) => s.sext(a[0], n.into()),
            Select => s.select(a[0], a[1]),
            Store => s.store(a[0], a[1], a[2]),
            ConstArray(index) => s.const_array(index.get().into(), a[0]),
        }
    }
}

#[derive(Debug, Eq, PartialEq, Hash)]
pub enum RawKind {
    Bool(bool),
    Bv(BvVal),
    Declaration(String),
    Bound(String),
    Apply(RawOp),
}

#[derive(Debug, Eq, PartialEq, Hash)]
pub struct RawNode {
    pub sort: RawSort,
    pub kind: RawKind,
    args: Arguments,
}

// The public scalar grammar has at most three operands. Only private
// symbolic checker frames need ordered variadic And/Or occurrences.
#[derive(Debug, Eq, PartialEq, Hash)]
enum Arguments {
    Inline([ExprId; 3], u8),
    Frame(Box<[ExprId]>),
}

impl RawNode {
    pub fn args(&self) -> &[ExprId] {
        match &self.args {
            Arguments::Inline(args, n) => &args[..*n as usize],
            Arguments::Frame(args) => args,
        }
    }
}

#[derive(Debug)]
pub struct RawExprArena {
    id: u32,
    nodes: Vec<Arc<RawNode>>,
    intern: HashMap<Arc<RawNode>, ExprId>,
}

impl Default for RawExprArena {
    fn default() -> Self {
        Self::new()
    }
}

impl RawExprArena {
    pub fn new() -> Self {
        Self {
            id: fresh_arena(),
            nodes: Vec::new(),
            intern: HashMap::new(),
        }
    }

    pub fn nodes(&self) -> impl ExactSizeIterator<Item = (ExprId, &RawNode)> {
        self.nodes.iter().enumerate().map(|(index, node)| {
            (
                ExprId {
                    arena: self.id,
                    index: index as u32,
                },
                node.as_ref(),
            )
        })
    }

    pub fn node(&self, id: ExprId) -> Result<&RawNode, Error> {
        if id.arena != self.id {
            return Err(Error::InvalidTerm);
        }
        Ok(&self.nodes[id.index as usize])
    }

    pub fn sort(&self, id: ExprId) -> Result<RawSort, Error> {
        Ok(self.node(id)?.sort)
    }

    fn insert(&mut self, sort: RawSort, kind: RawKind, args: &[ExprId]) -> ExprId {
        let fresh = matches!(kind, RawKind::Declaration(_) | RawKind::Bound(_));
        let args = if args.len() <= 3 {
            let mut short = [ExprId { arena: 0, index: 0 }; 3];
            short[..args.len()].copy_from_slice(args);
            Arguments::Inline(short, args.len() as u8)
        } else {
            Arguments::Frame(args.into())
        };
        let node = RawNode { sort, kind, args };
        if !fresh && let Some(&id) = self.intern.get(&node) {
            return id;
        }
        let id = ExprId {
            arena: self.id,
            index: self
                .nodes
                .len()
                .try_into()
                .expect("raw expression space exhausted"),
        };
        let node = Arc::new(node);
        if !fresh {
            self.intern.insert(Arc::clone(&node), id);
        }
        self.nodes.push(node);
        id
    }

    pub fn declare(&mut self, name: impl Into<String>, sort: RawSort) -> DeclId {
        DeclId(self.insert(sort, RawKind::Declaration(name.into()), &[]))
    }

    pub fn binder(&mut self, name: impl Into<String>, sort: RawSort) -> BinderId {
        BinderId(self.insert(sort, RawKind::Bound(name.into()), &[]))
    }

    pub fn boolean(&mut self, value: bool) -> ExprId {
        self.insert(RawSort::Bool, RawKind::Bool(value), &[])
    }

    pub fn bv(&mut self, value: BvVal) -> ExprId {
        let width = u16::try_from(value.width())
            .ok()
            .and_then(NonZeroU16::new)
            .expect("BvVal width");
        self.insert(RawSort::Bv(width), RawKind::Bv(value), &[])
    }

    pub fn apply(&mut self, op: RawOp, args: &[ExprId]) -> Result<ExprId, Error> {
        if args.len() > 3 {
            return Err(Error::InvalidTerm);
        }
        let mut sorts = [RawSort::Bool; 3];
        for (sort, &id) in sorts.iter_mut().zip(args) {
            *sort = self.sort(id)?;
        }
        let sort = op.result(&sorts[..args.len()])?;
        Ok(self.insert(sort, RawKind::Apply(op), args))
    }

    pub(super) fn frame(&mut self, op: RawOp, args: &[ExprId]) -> Result<ExprId, Error> {
        if args.len() > 2 && matches!(op, RawOp::And | RawOp::Or) {
            for &id in args {
                if self.sort(id)? != RawSort::Bool {
                    return Err(Error::InvalidTerm);
                }
            }
            return Ok(self.insert(RawSort::Bool, RawKind::Apply(op), args));
        }
        self.apply(op, args)
    }

    /// Dense, child-first IDs allow an iterative mark followed by a linear
    /// sweep. Shared children are visited once even in a diamond chain.
    pub fn topological(&self, roots: &[ExprId]) -> Result<Vec<ExprId>, Error> {
        let mut seen = vec![false; self.nodes.len()];
        let mut stack = roots.to_vec();
        let mut order = Vec::new();
        while let Some(id) = stack.pop() {
            let node = self.node(id)?;
            if !std::mem::replace(&mut seen[id.index as usize], true) {
                stack.extend_from_slice(node.args());
            }
        }
        for (index, marked) in seen.into_iter().enumerate() {
            if marked {
                order.push(ExprId {
                    arena: self.id,
                    index: index as u32,
                });
            }
        }
        Ok(order)
    }

    pub fn lower(&self, s: &mut Terms, roots: &[ExprId]) -> Result<Lowering, Error> {
        self.lower_bound(s, self.topological(roots)?, &[])
    }

    pub(super) fn lower_bound(
        &self,
        s: &mut Terms,
        order: Vec<ExprId>,
        bindings: &[(DeclId, Term)],
    ) -> Result<Lowering, Error> {
        let mut bound = HashMap::with_capacity(bindings.len());
        for &(decl, term) in bindings {
            if term.index() >= s.len()
                || self.sort(decl.0)?.solver_sort() != s.sort(term)
                || bound.insert(decl.0.index, term).is_some()
            {
                return Err(Error::InvalidTerm);
            }
        }
        // Machine substitutions may legitimately alias. Only an injective
        // renaming preserves independent raw declarations for standalone VCs.
        let mut variables = HashSet::new();
        let independent = bound.values().all(|&t| s.is_var(t) && variables.insert(t));
        let mut lowering = Lowering {
            raw: self.id,
            solver: s.arena_id(),
            independent_invocation: independent.then(fresh_arena),
            terms: Vec::with_capacity(order.len()),
        };
        for id in order {
            let n = self.node(id)?;
            let term = match &n.kind {
                RawKind::Bool(b) => s.bool_val(*b),
                RawKind::Bv(v) => s.bv(v.clone()),
                RawKind::Declaration(name) | RawKind::Bound(name) => bound
                    .get(&id.index)
                    .copied()
                    .unwrap_or_else(|| s.declare(name, n.sort.solver_sort())),
                RawKind::Apply(op) => {
                    let args = n.args();
                    let child =
                        |i: usize| lowering.lookup(args[i].index).expect("topological child");
                    let a = child(0);
                    match args.len() {
                        1 => op.lower(s, &[a]),
                        2 => op.lower(s, &[a, child(1)]),
                        _ if matches!(op, RawOp::And | RawOp::Or) => {
                            let roots: Vec<_> = (0..args.len()).map(child).collect();
                            if *op == RawOp::And {
                                s.and(&roots)
                            } else {
                                s.or(&roots)
                            }
                        }
                        _ => op.lower(s, &[a, child(1), child(2)]),
                    }
                }
            };
            lowering.terms.push((id.index, term));
        }
        Ok(lowering)
    }
}

/// Declaration provenance in a structured raw procedure. A binder is not
/// a free declaration: it has to be instantiated before entering a query.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RawOwner {
    Boundary,
    Local,
    Ghost,
    Auxiliary,
    Witness,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RawDeclaration {
    pub id: DeclId,
    pub scope: super::ContextId,
    pub owner: RawOwner,
}

/// Typed syntax and lexical ownership, independent of all solver arenas.
/// Construction uses the same checked DAG as `RawStatement` and lemmas.
#[derive(Debug)]
pub struct RawArena {
    expressions: RawExprArena,
    contexts: super::ContextArena,
    declarations: std::collections::BTreeMap<ExprId, RawDeclaration>,
}

impl RawArena {
    pub fn new(parents: &[Option<usize>]) -> Result<Self, Error> {
        Ok(Self {
            expressions: RawExprArena::new(),
            contexts: super::ContextArena::new(parents)?,
            declarations: Default::default(),
        })
    }

    pub fn expressions(&self) -> &RawExprArena {
        &self.expressions
    }
    pub fn contexts(&self) -> &super::ContextArena {
        &self.contexts
    }
    pub fn declarations(&self) -> impl Iterator<Item = &RawDeclaration> {
        self.declarations.values()
    }
    pub fn declaration(&self, id: DeclId) -> Result<&RawDeclaration, Error> {
        self.declarations.get(&id.expr()).ok_or(Error::InvalidTerm)
    }

    pub fn declare(
        &mut self,
        scope: super::ContextId,
        owner: RawOwner,
        name: impl Into<String>,
        sort: RawSort,
    ) -> Result<DeclId, Error> {
        if self.contexts.id(scope.index)? != scope
            || (owner == RawOwner::Boundary && scope.index != 0)
        {
            return Err(Error::InvalidContext);
        }
        let id = self.expressions.declare(name, sort);
        self.declarations
            .insert(id.expr(), RawDeclaration { id, scope, owner });
        Ok(id)
    }

    pub fn binder(&mut self, name: impl Into<String>, sort: RawSort) -> BinderId {
        self.expressions.binder(name, sort)
    }
    pub fn boolean(&mut self, value: bool) -> ExprId {
        self.expressions.boolean(value)
    }
    pub fn bv(&mut self, value: BvVal) -> ExprId {
        self.expressions.bv(value)
    }
    pub fn apply(&mut self, op: RawOp, args: &[ExprId]) -> Result<ExprId, Error> {
        self.expressions.apply(op, args)
    }

    pub(super) fn visible(
        &self,
        scope: super::ContextId,
        roots: &[ExprId],
        binder: Option<BinderId>,
    ) -> Result<(), Error> {
        if self.contexts.id(scope.index)? != scope {
            return Err(Error::InvalidContext);
        }
        for id in self.expressions.topological(roots)? {
            match &self.expressions.node(id)?.kind {
                RawKind::Declaration(_)
                    if !self.contexts.contains(self.declarations[&id].scope, scope) =>
                {
                    return Err(Error::InvalidContext);
                }
                RawKind::Bound(_) if binder.map(BinderId::expr) != Some(id) => {
                    return Err(Error::IndexCapture);
                }
                RawKind::Declaration(_)
                | RawKind::Bound(_)
                | RawKind::Apply(_)
                | RawKind::Bool(_)
                | RawKind::Bv(_) => (),
            }
        }
        Ok(())
    }

    pub(super) fn instantiate(
        &mut self,
        binder: BinderId,
        body: ExprId,
        value: ExprId,
    ) -> Result<ExprId, Error> {
        CheckedSubstitution::instantiate(&mut self.expressions, binder, body, value)
    }
}

/// A single invocation. Two lowerings deliberately get independent fresh
/// declarations. The map is a construction record, not a proof of rewriting.
#[derive(Debug)]
pub struct Lowering {
    raw: u32,
    solver: u64,
    pub(super) independent_invocation: Option<u32>,
    // Topological order is increasing raw index, with unreachable gaps.
    terms: Vec<(u32, Term)>,
}

impl Lowering {
    pub(super) fn check_arena(&self, raw: &RawExprArena, s: &Terms) -> Result<(), Error> {
        if self.raw != raw.id || self.solver != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        Ok(())
    }

    pub(super) fn storage_for(nodes: usize) -> usize {
        nodes * size_of::<(u32, Term)>()
    }

    fn lookup(&self, index: u32) -> Option<Term> {
        let slot = self.terms.binary_search_by_key(&index, |&(i, _)| i).ok()?;
        Some(self.terms[slot].1)
    }

    pub fn term(&self, s: &Terms, id: ExprId) -> Result<Term, Error> {
        if self.raw != id.arena || self.solver != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        self.lookup(id.index).ok_or(Error::InvalidTerm)
    }
}

#[derive(Debug)]
pub struct CheckedSubstitution {
    arena: u32,
    pairs: HashMap<ExprId, ExprId>,
}

impl CheckedSubstitution {
    pub fn new(raw: &RawExprArena, pairs: &[(DeclId, ExprId)]) -> Result<Self, Error> {
        let mut map = HashMap::with_capacity(pairs.len());
        for &(decl, value) in pairs {
            if raw.sort(decl.0)? != raw.sort(value)? || map.insert(decl.0, value).is_some() {
                return Err(Error::InvalidTerm);
            }
        }
        Ok(Self {
            arena: raw.id,
            pairs: map,
        })
    }

    pub fn apply(&self, raw: &mut RawExprArena, roots: &[ExprId]) -> Result<Vec<ExprId>, Error> {
        self.rebuild(raw, roots, None)
    }

    /// Alpha-rename the clause's binder *in the template only*. Replacement
    /// expressions are opaque: a free occurrence of the old index stays free.
    pub fn apply_under(
        &self,
        raw: &mut RawExprArena,
        binder: BinderId,
        body: ExprId,
    ) -> Result<(BinderId, ExprId), Error> {
        if self.arena != raw.id || body.arena != raw.id {
            return Err(Error::InvalidTerm);
        }
        let old = raw.node(binder.0)?;
        let RawKind::Bound(name) = &old.kind else {
            return Err(Error::IndexCapture);
        };
        let fresh = raw.binder(name.clone(), old.sort);
        let body = self.rebuild(raw, &[body], Some((binder.0, fresh.0)))?[0];
        Ok((fresh, body))
    }

    pub fn instantiate(
        raw: &mut RawExprArena,
        binder: BinderId,
        body: ExprId,
        value: ExprId,
    ) -> Result<ExprId, Error> {
        if raw.sort(binder.0)? != raw.sort(value)? || raw.topological(&[value])?.contains(&binder.0)
        {
            return Err(Error::IndexCapture);
        }
        Ok(Self::new(raw, &[])?.rebuild(raw, &[body], Some((binder.0, value)))?[0])
    }

    fn rebuild(
        &self,
        raw: &mut RawExprArena,
        roots: &[ExprId],
        bound: Option<(ExprId, ExprId)>,
    ) -> Result<Vec<ExprId>, Error> {
        if self.arena != raw.id {
            return Err(Error::InvalidTerm);
        }
        let mut result = vec![None; raw.nodes.len()];
        for id in raw.topological(roots)? {
            let node = raw.node(id)?;
            let new = if let Some((_, replacement)) = bound.filter(|(key, _)| *key == id) {
                replacement
            } else if let Some(&replacement) = self.pairs.get(&id) {
                replacement
            } else if let RawKind::Apply(op) = node.kind {
                let mut short = [id; 3];
                let mut frame;
                let args = if let Some(args) = short.get_mut(..node.args().len()) {
                    args
                } else {
                    frame = vec![id; node.args().len()];
                    &mut frame[..]
                };
                for (a, child) in args.iter_mut().zip(node.args()) {
                    *a = result[child.index as usize].expect("topological child");
                }
                if args == node.args() {
                    id
                } else {
                    raw.frame(op, args)?
                }
            } else {
                id
            };
            result[id.index as usize] = Some(new);
        }
        Ok(roots
            .iter()
            .map(|id| result[id.index as usize].expect("root"))
            .collect())
    }
}

#[test]
fn substitute_preserves_repeated_variadic_frame_positions() -> Result<(), Error> {
    let mut raw = RawExprArena::new();
    let x = raw.declare("x", RawSort::Bool);
    let no = raw.boolean(false);
    let yes = raw.boolean(true);
    let frame = raw.frame(RawOp::And, &[x.expr(), yes, x.expr(), yes])?;
    let image = CheckedSubstitution::new(&raw, &[(x, no)])?.apply(&mut raw, &[frame])?;
    assert_eq!(raw.node(image[0])?.args(), &[no, yes, no, yes]);
    Ok(())
}

#[test]
fn rejected_width_and_foreign_substitution_leave_the_arena_unchanged() -> Result<(), Error> {
    let mut raw = RawExprArena::new();
    let wide = raw.bv(BvVal::zero(u16::MAX.into()));
    let bit = raw.bv(BvVal::from_bool(true));
    let binder = raw.binder("i", RawSort::Bool);
    let mut other = RawExprArena::new();
    let foreign = other.boolean(true);
    let size = raw.nodes.len();
    assert_eq!(raw.sort(wide)?, RawSort::bv(u16::MAX)?);
    assert_eq!(
        raw.apply(RawOp::Concat, &[wide, bit]),
        Err(Error::InvalidTerm)
    );
    assert_eq!(raw.apply(RawOp::Zext(2), &[wide]), Err(Error::InvalidTerm));
    for (substitution, body) in [
        (CheckedSubstitution::new(&other, &[])?, binder.expr()),
        (CheckedSubstitution::new(&raw, &[])?, foreign),
    ] {
        assert_eq!(
            substitution.apply_under(&mut raw, binder, body),
            Err(Error::InvalidTerm)
        );
    }
    assert_eq!(raw.nodes.len(), size);
    Ok(())
}
