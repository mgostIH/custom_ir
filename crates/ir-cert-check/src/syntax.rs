//! Raw terms. A declaration's table index, never its display name, is its identity.
use std::num::NonZeroU16;

use crate::CheckerBudget;
use crate::error::{ErrorLocation, Result, Section};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct DeclId(pub u32);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ExprId(pub u32);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Sort {
    Bool,
    Bv(NonZeroU16),
    Array {
        index: NonZeroU16,
        value: NonZeroU16,
    },
}

impl Sort {
    /// Ghost maps are logical maps, not implicit machine RAM.
    pub(crate) fn ghost(self, symbolic: bool) -> bool {
        matches!(self, Self::Bv(_))
            || (symbolic
                && matches!(self, Self::Array { index, value }
                if index.get() == 64 && matches!(value.get(), 8 | 64)))
    }
    pub(crate) fn check_width(self, max: u16, at: ErrorLocation) -> Result<()> {
        let width = match self {
            Self::Bool => 0,
            Self::Bv(w) => w.get(),
            Self::Array { index, value } => index.max(value).get(),
        };
        if width > max {
            return Err(at.exceeded("bit width limit"));
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct CheckedBitVector {
    width: NonZeroU16,
    bytes: Vec<u8>,
}

impl CheckedBitVector {
    pub fn new(width: NonZeroU16, bytes: Vec<u8>) -> Result<Self> {
        let at = ErrorLocation::new(Section::Expressions);
        let used = width.get() % 8;
        if bytes.len() != usize::from(width.get()).div_ceil(8)
            || (used != 0 && bytes.last().is_some_and(|byte| byte >> used != 0))
        {
            return Err(at.malformed("noncanonical bit-vector size or high padding"));
        }
        Ok(Self { width, bytes })
    }

    pub fn width(&self) -> NonZeroU16 {
        self.width
    }

    pub fn little_endian(&self) -> &[u8] {
        &self.bytes
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Ownership {
    ImmutableFormal,
    Mutable,
    Local,
    Witness,
    /// A global symbol eligible for a fresh definitional extension.
    Auxiliary,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Declaration {
    pub name: String,
    pub sort: Sort,
    pub ownership: Ownership,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Op {
    Bool(bool),
    Bits(CheckedBitVector),
    Var(DeclId),
    Not,
    And,
    Or,
    Xor,
    Implies,
    Eq,
    Ite,
    BvNot,
    Neg,
    BvAnd,
    BvOr,
    BvXor,
    Add,
    Sub,
    Mul,
    Udiv,
    Urem,
    Sdiv,
    Srem,
    Shl,
    Lshr,
    Ashr,
    Ult,
    Ule,
    Slt,
    Sle,
    Concat,
    Extract { high: u16, low: u16 },
    ZeroExtend(u16),
    SignExtend(u16),
    Select,
    Store,
    ConstArray,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Expr {
    pub sort: Sort,
    pub op: Op,
    pub args: Vec<ExprId>,
}

impl Expr {
    fn well_sorted(&self, args: &[Sort], declarations: &[Declaration]) -> bool {
        use Op::*;
        use Sort::{Array, Bv};
        let out = self.sort;
        match (&self.op, args) {
            (Bool(_), []) => out == Sort::Bool,
            (Bits(bits), []) => out == Bv(bits.width()),
            (Var(id), []) => declarations
                .get(id.0 as usize)
                .is_some_and(|d| d.sort == out),
            (Not, [Sort::Bool]) | (Xor | Implies, [Sort::Bool, Sort::Bool]) => out == Sort::Bool,
            (And | Or, args) if args.len() >= 2 && args.iter().all(|s| *s == Sort::Bool) => {
                out == Sort::Bool
            }
            (Eq, [a, b]) => a == b && out == Sort::Bool,
            (Ite, [Sort::Bool, a, b]) => a == b && out == *a,
            (BvNot | Neg, [Bv(w)]) => out == Bv(*w),
            (
                BvAnd | BvOr | BvXor | Add | Sub | Mul | Udiv | Urem | Sdiv | Srem | Shl | Lshr
                | Ashr,
                [Bv(a), Bv(b)],
            ) => a == b && out == Bv(*a),
            (Ult | Ule | Slt | Sle, [Bv(a), Bv(b)]) => a == b && out == Sort::Bool,
            (Concat, [Bv(a), Bv(b)]) => a.checked_add(b.get()).is_some_and(|w| out == Bv(w)),
            (Extract { high, low }, [Bv(w)]) => {
                low <= high && *high < w.get() && matches!(out, Bv(n) if n.get() == high - low + 1)
            }
            (ZeroExtend(k) | SignExtend(k), [Bv(w)]) => {
                w.checked_add(*k).is_some_and(|n| out == Bv(n))
            }
            (Select, [Array { index, value }, Bv(i)]) => i == index && out == Bv(*value),
            (Store, [a @ Array { index, value }, Bv(i), Bv(v)]) => {
                i == index && v == value && out == *a
            }
            (ConstArray, [Bv(v)]) => matches!(out, Array { value, .. } if value == *v),
            _ => false,
        }
    }
}

/// Checked, topologically ordered borrowed syntax. No simplification or
/// normalization is performed, even for reflexive Boolean equalities.
pub struct TypedDag<'a> {
    pub(crate) declarations: &'a [Declaration],
    pub(crate) nodes: &'a [Expr],
    immutable: Vec<bool>,
}

impl<'a> TypedDag<'a> {
    pub fn check(
        declarations: &'a [Declaration],
        nodes: &'a [Expr],
        budget: &mut CheckerBudget,
    ) -> Result<Self> {
        let at = ErrorLocation::new(Section::Declarations);
        if declarations.len() > budget.limits.max_declarations {
            return Err(at.exceeded("declaration limit"));
        }
        budget.charge(declarations.len(), at)?;
        for (i, d) in declarations.iter().enumerate() {
            d.sort.check_width(
                budget.limits.max_width,
                ErrorLocation::record(Section::Declarations, i),
            )?;
        }
        let at = ErrorLocation::new(Section::Expressions);
        if nodes.len() > budget.limits.max_expressions {
            return Err(at.exceeded("expression limit"));
        }
        budget.charge(nodes.len(), at)?;
        let mut immutable = budget.reserve(nodes.len(), at)?;
        for (i, node) in nodes.iter().enumerate() {
            let at = ErrorLocation::record(Section::Expressions, i);
            node.sort.check_width(budget.limits.max_width, at)?;
            if !matches!(node.op, Op::And | Op::Or) && node.args.len() > 3 {
                return Err(at.malformed("expression arity"));
            }
            budget.charge(node.args.len(), at)?;
            let mut sorts = budget.reserve(node.args.len(), at)?;
            let mut pure = true;
            for child in &node.args {
                sorts.push(
                    nodes[..i]
                        .get(child.0 as usize)
                        .ok_or_else(|| at.malformed("forward expression reference"))?
                        .sort,
                );
                pure &= immutable[child.0 as usize];
            }
            if !node.well_sorted(&sorts, declarations) {
                return Err(at.malformed("ill-sorted expression or invalid arity"));
            }
            if let Op::Var(d) = node.op {
                pure = declarations[d.0 as usize].ownership == Ownership::ImmutableFormal;
            }
            immutable.push(pure);
        }
        Ok(Self {
            declarations,
            nodes,
            immutable,
        })
    }

    pub fn get(&self, id: ExprId) -> Option<&Expr> {
        self.nodes.get(id.0 as usize)
    }

    pub(crate) fn expr(&self, id: ExprId, at: ErrorLocation) -> Result<&Expr> {
        self.get(id)
            .ok_or_else(|| at.malformed("unknown expression"))
    }

    pub(crate) fn decl(&self, id: DeclId, at: ErrorLocation) -> Result<&Declaration> {
        self.declarations
            .get(id.0 as usize)
            .ok_or_else(|| at.malformed("unknown declaration"))
    }

    // Only the reachable part of the arena matters. Descending order visits
    // each shared subexpression at most once, even in a diamond-shaped DAG.
    pub(crate) fn fresh(
        &self,
        id: DeclId,
        roots: [ExprId; 2],
        budget: &mut CheckerBudget,
        at: ErrorLocation,
    ) -> Result<()> {
        let mut live = budget.filled(self.nodes.len(), false, at)?;
        for root in roots {
            live[root.0 as usize] = true;
        }
        for (i, e) in self.nodes.iter().enumerate().rev() {
            if live[i] {
                if e.op == Op::Var(id) {
                    return Err(at.invalid("definition is cyclic or symbol is not fresh"));
                }
                budget.charge(e.args.len(), at)?;
                for child in &e.args {
                    live[child.0 as usize] = true;
                }
            }
        }
        Ok(())
    }

    /// Check a simultaneous substitution without rebuilding the DAG. A bound
    /// variable's image is compared as-is, not recursively substituted. No
    /// local, witness, mutable state or auxiliary can enter a formal's image.
    pub(crate) fn instantiate(
        &self,
        source: [ExprId; 2],
        target: [ExprId; 2],
        bindings: &[(DeclId, ExprId)],
        budget: &mut CheckerBudget,
        at: ErrorLocation,
    ) -> Result<()> {
        let mut replacements = budget.filled(self.declarations.len(), None, at)?;
        budget.charge(bindings.len(), at)?;
        for &(d, image) in bindings {
            let decl = self.decl(d, at)?;
            if decl.ownership != Ownership::ImmutableFormal
                || self.expr(image, at)?.sort != decl.sort
                || !self.immutable[image.0 as usize]
                || replacements[d.0 as usize].replace(image).is_some()
            {
                return Err(at.invalid("invalid, mutable or repeated formal binding"));
            }
        }
        let mut images = budget.filled(self.nodes.len(), None, at)?;
        let bind = |images: &mut [Option<ExprId>], old: ExprId, new: ExprId| -> Result<()> {
            if images[old.0 as usize]
                .replace(new)
                .is_some_and(|prev| prev != new)
            {
                return Err(at.invalid("inconsistent substitution image"));
            }
            Ok(())
        };
        for (old, new) in source.into_iter().zip(target) {
            bind(&mut images, old, new)?;
        }
        for (i, old) in self.nodes.iter().enumerate().rev() {
            let Some(image) = images[i] else { continue };
            if let Op::Var(d) = old.op
                && let Some(replacement) = replacements[d.0 as usize]
            {
                if image != replacement {
                    return Err(at.invalid("not the simultaneous image"));
                }
                continue;
            }
            let new = self.expr(image, at)?;
            if let Op::Bits(bits) = &old.op {
                budget.charge(bits.little_endian().len(), at)?;
            }
            if old.sort != new.sort || old.op != new.op || old.args.len() != new.args.len() {
                return Err(at.invalid("substitution changed unbound syntax"));
            }
            budget.charge(old.args.len(), at)?;
            for (&a, &b) in old.args.iter().zip(&new.args) {
                bind(&mut images, a, b)?;
            }
        }
        Ok(())
    }
}
