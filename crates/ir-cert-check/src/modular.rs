//! Replay weighted paths from each original equality. Every visited node
//! consumes its entire pending weight once; a log entry cannot choose the
//! weight, hide a branch, or replace a subterm by a producer-local rewrite.
use std::cmp::Ordering;
use std::num::NonZeroU16;

use crate::bitvec::{Word, amount};
use crate::error::{ErrorLocation, Result};
use crate::exchange::{Destination, RowOrigin, Sources, WordFact, import};
use crate::{CheckedBitVector, CheckerBudget, Expr, ExprId, Op, Sort, TypedDag};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResizeRule {
    Exact,
    ZeroExtend,
    LowBits,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ModAtom {
    pub expr: ExprId,
    pub source_width: NonZeroU16,
    pub matrix_width: NonZeroU16,
    pub resize: ResizeRule,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModStep {
    pub expr: ExprId,
    pub scale: CheckedBitVector,
    pub carry_sum: Option<[ExprId; 2]>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModRow {
    pub origin: RowOrigin,
    pub steps: Vec<ModStep>,
    pub coefficients: Vec<CheckedBitVector>,
    pub rhs: CheckedBitVector,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModSystem {
    pub round: u32,
    pub width: NonZeroU16,
    pub columns: Vec<ModAtom>,
    pub rows: Vec<ModRow>,
}

pub(crate) enum Target<'a> {
    Contradiction(u16),
    Prefix(&'a WordFact),
}

fn literal(node: &Expr) -> Option<&CheckedBitVector> {
    if let Op::Bits(v) = &node.op {
        Some(v)
    } else {
        None
    }
}

fn small(node: &Expr, k: u16, budget: &mut CheckerBudget, at: ErrorLocation) -> Result<bool> {
    match literal(node) {
        None => Ok(false),
        Some(v) => Ok(amount(v, budget, at)? == k),
    }
}

/// x XOR y + 2*(x AND y) = x + y. Only literal low extracts of
/// the same pair witness truncated carries, not an optimizer's slice cache.
fn carry(
    dag: &TypedDag<'_>,
    sum: &Expr,
    [x, y]: [ExprId; 2],
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<bool> {
    if sum.op != Op::Add {
        return Ok(false);
    }
    let node = |id: ExprId| &dag.nodes[id.0 as usize];
    let pair = |args: &[ExprId]| args == [x, y] || args == [y, x];
    let and = |n: &Expr| n.op == Op::BvAnd && pair(&n.args);
    let low = |n: &Expr| matches!(n.op, Op::Extract { low: 0, .. }).then(|| n.args[0]);
    for i in [0, 1] {
        let xor = node(sum.args[i]);
        if xor.op != Op::BvXor || !pair(&xor.args) {
            continue;
        }
        let c = node(sum.args[1 - i]);
        if c.op == Op::Add && c.args[0] == c.args[1] && and(node(c.args[0])) {
            return Ok(true);
        }
        if c.op == Op::Shl && and(node(c.args[0])) && small(node(c.args[1]), 1, budget, at)? {
            return Ok(true);
        }
        if c.op == Op::Mul {
            for j in [0, 1] {
                if and(node(c.args[j])) && small(node(c.args[1 - j]), 2, budget, at)? {
                    return Ok(true);
                }
            }
        }
        if c.op != Op::Concat {
            continue;
        }
        let zero = node(c.args[1]);
        if zero.sort != Sort::Bv(NonZeroU16::MIN) || !small(zero, 0, budget, at)? {
            continue;
        }
        let hi = node(c.args[0]);
        if low(hi).is_some_and(|id| and(node(id))) {
            return Ok(true);
        }
        if hi.op == Op::BvAnd
            && let (Some(a), Some(b)) = (low(node(hi.args[0])), low(node(hi.args[1])))
            && pair(&[a, b])
        {
            return Ok(true);
        }
    }
    Ok(false)
}

#[derive(Default)]
enum Pending {
    #[default]
    Absent,
    Weight(Word),
    Done,
}

#[derive(Default)]
struct Cell {
    column: Option<usize>,
    pending: Pending,
}

/// One row of reusable arithmetic scratch. Last entry is always the RHS.
struct Replay<'a> {
    system: &'a ModSystem,
    at: ErrorLocation,
    cells: Vec<Cell>,
    outstanding: usize,
    row: Vec<Word>,
    literal: Word,
    product: Word,
}

fn zeros(system: &ModSystem, budget: &mut CheckerBudget, at: ErrorLocation) -> Result<Vec<Word>> {
    let n = system
        .columns
        .len()
        .checked_add(1)
        .ok_or_else(|| at.exceeded("modular column count"))?;
    let mut row = budget.reserve(n, at)?;
    for _ in 0..n {
        row.push(Word::zero(system.width, budget, at)?);
    }
    Ok(row)
}

impl<'a> Replay<'a> {
    fn new(s: &Sources<'_>, system: &'a ModSystem, budget: &mut CheckerBudget) -> Result<Self> {
        let at = s.at;
        let w = system.width;
        if w.get() > budget.limits.max_width {
            return Err(at.exceeded("matrix width limit"));
        }
        let mut cells = budget.reserve(s.dag.nodes.len(), at)?;
        cells.resize_with(s.dag.nodes.len(), Cell::default);
        for (i, col) in system.columns.iter().enumerate() {
            let expr = s.dag.expr(col.expr, at)?;
            let resize = match col.source_width.cmp(&w) {
                Ordering::Equal => ResizeRule::Exact,
                Ordering::Less => ResizeRule::ZeroExtend,
                Ordering::Greater => ResizeRule::LowBits,
            };
            if expr.sort != Sort::Bv(col.source_width)
                || col.matrix_width != w
                || col.resize != resize
                || cells[col.expr.0 as usize].column.replace(i).is_some()
            {
                return Err(at.invalid("duplicate or incorrectly resized modular column"));
            }
        }
        Ok(Self {
            system,
            at,
            cells,
            outstanding: 0,
            row: zeros(system, budget, at)?,
            literal: Word::zero(w, budget, at)?,
            product: Word::zero(w, budget, at)?,
        })
    }

    fn add(
        &mut self,
        id: ExprId,
        scale: &Word,
        negative: bool,
        budget: &mut CheckerBudget,
    ) -> Result<()> {
        let pending = &mut self.cells[id.0 as usize].pending;
        if matches!(pending, Pending::Absent) {
            *pending = Pending::Weight(Word::zero(self.system.width, budget, self.at)?);
            self.outstanding += 1;
        }
        let Pending::Weight(weight) = pending else {
            return Err(self.at.invalid("modular path to consumed step"));
        };
        if negative {
            weight.sub(scale);
        } else {
            weight.add(scale);
        }
        Ok(())
    }

    fn column(&self, id: ExprId) -> Result<usize> {
        self.cells[id.0 as usize]
            .column
            .ok_or_else(|| self.at.invalid("missing modular column"))
    }

    fn scaled(&mut self, fact: &WordFact) -> Result<()> {
        let shift = self.system.width.get() - fact.bits();
        let rhs = self.system.columns.len();
        self.literal.one();
        self.literal.shl(shift);
        match *fact {
            WordFact::Constant { term, ref value } => {
                let i = self.column(term)?;
                self.row[i].add(&self.literal);
                self.row[rhs].extract(value, 0);
                self.row[rhs].shl(shift);
            }
            WordFact::Equal { left, right, .. } => {
                let (i, j) = (self.column(left)?, self.column(right)?);
                self.row[i].add(&self.literal);
                self.row[j].sub(&self.literal);
            }
        }
        Ok(())
    }

    fn step(
        &mut self,
        dag: &TypedDag<'_>,
        step: &ModStep,
        budget: &mut CheckerBudget,
    ) -> Result<()> {
        let at = self.at;
        let expr = dag.expr(step.expr, at)?;
        let Sort::Bv(n) = expr.sort else {
            return Err(at.invalid("non-word modular step"));
        };
        let pending = &mut self.cells[step.expr.0 as usize].pending;
        let Pending::Weight(mut scale) = std::mem::replace(pending, Pending::Done) else {
            return Err(at.invalid("extraneous, repeated or out-of-order modular step"));
        };
        self.outstanding -= 1;
        let w = self.system.width.get();
        // Bound scans, +/- operations, shifts and copies at each step. Products
        // separately charge the complete triangular schoolbook loop.
        budget.charge(16 * usize::from(w).div_ceil(64), at)?;
        if !scale.matches(&step.scale) {
            return Err(at.invalid("modular path weight mismatch"));
        }
        let fits = scale.v2() >= w.saturating_sub(n.get());
        if let Some(pair) = step.carry_sum {
            if !fits || !carry(dag, expr, pair, budget, at)? {
                return Err(at.invalid("unsubstantiated carry sum"));
            }
            self.add(pair[0], &scale, false, budget)?;
            return self.add(pair[1], &scale, false, budget);
        }
        let args = &expr.args;
        let child = |i: usize| &dag.nodes[args[i].0 as usize];
        let rhs = self.system.columns.len();
        match &expr.op {
            Op::Bits(value) => {
                self.literal.extract(value, 0);
                self.product.clear();
                self.product.mul_add(&scale, &self.literal, budget, at)?;
                self.row[rhs].sub(&self.product);
            }
            Op::Add | Op::Sub if fits => {
                self.add(args[0], &scale, false, budget)?;
                self.add(args[1], &scale, expr.op == Op::Sub, budget)?;
            }
            Op::BvNot | Op::Neg if fits => {
                if expr.op == Op::BvNot {
                    self.row[rhs].add(&scale);
                }
                self.add(args[0], &scale, true, budget)?;
            }
            Op::Mul
                if fits
                    && let Some((i, k)) = [1, 0]
                        .into_iter()
                        .find_map(|i| literal(child(i)).map(|k| (i, k))) =>
            {
                self.literal.extract(k, 0);
                self.product.clear();
                self.product.mul_add(&scale, &self.literal, budget, at)?;
                std::mem::swap(&mut self.product, &mut scale);
                self.add(args[1 - i], &scale, false, budget)?;
            }
            Op::Shl if fits && let Some(k) = literal(child(1)) => {
                scale.shl(amount(k, budget, at)?);
                self.add(args[0], &scale, false, budget)?;
            }
            Op::Concat if fits && small(child(1), 0, budget, at)? => {
                let Sort::Bv(low) = child(1).sort else {
                    return Err(at.invalid("non-word concat"));
                };
                scale.shl(low.get());
                self.add(args[0], &scale, false, budget)?;
            }
            Op::Concat if small(child(0), 0, budget, at)? => {
                self.add(args[1], &scale, false, budget)?
            }
            Op::ZeroExtend(_) => self.add(args[0], &scale, false, budget)?,
            // Low extraction is reduction modulo 2^n, subject to the same
            // annihilation check. A canceled opaque slice has no column;
            // only a matrix-width source mandates descent at zero weight.
            Op::Extract { low: 0, .. }
                if fits
                    && (child(0).sort == Sort::Bv(self.system.width)
                        || (!scale.is_zero()
                            && self.cells[step.expr.0 as usize].column.is_none())) =>
            {
                self.add(args[0], &scale, false, budget)?
            }
            Op::Bool(_)
            | Op::Var(_)
            | Op::Not
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Implies
            | Op::Eq
            | Op::Ite
            | Op::BvNot
            | Op::Neg
            | Op::BvAnd
            | Op::BvOr
            | Op::BvXor
            | Op::Add
            | Op::Sub
            | Op::Mul
            | Op::Udiv
            | Op::Urem
            | Op::Sdiv
            | Op::Srem
            | Op::Shl
            | Op::Lshr
            | Op::Ashr
            | Op::Ult
            | Op::Ule
            | Op::Slt
            | Op::Sle
            | Op::Concat
            | Op::Extract { .. }
            | Op::SignExtend(_)
            | Op::Select
            | Op::Store
            | Op::ConstArray => {
                // Including SignExtend and all unscaled narrow arithmetic.
                if !scale.is_zero() {
                    let col = self.column(step.expr)?;
                    self.row[col].add(&scale);
                }
            }
        }
        Ok(())
    }

    fn extract(&mut self, s: &Sources<'_>, row: &ModRow, budget: &mut CheckerBudget) -> Result<()> {
        let at = self.at;
        match row.origin {
            RowOrigin::Exchange { id, bit } => {
                if !row.steps.is_empty() {
                    return Err(at.invalid("steps on prefix import"));
                }
                let fact = import(
                    s.prior,
                    id,
                    bit,
                    self.system.round,
                    Destination::Modular(self.system.width),
                    at,
                )?;
                self.scaled(fact)?;
            }
            RowOrigin::Input { expr, bit } => {
                let eq = s.input(expr)?;
                if bit != 0
                    || eq.op != Op::Eq
                    || s.dag.expr(eq.args[0], at)?.sort != Sort::Bv(self.system.width)
                {
                    return Err(at.invalid("expected positive word equality at matrix width"));
                }
                let mut one = Word::zero(self.system.width, budget, at)?;
                one.one();
                self.add(eq.args[0], &one, false, budget)?;
                self.add(eq.args[1], &one, true, budget)?;
                for step in &row.steps {
                    self.step(s.dag, step, budget)?;
                }
                if self.outstanding != 0 {
                    return Err(at.invalid("incomplete modular extraction"));
                }
                for step in &row.steps {
                    self.cells[step.expr.0 as usize].pending = Pending::Absent;
                }
            }
        }
        if row.coefficients.len() != self.system.columns.len()
            || !self
                .row
                .iter()
                .zip(row.coefficients.iter().chain([&row.rhs]))
                .all(|(a, b)| a.matches(b))
        {
            return Err(at.invalid("modular row differs from extraction"));
        }
        Ok(())
    }
}

pub(crate) fn check(
    s: &Sources<'_>,
    system: &ModSystem,
    lambda: &[CheckedBitVector],
    target: Target<'_>,
    used: &mut [bool],
    budget: &mut CheckerBudget,
) -> Result<()> {
    let at = s.at;
    if system.rows.len() > budget.limits.max_proofs {
        return Err(at.exceeded("modular row limit"));
    }
    let w = system.width;
    if lambda.len() != system.rows.len() {
        return Err(at.invalid("modular multiplier dimensions"));
    }
    budget.charge(lambda.len(), at)?;
    if lambda.iter().any(|k| k.width() != w) {
        return Err(at.invalid("modular multiplier dimensions"));
    }
    let mut replay = Replay::new(s, system, budget)?;
    let mut sum = zeros(system, budget, at)?;
    let mut k = Word::zero(w, budget, at)?;
    let scans = sum
        .len()
        .checked_mul(12 * usize::from(w.get()).div_ceil(64))
        .ok_or_else(|| at.exceeded("matrix work"))?;
    for (row, multiplier) in system.rows.iter().zip(lambda) {
        budget.charge(scans, at)?;
        replay.extract(s, row, budget)?;
        k.extract(multiplier, 0);
        if !k.is_zero() {
            if let RowOrigin::Exchange { id, .. } = row.origin {
                used[id as usize] = true;
            }
            for (dst, a) in sum.iter_mut().zip(&replay.row) {
                dst.mul_add(a, &k, budget, at)?;
            }
        }
        for cell in &mut replay.row {
            cell.clear();
        }
    }
    budget.charge(scans, at)?;
    match target {
        Target::Prefix(fact) => {
            replay.scaled(fact)?;
            if sum != replay.row {
                return Err(at.invalid("combination does not derive scaled prefix"));
            }
        }
        Target::Contradiction(t) => {
            let cols = system.columns.len();
            if !(1..=w.get()).contains(&t)
                || sum[..cols].iter().any(|x| x.v2() < t)
                || sum[cols].v2() >= t
            {
                return Err(at.invalid("invalid modular contradiction valuation"));
            }
        }
    }
    Ok(())
}
