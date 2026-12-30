//! Context-free, demanded-bit replay. Column identities are expression/bit
//! pairs, never names. Unknown functions are opaque, not freely assignable
//! inputs. Only the original asserted rows participate in a contradiction.
use std::num::NonZeroU32;

use crate::bitvec::{amount, bit};
use crate::error::{ErrorLocation, Result};
use crate::exchange::{Destination, RowOrigin, Sources, WordFact, assertions, import};
use crate::{CheckerBudget, ExprId, Judgment, Op, Sort, TypedDag};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Bit {
    pub expr: ExprId,
    pub bit: u16,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AffineConclusion {
    Equal,
    Different { bit: u16 },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AffineEquality {
    /// None for a direct TermEq; otherwise the full asserted literal.
    pub assertion: Option<ExprId>,
    pub left: ExprId,
    pub right: ExprId,
    pub conclusion: AffineConclusion,
    pub demanded_roots: Vec<Bit>,
    pub shared_atoms: Vec<Bit>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Gf2Rule {
    PositiveWordEquality,
    Boolean { positive: bool },
    LowPrefix,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Gf2Row {
    pub origin: RowOrigin,
    pub rule: Gf2Rule,
    /// Little-endian, low bit of word zero is column zero.
    pub coefficients: Vec<u64>,
    pub rhs: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Gf2System {
    pub round: u32,
    pub columns: Vec<Bit>,
    pub rows: Vec<Gf2Row>,
}

fn width(sort: Sort) -> u16 {
    match sort {
        Sort::Bool => 1,
        Sort::Bv(w) => w.get(),
        Sort::Array { .. } => 0,
    }
}

#[derive(Clone, Copy)]
enum Action {
    Constant(bool),
    Atom,
    Copy(Bit, bool),
    Xor(Bit, Bit, bool),
    Select(Bit, Bit, Bit),
}

fn action(
    dag: &TypedDag<'_>,
    root: Bit,
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<Action> {
    use Action::*;
    let node = dag.expr(root.expr, at)?;
    let i = root.bit;
    if i >= width(node.sort) {
        return Err(at.invalid("out-of-range bit or array operand"));
    }
    let arg = |j: usize, bit| Bit {
        expr: node.args[j],
        bit,
    };
    let child = |j: usize| &dag.nodes[node.args[j].0 as usize];
    let w = |j| width(child(j).sort);
    let literal = |j| {
        if let Op::Bits(v) = &child(j).op {
            Some(v)
        } else {
            None
        }
    };
    Ok(match &node.op {
        Op::Bool(v) => Constant(*v),
        Op::Bits(v) => Constant(bit(v, i)),
        Op::Not | Op::BvNot => Copy(arg(0, i), true),
        Op::Xor | Op::BvXor => Xor(arg(0, i), arg(1, i), false),
        Op::Eq if w(0) == 1 => Xor(arg(0, 0), arg(1, 0), true),
        Op::Add | Op::Sub if i == 0 => Xor(arg(0, 0), arg(1, 0), false),
        Op::Neg if i == 0 => Copy(arg(0, 0), false),
        Op::Extract { low, .. } => Copy(arg(0, low + i), false),
        Op::Concat if i < w(1) => Copy(arg(1, i), false),
        Op::Concat => Copy(arg(0, i - w(1)), false),
        Op::ZeroExtend(_) if i >= w(0) => Constant(false),
        Op::ZeroExtend(_) => Copy(arg(0, i), false),
        Op::SignExtend(_) => Copy(arg(0, i.min(w(0) - 1)), false),
        Op::Slt
            if let Some(v) = literal(1)
                && amount(v, budget, at)? == 0 =>
        {
            Copy(arg(0, w(0) - 1), false)
        }
        Op::Shl | Op::Lshr | Op::Ashr if let Some(v) = literal(1) => {
            let shift = amount(v, budget, at)?;
            let source = if node.op == Op::Shl {
                i.checked_sub(shift)
            } else {
                i.checked_add(shift).filter(|&j| j < w(0))
            };
            match source {
                Some(j) => Copy(arg(0, j), false),
                None if node.op == Op::Ashr => Copy(arg(0, w(0) - 1), false),
                None => Constant(false),
            }
        }
        Op::BvAnd | Op::BvOr => {
            let forced = node.op == Op::BvOr;
            for j in [1, 0] {
                if let Some(mask) = literal(j) {
                    return Ok(if bit(mask, i) == forced {
                        Constant(forced)
                    } else {
                        Copy(arg(1 - j, i), false)
                    });
                }
            }
            Atom
        }
        Op::Ite => {
            if let Op::Bool(guard) = child(0).op {
                Copy(arg(if guard { 1 } else { 2 }, i), false)
            } else if node.args[1] == node.args[2] {
                Copy(arg(1, i), false)
            } else if let (Some(t), Some(e)) = (literal(1), literal(2)) {
                let base = bit(e, i);
                if bit(t, i) == base {
                    Constant(base)
                } else {
                    Copy(arg(0, 0), base)
                }
            } else {
                Select(arg(1, i), arg(2, i), arg(0, 0))
            }
        }
        Op::Var(_)
        | Op::And
        | Op::Or
        | Op::Implies
        | Op::Eq
        | Op::Neg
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
        | Op::Select
        | Op::Store
        | Op::ConstArray => Atom,
    })
}

#[derive(Clone, Copy, Default)]
struct Memo {
    uses: u32,
    slot: u32,
    column: Option<NonZeroU32>,
}

/// Two-level direct index. Only demanded 64-bit pages have counters. A
/// single slice of a wide intermediate doesn't allocate a row per bit, and
/// a dense slice needs neither hash buckets nor a copy of every key.
#[derive(Default)]
struct Index {
    directory: Vec<Vec<u32>>,
    pages: Vec<Vec<Memo>>,
}

impl Index {
    fn visit(
        &mut self,
        dag: &TypedDag<'_>,
        key: Bit,
        budget: &mut CheckerBudget,
        at: ErrorLocation,
    ) -> Result<bool> {
        let w = width(dag.expr(key.expr, at)?.sort);
        if key.bit >= w {
            return Err(at.invalid("out-of-range bit or array operand"));
        }
        let directory = &mut self.directory[key.expr.0 as usize];
        if directory.is_empty() {
            *directory = budget.filled(usize::from(w).div_ceil(64), 0, at)?;
        }
        let page = usize::from(key.bit / 64);
        if directory[page] == 0 {
            let count = (usize::from(w) - page * 64).min(64);
            let block = budget.filled(count, Memo::default(), at)?;
            budget.push(&mut self.pages, block, at)?;
            directory[page] =
                u32::try_from(self.pages.len()).map_err(|_| at.exceeded("bit page count"))?;
        }
        let node = &mut self.pages[directory[page] as usize - 1][usize::from(key.bit % 64)];
        node.uses = node
            .uses
            .checked_add(1)
            .ok_or_else(|| at.exceeded("bit fanout"))?;
        Ok(node.uses == 1)
    }

    fn get_mut(&mut self, key: Bit) -> Option<&mut Memo> {
        let page = self
            .directory
            .get(key.expr.0 as usize)?
            .get(usize::from(key.bit / 64))?;
        self.pages
            .get_mut((*page as usize).checked_sub(1)?)?
            .get_mut(usize::from(key.bit % 64))
    }

    fn root_slot(&self, key: Bit) -> usize {
        let page = self.directory[key.expr.0 as usize][usize::from(key.bit / 64)];
        self.pages[page as usize - 1][usize::from(key.bit % 64)].slot as usize
    }
}

/// The high bit of the last scratch word is the constant; matrix vectors
/// themselves contain only atom coefficients, with zero padding.
const CONSTANT: u64 = 1 << 63;

#[derive(Default)]
struct Plan {
    nodes: Index,
    stack: Vec<(Bit, bool)>,
    order: Vec<Bit>,
    potential_atoms: usize,
    rows: Vec<Vec<u64>>,
    free: Vec<usize>,
}

impl Plan {
    fn new(dag: &TypedDag<'_>, budget: &mut CheckerBudget, at: ErrorLocation) -> Result<Self> {
        let mut directory = budget.reserve(dag.nodes.len(), at)?;
        directory.resize_with(dag.nodes.len(), Vec::new);
        Ok(Self {
            nodes: Index {
                directory,
                pages: Vec::new(),
            },
            ..Self::default()
        })
    }

    fn demand(
        &mut self,
        dag: &TypedDag<'_>,
        root: Bit,
        budget: &mut CheckerBudget,
        at: ErrorLocation,
    ) -> Result<()> {
        budget.push(&mut self.stack, (root, false), at)?;
        while let Some((key, ready)) = self.stack.pop() {
            budget.charge(1, at)?;
            if ready {
                budget.push(&mut self.order, key, at)?;
                continue;
            }
            if !self.nodes.visit(dag, key, budget, at)? {
                continue;
            }
            let op = action(dag, key, budget, at)?;
            budget.push(&mut self.stack, (key, true), at)?;
            let mut visit = |child| budget.push(&mut self.stack, (child, false), at);
            match op {
                Action::Atom => self.potential_atoms += 1,
                Action::Constant(_) => {}
                Action::Copy(a, _) => visit(a)?,
                Action::Xor(a, b, _) => {
                    visit(b)?;
                    visit(a)?;
                }
                Action::Select(t, e, c) => {
                    self.potential_atoms += 1;
                    visit(c)?;
                    visit(e)?;
                    visit(t)?;
                }
            }
        }
        Ok(())
    }

    fn take(&mut self, key: Bit, budget: &mut CheckerBudget, at: ErrorLocation) -> Result<usize> {
        let node = self
            .nodes
            .get_mut(key)
            .ok_or_else(|| at.invalid("missing child demand"))?;
        node.uses -= 1;
        if node.uses == 0 {
            budget.push(&mut self.free, node.slot as usize, at)?;
        }
        Ok(node.slot as usize)
    }

    fn row(&self, key: Bit) -> &[u64] {
        &self.rows[self.nodes.root_slot(key)]
    }

    fn evaluate(
        &mut self,
        dag: &TypedDag<'_>,
        columns: &[Bit],
        ordered: bool,
        mut emit: Option<&mut Vec<Bit>>,
        budget: &mut CheckerBudget,
        at: ErrorLocation,
    ) -> Result<()> {
        if columns.len() > self.potential_atoms {
            return Err(at.invalid("too many atom origins"));
        }
        budget.charge(columns.len(), at)?;
        for (i, key) in columns.iter().enumerate() {
            let node = self
                .nodes
                .get_mut(*key)
                .filter(|m| m.uses != 0)
                .ok_or_else(|| at.invalid("undemanded atom origin"))?;
            let col = NonZeroU32::try_from(
                u32::try_from(i + 1).map_err(|_| at.exceeded("column count"))?,
            )
            .map_err(|_| at.exceeded("column count"))?;
            if node.column.replace(col).is_some() {
                return Err(at.invalid("duplicate atom origin"));
            }
        }
        // Matrix columns can omit atoms cancelled within a row. Such atoms
        // get separate scratch columns, never a shared implicit zero.
        let capacity = if ordered {
            columns.len()
        } else {
            self.potential_atoms
        };
        let stride = capacity / 64 + 1;
        let last = stride - 1;
        let mut introduced = 0;
        let mut extra = columns.len();
        for i in 0..self.order.len() {
            let key = self.order[i];
            let op = action(dag, key, budget, at)?;
            budget.charge(stride + 1, at)?;
            let mut take = |key| self.take(key, budget, at);
            let mut x = None;
            let mut y = None;
            let mut flip = false;
            let mut opaque = false;
            match op {
                Action::Atom => opaque = true,
                Action::Constant(c) => flip = c,
                Action::Copy(a, c) => {
                    x = Some(take(a)?);
                    flip = c;
                }
                Action::Xor(a, b, c) => {
                    x = Some(take(a)?);
                    y = Some(take(b)?);
                    flip = c;
                }
                Action::Select(t, e, c) => {
                    let (t, e, c) = (take(t)?, take(e)?, take(c)?);
                    budget.charge(stride, at)?;
                    let (a, b) = (&self.rows[t], &self.rows[e]);
                    if a[..last] != b[..last] || (a[last] ^ b[last]) & !CONSTANT != 0 {
                        opaque = true;
                    } else {
                        x = Some(e);
                        if a[last] != b[last] {
                            y = Some(c);
                        }
                    }
                }
            }
            let node = self
                .nodes
                .get_mut(key)
                .ok_or_else(|| at.invalid("missing demand"))?;
            let dst = if let Some(slot) = self.free.pop() {
                slot
            } else {
                let row = budget.filled(stride, 0, at)?;
                budget.push(&mut self.rows, row, at)?;
                self.rows.len() - 1
            };
            node.slot = u32::try_from(dst).map_err(|_| at.exceeded("live row slots"))?;
            if opaque {
                if let Some(keys) = emit.as_deref_mut() {
                    budget.push(keys, key, at)?;
                }
                let col = match node.column.map(|n| n.get() as usize - 1) {
                    Some(col) if !ordered || col == introduced => {
                        introduced += 1;
                        col
                    }
                    None if !ordered && extra < capacity => {
                        extra += 1;
                        extra - 1
                    }
                    _ => return Err(at.invalid("incorrect affine atom origin or order")),
                };
                self.rows[dst].fill(0);
                self.rows[dst][col / 64] = 1 << (col % 64);
            } else {
                if node.column.is_some() {
                    return Err(at.invalid("non-atom used as an opaque column"));
                }
                // The destination may be either last-use operand. Read both
                // words before overwriting that position.
                for j in 0..stride {
                    self.rows[dst][j] =
                        x.map_or(0, |s| self.rows[s][j]) ^ y.map_or(0, |s| self.rows[s][j]);
                }
                if flip {
                    self.rows[dst][last] ^= CONSTANT;
                }
            }
        }
        if introduced != columns.len() {
            return Err(at.invalid("unmatched affine atoms"));
        }
        Ok(())
    }
}

/// One bit of x XOR y = constant, with y optional for a Boolean or pin.
struct Equation {
    x: Bit,
    y: Option<Bit>,
    constant: bool,
}

impl Equation {
    fn pair(left: ExprId, right: ExprId, bit: u16) -> Self {
        Self {
            x: Bit { expr: left, bit },
            y: Some(Bit { expr: right, bit }),
            constant: false,
        }
    }

    fn prefix(fact: &WordFact, index: u16) -> Self {
        match *fact {
            WordFact::Constant { term, ref value } => Self {
                x: Bit {
                    expr: term,
                    bit: index,
                },
                y: None,
                constant: bit(value, index),
            },
            WordFact::Equal { left, right, .. } => Self::pair(left, right, index),
        }
    }

    fn demand(
        &self,
        plan: &mut Plan,
        dag: &TypedDag<'_>,
        budget: &mut CheckerBudget,
        at: ErrorLocation,
    ) -> Result<()> {
        plan.demand(dag, self.x, budget, at)?;
        if let Some(y) = self.y {
            plan.demand(dag, y, budget, at)?;
        }
        Ok(())
    }

    fn compare(
        &self,
        plan: &Plan,
        coefficients: &[u64],
        rhs: bool,
        budget: &mut CheckerBudget,
        at: ErrorLocation,
    ) -> Result<()> {
        let x = plan.row(self.x);
        let y = self.y.map(|y| plan.row(y));
        budget.charge(x.len(), at)?;
        for (i, &word) in x.iter().enumerate() {
            let constant = if i + 1 == x.len() && self.constant != rhs {
                CONSTANT
            } else {
                0
            };
            let expected = coefficients.get(i).copied().unwrap_or(0) ^ constant;
            if word ^ y.map_or(0, |row| row[i]) != expected {
                return Err(at.invalid("affine equation differs from normalized bits"));
            }
        }
        Ok(())
    }
}

/// Construct a proposal in the exact demanded-bit order. Unlike replay this
/// supplies no column identities up front. It records each discovered atom
/// and fails if any of the demanded rows differ. No judgment is issued here.
pub fn propose_equality(
    dag: &TypedDag<'_>,
    left: ExprId,
    right: ExprId,
    budget: &mut CheckerBudget,
) -> Result<AffineEquality> {
    let at = ErrorLocation::new(crate::Section::Proofs);
    let lhs = dag.expr(left, at)?;
    let w = width(lhs.sort);
    if w == 0 || dag.expr(right, at)?.sort != lhs.sort {
        return Err(at.invalid("affine equality requires matching scalar sorts"));
    }
    let ordered = if lhs.args.is_empty() {
        [right, left]
    } else {
        [left, right]
    };
    let mut demanded_roots = budget.reserve(2 * usize::from(w), at)?;
    let mut plan = Plan::new(dag, budget, at)?;
    for expr in ordered {
        for bit in (0..w).rev() {
            let root = Bit { expr, bit };
            plan.demand(dag, root, budget, at)?;
            demanded_roots.push(root);
        }
    }
    let mut shared_atoms = Vec::new();
    plan.evaluate(dag, &[], false, Some(&mut shared_atoms), budget, at)?;
    for i in 0..w {
        Equation::pair(left, right, i).compare(&plan, &[], false, budget, at)?;
    }
    Ok(AffineEquality {
        assertion: None,
        left,
        right,
        demanded_roots,
        shared_atoms,
        conclusion: AffineConclusion::Equal,
    })
}

pub(crate) fn equality(
    dag: &TypedDag<'_>,
    out: &Judgment,
    proof: &AffineEquality,
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<()> {
    let (a, b) = (proof.left, proof.right);
    let lhs = dag.expr(a, at)?;
    let w = width(lhs.sort);
    if w == 0 || dag.expr(b, at)?.sort != lhs.sort {
        return Err(at.invalid("affine equality requires matching scalar sorts"));
    }
    let equal = proof.conclusion == AffineConclusion::Equal;
    match (out, proof.assertion) {
        (&Judgment::TermEq { lhs, rhs, .. }, None) if equal && [a, b] == [lhs, rhs] => {}
        (&Judgment::Refutation { formula }, Some(id)) => {
            let node = dag.expr(id, at)?;
            if !assertions(dag, formula, budget, at)?[id.0 as usize]
                || equal != (node.op == Op::Not)
            {
                return Err(at.invalid("unasserted affine literal or wrong polarity"));
            }
            let eq = if equal {
                dag.expr(node.args[0], at)?
            } else {
                node
            };
            if eq.op != Op::Eq || eq.args != [a, b] {
                return Err(at.invalid("wrong affine operands"));
            }
        }
        _ => return Err(at.invalid("affine conclusion mismatch")),
    }
    let ordered = if lhs.args.is_empty() { [b, a] } else { [a, b] };
    let roots = ordered
        .into_iter()
        .flat_map(|expr| (0..w).rev().map(move |bit| Bit { expr, bit }));
    if !roots.eq(proof.demanded_roots.iter().copied()) {
        return Err(at.invalid("missing or reordered affine roots"));
    }
    let mut plan = Plan::new(dag, budget, at)?;
    for &root in &proof.demanded_roots {
        plan.demand(dag, root, budget, at)?;
    }
    plan.evaluate(dag, &proof.shared_atoms, true, None, budget, at)?;
    match proof.conclusion {
        AffineConclusion::Equal => {
            for i in 0..w {
                Equation::pair(a, b, i).compare(&plan, &[], false, budget, at)?;
            }
            Ok(())
        }
        AffineConclusion::Different { bit } if bit < w => {
            Equation::pair(a, b, bit).compare(&plan, &[], true, budget, at)
        }
        AffineConclusion::Different { .. } => Err(at.invalid("out-of-range differing bit")),
    }
}

pub(crate) fn canonical(words: &[u64], bits: usize) -> bool {
    words.len() == bits.div_ceil(64)
        && (bits.is_multiple_of(64) || words.last().is_some_and(|x| x >> (bits % 64) == 0))
}

pub(crate) enum Target<'a> {
    Contradiction(&'a [u64]),
    Prefix(&'a WordFact, &'a [Vec<u64>]),
}

fn equation(s: &Sources<'_>, round: u32, row: &Gf2Row) -> Result<Equation> {
    match row.origin {
        RowOrigin::Exchange { id, bit } if row.rule == Gf2Rule::LowPrefix => {
            let fact = import(s.prior, id, bit, round, Destination::Gf2, s.at)?;
            Ok(Equation::prefix(fact, bit))
        }
        RowOrigin::Exchange { .. } => Err(s.at.invalid("expected GF prefix rule")),
        RowOrigin::Input { expr, bit } => {
            let node = s.input(expr)?;
            match row.rule {
                Gf2Rule::PositiveWordEquality if node.op == Op::Eq => {
                    Ok(Equation::pair(node.args[0], node.args[1], bit))
                }
                Gf2Rule::Boolean { positive } if bit == 0 && positive != (node.op == Op::Not) => {
                    Ok(Equation {
                        x: Bit { expr, bit },
                        y: None,
                        constant: true,
                    })
                }
                Gf2Rule::PositiveWordEquality | Gf2Rule::Boolean { .. } | Gf2Rule::LowPrefix => {
                    Err(s.at.invalid("wrong GF row polarity or source"))
                }
            }
        }
    }
}

pub(crate) fn check(
    s: &Sources<'_>,
    system: &Gf2System,
    target: Target<'_>,
    used: &mut [bool],
    budget: &mut CheckerBudget,
) -> Result<()> {
    let at = s.at;
    if system.rows.len() > budget.limits.max_proofs {
        return Err(at.exceeded("GF row limit"));
    }
    let cols = system.columns.len();
    let mut plan = Plan::new(s.dag, budget, at)?;
    let mut equations = budget.reserve(system.rows.len(), at)?;
    for row in &system.rows {
        if !canonical(&row.coefficients, cols) {
            return Err(at.invalid("GF row dimensions or padding"));
        }
        let eq = equation(s, system.round, row)?;
        eq.demand(&mut plan, s.dag, budget, at)?;
        equations.push(eq);
    }
    let goals = match target {
        Target::Contradiction(_) => 1,
        Target::Prefix(fact, lambdas) => {
            if lambdas.len() != usize::from(fact.bits()) {
                return Err(at.invalid("missing GF prefix bit"));
            }
            for i in 0..fact.bits() {
                Equation::prefix(fact, i).demand(&mut plan, s.dag, budget, at)?;
            }
            fact.bits()
        }
    };
    plan.evaluate(s.dag, &system.columns, false, None, budget, at)?;
    for (row, eq) in system.rows.iter().zip(equations) {
        eq.compare(&plan, &row.coefficients, row.rhs, budget, at)?;
    }
    let mut sum = budget.filled(cols.div_ceil(64), 0u64, at)?;
    for i in 0..goals {
        let lambda = match target {
            Target::Contradiction(v) => v,
            Target::Prefix(_, v) => &v[usize::from(i)],
        };
        if !canonical(lambda, system.rows.len()) {
            return Err(at.invalid("GF lambda dimensions or padding"));
        }
        budget.charge(system.rows.len(), at)?;
        budget.charge(sum.len(), at)?;
        sum.fill(0);
        let mut rhs = false;
        for (j, row) in system.rows.iter().enumerate() {
            if lambda[j / 64] & (1 << (j % 64)) == 0 {
                continue;
            }
            if let RowOrigin::Exchange { id, .. } = row.origin {
                used[id as usize] = true;
            }
            budget.charge(sum.len(), at)?;
            for (dst, x) in sum.iter_mut().zip(&row.coefficients) {
                *dst ^= x;
            }
            rhs ^= row.rhs;
        }
        match target {
            Target::Prefix(fact, _) => {
                Equation::prefix(fact, i).compare(&plan, &sum, rhs, budget, at)?
            }
            Target::Contradiction(_) if !rhs || sum.iter().any(|&v| v != 0) => {
                return Err(at.invalid("GF combination does not derive 0 = 1"));
            }
            Target::Contradiction(_) => {}
        }
    }
    Ok(())
}
