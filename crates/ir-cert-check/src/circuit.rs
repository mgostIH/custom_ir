//! Independent canonical bit-blasting and Tseitin CNF regeneration (§4c.10).
//!
//! Matches `CanonicalCircuitProfile::V1` bit-for-bit without sharing code with
//! the producer:
//! - DIMACS variable `1` is constant true (`[1]` emitted first); `-1` is false.
//! - Postorder DFS over the root(s), visiting operands left-to-right, emitting
//!   each expression node once; consecutive positive variables start at `2`.
//! - LSB-first bit order; exact Tseitin gate clauses matching `blast.rs`:
//!   - `AND(a, b)`: `[-z, a] [-z, b] [z, -a, -b]`
//!   - `XOR(a, b)`: `[-z, a, b] [-z, -a, -b] [z, -a, b] [z, a, -b]`
//!   - `ITE(c, t, e)`: `[-c, -t, z] [-c, t, -z] [c, -e, z] [c, e, -z]`
//! - Root unit literals are appended last in order.
//!
//! Refutation proofs (`Rule::BooleanRefutation`) NEVER accept producer-supplied
//! CNF clauses: the checker regenerates the exact canonical CNF from the DAG
//! and verifies the attached [`LratProof`] directly against it.
mod finite;
#[cfg(test)]
mod vectors;

use crate::error::{ErrorLocation, Result};
use crate::lrat::{self, LratProof};
use crate::{CheckerBudget, ExprId, Op, Sort, TypedDag};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalCnf {
    pub num_vars: u32,
    pub clauses: Vec<Vec<i32>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BooleanRefutation {
    pub lrat: LratProof,
}

const TRUE_LIT: i32 = 1;
const FALSE_LIT: i32 = -1;

fn constant(value: bool) -> i32 {
    if value { TRUE_LIT } else { FALSE_LIT }
}

struct Encoder<'a> {
    num_vars: u32,
    clauses: Vec<Vec<i32>>,
    budget: &'a mut CheckerBudget,
    at: ErrorLocation,
}

impl<'a> Encoder<'a> {
    fn new(budget: &'a mut CheckerBudget, at: ErrorLocation) -> Result<Self> {
        if budget.limits.max_circuit_vars == 0 {
            return Err(at.exceeded("circuit variable limit"));
        }
        let mut enc = Self {
            num_vars: 1,
            clauses: Vec::new(),
            budget,
            at,
        };
        enc.unit(TRUE_LIT)?;
        Ok(enc)
    }

    fn fresh(&mut self, width: u32) -> Result<u32> {
        let start = self
            .num_vars
            .checked_add(1)
            .ok_or_else(|| self.at.exceeded("circuit variable overflow"))?;
        let end = self
            .num_vars
            .checked_add(width)
            .ok_or_else(|| self.at.exceeded("circuit variable overflow"))?;
        if end > self.budget.limits.max_circuit_vars || end > i32::MAX as u32 {
            return Err(self.at.exceeded("circuit variable limit"));
        }
        self.num_vars = end;
        Ok(start)
    }

    fn clause(&mut self, lits: &[i32]) -> Result<()> {
        if self.clauses.len() >= self.budget.limits.max_cnf_clauses {
            return Err(self.at.exceeded("CNF clause limit"));
        }
        self.budget
            .charge(1usize.saturating_add(lits.len()), self.at)?;
        let mut owned = self.budget.reserve(lits.len(), self.at)?;
        owned.extend_from_slice(lits);
        self.budget.push(&mut self.clauses, owned, self.at)?;
        Ok(())
    }

    fn unit(&mut self, lit: i32) -> Result<()> {
        self.clause(&[lit])
    }

    fn and(&mut self, a: i32, b: i32) -> Result<i32> {
        self.budget.charge(1, self.at)?;
        if a == FALSE_LIT || b == FALSE_LIT || a == -b {
            return Ok(FALSE_LIT);
        }
        if a == TRUE_LIT || a == b {
            return Ok(b);
        }
        if b == TRUE_LIT {
            return Ok(a);
        }
        let z = self.fresh(1)? as i32;
        self.clause(&[-z, a])?;
        self.clause(&[-z, b])?;
        self.clause(&[z, -a, -b])?;
        Ok(z)
    }

    fn or(&mut self, a: i32, b: i32) -> Result<i32> {
        Ok(-self.and(-a, -b)?)
    }

    fn xor(&mut self, a: i32, b: i32) -> Result<i32> {
        self.budget.charge(1, self.at)?;
        if a == b {
            return Ok(FALSE_LIT);
        }
        if a == -b {
            return Ok(TRUE_LIT);
        }
        if a == TRUE_LIT {
            return Ok(-b);
        }
        if a == FALSE_LIT {
            return Ok(b);
        }
        if b == TRUE_LIT {
            return Ok(-a);
        }
        if b == FALSE_LIT {
            return Ok(a);
        }
        let z = self.fresh(1)? as i32;
        self.clause(&[-z, a, b])?;
        self.clause(&[-z, -a, -b])?;
        self.clause(&[z, -a, b])?;
        self.clause(&[z, a, -b])?;
        Ok(z)
    }

    fn ite(&mut self, c: i32, t: i32, e: i32) -> Result<i32> {
        self.budget.charge(1, self.at)?;
        if c == TRUE_LIT || t == e {
            return Ok(t);
        }
        if c == FALSE_LIT {
            return Ok(e);
        }
        let z = self.fresh(1)? as i32;
        self.clause(&[-c, -t, z])?;
        self.clause(&[-c, t, -z])?;
        self.clause(&[c, -e, z])?;
        self.clause(&[c, e, -z])?;
        Ok(z)
    }

    fn equal(&mut self, a: &[i32], b: &[i32]) -> Result<i32> {
        let mut q = TRUE_LIT;
        for (&x, &y) in a.iter().zip(b) {
            let same = -self.xor(x, y)?;
            q = self.and(q, same)?;
        }
        Ok(q)
    }

    fn add(&mut self, a: &[i32], b: &[i32], subtract: bool) -> Result<Vec<i32>> {
        let mut carry = constant(subtract);
        let mut out = self.budget.reserve(a.len(), self.at)?;
        for (i, (&x, &y)) in a.iter().zip(b).enumerate() {
            let s = self.xor(x, if subtract { -y } else { y })?;
            out.push(self.xor(s, carry)?);
            if i + 1 < a.len() {
                carry = self.ite(s, carry, x)?;
            }
        }
        Ok(out)
    }

    fn less(&mut self, a: &[i32], b: &[i32], signed: bool) -> Result<i32> {
        let mut less = FALSE_LIT;
        for (i, (&x, &y)) in a.iter().zip(b).enumerate() {
            let (x, y) = if signed && i + 1 == a.len() {
                (-x, -y)
            } else {
                (x, y)
            };
            let diff = self.xor(x, y)?;
            less = self.ite(diff, y, less)?;
        }
        Ok(less)
    }

    fn multiply(&mut self, a: &[i32], b: &[i32]) -> Result<Vec<i32>> {
        let mut sum = self.budget.filled(a.len(), FALSE_LIT, self.at)?;
        let mut row = self.budget.filled(a.len(), FALSE_LIT, self.at)?;
        for (j, &y) in b.iter().enumerate() {
            if j != 0 {
                row[j - 1] = FALSE_LIT;
            }
            for (slot, &x) in row[j..].iter_mut().zip(a) {
                *slot = self.and(x, y)?;
            }
            sum = self.add(&sum, &row, false)?;
        }
        Ok(sum)
    }

    fn shift(&mut self, a: &[i32], amount: &[i32], shl: bool, arith: bool) -> Result<Vec<i32>> {
        let width = a.len();
        let fill = if arith { a[width - 1] } else { FALSE_LIT };
        let mut current = self.budget.reserve(width, self.at)?;
        current.extend_from_slice(a);
        let mut shifted = self.budget.filled(width, fill, self.at)?;
        let stages = width.next_power_of_two().trailing_zeros() as usize;
        let (low, high) = amount.split_at(stages.min(amount.len()));
        for (j, &select) in low.iter().enumerate() {
            let step = 1usize << j;
            for (i, slot) in shifted.iter_mut().enumerate() {
                let src = if shl {
                    i.checked_sub(step)
                } else {
                    Some(i + step)
                };
                let other = src.and_then(|k| current.get(k)).copied().unwrap_or(fill);
                *slot = self.ite(select, other, current[i])?;
            }
            std::mem::swap(&mut shifted, &mut current);
        }
        let mut oversized = FALSE_LIT;
        for &bit in high {
            oversized = self.or(oversized, bit)?;
        }
        for value in &mut current {
            *value = self.ite(oversized, fill, *value)?;
        }
        Ok(current)
    }
}

fn bit_width(sort: Sort) -> Option<u32> {
    match sort {
        Sort::Bool => Some(1),
        Sort::Bv(w) => Some(u32::from(w.get())),
        Sort::Array { .. } => None,
    }
}

fn get_arg<'w>(
    words: &'w [Option<Vec<i32>>],
    args: &[ExprId],
    n: usize,
    at: ErrorLocation,
) -> Result<&'w [i32]> {
    words[args[n].0 as usize]
        .as_deref()
        .ok_or_else(|| at.invalid("missing lowered operand"))
}

/// Generates the canonical V1 CNF for `roots` in exact postorder DFS order
/// (visiting each reachable node once, operands left-to-right), appending unit
/// clauses for `roots` last in order.
pub fn encode_roots(
    dag: &TypedDag<'_>,
    roots: &[ExprId],
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<CanonicalCnf> {
    let table = finite::Sharing::new(dag, budget, at)?;
    encode(dag, RootFrame::ordered(roots), budget, at, Some(table))
}

/// The frame is external to the DAG. A real And within either list remains
/// a gate even when it is the first or the only root.
#[derive(Clone, Copy, Debug)]
pub struct RootFrame<'a> {
    pub assertions: &'a [ExprId],
    pub assumptions: &'a [ExprId],
}

impl<'a> RootFrame<'a> {
    pub fn ordered(roots: &'a [ExprId]) -> Self {
        Self {
            assertions: roots,
            assumptions: &[],
        }
    }

    pub(crate) fn formula(
        dag: &'a TypedDag<'_>,
        root: &'a ExprId,
        split: bool,
        at: ErrorLocation,
    ) -> Result<Self> {
        if !split {
            return Ok(Self::ordered(std::slice::from_ref(root)));
        }
        let outer = dag.expr(*root, at)?;
        if outer.op != Op::And {
            return Err(at.invalid("expected synthetic outer conjunction"));
        }
        Ok(Self::ordered(&outer.args))
    }

    fn iter(self) -> impl Iterator<Item = &'a ExprId> {
        self.assertions.iter().chain(self.assumptions)
    }

    pub fn encode(
        self,
        dag: &TypedDag<'_>,
        budget: &mut CheckerBudget,
        at: ErrorLocation,
    ) -> Result<CanonicalCnf> {
        encode(dag, self, budget, at, None)
    }
}

/// Symbolic profile: distinct comparison nodes are not conflated. `Ule`
/// and `Sle` visit their operands in reverse order as negated strict tests.
pub fn encode_symbolic_roots(
    dag: &TypedDag<'_>,
    roots: &[ExprId],
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<CanonicalCnf> {
    RootFrame::ordered(roots).encode(dag, budget, at)
}

fn encode(
    dag: &TypedDag<'_>,
    roots: RootFrame<'_>,
    budget: &mut CheckerBudget,
    at: ErrorLocation,
    mut finite: Option<finite::Sharing>,
) -> Result<CanonicalCnf> {
    let mut visited = budget.filled(dag.nodes.len(), false, at)?;
    let mut order = Vec::new();
    let mut stack = Vec::new();
    for &root in roots.iter() {
        if dag.expr(root, at)?.sort != Sort::Bool {
            return Err(at.invalid("canonical circuit root must be Boolean"));
        }
        budget.push(&mut stack, (root, 0usize), at)?;
        while let Some((id, next)) = stack.last_mut() {
            budget.charge(1, at)?;
            let id = *id;
            if visited[id.0 as usize] {
                stack.pop();
                continue;
            }
            let node = dag.expr(id, at)?;
            if *next == node.args.len() {
                visited[id.0 as usize] = true;
                budget.push(&mut order, id, at)?;
                stack.pop();
            } else {
                // DFS 0..n in the desugared syntax. The virtual Not of a
                // reversed strict test has no gates or additional children.
                let i = if matches!(node.op, Op::Ule | Op::Sle) {
                    1 - *next
                } else {
                    *next
                };
                *next += 1;
                budget.push(&mut stack, (node.args[i], 0), at)?;
            }
        }
    }

    let mut enc = Encoder::new(budget, at)?;
    enc.budget
        .charge(dag.nodes.len().saturating_add(dag.declarations.len()), at)?;
    let mut words: Vec<Option<Vec<i32>>> = enc.budget.reserve(dag.nodes.len(), at)?;
    words.resize_with(dag.nodes.len(), || None);
    let mut ranges = enc.budget.filled(dag.declarations.len(), None, at)?;
    for id in order {
        let node = dag.expr(id, at)?;
        let Some(width) = bit_width(node.sort) else {
            return Err(at.invalid("array expression is not permitted in pure canonical circuit"));
        };
        enc.budget
            .charge(1usize.saturating_add(width as usize), at)?;
        if let Some(table) = &mut finite {
            table.visit(dag, id, node);
        }
        let out: Vec<i32> = match &node.op {
            Op::Bool(v) => {
                let mut bits = enc.budget.reserve(1, at)?;
                bits.push(constant(*v));
                bits
            }
            Op::Bits(bv) => {
                let bytes = bv.little_endian();
                let mut bits = enc.budget.reserve(width as usize, at)?;
                for i in 0..(width as usize) {
                    let is_one = (bytes[i / 8] >> (i % 8)) & 1 != 0;
                    bits.push(constant(is_one));
                }
                bits
            }
            Op::Var(decl_id) => {
                let slot = &mut ranges[decl_id.0 as usize];
                let first = if let Some(start) = *slot {
                    start
                } else {
                    let start = enc.fresh(width)?;
                    *slot = Some(start);
                    start
                };
                let mut bits = enc.budget.reserve(width as usize, at)?;
                bits.extend((first..first + width).map(|i| i as i32));
                bits
            }
            Op::Not | Op::BvNot => {
                let src = get_arg(&words, &node.args, 0, at)?;
                let mut out = enc.budget.reserve(src.len(), at)?;
                for &l in src {
                    out.push(-l);
                }
                out
            }
            Op::And => {
                let mut v = TRUE_LIT;
                for &a in &node.args {
                    let bit = words[a.0 as usize]
                        .as_deref()
                        .ok_or_else(|| at.invalid("missing operand"))?[0];
                    v = enc.and(v, bit)?;
                }
                let mut bits = enc.budget.reserve(1, at)?;
                bits.push(v);
                bits
            }
            Op::Or => {
                let mut v = FALSE_LIT;
                for &a in &node.args {
                    let bit = words[a.0 as usize]
                        .as_deref()
                        .ok_or_else(|| at.invalid("missing operand"))?[0];
                    v = enc.or(v, bit)?;
                }
                let mut bits = enc.budget.reserve(1, at)?;
                bits.push(v);
                bits
            }
            Op::Implies => {
                let a = get_arg(&words, &node.args, 0, at)?[0];
                let b = get_arg(&words, &node.args, 1, at)?[0];
                let mut bits = enc.budget.reserve(1, at)?;
                bits.push(enc.or(-a, b)?);
                bits
            }
            Op::Xor | Op::BvXor => {
                let a = get_arg(&words, &node.args, 0, at)?;
                let b = get_arg(&words, &node.args, 1, at)?;
                let mut out = enc.budget.reserve(a.len(), at)?;
                for (&x, &y) in a.iter().zip(b) {
                    out.push(enc.xor(x, y)?);
                }
                out
            }
            Op::BvAnd => {
                let a = get_arg(&words, &node.args, 0, at)?;
                let b = get_arg(&words, &node.args, 1, at)?;
                let mut out = enc.budget.reserve(a.len(), at)?;
                for (&x, &y) in a.iter().zip(b) {
                    out.push(enc.and(x, y)?);
                }
                out
            }
            Op::BvOr => {
                let a = get_arg(&words, &node.args, 0, at)?;
                let b = get_arg(&words, &node.args, 1, at)?;
                let mut out = enc.budget.reserve(a.len(), at)?;
                for (&x, &y) in a.iter().zip(b) {
                    out.push(enc.or(x, y)?);
                }
                out
            }
            Op::Ite => {
                let c = get_arg(&words, &node.args, 0, at)?[0];
                let t = get_arg(&words, &node.args, 1, at)?;
                let e = get_arg(&words, &node.args, 2, at)?;
                let mut out = enc.budget.reserve(t.len(), at)?;
                for (&tv, &ev) in t.iter().zip(e) {
                    out.push(enc.ite(c, tv, ev)?);
                }
                out
            }
            Op::Eq => {
                let a = get_arg(&words, &node.args, 0, at)?;
                let b = get_arg(&words, &node.args, 1, at)?;
                let mut bits = enc.budget.reserve(1, at)?;
                bits.push(enc.equal(a, b)?);
                bits
            }
            Op::Add | Op::Sub => {
                let a = get_arg(&words, &node.args, 0, at)?;
                let b = get_arg(&words, &node.args, 1, at)?;
                enc.add(a, b, node.op == Op::Sub)?
            }
            Op::Neg => {
                let a = get_arg(&words, &node.args, 0, at)?;
                let zeros = enc.budget.filled(a.len(), FALSE_LIT, at)?;
                enc.add(&zeros, a, true)?
            }
            Op::Mul => {
                let a = get_arg(&words, &node.args, 0, at)?;
                let b = get_arg(&words, &node.args, 1, at)?;
                enc.multiply(a, b)?
            }
            Op::Ult | Op::Slt | Op::Ule | Op::Sle => {
                let signed = matches!(node.op, Op::Slt | Op::Sle);
                let reverse = matches!(node.op, Op::Ule | Op::Sle);
                let (i, j) = if reverse { (1, 0) } else { (0, 1) };
                let a = get_arg(&words, &node.args, i, at)?;
                let b = get_arg(&words, &node.args, j, at)?;
                let lit = if let Some(table) = &mut finite {
                    table.less(&mut enc, signed, [node.args[i], node.args[j]], a, b)?
                } else {
                    enc.less(a, b, signed)?
                };
                let mut bits = enc.budget.reserve(1, at)?;
                bits.push(if reverse { -lit } else { lit });
                bits
            }
            Op::Shl => {
                let a = get_arg(&words, &node.args, 0, at)?;
                let b = get_arg(&words, &node.args, 1, at)?;
                enc.shift(a, b, true, false)?
            }
            Op::Lshr => {
                let a = get_arg(&words, &node.args, 0, at)?;
                let b = get_arg(&words, &node.args, 1, at)?;
                enc.shift(a, b, false, false)?
            }
            Op::Ashr => {
                let a = get_arg(&words, &node.args, 0, at)?;
                let b = get_arg(&words, &node.args, 1, at)?;
                enc.shift(a, b, false, true)?
            }
            Op::Concat => {
                let hi = get_arg(&words, &node.args, 0, at)?;
                let lo = get_arg(&words, &node.args, 1, at)?;
                let mut out = enc.budget.reserve(hi.len() + lo.len(), at)?;
                out.extend_from_slice(lo);
                out.extend_from_slice(hi);
                out
            }
            Op::Extract { high, low } => {
                let src = get_arg(&words, &node.args, 0, at)?;
                let mut out = enc.budget.reserve(usize::from(high - low + 1), at)?;
                out.extend_from_slice(&src[usize::from(*low)..=usize::from(*high)]);
                out
            }
            Op::ZeroExtend(k) => {
                let src = get_arg(&words, &node.args, 0, at)?;
                let mut out = enc.budget.reserve(src.len() + usize::from(*k), at)?;
                out.extend_from_slice(src);
                out.resize(src.len() + usize::from(*k), FALSE_LIT);
                out
            }
            Op::SignExtend(k) => {
                let src = get_arg(&words, &node.args, 0, at)?;
                let sign = *src.last().ok_or_else(|| at.invalid("empty bv"))?;
                let mut out = enc.budget.reserve(src.len() + usize::from(*k), at)?;
                out.extend_from_slice(src);
                out.resize(src.len() + usize::from(*k), sign);
                out
            }
            Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem | Op::Select | Op::Store | Op::ConstArray => {
                return Err(at.invalid("unsupported operator in canonical circuit profile V1"));
            }
        };
        words[id.0 as usize] = Some(out);
    }

    for &root in roots.iter() {
        let lit = words[root.0 as usize]
            .as_deref()
            .ok_or_else(|| at.invalid("missing lowered root"))?[0];
        enc.unit(lit)?;
    }

    Ok(CanonicalCnf {
        num_vars: enc.num_vars,
        clauses: enc.clauses,
    })
}

/// Regenerates the canonical CNF directly from `formula` and checks `proof.lrat`.
pub(crate) fn check_refutation(
    dag: &TypedDag<'_>,
    formula: ExprId,
    proof: &BooleanRefutation,
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<()> {
    let cnf = encode_roots(dag, &[formula], budget, at)?;
    if proof.lrat.num_vars < cnf.num_vars {
        return Err(at.invalid("LRAT proof declares fewer variables than canonical CNF"));
    }
    lrat::verify_unsat(&cnf.clauses, &proof.lrat, budget, at)
}
