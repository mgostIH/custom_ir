//! A deterministic stream transducer, closed over (state, byte). Cursor zero
//! denotes the original snapshot; each consumption uses its next byte, never
//! a later mutable RAM version or a producer-chosen alternative address.
mod symbolic;
use crate::CheckedBitVector as Bits;
use crate::error::Result;
use crate::induction::{Environment, Procedure, Progress};
use crate::machine::{Operation, word_tag};
use crate::theorem_v2::{Evidence, Kernel};
use crate::{DeclId, ExprId, Op, Ownership, Sort};
use std::borrow::Cow;
use std::num::NonZeroU16;
pub use symbolic::*;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Reference {
    pub base: u64,
    pub length: u32,
    pub initial: ExprId,
    pub state: DeclId,
    pub byte: DeclId,
    pub step: ExprId,
    pub observe: ExprId,
    pub result: u16,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Point {
    pub cursor: u32,
    pub state: ExprId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Consumption {
    pub address: u64,
    pub next: ExprId,
}

impl<'a> Kernel<'a> {
    /// Evaluate only the reachable, pre-normalization predicate. Literals
    /// borrow the statement; computed values have metered backing storage.
    pub(crate) fn evaluate(
        &mut self,
        root: ExprId,
        assignment: &[(DeclId, ExprId)],
    ) -> Result<Cow<'a, Bits>> {
        self.expr(root)?;
        let n = root.0 as usize + 1;
        let mut needed = self.budget.filled(n, false, self.at)?;
        let mut values: Vec<Option<Cow<'a, Bits>>> = self.budget.reserve(n, self.at)?;
        let mut slots = self
            .budget
            .filled(self.core.declarations.len(), None, self.at)?;
        self.budget.charge(assignment.len(), self.at)?;
        for &(d, x) in assignment {
            let index = d.0 as usize;
            if self.symbolic && matches!(self.expr(x)?.sort, Sort::Array { .. }) {
                // A seed is data, never another open expression. This also
                // makes following Var -> seed links acyclic.
                let mut head = x;
                loop {
                    self.budget.charge(1, self.at)?;
                    let e = self.expr(head)?;
                    if e.op == Op::ConstArray {
                        self.literal(e.args[0])?;
                        break;
                    }
                    if e.op != Op::Store {
                        return Err(self.at.invalid("expected finite array seed"));
                    }
                    self.literal(e.args[1])?;
                    self.literal(e.args[2])?;
                    head = e.args[0];
                }
            } else if !matches!(self.expr(x)?.op, Op::Bool(_)) {
                self.literal(x)?;
            }
            if index >= slots.len()
                || self.expr(x)?.sort != self.core.declarations[index].sort
                || slots[index].replace(x).is_some()
            {
                return Err(self.at.invalid("duplicate or ill-typed assignment"));
            }
        }
        needed[n - 1] = true;
        for i in (0..n).rev() {
            if needed[i] {
                let args = &self.core.expressions[i].args;
                self.budget.charge(args.len(), self.at)?;
                for x in args {
                    needed[x.0 as usize] = true;
                }
            }
        }
        let at = self.at;
        for (i, e) in self.core.expressions[..n].iter().enumerate() {
            if !needed[i] {
                values.push(None);
                continue;
            }
            let w = match e.sort {
                Sort::Bool => 1,
                Sort::Bv(w) if self.symbolic || w.get() <= 128 => w.get(),
                Sort::Array { .. } if self.symbolic && i + 1 < n => {
                    // Store nodes form persistent override lists. Do not copy
                    // the array on each store or materialize its index space.
                    if let Op::Var(d) = e.op
                        && slots[d.0 as usize].is_none()
                    {
                        return Err(at.invalid("unbound array seed"));
                    }
                    values.push(None);
                    continue;
                }
                Sort::Bv(_) | Sort::Array { .. } => {
                    return Err(at.invalid("unsupported evaluation sort"));
                }
            };
            let get = |x: ExprId| values[x.0 as usize].as_deref().expect("reachable child");
            let child = |j: usize| get(e.args[j]);
            let boolean = |v: bool, b: &mut crate::CheckerBudget| -> Result<_> {
                Ok(Cow::Owned(Bits::new(
                    NonZeroU16::MIN,
                    b.filled(1, u8::from(v), at)?,
                )?))
            };
            let arrays = crate::scalar::Arrays {
                nodes: &self.core.expressions,
                values: &values,
                slots: &slots,
                at,
            };
            let value = match e.op {
                Op::Var(d) => {
                    let x = slots[d.0 as usize]
                        .ok_or_else(|| at.invalid("unbound seed or reference variable"))?;
                    if let Op::Bool(v) = self.expr(x)?.op {
                        boolean(v, self.budget)?
                    } else {
                        Cow::Borrowed(self.literal(x)?)
                    }
                }
                Op::Bits(_) => Cow::Borrowed(self.literal(ExprId(i as u32))?),
                Op::Bool(v) => boolean(v, self.budget)?,
                Op::Not => boolean(child(0).little_endian() == [0], self.budget)?,
                Op::Xor => boolean(child(0) != child(1), self.budget)?,
                Op::Implies => boolean(
                    child(0).little_endian() == [0] || child(1).little_endian() == [1],
                    self.budget,
                )?,
                Op::And => boolean(
                    e.args.iter().all(|&x| get(x).little_endian() == [1]),
                    self.budget,
                )?,
                Op::Or => boolean(
                    e.args.iter().any(|&x| get(x).little_endian() == [1]),
                    self.budget,
                )?,
                Op::Ite => {
                    let chosen = child(if child(0).little_endian() == [1] {
                        1
                    } else {
                        2
                    });
                    let bytes = chosen.little_endian();
                    self.budget.charge(bytes.len(), at)?;
                    let mut copy = self.budget.reserve(bytes.len(), at)?;
                    copy.extend_from_slice(bytes);
                    Cow::Owned(Bits::new(chosen.width(), copy)?)
                }
                Op::Select if self.symbolic => {
                    let word = arrays.select(e.args[0], child(1), self.budget)?;
                    let bytes = word.little_endian();
                    self.budget.charge(bytes.len(), at)?;
                    let mut copy = self.budget.reserve(bytes.len(), at)?;
                    copy.extend_from_slice(bytes);
                    Cow::Owned(Bits::new(word.width(), copy)?)
                }
                Op::Eq
                    if self.symbolic
                        && matches!(self.expr(e.args[0])?.sort, Sort::Array { .. }) =>
                {
                    boolean(
                        arrays.equal(e.args[0], e.args[1], self.budget)?,
                        self.budget,
                    )?
                }
                Op::Select | Op::Store | Op::ConstArray => {
                    return Err(at.invalid("array-valued seed or monitor"));
                }
                Op::Extract { .. }
                | Op::ZeroExtend(_)
                | Op::SignExtend(_)
                | Op::Concat
                | Op::Eq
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
                | Op::Sle => {
                    let op = if let Op::Extract { low, .. } = e.op {
                        Operation::Extract(low)
                    } else if matches!(e.op, Op::ZeroExtend(_)) {
                        Operation::ZeroExtend
                    } else if matches!(e.op, Op::SignExtend(_)) {
                        Operation::SignExtend
                    } else {
                        Operation::Word(
                            word_tag(&e.op).ok_or_else(|| at.invalid("unknown word op"))?,
                        )
                    };
                    Cow::Owned(crate::scalar::compute(
                        op,
                        w,
                        child(0),
                        child(e.args.len() - 1),
                        self.budget,
                        at,
                    )?)
                }
            };
            values.push(Some(value));
        }
        Ok(values.pop().flatten().expect("reachable root"))
    }

    fn evaluates_to(
        &mut self,
        root: ExprId,
        assignment: &[(DeclId, ExprId)],
        expected: ExprId,
    ) -> Result<bool> {
        let value = self.evaluate(root, assignment)?;
        let expected = self.literal(expected)?;
        // Borrowing a literal avoids allocating it, not scanning its bytes.
        self.budget.charge(value.little_endian().len(), self.at)?;
        Ok(value.as_ref() == expected)
    }
}

pub(crate) fn initial(k: &mut Kernel<'_>, p: &Procedure) -> Result<()> {
    let Some(r) = &p.reference else {
        return Ok(());
    };
    k.input(r.initial)?;
    let state = k.expr(r.initial)?.sort;
    let decl = |d: DeclId| {
        k.core
            .declarations
            .get(d.0 as usize)
            .filter(|x| x.ownership == Ownership::Mutable)
            .map(|d| d.sort)
    };
    if r.step.0 as usize >= k.prefix
        || r.observe.0 as usize >= k.prefix
        || r.state == r.byte
        || decl(r.state) != Some(state)
        || !matches!(decl(r.byte),Some(Sort::Bv(w)) if w.get()==8)
        || k.expr(r.step)?.sort != state
        || k.width(r.observe)? != k.width(p.entry.regs[k.reg(p, r.result)?])?
        || p.entry.monitor
            != Some(Point {
                cursor: 0,
                state: r.initial,
            })
        || r.base.checked_add(u64::from(r.length)).is_none()
        || r.length as usize > p.cells.len()
    {
        return Err(k.at.invalid("reference definition or initial mapping"));
    }
    k.width(r.initial)?;
    for (root, byte) in [(r.step, true), (r.observe, false)] {
        let mut seen = k.budget.filled(root.0 as usize + 1, false, k.at)?;
        seen[root.0 as usize] = true;
        for i in (0..seen.len()).rev() {
            if !seen[i] {
                continue;
            }
            let e = &k.core.expressions[i];
            if let Op::Var(d) = e.op
                && d != r.state
                && !(byte && d == r.byte)
            {
                return Err(k.at.invalid("open reference function"));
            }
            k.budget.charge(e.args.len(), k.at)?;
            for id in &e.args {
                seen[id.0 as usize] = true;
            }
        }
    }
    Ok(())
}

pub(crate) fn advance(
    k: &mut Kernel<'_>,
    p: &Procedure,
    env: &mut Environment,
    steps: &[Consumption],
) -> Result<()> {
    let Some(r) = &p.reference else {
        return if steps.is_empty() {
            Ok(())
        } else {
            Err(k.at.invalid("no monitor"))
        };
    };
    let point = env
        .monitor
        .as_mut()
        .ok_or_else(|| k.at.invalid("missing monitor point"))?;
    if point.cursor > r.length || k.width(point.state)? != k.width(r.initial)? {
        return Err(k.at.invalid("monitor state shape"));
    }
    for step in steps {
        k.budget.charge(32, k.at)?;
        if point.cursor >= r.length || step.address != r.base + u64::from(point.cursor) {
            return Err(k.at.invalid("stream skip, overrun or duplication"));
        }
        let i = k.cell(p, step.address)?;
        let x = p.entry.memory[i];
        if !p.cells[i].read
            || k.width(step.next)? != k.width(point.state)?
            || !k.evaluates_to(r.step, &[(r.state, point.state), (r.byte, x)], step.next)?
        {
            return Err(k.at.invalid("monitor step equation"));
        }
        point.state = step.next;
        point.cursor += 1;
    }
    Ok(())
}

pub(crate) fn terminal(
    k: &mut Kernel<'_>,
    p: &Procedure,
    env: &Environment,
    proof: Evidence,
    facts: &[ExprId],
) -> Result<()> {
    let (Some(r), Some(point)) = (&p.reference, env.monitor) else {
        return Err(k.at.invalid("missing reference"));
    };
    let actual = env.regs[k.reg(p, r.result)?];
    if point.cursor != r.length || env.memory != p.entry.memory {
        return Err(k.at.invalid("stream terminal length or RAM frame"));
    }
    if k.expr(r.observe)?.op == Op::Var(r.state) {
        return k.equal(actual, point.state, proof, facts);
    }
    if proof != Evidence::Direct || !k.evaluates_to(r.observe, &[(r.state, point.state)], actual)? {
        return Err(k.at.invalid("monitor observation"));
    }
    Ok(())
}

/// Verifies that two procedures share the same reference, observation, domain,
/// environment, and progress grade. When the shared grade is
/// [`Progress::Matched`], composition establishes partial agreement only, not
/// synchronized termination/progress between returning and looping executions.
pub(crate) fn compose(k: &mut Kernel<'_>, a: &Procedure, b: &Procedure) -> Result<Progress> {
    k.budget.charge(
        a.cells.len()
            + a.registers.len()
            + a.entry.ghosts.len()
            + a.entry.ssa.len()
            + a.original.image.as_ref().map_or(0, |x| x.bytes.len()),
        k.at,
    )?;
    if a.reference.is_none()
        || a.reference != b.reference
        || a.entry != b.entry
        || a.registers != b.registers
        || a.cells != b.cells
        || a.domain != b.domain
        || a.original.abi != b.original.abi
        || a.original.context != b.original.context
        || a.original.image.is_some() != b.original.image.is_some()
        || (!k.symbolic && a.original.image != b.original.image)
        || a.original.parameters != b.original.parameters
        || a.imports != b.imports
        || a.progress != b.progress
    {
        return Err(k
            .at
            .invalid("different reference, observation, domain or environment"));
    }
    Ok(a.progress)
}
