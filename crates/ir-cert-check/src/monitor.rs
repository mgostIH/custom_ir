//! A deterministic stream transducer, closed over (state, byte). Cursor zero
//! denotes the original snapshot; each consumption uses its next byte, never
//! a later mutable RAM version or a producer-chosen alternative address.
use crate::error::Result;
use crate::induction::{Environment, Procedure, Progress};
use crate::machine::{concrete, mask, word_tag};
use crate::theorem_v2::{Evidence, Kernel};
use crate::{DeclId, ExprId, Op, Ownership, Sort};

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

impl Kernel<'_> {
    /// A finite assignment is an inhabitation proof only after replaying
    /// every reachable operator of the raw, pre-normalization predicate.
    pub(crate) fn evaluate(
        &mut self,
        root: ExprId,
        assignment: &[(DeclId, ExprId)],
    ) -> Result<u128> {
        self.expr(root)?;
        let n = root.0 as usize + 1;
        let mut needed = self.budget.filled(n, false, self.at)?;
        let mut values = self.budget.filled(n, 0u128, self.at)?;
        let mut slots = self
            .budget
            .filled(self.core.declarations.len(), None, self.at)?;
        self.budget.charge(assignment.len(), self.at)?;
        for &(d, x) in assignment {
            let index = d.0 as usize;
            let value = if let Op::Bool(v) = self.expr(x)?.op {
                u128::from(v)
            } else {
                self.literal(x)?
            };
            if index >= slots.len()
                || self.expr(x)?.sort != self.core.declarations[index].sort
                || slots[index].replace(value).is_some()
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
        for (i, e) in self.core.expressions[..n].iter().enumerate() {
            if !needed[i] {
                continue;
            }
            let width = |s: Sort| match s {
                Sort::Bool => Ok(1),
                Sort::Bv(w) if w.get() <= 128 => Ok(w.get()),
                Sort::Bv(_) | Sort::Array { .. } => {
                    Err(self.at.invalid("unsupported evaluation sort"))
                }
            };
            let w = width(e.sort)?;
            let child = |j: usize| values[e.args[j].0 as usize];
            let arg_width = |j: usize| width(self.core.expressions[e.args[j].0 as usize].sort);
            let value = match e.op {
                Op::Var(d) => slots[d.0 as usize]
                    .ok_or_else(|| self.at.invalid("unbound seed or reference variable"))?,
                Op::Bits(_) => self.literal(ExprId(i as u32))?,
                Op::Bool(b) => u128::from(b),
                Op::Not => 1 - child(0),
                Op::Xor => child(0) ^ child(1),
                Op::Implies => (1 - child(0)) | child(1),
                Op::And => u128::from(e.args.iter().all(|x| values[x.0 as usize] == 1)),
                Op::Or => u128::from(e.args.iter().any(|x| values[x.0 as usize] == 1)),
                Op::Ite => child(if child(0) == 1 { 1 } else { 2 }),
                Op::Extract { low, .. } => child(0) >> low,
                Op::Concat => (child(0) << arg_width(1)?) | child(1),
                Op::ZeroExtend(_) => child(0),
                Op::SignExtend(_) => {
                    let shift = 128 - arg_width(0)?;
                    (((child(0) << shift) as i128) >> shift) as u128
                }
                Op::Select | Op::Store | Op::ConstArray => {
                    return Err(self.at.invalid("array-valued seed or monitor"));
                }
                Op::Eq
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
                    let code = word_tag(&e.op).ok_or_else(|| self.at.invalid("unknown word op"))?;
                    concrete(
                        code,
                        arg_width(0)?,
                        child(0),
                        if e.args.len() > 1 { child(1) } else { 0 },
                    )
                    .ok_or_else(|| self.at.invalid("unsupported computation"))?
                }
            };
            values[i] = value & mask(w);
        }
        Ok(values[n - 1])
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
            || k.evaluate(r.step, &[(r.state, point.state), (r.byte, x)])?
                != k.literal(step.next)?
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
    if proof != Evidence::Direct
        || k.evaluate(r.observe, &[(r.state, point.state)])? != k.literal(actual)?
    {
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
        || a.original.image != b.original.image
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
