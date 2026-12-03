use arch_common::Abi;
use ir_core::{MemoryContract, ast::*, memory::RegisterEffect, provenance::Site};

use crate::{project::{ValueConstraint, ValuePrecondition}, value::{self, AbsVal, ValueAnalysis}};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Status { Holds, Impossible, Unknown }

/// Resolve the value of a register at a call term, not its value at function entry.
/// Reads count as witnesses only until an intervening write or opaque effect. At
/// merges every reaching path must contribute; cycles cannot prove facts alone.
pub(crate) struct GuardAnalysis<'a> {
    f: &'a Function,
    values: ValueAnalysis,
    predecessors: Vec<Vec<BlockId>>,
}

impl<'a> GuardAnalysis<'a> {
    pub(crate) fn new(f: &'a Function, _abi: &Abi<'_>) -> Result<Self, String> {
        let values = value::analyze(f)?;
        let mut predecessors = vec![vec![]; f.blocks.len()];
        for (i, block) in f.blocks.iter().enumerate() {
            for edge in block.term.edges() {
                predecessors[edge.block.0 as usize].push(BlockId(i as u32));
            }
        }
        Ok(Self { f, values, predecessors })
    }

    pub(crate) fn check(&self, site: Site, guards: &[ValuePrecondition]) -> Result<(), String> {
        let Site::Term(block) = site else { return Err("summary guard requires a call terminator".into()); };
        for guard in guards {
            match self.status(block, guard)? {
                Status::Holds => {}
                status @ (Status::Impossible | Status::Unknown) => return Err(format!("{}: {}", describe(guard), message(status))),
            }
        }
        Ok(())
    }

    pub(super) fn status(&self, site: BlockId, guard: &ValuePrecondition) -> Result<Status, String> {
        let width = Width::new(guard.width).ok_or("zero-width summary guard")?;
        if !self.values.reachable(site) { return Ok(Status::Unknown); }
        let value = self.reaching(site, RegId(guard.register), width);
        let Some((lo, hi)) = value.unsigned() else { return Ok(Status::Unknown); };
        Ok(match guard.constraint {
            ValueConstraint::NonZero if !value.contains(0) => Status::Holds,
            ValueConstraint::NonZero if hi == 0 => Status::Impossible,
            ValueConstraint::UnsignedRange { min, max } if lo >= min && hi <= max => Status::Holds,
            ValueConstraint::UnsignedRange { min, max } if lo > max || hi < min => Status::Impossible,
            ValueConstraint::NonZero | ValueConstraint::UnsignedRange { .. } => Status::Unknown,
        })
    }

    fn reaching(&self, site: BlockId, reg: RegId, width: Width) -> AbsVal {
        let mut visited = vec![false; self.f.blocks.len()];
        let mut pending = vec![site];
        let top = AbsVal::top(width);
        let mut joined: Option<AbsVal> = None;
        'next: while let Some(block) = pending.pop() {
            let n = block.0 as usize;
            if std::mem::replace(&mut visited[n], true) { continue; }
            for inst in self.f.blocks[n].insts.iter().rev() {
                let (arg, read) = if let Op::ReadReg(r, w) = inst.op && r == reg {
                    if w != width { return top; }
                    (Operand::Value(inst.results[0].id), true)
                } else if let Op::WriteReg(r, w) = inst.op && r == reg {
                    if w != width { return top; }
                    (inst.args[0].clone(), false)
                } else {
                    if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber { return top; }
                    continue;
                };
                // A read witnesses the current register version and may safely use a
                // dominating branch's refinement. A store's SSA source could have been
                // rebound by a loop after the store, so query it where it was written.
                let current = if read { self.values.operand(site, &arg) } else { None }
                    .or_else(|| self.values.operand(block, &arg)).unwrap_or(top);
                joined = Some(joined.map_or(current, |previous| previous.join(current)));
                if joined == Some(top) { return top; }
                continue 'next;
            }
            if n == 0 { return top; }
            for &pred in &self.predecessors[n] {
                if !self.values.reachable(pred) { continue; }
                if matches!(self.f.blocks[pred.0 as usize].term, Term::Call { .. }) { return top; }
                pending.push(pred);
            }
        }
        joined.unwrap_or(top)
    }
}

pub(super) fn describe(g: &ValuePrecondition) -> String {
    let prefix = format!("r{}:bv{}", g.register, g.width);
    match g.constraint {
        ValueConstraint::NonZero => format!("{prefix} != 0"),
        ValueConstraint::UnsignedRange { min, max } => format!("{prefix} in [{min}, {max}] (unsigned)"),
    }
}

pub(super) fn message(status: Status) -> &'static str {
    match status {
        Status::Holds => "proved at call site",
        Status::Impossible => "excluded by caller values",
        Status::Unknown => "not established at call site",
    }
}

pub(super) fn conditions(insts: &mut Vec<Inst>, ids: &mut super::Fresh, inputs: &[Operand], parameters: &[crate::project::RegisterBinding], guards: &[&ValuePrecondition]) -> Result<Operand, String> {
    let mut condition = None;
    for &guard in guards {
        let width = Width::new(guard.width).ok_or("zero-width summary guard")?;
        let pos = parameters.iter().position(|binding| binding.register == guard.register)
            .ok_or("guard does not bind a spec parameter")?;
        let value = inputs[pos].clone();
        let imm = |value| Operand::Imm(Bits::from_u64(width, value));
        let test = match guard.constraint {
            ValueConstraint::NonZero => ids.emit(insts, Width::B1, Op::Binary(Binary::Ne), vec![value, imm(0)])?,
            ValueConstraint::UnsignedRange { min, max } => {
                let max_test = ids.emit(insts, Width::B1, Op::Binary(Binary::ULe), vec![value.clone(), imm(max)])?;
                if min == 0 { max_test } else {
                    let min_test = ids.emit(insts, Width::B1, Op::Binary(Binary::ULe), vec![imm(min), value])?;
                    ids.emit(insts, Width::B1, Op::Binary(Binary::And), vec![min_test, max_test])?
                }
            }
        };
        condition = Some(match condition {
            None => test,
            Some(earlier) => ids.emit(insts, Width::B1, Op::Binary(Binary::And), vec![earlier, test])?,
        });
    }
    condition.ok_or_else(|| "missing dynamic summary guard".into())
}
