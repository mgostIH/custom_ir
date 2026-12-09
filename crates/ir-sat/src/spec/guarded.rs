use ir_analysis::project::GuardedReturnBound;
use ir_core::ast::{Binary, Binding, BlockId, Function, Inst, Op, Operand, RegId, Term, ValueId, Width};

use super::{Contract, Output, WordInit};

/// Lower a scoped postcondition to an ordinary exact-miter observation. Only
/// the postcondition witness IR changes: the certified exit, frame effects,
/// execution coverage and cut-point obligations are checked as usual.
pub fn observe_guarded_return(f: &mut Function, contract: &Contract, bound: GuardedReturnBound) -> Result<(), String> {
    ir_core::verify::verify(f)?;
    if f.blocks.iter().flat_map(|b| b.term.edges()).any(|edge| edge.block == BlockId(0)) {
        return Err("guarded return cannot capture the original entry divisor when bb0 has a predecessor".into());
    }
    let (result, divisor) = (RegId(bound.result), RegId(bound.divisor));
    let Some(WordInit::Range { width, lo, hi }) = contract.registers.get(&divisor) else {
        return Err("the guarded return divisor needs an unsigned entry range".into());
    };
    let width = *width;
    if !matches!(contract.outputs.as_slice(), [(Output::Register(reg), Output::Return(0))] if *reg == result)
        || contract.preserved.contains(&result) || width.bits() > 64
        || bound.min == 0 || *lo != bound.min || *hi != u64::MAX >> (64 - width.bits())
    {
        return Err("guarded return needs exactly its result observation and its full lower-bounded divisor domain".into());
    }
    let mut next = f.params.iter().chain(f.blocks.iter().flat_map(|b| b.params.iter()
        .chain(b.insts.iter().flat_map(|inst| &inst.results))))
        .map(|b| u64::from(b.id.0) + 1).max().unwrap_or(0);
    let mut bind = |width| {
        let id = ValueId(u32::try_from(next).map_err(|_| "guarded return exhausted SSA identifiers")?);
        next += 1;
        Ok::<_, String>((Binding { id, width }, Operand::Value(id)))
    };
    let (input, captured) = bind(width)?;
    f.blocks[0].insts.insert(0, Inst { op: Op::ReadReg(divisor, width), args: vec![], results: vec![input] });
    for block in &mut f.blocks {
        if !matches!(block.term, Term::Return(_) | Term::IndirectJump { .. }) { continue; }
        let (output, actual) = bind(width)?;
        let (comparison, holds) = bind(Width::B1)?;
        let (observation, widened) = bind(width)?;
        block.insts.extend([
            Inst { op: Op::ReadReg(result, width), args: vec![], results: vec![output] },
            Inst { op: Op::Binary(Binary::ULt), args: vec![actual, captured.clone()], results: vec![comparison] },
            Inst { op: Op::ZExt(width), args: vec![holds], results: vec![observation] },
            Inst { op: Op::WriteReg(result, width), args: vec![widened], results: vec![] },
        ]);
    }
    ir_core::verify::verify(f)
}
