use std::collections::HashMap;

use ir_core::{ast::*, provenance::{Provenance, Site}};

use super::{CalleeInputs, Fresh, Plan, guards};

fn next_block(f: &Function) -> Result<BlockId, String> {
    Ok(BlockId(u32::try_from(f.blocks.len()).map_err(|_| "block identifier space exhausted")?))
}

fn edge(block: BlockId) -> Edge { Edge { block, args: vec![] } }

pub(super) fn materialize(
    f: &mut Function, provenance: &mut Provenance, call: BlockId, fresh: &mut Fresh, plan: &Plan<'_>, abi: &arch_common::Abi<'_>,
    register_facts: &CalleeInputs,
) -> Result<Option<BlockId>, String> {
    let n = call.0 as usize;
    let Term::Call { context, target, continuation } = f.blocks[n].term.clone() else {
        return Err("summary plan lost its original call".into());
    };
    let spec = plan.summary.scalar_spec()?;
    let contract = &plan.summary.record.contract;
    let mut operands = HashMap::new();
    let mut inputs = Vec::with_capacity(contract.parameters.len());
    for (p, register) in spec.params.iter().zip(&contract.parameters) {
        let input = fresh.emit(&mut f.blocks[n].insts, p.width, Op::ReadReg(RegId(register.register), p.width), vec![])?;
        operands.insert(p.id, input.clone());
        inputs.push(input);
    }
    let guarded = !plan.unresolved.is_empty();
    // Keep the common branchless case at the original call block.
    let standalone = guarded || spec.blocks.len() != 1;
    let base = if standalone { next_block(f)? } else { call };
    let translate = |id: BlockId| -> Result<BlockId, String> {
        Ok(BlockId(base.0.checked_add(id.0).ok_or("block identifier space exhausted")?))
    };
    let mut bindings = HashMap::new();
    for block in &spec.blocks {
        for p in block.params.iter().chain(block.insts.iter().flat_map(|i| &i.results)) {
            let new = fresh.binding(p.width)?;
            operands.insert(p.id, Operand::Value(new.id));
            bindings.insert(p.id, new);
        }
    }
    let replace = |o: &Operand| match o {
        Operand::Value(id) => operands[id].clone(),
        Operand::Imm(_) => o.clone(),
    };
    let cond = if guarded {
        Some(guards::conditions(&mut f.blocks[n].insts, fresh, &inputs, &contract.parameters, &plan.unresolved)?)
    } else { None };
    for block in &spec.blocks {
        let params = block.params.iter().map(|p| bindings[&p.id]).collect();
        let mut insts: Vec<_> = block.insts.iter().map(|i| Inst {
            results: i.results.iter().map(|r| bindings[&r.id]).collect(),
            op: i.op.clone(),
            args: i.args.iter().map(replace).collect(),
        }).collect();
        let term = if let Term::Return(values) = &block.term {
            for ((register, val), &width) in contract.results.iter().zip(values).zip(&spec.returns) {
                insts.push(Inst {
                    results: vec![], op: Op::WriteReg(RegId(register.register), width), args: vec![replace(val)],
                });
            }
            // An omitted output is not preserved. Reuse a known machine value
            // if one was recovered from the bound callee, else forget the input.
            for (reg, width, constant) in register_facts.outputs(plan.callee) {
                if contract.preserved.contains(&reg.0) || contract.results.iter().any(|b| b.register == reg.0)
                    || reg == abi.stack_pointer && plan.summary.record.stack_return_adjust().is_some()
                {
                    continue;
                }
                let value = match constant {
                    Some(value) => Operand::Imm(Bits::from_u64(width, value)),
                    None => fresh.emit(&mut insts, width, Op::Havoc(width), vec![])?,
                };
                insts.push(Inst { results: vec![], op: Op::WriteReg(reg, width), args: vec![value] });
            }
            if let Some(adjust) = plan.summary.record.stack_return_adjust() {
                // The lifted CALL has already written its slot and decremented SP.
                // Only the substituted edge performs the matching pop here.
                let width = abi.pointer_width;
                let sp = abi.stack_pointer;
                let current = fresh.emit(&mut insts, width, Op::ReadReg(sp, width), vec![])?;
                let arch_common::ReturnAddress::Stack { endian, .. } = abi.return_address else {
                    return Err("stack-return projection requires a stack-based return ABI".into());
                };
                fresh.emit(&mut insts, width, Op::ReadMem(Access { width, endian, align: 1 }), vec![current.clone()])?;
                let next = fresh.emit(&mut insts, width, Op::Binary(Binary::Add), vec![
                    current, Operand::Imm(Bits::from_u64(width, adjust.into())),
                ])?;
                insts.push(Inst { op: Op::WriteReg(sp, width), args: vec![next], results: vec![] });
            }
            Term::Jump(continuation.clone())
        } else {
            let mut term = block.term.clone();
            term.visit_operands_mut(|o| *o = replace(o));
            for e in term.edges_mut() { e.block = translate(e.block)?; }
            term
        };
        if standalone {
            f.blocks.push(Block { params, insts, term });
        } else {
            f.blocks[n].insts.append(&mut insts);
            f.blocks[n].term = term;
        }
    }
    if let Some(cond) = cond {
        let fallback = next_block(f)?;
        f.blocks.push(Block { params: vec![], insts: vec![], term: Term::Call { context, target, continuation } });
        if let Some(bundle) = provenance.get(&Site::Term(call)).cloned() {
            provenance.insert(Site::Term(fallback), bundle);
        }
        f.blocks[n].term = Term::BranchIf { cond, yes: edge(base), no: edge(fallback) };
        return Ok(Some(fallback));
    } else if standalone {
        f.blocks[n].term = Term::Jump(edge(base));
    }
    Ok(None)
}
