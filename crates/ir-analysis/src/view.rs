//! Construct a call-aware analysis view from machine windows. The executable L0/L1 artifacts
//! are unchanged. Only direct calls explicitly classified by an architecture become `Call`.
use arch_common::{Abi, Lifted};
use ir_core::{ast::*, provenance::Address};
use std::collections::BTreeMap;

pub fn link_calls(
    entry: Address,
    mut units: BTreeMap<Address, Lifted>,
    abi: &Abi<'_>,
) -> Result<Function, String> {
    let operand = |width, value| Operand::Imm(Bits::from_u64(width, value));
    let args = |addr: Address| -> Result<(Operand, Operand), String> {
        let w = abi.pointer_width;
        if w.bits() > 64 || (w.bits() < 64 && addr.pc >> w.bits() != 0) {
            return Err("call address outside ABI pointer width".into());
        }
        Ok((
            operand(Width::B32, addr.context.0.into()),
            operand(w, addr.pc),
        ))
    };
    for unit in units.values_mut() {
        let Some(call) = unit.direct_call.take() else {
            continue;
        };
        let (context, target) = args(call.target)?;
        let (resume_ctx, resume_pc) = args(call.resume)?;
        let blocks = &mut unit.function.blocks;
        let continuation = Edge {
            block: BlockId(u32::try_from(blocks.len()).map_err(|_| "too many blocks")?),
            args: vec![],
        };
        let b = blocks
            .get_mut(call.block.0 as usize)
            .ok_or("invalid call site block")?;
        if !matches!(b.term, Term::IndirectJump { .. }) {
            return Err("call site does not end in a machine jump".into());
        }
        b.term = Term::Call {
            context,
            target,
            continuation,
        };
        blocks.push(Block {
            params: vec![],
            insts: vec![],
            term: Term::IndirectJump {
                context: resume_ctx,
                target: resume_pc,
            },
        });
    }
    ir_passes::canonicalize(&ir_passes::cfg::link(entry, &units)?)
}
