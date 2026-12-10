//! Link bounded, individually lifted machine windows without cross-window register promotion.
use std::{collections::{BTreeMap, BTreeSet, VecDeque}, sync::Arc};

use arch_common::Lifted;
use ir_core::{ast::{Bits, Block, BlockId, Edge, Operand, Term, Width}, provenance::{Address, Site}};
use ir_eval::sandbox::ResolvedFunction;
use ir_passes::{ReadOnlyImage, canonicalize_observing_registers_with_sources, cfg};

pub(super) const MAX_BLOCKS: usize = 4096;

pub(super) fn body(
    entry: Address, width: Width, x86: bool, mut decode: impl FnMut(Address) -> Result<Option<Lifted>, String>,
) -> Result<Option<ResolvedFunction>, String> {
    let mut pending = VecDeque::from([entry]);
    let mut visited = BTreeSet::from([entry]);
    let mut units = BTreeMap::new();
    let mut remaining = MAX_BLOCKS;
    while let Some(at) = pending.pop_front() {
        let Some(mut unit) = decode(at)? else { continue };
        attach_call(&mut unit, width)?;
        if x86 {
            // Within one instruction, a repeated read is the same value (e.g. zeroing XOR).
            // Never promote across instructions: that can hoist untaken-path register reads and
            // change an execution with unspecified inputs. Every resulting site still belongs
            // to this one machine instruction, including the first effect at a stop boundary.
            let bundle = unit.provenance.values().next().cloned().ok_or("x86 instruction has no provenance")?;
            canonicalize_observing_registers_with_sources(&mut unit.function, &unit.provenance, &ReadOnlyImage::new(&[])?)?;
            unit.provenance.clear();
            for (id, block) in unit.function.blocks.iter().enumerate() {
                let id = BlockId(id as u32);
                unit.provenance.extend((0..block.insts.len()).map(|i| (Site::Inst(id, i), bundle.clone())));
                unit.provenance.insert(Site::Term(id), bundle.clone());
            }
        }
        let (blocks, exits) = cfg::window_exits(at, &unit)?;
        remaining = remaining.checked_sub(blocks).ok_or("eval lifted block limit reached")?;
        units.insert(at, unit);
        for (_, target) in exits {
            if visited.insert(target) {
                if visited.len() > MAX_BLOCKS { return Err("eval instruction window limit reached".into()); }
                pending.push_back(target);
            }
        }
    }
    if !units.contains_key(&entry) { return Ok(None); }
    let (function, provenance) = cfg::link_with_provenance(entry, &units)?;
    Ok(Some(ResolvedFunction { function: Arc::new(function), provenance: Arc::new(provenance) }))
}

fn attach_call(unit: &mut Lifted, width: Width) -> Result<(), String> {
    let (block, direct, resume) = match (unit.direct_call, unit.computed_call) {
        (None, None) => return Ok(()),
        (Some(call), None) => (call.block, Some(call.target), call.resume),
        (None, Some(call)) => (call.block, None, call.resume),
        (Some(_), Some(_)) => return Err("ambiguous lifted call metadata".into()),
    };
    let operand = |width: Width, n: u64| Operand::Imm(Bits::from_u64(width, n));
    let coordinate = |at: Address| {
        let pc = Bits::from_u64(width, at.pc);
        if pc.low_u64() != at.pc { return Err("lifted call address exceeds the ABI pointer width"); }
        Ok((operand(Width::B32, u64::from(at.context.0)), Operand::Imm(pc)))
    };
    let (resume_ctx, resume_pc) = coordinate(resume)?;
    let continuation = BlockId(unit.function.blocks.len() as u32);
    let term = &mut unit.function.blocks.get_mut(block.0 as usize).ok_or("invalid lifted call site")?.term;
    let Term::IndirectJump { context, target } = term else { return Err("lifted call is not a machine jump".into()); };
    let (context, target) = match direct {
        Some(at) => coordinate(at)?,
        None => (context.clone(), target.clone()),
    };
    *term = Term::Call { context, target, continuation: Edge { block: continuation, args: Vec::new() } };
    unit.function.blocks.push(Block { params: Vec::new(), insts: Vec::new(), term: Term::IndirectJump { context: resume_ctx, target: resume_pc } });
    let bundle = unit.provenance.get(&Site::Term(block)).cloned().ok_or("lifted call has no provenance")?;
    unit.provenance.insert(Site::Term(continuation), bundle);
    Ok(())
}
