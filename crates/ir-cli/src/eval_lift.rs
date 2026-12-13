//! Link bounded, individually lifted machine windows without cross-window register promotion.
use std::{collections::{BTreeMap, BTreeSet, VecDeque}, sync::Arc};

use arch_common::Lifted;
use ir_core::{ast::{Binding, Bits, Block, BlockId, Edge, Function, Inst, Op, Operand, Term, Unary, ValueId, Width}, provenance::{Address, Site}};
use ir_eval::sandbox::ResolvedFunction;
use ir_passes::{ReadOnlyImage, canonicalize_observing_registers_with_sources, cfg, specialize::use_register};

pub(super) const MAX_BLOCKS: usize = 4096;

/// Both native evaluation and executable specialization install validity
/// guards before instruction-local normalization can erase a status read.
pub(super) fn prepare_x86(unit: &mut Lifted) -> Result<(), String> {
    crate::eval_status::guard(unit)?;
    // Call metadata still refers to the decoded blocks until linking.
    if unit.direct_call.is_none() && unit.computed_call.is_none() { normalize_x86(unit)?; }
    Ok(())
}

pub(super) fn token_widths(abi: &arch_common::Abi<'_>, lifter: &dyn arch_common::Lifter) -> Vec<Width> {
    let mut widths = Vec::new();
    for &id in abi.callee_saved {
        if let Some(reg) = lifter.register(id) && !widths.contains(&reg.width) { widths.push(reg.width); }
    }
    widths
}

/// An opaque value can travel through a register, a whole spill or an
/// edge argument. The first arithmetic use on each path must check it,
/// even if cross-instruction promotion later exposes an identity.
pub(super) fn preserve_uses(unit: &mut Lifted, widths: &[Width]) -> Result<(), String> {
    let mut sources = BTreeMap::new();
    for block in &unit.function.blocks {
        for inst in &block.insts {
            if let Op::ReadReg(reg, w) | Op::WriteReg(reg, w) = inst.op && Some(reg) == use_register(w) {
                return Err("reserved replay observation register".into());
            }
            if matches!(inst.op, Op::ReadReg(..) | Op::ReadMem(_)) {
                let result = inst.results[0];
                if widths.contains(&result.width) { sources.insert(result.id, result.width); }
            }
        }
        for p in &block.params {
            if widths.contains(&p.width) { sources.insert(p.id, p.width); }
        }
    }
    if sources.is_empty() { return Ok(()); }
    for (i, block) in unit.function.blocks.iter_mut().enumerate() {
        let id = BlockId(i as u32);
        if !block.insts.iter().any(|inst| inst.op.is_total_pure() && inst.args.iter().any(|arg|
            matches!(arg, Operand::Value(v) if sources.contains_key(v)))) { continue; }
        let original = std::mem::take(&mut block.insts);
        let bundles: Vec<_> = (0..original.len()).map(|n| unit.provenance.remove(&Site::Inst(id, n))).collect();
        let mut checks = BTreeSet::new();
        block.insts.reserve(original.len() + sources.len());
        for (inst, source) in original.into_iter().zip(bundles) {
            if inst.op.is_total_pure() {
                for arg in &inst.args {
                    if let Operand::Value(v) = arg && let Some(&width) = sources.get(v) && checks.insert(*v) {
                        if let Some(bundle) = &source { unit.provenance.insert(Site::Inst(id, block.insts.len()), bundle.clone()); }
                        let reg = use_register(width).ok_or("unsupported opaque token width")?;
                        block.insts.push(Inst { results: vec![], op: Op::WriteReg(reg, width), args: vec![arg.clone()] });
                    }
                }
            }
            if let Some(bundle) = source { unit.provenance.insert(Site::Inst(id, block.insts.len()), bundle); }
            block.insts.push(inst);
        }
    }
    Ok(())
}

/// Replay checks every pure operand before stepping. Consume the checked
/// value without altering any architectural state, after the last rewrite.
pub(super) fn lower_checks(f: &mut Function) -> Result<(), String> {
    let mut next = f.params.iter().chain(f.blocks.iter().flat_map(|b| b.params.iter()
        .chain(b.insts.iter().flat_map(|i| &i.results)))).map(|r| r.id.0).max().unwrap_or(0);
    for inst in f.blocks.iter_mut().flat_map(|b| &mut b.insts) {
        if let Op::WriteReg(reg, width) = inst.op && Some(reg) == use_register(width) {
            next = next.checked_add(1).ok_or("no fresh SSA ID for replay check")?;
            inst.op = Op::Unary(Unary::Not);
            inst.results.push(Binding { id: ValueId(next), width });
        }
    }
    Ok(())
}

/// Normalize reads of one machine instruction before linking. A zeroing
/// XOR has no input; an earlier instruction reading that register still
/// must fault if it is unbound. Every output site has the same source PC.
pub(super) fn normalize_x86(unit: &mut Lifted) -> Result<(), String> {
    let bundle = unit.provenance.values().next().cloned().ok_or("x86 instruction has no provenance")?;
    canonicalize_observing_registers_with_sources(&mut unit.function, &unit.provenance, &ReadOnlyImage::new(&[])?)?;
    unit.provenance.clear();
    for (id, block) in unit.function.blocks.iter().enumerate() {
        let id = BlockId(id as u32);
        unit.provenance.extend((0..block.insts.len()).map(|i| (Site::Inst(id, i), bundle.clone())));
        unit.provenance.insert(Site::Term(id), bundle.clone());
    }
    Ok(())
}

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
        if x86 && (unit.direct_call.is_some() || unit.computed_call.is_some()) { normalize_x86(&mut unit)?; }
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
