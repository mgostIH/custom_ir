//! Link bounded, individually lifted machine windows without cross-window register promotion.
use std::{collections::{BTreeMap, BTreeSet, VecDeque}, sync::Arc};

use arch_common::Lifted;
use ir_core::{ast::{BlockId, Inst, ObservationOp, Op, Operand, Width}, provenance::{Address, Site}};
use ir_eval::sandbox::ResolvedFunction;
use ir_passes::{ReadOnlyImage, canonicalize, cfg};

pub(super) const MAX_BLOCKS: usize = 4096;

/// Both native evaluation and executable specialization install validity
/// guards before instruction-local normalization can erase a status read.
pub(super) fn prepare_x86(unit: &mut Lifted) -> Result<(), String> {
    crate::eval_status::guard(unit)?;
    // Call metadata still refers to the decoded blocks until linking.
    if unit.exits.call_site().is_none() {
        normalize_x86(unit, &crate::eval_status::NORMALIZE)?;
    }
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
            if let Op::Observe(ObservationOp::RequireConcrete(_)) = inst.op
                && let [Operand::Value(v)] = inst.args.as_slice() { checks.insert(*v); }
            if inst.op.is_total_pure() {
                for arg in &inst.args {
                    if let Operand::Value(v) = arg && let Some(&width) = sources.get(v) && checks.insert(*v) {
                        if let Some(bundle) = &source { unit.provenance.insert(Site::Inst(id, block.insts.len()), bundle.clone()); }
                        block.insts.push(Inst { results: vec![], op: Op::Observe(ObservationOp::RequireConcrete(width)), args: vec![arg.clone()] });
                    }
                }
            }
            if let Some(bundle) = source { unit.provenance.insert(Site::Inst(id, block.insts.len()), bundle); }
            block.insts.push(inst);
        }
    }
    Ok(())
}

/// Normalize reads of one machine instruction before linking. A zeroing
/// XOR has no input; an earlier instruction reading that register still
/// must fault if it is unbound. Every output site has the same source PC.
pub(super) fn normalize_x86(unit: &mut Lifted, observation: &ir_passes::ObservationContract) -> Result<(), String> {
    let bundle = unit.provenance.values().next().cloned().ok_or("x86 instruction has no provenance")?;
    canonicalize(&mut unit.function, &unit.provenance, &ReadOnlyImage::new(&[])?, observation)?;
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
        if let Some(resume) = ir_analysis::view::attach_call(&mut unit, width)? {
            if !unit.provenance.contains_key(&Site::Term(resume)) {
                return Err("lifted call has no provenance".into());
            }
            if x86 {
                normalize_x86(&mut unit, &crate::eval_status::NORMALIZE)?;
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
