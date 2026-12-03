use ir_core::{ast::*, provenance::{Provenance, Site}};
use std::collections::HashSet;

// Express the identities as copies understood by the ordinary SSA cleanup,
// without changing canonical simplification (which also normalizes addresses).
fn identities(f: &mut Function) -> bool {
    let zero = |o: &Operand| matches!(o, Operand::Imm(b) if b.low_u64() == 0
        && b.as_biguint().is_none_or(|n| n.bits() == 0));
    let mut changed = false;
    for i in f.blocks.iter_mut().flat_map(|b| &mut b.insts) {
        let redundant = match (&i.op, i.args.as_slice()) {
            (Op::Binary(Binary::Add | Binary::Sub), [_, b]) if zero(b) => 1,
            (Op::Binary(Binary::Add), [a, _]) if zero(a) => 0,
            _ => continue,
        };
        i.args.swap_remove(redundant);
        i.op = Op::ZExt(i.results[0].width);
        changed = true;
    }
    changed
}

/// Compact an instruction sequence and move (never copy) its surviving witnesses.
pub(super) fn retain_insts(
    block: &mut Block, id: BlockId, sources: &mut Provenance, mut keep: impl FnMut(usize, &Inst) -> bool,
) {
    let (mut old, mut new) = (0, 0);
    block.insts.retain(|inst| {
        let keep = keep(old, inst);
        if !keep || old != new {
            let bundle = sources.remove(&Site::Inst(id, old));
            if keep && let Some(bundle) = bundle { sources.insert(Site::Inst(id, new), bundle); }
        }
        old += 1;
        new += usize::from(keep);
        keep
    });
}

// ABI-private L3 under Normal: register reads are initialized, infallible
// storage reads. Never generalize this to ordinary RAM, devices or ReadInput.
fn prune_dead_reads(f: &mut Function, source: &mut Provenance) {
    let mut unused: HashSet<_> = f.blocks.iter().flat_map(|b| &b.insts)
        .filter(|i| matches!(i.op, Op::ReadReg(..))).map(|i| i.results[0].id).collect();
    for b in &f.blocks {
        if unused.is_empty() { return; }
        let mut used = |op: &Operand| { if let Operand::Value(id) = op { unused.remove(id); } };
        b.insts.iter().flat_map(|i| &i.args).for_each(&mut used);
        b.term.visit_operands(used);
    }
    if unused.is_empty() { return; }
    for (n, b) in f.blocks.iter_mut().enumerate() {
        retain_insts(b, BlockId(n as u32), source, |_, i| {
            !matches!(i.op, Op::ReadReg(..)) || !unused.contains(&i.results[0].id)
        });
    }
}

pub(super) fn clean(
    f: &mut Function, source: &mut Provenance, origins: &mut Vec<BlockId>,
) -> Result<(), String> {
    identities(f);
    loop {
        let cleaned = ir_passes::cleanup_with_sources(f, source)?;
        *source = cleaned.provenance;
        let mut remapped = cleaned.terminators;
        // Compaction/fusion can reorder block origins; read from the old map.
        for original in &mut remapped { *original = origins[original.0 as usize]; }
        *origins = remapped;
        if !identities(f) {
            prune_dead_reads(f, source);
            return Ok(());
        }
    }
}
