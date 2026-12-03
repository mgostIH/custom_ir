use ir_core::{ast::*, provenance::Provenance};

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
        if !identities(f) { return Ok(()); }
    }
}
