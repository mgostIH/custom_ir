//! Word-level counterparts. All terms must belong to the same arena. Physical
//! byte addresses use bv64, independent of an array's internal coordinates.

use super::{ByteRange, Footprint};
use sat_smt::{Term, Terms};

pub fn contains(s: &mut Terms, byte: Term, ranges: &[ByteRange]) -> Term {
    let mut hit = s.ff();
    for run in ranges.iter().flat_map(|r| r.runs()) {
        let lo = s.bv_u64(*run.start(), 64);
        let hi = s.bv_u64(*run.end(), 64);
        let above = s.bvule(lo, byte);
        let below = s.bvule(byte, hi);
        let inside = s.and2(above, below);
        hit = s.or2(hit, inside);
    }
    hit
}

/// Addition is modular at the width of `start`. For a non-wrapping machine
/// the commit predicate must include successful checked transfer, not merely
/// the pre-instruction path. A masked-out lane never contributes a hit.
pub fn modular_overlap(
    s: &mut Terms,
    start: Term,
    footprint: &Footprint<Term>,
    protected: &[ByteRange],
) -> Result<Term, String> {
    let width = s.width(start);
    if !matches!(width, 32 | 64) {
        return Err("unsupported physical address width".into());
    }
    let mut hit = s.ff();
    for lane in footprint.lanes() {
        if s.bool_value(lane.commit) == Some(false) {
            continue;
        }
        let offset = s.bv_u64(lane.offset, width);
        let byte = s.bvadd(start, offset);
        let byte = s.zext(byte, 64 - width);
        let inside = contains(s, byte, protected);
        let changed = s.and2(lane.commit, inside);
        hit = s.or2(hit, changed);
    }
    Ok(hit)
}

/// The permitted-write predicate and both array selections must refer to the
/// same physical byte, even when RAM indices are relative to an entry origin.
pub fn frame_at(s: &mut Terms, entry: Term, exit: Term, index: Term, may_write: Term) -> Term {
    if entry == exit {
        return s.tt();
    }
    let before = s.select(entry, index);
    let after = s.select(exit, index);
    let same = s.eq(before, after);
    s.or2(may_write, same)
}
