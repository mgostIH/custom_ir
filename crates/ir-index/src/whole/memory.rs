//! Whole-image global footprints and independent optional high-water observations.
use crate::{Access, FunctionSummary, GlobalFootprint, GlobalRegion, GlobalSpan, globals};
use ir_analysis::frame::FrameContract;

// Keep the lexicographically first witnesses and an explicit top on overflow.
// This union is associative and idempotent, including on recursive components.
fn insert(set: &mut Vec<GlobalSpan>, span: GlobalSpan) {
    let Err(i) = set.binary_search(&span) else { return };
    if set.len() == GlobalFootprint::LIMIT {
        let last = GlobalFootprint::LIMIT - 1;
        set[last] = GlobalSpan::UnknownGlobal;
        if i >= last { return; }
        set.remove(last - 1);
    }
    set.insert(i, span);
}

fn include(set: &mut Vec<GlobalSpan>, spans: &[GlobalSpan]) {
    for &span in spans { insert(set, span); }
}

fn observe(fp: &mut GlobalFootprint, access: &Access, regions: &[GlobalRegion]) {
    let (placed, unknown) = globals::clipped(access, regions);
    let spans = if access.write { &mut fp.writes } else { &mut fp.reads };
    if let Some(span) = placed { insert(spans, span); }
    if unknown { insert(spans, GlobalSpan::UnknownGlobal); }
}

pub(super) fn summarize(rows: &mut [FunctionSummary], regions: &[GlobalRegion], components: &[Vec<usize>],
    edges: &[Vec<usize>], frame: FrameContract) {
    // Rebuild after replay as well as a cold solve. The SCC cache contains
    // operation witnesses, never a closure tied to a previous caller graph.
    for members in components {
        let mut closure = GlobalFootprint::default();
        for &i in members {
            let row = &mut rows[i];
            let mut local = GlobalFootprint::default();
            for access in &row.accesses { observe(&mut local, access, regions); }
            let opaque = row.failure.is_some() || row.local_unresolved || row.unmodeled_here;
            for (dir, spans) in [&mut local.reads, &mut local.writes].into_iter().enumerate() {
                let unresolved = if dir == 0 { row.unknown_sites.read_truncated || !row.unknown_sites.read.is_empty() }
                    else { row.unknown_sites.write_truncated || !row.unknown_sites.write.is_empty() };
                if opaque || unresolved || row.unlisted.entry[dir] != 0 || row.unlisted.other[dir] != 0
                    || frame == FrameContract::StrictFlatMemory && row.unlisted.frame[dir] != 0 {
                    insert(spans, GlobalSpan::UnknownGlobal);
                }
            }
            include(&mut closure.reads, &local.reads);
            include(&mut closure.writes, &local.writes);
            row.direct_globals = local;
            for via in &row.delegated_accesses { observe(&mut closure, &via.access, regions); }
            let effects = &row.effects;
            // Delegated witnesses are optional refinements. A missing witness
            // cannot remove the leaf's directional may-effect from the SCC union.
            let lost = opaque || row.unmodeled || effects.unknown_call
                || effects.unresolved_indirect || effects.trap_resumes || row.linked_library
                || row.calls.iter().any(|e| e.kind == crate::EdgeKind::DirectExternal)
                || row.indirect_sites.iter().flatten().any(|s| s.kind != crate::SiteKind::IndirectJump);
            if lost || effects.unknown_read || effects.device_read { insert(&mut closure.reads, GlobalSpan::UnknownGlobal); }
            if lost || effects.unknown_write || effects.device_write { insert(&mut closure.writes, GlobalSpan::UnknownGlobal); }
            for &j in &edges[i] {
                // Intra-component closures are empty until the union is complete.
                include(&mut closure.reads, &rows[j].transitive_globals.reads);
                include(&mut closure.writes, &rows[j].transitive_globals.writes);
            }
        }
        if let Some((&last, rest)) = members.split_last() {
            for &i in rest { rows[i].transitive_globals.clone_from(&closure); }
            rows[last].transitive_globals = closure;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn closure_keeps_banks_stride_holes_and_both_recursive_directions() {
        let access = |base, stride, bounds, write| Access { base, width: 16, address_bits: 32,
            arithmetic: "native".into(), stride, bounds, write, ..Default::default() };
        let regions = GlobalRegion::gba();
        let mut rows = vec![FunctionSummary::default(); 4];
        rows[0].accesses.push(access(0x0200_0000, 8, Some((1, 3)), false));
        rows[1].accesses.push(access(0x0300_0010, 0, None, true));
        rows[2].accesses.push(access(0x0203_fff0, 8, Some((0, 0x20_0002)), false));
        rows[3].accesses.push(access(0x0200_0000, 4, None, true));
        let edges = [vec![1], vec![0], vec![0], vec![2]];
        summarize(&mut rows, regions, &ir_analysis::module::components::callee_first(&edges), &edges, FrameContract::AbiPrivateLocals);
        assert_eq!(rows[0].transitive_globals, rows[1].transitive_globals);
        let fp = &rows[0].transitive_globals;
        assert!(fp.may_read(0x0200_0009..0x0200_000a));
        assert!(!fp.may_read(0x0200_000a..0x0200_0010));
        assert!(fp.may_write(0x0300_0010..0x0300_0011));
        assert!(!fp.may_write(0x0200_0000..0x0204_0000));
        assert!(rows[0].direct_globals.writes.is_empty());
        assert_eq!(rows[2].direct_globals.reads, [GlobalSpan::StridedRange { base: 0x0203_fff0, stride: 8, count_bound: 2, width: 2 }, GlobalSpan::UnknownGlobal]);
        assert_eq!(rows[3].direct_globals.writes, [GlobalSpan::UnboundedRegion { region: regions[1] }, GlobalSpan::UnknownGlobal]);
        assert!(rows.iter().all(|r| r.transitive_globals.valid(regions)));
        let mut capped = Vec::new();
        for start in (0..100).rev() { insert(&mut capped, GlobalSpan::ExactRange { start, end: start + 1 }); }
        assert_eq!(capped.len(), GlobalFootprint::LIMIT);
        assert_eq!(capped.last(), Some(&GlobalSpan::UnknownGlobal));
    }
}
use ir_analysis::Pc;
use ir_core::provenance::Address;
use serde::Serialize;
use std::{fs::File, io::{Read, Seek}, time::{Duration, Instant}};

#[derive(Serialize)]
pub struct HighWater {
    pub phase: &'static str,
    /// A multi-function region is named by its first member, not charged to that function.
    pub entry: Option<Pc>,
    pub members: usize,
    pub hwm_kib: u64,
    pub current_kib: u64,
}

pub(super) struct Tracker {
    file: Option<File>,
    buf: String,
    pub samples: Vec<HighWater>,
    pub overhead: Duration,
}

impl Tracker {
    pub fn new(enabled: bool) -> Self {
        let file = (enabled && cfg!(target_os = "linux")).then(|| File::open("/proc/self/status").ok()).flatten();
        Self {file,buf:String::new(),samples:Vec::new(),overhead:Duration::ZERO}
    }

    pub fn sample(&mut self, phase: &'static str, entry: Option<Address>, members: usize) {
        let Some(file)=self.file.as_mut() else { return };
        let start=Instant::now();
        self.buf.clear();
        if file.rewind().and_then(|_| file.read_to_string(&mut self.buf)).is_err() {
            self.file=None;
            return;
        }
        let kib=|key|self.buf.lines().find_map(|s|s.strip_prefix(key))?.split_whitespace().next()?.parse().ok();
        if let (Some(hwm_kib),Some(current_kib))=(kib("VmHWM:"),kib("VmRSS:"))
            && self.samples.last().is_none_or(|s| s.hwm_kib < hwm_kib) {
            self.samples.push(HighWater{phase,entry:entry.map(Into::into),members,hwm_kib,current_kib});
        }
        self.overhead+=start.elapsed();
    }
}
