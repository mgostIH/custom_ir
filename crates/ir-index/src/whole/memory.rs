//! Whole-image global footprints and independent optional high-water observations.
use crate::{FunctionSummary, GlobalFootprint, GlobalRegion, GlobalSpan, globals};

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


impl FunctionSummary {
    /// Both publication and admission consume this exact stream. In particular,
    /// neither path can lose the uncovered remainder of a clipped operation.
    fn local_spans(&self, regions: &[GlobalRegion], mut emit: impl FnMut(usize, GlobalSpan)) {
        for access in &self.accesses {
            let dir = usize::from(access.write);
            if !globals::clipped(access, regions, |span| emit(dir, span)) { emit(dir, GlobalSpan::UnknownGlobal); }
        }
        let opaque = self.failure.is_some() || self.local_unresolved || self.unmodeled_here;
        let unknown = &self.unknown_sites;
        for (dir, unresolved) in [unknown.read_truncated || !unknown.read.is_empty(),
            unknown.write_truncated || !unknown.write.is_empty()].into_iter().enumerate() {
            if opaque || unresolved || self.unlisted.entry[dir] != 0 || self.unlisted.other[dir] != 0 || self.unlisted.frame[dir] != 0 {
                emit(dir, GlobalSpan::UnknownGlobal);
            }
        }
    }

    pub(crate) fn covers_local_accesses(&self, regions: &[GlobalRegion]) -> bool {
        let mut covered = true;
        let sets = [&self.direct_globals.reads, &self.direct_globals.writes];
        self.local_spans(regions, |dir, span| {
            covered &= sets[dir].last() == Some(&GlobalSpan::UnknownGlobal) || sets[dir].binary_search(&span).is_ok();
        });
        covered
    }
}

pub(super) fn summarize(rows: &mut [&mut FunctionSummary], regions: &[GlobalRegion], components: &[Vec<usize>],
    edges: &[Vec<usize>], boundary: &[bool]) {
    // Rebuild after replay as well as a cold solve. The SCC cache contains
    // operation witnesses, never a closure tied to a previous caller graph.
    for members in components {
        let mut closure = GlobalFootprint::default();
        for &i in members {
            let row = &mut rows[i];
            let mut local = GlobalFootprint::default();
            row.local_spans(regions, |dir, span| insert(if dir == 0 { &mut local.reads } else { &mut local.writes }, span));
            include(&mut closure.reads, &local.reads);
            include(&mut closure.writes, &local.writes);
            row.direct_globals = local;
            for via in &row.delegated_accesses {
                let spans = if via.access.write { &mut closure.writes } else { &mut closure.reads };
                if !globals::clipped(&via.access, regions, |span| insert(spans, span)) { insert(spans, GlobalSpan::UnknownGlobal); }
            }
            let [reads, writes] = row.required_global_top();
            if reads || boundary[i] { insert(&mut closure.reads, GlobalSpan::UnknownGlobal); }
            if writes || boundary[i] { insert(&mut closure.writes, GlobalSpan::UnknownGlobal); }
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
    use crate::Access;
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
        summarize(&mut rows.iter_mut().collect::<Vec<_>>(), regions, &ir_analysis::module::components::callee_first(&edges), &edges, &[false; 4]);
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
