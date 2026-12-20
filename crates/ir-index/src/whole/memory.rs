//! Whole-image global footprints and independent optional high-water observations.
use crate::{PublishedSummary, GlobalFootprint, GlobalRegion, GlobalSpan, globals};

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

fn footprint_spans(footprint: &GlobalFootprint, mut emit: impl FnMut(usize, GlobalSpan)) {
    for (dir, spans) in [&footprint.reads, &footprint.writes].into_iter().enumerate() {
        for &span in spans { emit(dir, span); }
    }
}

fn covers(footprint: &GlobalFootprint, dir: usize, span: GlobalSpan) -> bool {
    let set = if dir == 0 { &footprint.reads } else { &footprint.writes };
    set.last() == Some(&GlobalSpan::UnknownGlobal) || set.binary_search(&span).is_ok()
}


impl PublishedSummary {
    /// Both publication and admission consume this exact stream. In particular,
    /// neither path can lose the uncovered remainder of a clipped operation.
    fn local_spans(&self, regions: &[GlobalRegion], mut emit: impl FnMut(usize, GlobalSpan)) {
        for access in &self.local().accesses {
            let dir = usize::from(access.write);
            if !globals::clipped(access, regions, |span| emit(dir, span)) { emit(dir, GlobalSpan::UnknownGlobal); }
        }
        let opaque = self.failure().is_some() || self.machine().local_unresolved || self.local().unmodeled_here;
        let unknown = &self.local().unknown_sites;
        for (dir, unresolved) in [unknown.read_truncated || !unknown.read.is_empty(),
            unknown.write_truncated || !unknown.write.is_empty()].into_iter().enumerate() {
            if opaque || unresolved || self.local().unlisted.entry[dir] != 0 || self.local().unlisted.other[dir] != 0 || self.local().unlisted.frame[dir] != 0 {
                emit(dir, GlobalSpan::UnknownGlobal);
            }
        }
    }

    pub(crate) fn covers_local_accesses(&self, regions: &[GlobalRegion]) -> bool {
        let mut covered = true;
        self.local_spans(regions, |dir, span| covered &= covers(&self.joined().direct_globals, dir, span));
        covered
    }

    fn closure_spans<'a>(&self, regions: &[GlobalRegion], boundary: bool,
        callees: impl Iterator<Item = Option<&'a GlobalFootprint>>, mut emit: impl FnMut(usize, GlobalSpan)) {
        footprint_spans(&self.joined().direct_globals, &mut emit);
        for via in &self.local().delegated_accesses {
            let dir = usize::from(via.access.write);
            if !globals::clipped(&via.access, regions, |span| emit(dir, span)) { emit(dir, GlobalSpan::UnknownGlobal); }
        }
        let mut opaque = boundary;
        for callee in callees {
            if let Some(fp) = callee { footprint_spans(fp, &mut emit); } else { opaque = true; }
        }
        for (dir, required) in self.required_global_top().into_iter().enumerate() {
            if required || opaque { emit(dir, GlobalSpan::UnknownGlobal); }
        }
    }

    pub(crate) fn global_callees(&self) -> impl Iterator<Item = Pc> + '_ {
        // Canonical direct facts include transfers with no machine source.
        self.call_facts().direct.iter().map(|s| s.1)
            .chain(self.joined().calls.iter().filter(|e| e.kind.is_direct()).map(|e| e.target))
    }

    pub(crate) fn globals_opaque(&self) -> bool {
        [&self.joined().transitive_globals.reads, &self.joined().transitive_globals.writes].into_iter()
            .all(|set| set.last() == Some(&GlobalSpan::UnknownGlobal))
    }

    // A post-fixed point on every edge covers the least SCC closure; extra
    // conservative spans (including Top) need not be reproduced exactly.
    pub(crate) fn validate_global_closure<'a>(&self, regions: &[GlobalRegion],
        callees: impl Iterator<Item = Option<&'a GlobalFootprint>>) -> Result<(), String> {
        if self.globals_opaque() { return Ok(()); }
        let mut covered = true;
        self.closure_spans(regions, false, callees, |dir, span| covered &= covers(&self.joined().transitive_globals, dir, span));
        if !covered { return Err(format!("incomplete transitive global footprint in {}", self.entry)); }
        Ok(())
    }
}

pub(super) fn summarize(rows: &mut [&mut PublishedSummary], regions: &[GlobalRegion], components: &[Vec<usize>],
    edges: &[Vec<usize>], boundary: &[bool]) {
    // Rebuild after replay as well as a cold solve. The SCC cache contains
    // operation witnesses, never a closure tied to a previous caller graph.
    for members in components {
        let mut closure = GlobalFootprint::default();
        for &i in members {
            let row = &mut rows[i];
            let mut local = GlobalFootprint::default();
            row.local_spans(regions, |dir, span| insert(if dir == 0 { &mut local.reads } else { &mut local.writes }, span));
            row.joined_mut().direct_globals = local;
            // Intra-component closures are empty until the union is complete.
            let callees = edges[i].iter().map(|&j| Some(&rows[j].joined().transitive_globals));
            rows[i].closure_spans(regions, boundary[i], callees, |dir, span| {
                insert(if dir == 0 { &mut closure.reads } else { &mut closure.writes }, span);
            });
        }
        if let Some((&last, rest)) = members.split_last() {
            for &i in rest { rows[i].joined_mut().transitive_globals.clone_from(&closure); }
            rows[last].joined_mut().transitive_globals = closure;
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
            stride, bounds, write, ..Default::default() };
        let regions = GlobalRegion::gba();
        let mut rows = vec![PublishedSummary::fixture(); 4];
        rows[0].edit_local().accesses.push(access(0x0200_0000, 8, Some((1, 3)), false));
        rows[1].edit_local().accesses.push(access(0x0300_0010, 0, None, true));
        rows[2].edit_local().accesses.push(access(0x0203_fff0, 8, Some((0, 0x20_0002)), false));
        rows[3].edit_local().accesses.push(access(0x0200_0000, 4, None, true));
        let edges = [vec![1], vec![0], vec![0], vec![2]];
        summarize(&mut rows.iter_mut().collect::<Vec<_>>(), regions, &ir_analysis::module::components::callee_first(&edges), &edges, &[false; 4]);
        assert_eq!(rows[0].joined().transitive_globals, rows[1].joined().transitive_globals);
        let fp = &rows[0].joined().transitive_globals;
        assert!(fp.may_read(0x0200_0009..0x0200_000a));
        assert!(!fp.may_read(0x0200_000a..0x0200_0010));
        assert!(fp.may_write(0x0300_0010..0x0300_0011));
        assert!(!fp.may_write(0x0200_0000..0x0204_0000));
        assert!(rows[0].joined().direct_globals.writes.is_empty());
        assert_eq!(rows[2].joined().direct_globals.reads, [GlobalSpan::StridedRange { base: 0x0203_fff0, stride: 8, count_bound: 2, width: 2 }, GlobalSpan::UnknownGlobal]);
        assert_eq!(rows[3].joined().direct_globals.writes, [GlobalSpan::UnboundedRegion { region: regions[1] }, GlobalSpan::UnknownGlobal]);
        assert!(rows.iter().all(|r| r.joined().transitive_globals.valid(regions)));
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
