use std::{borrow::Cow, collections::BTreeMap};

use ir_core::ast::{Bits, Endian, RegId, Width};

use crate::{AddrSpan, Boundary, Coord, MemoryWriteError, RuntimeError, TargetAddr};

#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Epoch(pub u64);

impl Epoch {
    pub fn advance(&mut self) -> Result<Self, RuntimeError> {
        self.0 = self.0.checked_add(1).ok_or(RuntimeError::EpochExhausted)?;
        Ok(*self)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MemSegment { pub bytes: Vec<u8>, pub writable: bool }

/// Canonical interval map: nonempty non-overlapping segments, coalescing
/// adjacent segments with identical permissions. Addresses are runtime values.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct IntervalMap(BTreeMap<u64, MemSegment>);

pub type MemoryMap = IntervalMap;

impl IntervalMap {
    pub fn segments(&self) -> impl ExactSizeIterator<Item = (u64, &MemSegment)> {
        self.0.iter().map(|(&start, segment)| (start, segment))
    }

    pub fn into_segments(self) -> impl Iterator<Item = (u64, MemSegment)> { self.0.into_iter() }

    /// Map new bytes and permissions, preserving both unaffected sides of every overlap.
    pub fn insert(&mut self, addr: u64, bytes: Vec<u8>, writable: bool) -> Result<(), RuntimeError> {
        let span = AddrSpan::new(addr, bytes.len() as u64)?;
        let end = addr + span.len;
        if let Some((&start, segment)) = self.0.range(..=addr).next_back()
            && addr < segment_end(start, segment)
        {
            let mut segment = self.0.remove(&start).expect("located segment");
            if end < segment_end(start, &segment) {
                let tail = segment.bytes.split_off((end - start) as usize);
                self.0.insert(end, MemSegment { bytes: tail, writable: segment.writable });
            }
            if start < addr {
                segment.bytes.truncate((addr - start) as usize);
                self.0.insert(start, segment);
            }
        }
        while let Some((&start, _)) = self.0.range(addr..end).next() {
            let mut segment = self.0.remove(&start).expect("located segment");
            if end < segment_end(start, &segment) {
                segment.bytes.drain(..(end - start) as usize);
                self.0.insert(end, segment);
            }
        }
        let right = self.0.get(&end).is_some_and(|s| s.writable == writable)
            .then(|| self.0.remove(&end).expect("located successor"));
        if let Some((start, segment)) = self.0.range_mut(..addr).next_back()
            && segment_end(*start, segment) == addr && segment.writable == writable
        {
            segment.bytes.extend(bytes);
            if let Some(right) = right { segment.bytes.extend(right.bytes); }
        } else {
            let mut bytes = bytes;
            if let Some(right) = right { bytes.extend(right.bytes); }
            self.0.insert(addr, MemSegment { bytes, writable });
        }
        Ok(())
    }

    pub fn read_exact(&self, addr: u64, len: u64) -> Result<Vec<u8>, AddrSpan> {
        self.read_cow(addr, len).map(Cow::into_owned)
    }

    pub fn read_cow(&self, addr: u64, len: u64) -> Result<Cow<'_, [u8]>, AddrSpan> {
        if len == 0 { return Ok(Cow::Borrowed(&[])); }
        let end = addr.checked_add(len).ok_or(AddrSpan { start: addr, len })?;
        if let Some((&start, segment)) = self.0.range(..=addr).next_back()
            && end <= segment_end(start, segment)
        {
            return Ok(Cow::Borrowed(&segment.bytes[(addr - start) as usize..(end - start) as usize]));
        }
        self.check(addr, len, false).map_err(|error| match error {
            MemoryWriteError::MissingMemorySpan(span) | MemoryWriteError::InvalidSpan(span) => span,
            MemoryWriteError::ReadOnlyMemory(_) => unreachable!("reads ignore write permissions"),
        })?;
        let mut bytes = Vec::new();
        self.visit(addr, end, |_, data, _| { bytes.extend_from_slice(data); Ok(()) })?;
        Ok(Cow::Owned(bytes))
    }

    /// The entire write is checked before modifying any byte, including across permissions.
    pub fn write_exact(&mut self, addr: u64, bytes: &[u8]) -> Result<Vec<u8>, MemoryWriteError> {
        let end = self.check(addr, bytes.len() as u64, true)?;
        let mut old = Vec::with_capacity(bytes.len());
        self.write_checked(addr, end, bytes, Some(&mut old));
        Ok(old)
    }

    pub fn write_without_delta(&mut self, addr: u64, bytes: &[u8]) -> Result<(), MemoryWriteError> {
        let end = self.check(addr, bytes.len() as u64, true)?;
        self.write_checked(addr, end, bytes, None);
        Ok(())
    }

    /// Check the entire batch before committing any writes, in request order.
    pub fn write_batch(&mut self, writes: &[(u64, Vec<u8>)]) -> Result<(), MemoryWriteError> {
        for (addr, bytes) in writes { self.check(*addr, bytes.len() as u64, true)?; }
        for (addr, bytes) in writes {
            self.write_checked(*addr, *addr + bytes.len() as u64, bytes, None);
        }
        Ok(())
    }

    fn check(&self, addr: u64, len: u64, write: bool) -> Result<u64, MemoryWriteError> {
        let span = AddrSpan { start: addr, len };
        let end = span.end().ok_or(MemoryWriteError::InvalidSpan(span))?;
        let mut pos = addr;
        let mut read_only = None;
        while pos < end {
            let Some((&start, segment)) = self.0.range(..=pos).next_back().filter(|(s, segment)| pos < segment_end(**s, segment)) else {
                let gap_end = self.0.range(pos..end).next().map_or(end, |(&next, _)| next);
                return Err(MemoryWriteError::MissingMemorySpan(AddrSpan { start: pos, len: gap_end - pos }));
            };
            let next = end.min(segment_end(start, segment));
            if write && !segment.writable && read_only.is_none() {
                read_only = Some(AddrSpan { start: pos, len: next - pos });
            }
            pos = next;
        }
        read_only.map_or(Ok(end), |span| Err(MemoryWriteError::ReadOnlyMemory(span)))
    }

    fn visit<E>(&self, mut pos: u64, end: u64, mut visit: impl FnMut(u64, &[u8], bool) -> Result<(), E>) -> Result<(), E> {
        while pos < end {
            let (&start, segment) = self.0.range(..=pos).next_back().expect("validated interval");
            let next = end.min(segment_end(start, segment));
            visit(pos, &segment.bytes[(pos - start) as usize..(next - start) as usize], segment.writable)?;
            pos = next;
        }
        Ok(())
    }

    fn write_checked(&mut self, addr: u64, end: u64, bytes: &[u8], mut old: Option<&mut Vec<u8>>) {
        let mut pos = addr;
        while pos < end {
            let (&start, segment) = self.0.range_mut(..=pos).next_back().expect("validated interval");
            let next = end.min(segment_end(start, segment));
            let target = &mut segment.bytes[(pos - start) as usize..(next - start) as usize];
            if let Some(out) = &mut old { out.extend_from_slice(target); }
            target.copy_from_slice(&bytes[(pos - addr) as usize..(next - addr) as usize]);
            pos = next;
        }
    }

    fn capture(&self, target: &mut Self, span: AddrSpan) -> Result<(), RuntimeError> {
        span.validate()?;
        let end = self.check(span.start, span.len, false)?;
        self.visit(span.start, end, |addr, bytes, writable| {
            target.insert(addr, bytes.to_vec(), writable)?;
            if target.0.len() > MAX_MEM_SEGMENTS { return Err(RuntimeError::FrameTooLarge(target.0.len() as u64)); }
            Ok(())
        })
    }
}

fn segment_end(start: u64, segment: &MemSegment) -> u64 { start + segment.bytes.len() as u64 }

/// A capture anchored at a tagged image or external runtime location.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PartialState {
    pub location: TargetAddr,
    /// One termination per pointer-chase query, in request order.
    pub chase_ends: Vec<ChaseEnd>,
    pub regs: BTreeMap<RegId, Bits>,
    pub mem: MemoryMap,
    pub epoch: Epoch,
}

/// Generic hardware input-port identity (e.g. port 0 = primary button/keypad bitmask).
/// Adapters define port semantics and active-level polarity without leaking console
/// details into the protocol.
pub const PRIMARY_INPUT_PORT: u32 = 0;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct StateDelta {
    pub regs: BTreeMap<RegId, Bits>,
    pub mem: Vec<(u64, Vec<u8>)>,
    /// Optional deterministic hardware input state keyed by port ID.
    pub inputs: BTreeMap<u32, u64>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct StateQuery { pub regs: Vec<RegId>, pub mem_spans: Vec<MemSpanQuery> }

pub const MAX_SNAPSHOT_BYTES: u64 = 4 * 1024 * 1024;
pub const MAX_MEM_SEGMENTS: usize = 4096;

impl StateQuery {
    pub fn validate(&self) -> Result<(), RuntimeError> {
        let mut bytes = 0u64;
        for span in &self.mem_spans {
            let size = match span {
                MemSpanQuery::Absolute(span) => { span.validate()?; span.len }
                MemSpanQuery::RegRelative { len, .. } => {
                    if *len == 0 { return Err(RuntimeError::InvalidSpan(AddrSpan { start: 0, len: 0 })); }
                    u64::from(*len)
                }
                MemSpanQuery::PointerChase { offsets, width, len, node_len, .. } => {
                    if *len == 0 || width.bits() > 64 || !width.bits().is_multiple_of(8) {
                        return Err(RuntimeError::InvalidSpan(AddrSpan { start: 0, len: u64::from(*len) }));
                    }
                    let cells = (offsets.len() as u64).saturating_mul(u64::from(width.bits().div_ceil(8)).max(u64::from(*node_len)));
                    u64::from(*len).saturating_add(cells)
                }
            };
            bytes = bytes.saturating_add(size);
            if bytes > MAX_SNAPSHOT_BYTES { return Err(RuntimeError::FrameTooLarge(bytes)); }
        }
        Ok(())
    }
}

/// Required queries fail on missing memory. Exploration retains the readable
/// prefix, without assuming that every word at the head of a node is a link.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ChaseMode { Required, ReadablePrefix }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ChaseEnd { Null, DepthLimit, Unavailable(u64) }

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MemSpanQuery {
    Absolute(AddrSpan),
    RegRelative { reg: RegId, offset: i64, len: u32 },
    /// From the register value, read one pointer for each signed displacement.
    /// At each link capture the pointer cell and at least node_len bytes
    /// starting there. Capture the final slice only if the endpoint is non-null.
    /// A null link ends the traversal; a missing non-null link is never null.
    PointerChase { reg: RegId, offsets: Vec<i64>, mode: ChaseMode, node_len: u32, width: Width, endian: Endian, offset: i64, len: u32 },
}

pub fn word(reg: RegId, value: &Bits) -> Result<u64, RuntimeError> {
    if value.width().bits() > 64 { return Err(RuntimeError::RegisterWidth { reg, expected: Width::B64, actual: value.width() }); }
    Ok(value.low_u64())
}

pub fn relative(base: u64, offset: i64) -> Result<u64, RuntimeError> {
    base.checked_add_signed(offset).ok_or(RuntimeError::InvalidAddress(base))
}

pub fn read_word(mem: &MemoryMap, addr: u64, width: Width, endian: Endian) -> Result<u64, RuntimeError> {
    if width.bits() > 64 || !width.bits().is_multiple_of(8) { return Err(RuntimeError::InvalidAddress(addr)); }
    let span = AddrSpan::new(addr, u64::from(width.bits() / 8))?;
    let bytes = mem.read_cow(span.start, span.len).map_err(RuntimeError::MissingMemorySpan)?;
    Ok(match endian { Endian::Little => Bits::from_le_bytes(width, &bytes), Endian::Big => Bits::from_be_bytes(width, &bytes) }.low_u64())
}

impl PartialState {
    pub fn module_coord(&self) -> Result<Coord, RuntimeError> {
        match self.location {
            TargetAddr::Module(at) => Ok(at),
            target @ TargetAddr::External { .. } => Err(RuntimeError::ExternalBoundary(Boundary::UnmappedCode(target))),
        }
    }

    pub fn select(&self, query: &StateQuery) -> Result<Self, RuntimeError> {
        self.select_with(query, |reg| self.regs.get(&reg).cloned().ok_or(RuntimeError::MissingRegister(reg)))
    }

    pub fn select_with(&self, query: &StateQuery, read: impl Fn(RegId) -> Result<Bits, RuntimeError>) -> Result<Self, RuntimeError> {
        query.capture_with(self.location, self.epoch, read, |mem, span| self.mem.capture(mem, span))
    }
}

impl MemSpanQuery {
    /// Capture and admission must follow exactly the same links, including
    /// unreadable prefixes and the final non-null leaf.
    fn resolve(
        &self, regs: &BTreeMap<RegId, Bits>,
        mut visit: impl FnMut(AddrSpan, Option<(Width, Endian)>) -> Result<Option<u64>, RuntimeError>,
    ) -> Result<Option<ChaseEnd>, RuntimeError> {
        let base = |reg| word(reg, regs.get(&reg).ok_or(RuntimeError::MissingRegister(reg))?);
        match self {
            Self::Absolute(span) => { visit(*span, None)?; }
            Self::RegRelative { reg, offset, len } => {
                visit(AddrSpan::new(relative(base(*reg)?, *offset)?, u64::from(*len))?, None)?;
            }
            Self::PointerChase { reg, offsets, mode, node_len, width, endian, offset, len } => {
                let mut addr = base(*reg)?;
                let mut steps = offsets.iter();
                return Ok(Some(loop {
                    if addr == 0 { break ChaseEnd::Null; }
                    let step = steps.next();
                    let start = relative(addr, step.copied().unwrap_or(*offset))?;
                    let size = if step.is_some() { u64::from(width.bits() / 8).max(u64::from(*node_len)) } else { u64::from(*len) };
                    match AddrSpan::new(start, size).and_then(|span| visit(span, step.map(|_| (*width, *endian)))) {
                        Ok(Some(next)) => addr = next,
                        Ok(None) => break ChaseEnd::DepthLimit,
                        Err(RuntimeError::MissingMemorySpan(_) | RuntimeError::InvalidSpan(_))
                            if *mode == ChaseMode::ReadablePrefix => break ChaseEnd::Unavailable(start),
                        Err(error) => return Err(error),
                    }
                }));
            }
        }
        Ok(None)
    }
}

impl StateQuery {
    /// Require every requested byte in permission-bearing segments, including
    /// split spans. A read query does not require the segments to be writable.
    pub fn validate_result(&self, state: &PartialState) -> Result<(), RuntimeError> {
        self.validate()?;
        for reg in &self.regs {
            if !state.regs.contains_key(reg) { return Err(RuntimeError::MissingRegister(*reg)); }
        }
        let mut ends = state.chase_ends.iter();
        for query in &self.mem_spans {
            let end = query.resolve(&state.regs, |span, link| {
                state.mem.check(span.start, span.len, false)?;
                link.map(|(w, e)| read_word(&state.mem, span.start, w, e)).transpose()
            })?;
            if let Some(end) = end && ends.next() != Some(&end) {
                return Err(RuntimeError::Trace("snapshot pointer chase does not match query".into()));
            }
        }
        if ends.next().is_some() { return Err(RuntimeError::Trace("unexpected pointer-chase termination".into())); }
        Ok(())
    }

    /// Resolve a query against a stopped machine. `capture` must add the whole
    /// span with its permissions or leave the output unchanged on missing memory.
    pub fn capture_with(
        &self, location: TargetAddr, epoch: Epoch,
        mut read: impl FnMut(RegId) -> Result<Bits, RuntimeError>,
        mut capture: impl FnMut(&mut MemoryMap, AddrSpan) -> Result<(), RuntimeError>,
    ) -> Result<PartialState, RuntimeError> {
        self.validate()?;
        let mut regs = BTreeMap::new();
        let mut mem = MemoryMap::default();
        let mut chase_ends = Vec::new();
        for &reg in &self.regs {
            if let std::collections::btree_map::Entry::Vacant(entry) = regs.entry(reg) { entry.insert(read(reg)?); }
        }
        for query in &self.mem_spans {
            // The address register is part of the evidence for relative reads.
            if let MemSpanQuery::RegRelative { reg, .. } | MemSpanQuery::PointerChase { reg, .. } = query
                && let std::collections::btree_map::Entry::Vacant(entry) = regs.entry(*reg)
            {
                entry.insert(read(*reg)?);
            }
            if let Some(end) = query.resolve(&regs, |span, link| {
                capture(&mut mem, span)?;
                link.map(|(w, e)| read_word(&mem, span.start, w, e)).transpose()
            })? {
                chase_ends.push(end);
            }
        }
        Ok(PartialState { location, chase_ends, regs, mem, epoch })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replacement_splits_and_coalesces_without_losing_bytes() {
        let mut map = IntervalMap::default();
        map.insert(10, vec![1, 2, 3, 4, 5], true).expect("initial mapping");
        map.insert(12, vec![6, 7], false).expect("overlap");
        assert_eq!(map.read_exact(10, 5), Ok(vec![1, 2, 6, 7, 5]));
        assert_eq!(map.segments().map(|(a, s)| (a, s.writable)).collect::<Vec<_>>(), [(10, true), (12, false), (14, true)]);
        map.insert(11, vec![8, 9, 10, 11], true).expect("bridge");
        assert_eq!(map.segments().len(), 1);
        assert_eq!(map.read_exact(10, 5), Ok(vec![1, 8, 9, 10, 11]));
    }

    #[test]
    fn holes_and_read_only_fail_atomically() {
        let mut map = IntervalMap::default();
        map.insert(2, vec![5, 6], true).expect("left data");
        map.insert(5, vec![7, 8], false).expect("right data");
        let gap = AddrSpan { start: 4, len: 1 };
        assert_eq!(map.read_exact(2, 5), Err(gap));
        assert_eq!(map.write_exact(3, &[9, 9, 9]), Err(MemoryWriteError::MissingMemorySpan(gap)));
        map.insert(4, vec![4], true).expect("bridge");
        assert_eq!(map.write_exact(3, &[9, 9, 9]), Err(MemoryWriteError::ReadOnlyMemory(AddrSpan { start: 5, len: 1 })));
        assert_eq!(map.read_exact(2, 5), Ok(vec![5, 6, 4, 7, 8]));
        assert_eq!(map.write_exact(3, &[9, 8]), Ok(vec![6, 4]));
        assert_eq!(map.read_exact(2, 5), Ok(vec![5, 9, 8, 7, 8]));
    }

    #[test]
    fn interval_overlays_match_a_byte_model_at_all_small_offsets() {
        for initial in 0..5u64 {
            for length in 1..=5u64 {
                let mut baseline = IntervalMap::default();
                baseline.insert(initial, vec![1; length as usize], true).expect("initial");
                for replacement in 0..8u64 {
                    for size in 1..=4u64 {
                        let mut map = baseline.clone();
                        map.insert(replacement, vec![2; size as usize], false).expect("overlay");
                        for at in 0..12u64 {
                            let expected = if (replacement..replacement + size).contains(&at) { Some((2, false)) }
                                else if (initial..initial + length).contains(&at) { Some((1, true)) } else { None };
                            if let Some((byte, writable)) = expected {
                                assert_eq!(map.read_exact(at, 1), Ok(vec![byte]));
                                assert_eq!(map.write_exact(at, &[byte]).is_ok(), writable);
                            } else {
                                assert_eq!(map.read_exact(at, 1), Err(AddrSpan { start: at, len: 1 }));
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn bounded_chain_stops_at_null_but_not_at_missing_non_null_data() {
        let reg = RegId(1);
        let mut state = PartialState { chase_ends: vec![], location: Coord { context: 0, addr: 1 }.into(), epoch: Epoch(0),
            regs: [(reg, Bits::from_u64(Width::B64, 0x100))].into(), mem: MemoryMap::default() };
        let mut query = StateQuery { regs: vec![], mem_spans: vec![MemSpanQuery::PointerChase {
            reg, offsets: vec![0; 8], mode: ChaseMode::Required, node_len: 16, width: Width::B64, endian: Endian::Little, offset: 0, len: 16,
        }] };
        state.mem.insert(0x100, vec![0; 16], true).expect("node");
        let captured = state.select(&query).expect("null terminator");
        assert_eq!(captured.mem, state.mem);
        assert_eq!(captured.chase_ends, [ChaseEnd::Null]);
        state.mem.write_exact(0x100, &0x300u64.to_le_bytes()).expect("missing link");
        assert!(matches!(state.select(&query), Err(RuntimeError::MissingMemorySpan(AddrSpan { start: 0x300, len: 16 }))));
        let MemSpanQuery::PointerChase { mode, .. } = &mut query.mem_spans[0] else { unreachable!() };
        *mode = ChaseMode::ReadablePrefix;
        let prefix = state.select(&query).expect("explicitly bounded exploration");
        assert_eq!(prefix.chase_ends, [ChaseEnd::Unavailable(0x300)]);
        assert_eq!(prefix.mem, state.mem);
        query.validate_result(&prefix).expect("checked prefix with implicit address register");
        let mut forged = prefix;
        forged.chase_ends[0] = ChaseEnd::Null;
        assert!(query.validate_result(&forged).is_err());
        forged.chase_ends[0] = ChaseEnd::Unavailable(0x301);
        assert!(query.validate_result(&forged).is_err());
    }

    #[test]
    fn pointer_query_keeps_cells_and_permissions() {
        let reg = RegId(1);
        let mut state = PartialState { chase_ends: vec![], location: Coord { context: 0, addr: 0x100 }.into(), regs: [(reg, Bits::from_u64(Width::B64, 0x1000))].into(), mem: MemoryMap::default(), epoch: Epoch(9) };
        state.mem.insert(0xffc, vec![0x20, 0, 0, 0], false).expect("pointer");
        state.mem.insert(0x20, vec![1, 2, 3], true).expect("target");
        let query = StateQuery { regs: vec![reg], mem_spans: vec![MemSpanQuery::PointerChase { reg, offsets: vec![-4], mode: ChaseMode::Required, node_len: 0, width: Width::B32, endian: Endian::Little, offset: 1, len: 2 }] };
        let selected = state.select(&query).expect("complete capture");
        assert_eq!(selected.epoch, Epoch(9));
        assert_eq!(selected.mem.read_exact(0xffc, 4), Ok(vec![0x20, 0, 0, 0]));
        assert_eq!(selected.mem.read_exact(0x21, 2), Ok(vec![2, 3]));
        assert!(!selected.mem.segments().last().expect("pointer cell").1.writable);
        query.validate_result(&selected).expect("complete chase");
        let mut missing = selected;
        missing.mem = MemoryMap::default();
        missing.mem.insert(0xffc, vec![0x20, 0, 0, 0], false).expect("pointer");
        assert!(matches!(query.validate_result(&missing), Err(RuntimeError::MissingMemorySpan(_))));
    }
}
