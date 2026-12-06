use std::{
    collections::{BTreeMap, HashMap},
    sync::Arc,
};

use ir_analysis::{
    frame::{Frame, FrameContract, SlotKind, SlotLifetime},
    value::AbsVal,
};
use ir_core::{
    ast::{Access, BlockId, Endian, Width},
    provenance::Site,
};
use ir_passes::ReadOnlyImage;
use sat_smt::{Endian as RomEndian, RomTable, Solver, Term, Terms};

use super::{Budget, Limits, ResultOf, Stop, Unknown, query::{Answer, QueryBudget}};

/// Contiguous immutable bytes exposed by one successful address-window proof.
const PROVED_WINDOW_BYTES: usize = 512;

type Cell = (i64, Width);

enum FrameSite {
    Private(Cell),
    DisjointWrite,
}

enum IndexError {
    Invalid,
    Limit,
}

/// Private spill values in address order (byte `k` of the cell in bits `8k..8k+8`).
/// Missing cells are unknown, not zero or free variables that qualify as exact reads.
#[derive(Clone, Default)]
pub(super) struct State(BTreeMap<Cell, Term>);

impl State {
    pub(super) fn clear(&mut self) {
        self.0.clear();
    }
}

pub(super) struct Load {
    pub word: Term,
    /// A table word is usable only where this holds: the access reads immutable
    /// bytes. For a private spill this is the alignment and non-wrapping access
    /// precondition.
    pub covered: Term,
    /// For tables, every address in the supplied domain was covered. An
    /// incomplete load requires a guarded precision loss on the uncovered arm.
    pub complete: bool,
    /// The table needed more immutable bytes than one load may expose: `word` is
    /// meaningless, and `covered` is where only that budget leaves the read unmodeled.
    pub capped: bool,
}

pub(super) struct Memory<'a, 'i> {
    readonly: &'a ReadOnlyImage<'i>,
    frame: Option<&'a Frame>,
    sites: HashMap<Site, FrameSite>,
    /// Immutable bytes a single load may expose, and those still available to ROM tables.
    table_bytes: usize,
    table_bytes_left: usize,
    exhausted: Option<Budget>,
}

impl<'a, 'i> Memory<'a, 'i> {
    /// A supplied frame must come from this exact function. Only an explicit
    /// ABI-private frame opts into ordinary byte RAM for its private local slots.
    pub(super) fn new(
        readonly: &'a ReadOnlyImage<'i>,
        frame: Option<&'a Frame>,
        limits: Limits,
    ) -> Self {
        let frame = frame.filter(|f| f.contract() == FrameContract::AbiPrivateLocals);
        let (frame, sites, exhausted) = match frame.map(|f| index_frame(f, limits.max_ops)) {
            Some(Ok(sites)) => (frame, sites, None),
            Some(Err(IndexError::Limit)) => (None, HashMap::new(), Some(Budget::Ops)),
            Some(Err(IndexError::Invalid)) | None => (None, HashMap::new(), None),
        };
        let table_bytes = limits.max_table_cells;
        Self { readonly, frame, sites, table_bytes, table_bytes_left: table_bytes, exhausted }
    }

    /// The budget a frame index or a ROM table ran out of, if any.
    pub(super) fn exhausted(&self) -> Option<Budget> {
        self.exhausted
    }

    /// ROM table bytes still available to this encoding.
    pub(super) fn table_bytes_left(&self) -> usize {
        self.table_bytes_left
    }

    /// Continue the table budget of an earlier encoding in the same solver.
    pub(super) fn limit_table_bytes(&mut self, left: usize) {
        self.table_bytes_left = self.table_bytes_left.min(left);
    }


    /// Entry-SP displacement for an instruction accessing a tracked private cell.
    pub(super) fn stack_offset(&self, site: (BlockId, usize)) -> Option<i64> {
        match self.sites.get(&Site::Inst(site.0, site.1)) {
            Some(FrameSite::Private((offset, _))) => Some(*offset),
            Some(FrameSite::DisjointWrite) | None => None,
        }
    }

    /// Join on mutually exclusive incoming guards. Retain a cell only if every
    /// incoming state with a non-false guard supplies its value.
    pub(super) fn merge(&self, s: &mut Terms, incoming: &[(Term, &State)]) -> State {
        let reachable: Vec<(Term, &State)> = incoming.iter().copied()
            .filter(|&(guard, _)| s.bool_value(guard) != Some(false)).collect();
        let Some(&(_, base)) = reachable.iter().min_by_key(|(_, state)| state.0.len()) else {
            return State::default();
        };
        let mut merged = BTreeMap::new();
        'cell: for (&cell, &base_word) in &base.0 {
            let mut word = base_word;
            for &(guard, state) in &reachable {
                let Some(&other) = state.0.get(&cell) else { continue 'cell };
                // Disjoint guards make the base word a valid default for
                // every predecessor with that same word.
                if other != base_word {
                    word = s.ite(guard, other, word);
                }
            }
            merged.insert(cell, word);
        }
        State(merged)
    }

    pub(super) fn load(
        &mut self,
        s: &mut Terms,
        state: &State,
        site: (BlockId, usize),
        access: Access,
        address: Term,
        fact: Option<AbsVal>,
    ) -> Option<Load> {
        if let Some(&FrameSite::Private(cell)) = self.sites.get(&Site::Inst(site.0, site.1)) {
            if cell.1 != access.width {
                return None;
            }
            let word = byte_order(s, *state.0.get(&cell)?, access.endian);
            let covered = valid_ram_access(s, address, access)?;
            return Some(Load { word, covered, complete: true, capped: false });
        }
        self.table_load(s, access, address, fact)
    }

    /// Apply a store in instruction order. On normal completion, an arbitrary
    /// store does not affect the immutable image but kills the spill overlay
    /// unless the frame certifies the store disjoint. `operands` are the address
    /// and value, where known.
    pub(super) fn store(
        &self,
        s: &mut Terms,
        state: &mut State,
        site: (BlockId, usize),
        access: Access,
        operands: &[Option<Term>],
    ) -> Option<Term> {
        let site = Site::Inst(site.0, site.1);
        match self.sites.get(&site) {
            Some(&FrameSite::Private(cell)) => {
                // A store replaces the previous definition even if its value
                // was not included in the slice or couldn't be modeled.
                state.0.remove(&cell);
                if access.width != cell.1 {
                    return None;
                }
                let address = (*operands.first()?)?;
                let valid = valid_ram_access(s, address, access)?;
                if let Some(&Some(word)) = operands.get(1)
                    && s.width(word) == u32::from(access.width.bits())
                {
                    let word = byte_order(s, word, access.endian);
                    state.0.insert(cell, word);
                }
                return Some(valid);
            }
            Some(FrameSite::DisjointWrite) => {}
            None => {
                if !self.frame.is_some_and(|frame| frame.is_disjoint_write(site)) {
                    state.clear();
                }
            }
        }
        Some(s.tt())
    }

    /// A load from the immutable image as ROM-table reads over the image ranges
    /// that the address domain can reach. Bytes are materialized for the domain
    /// only, within the projection's table byte budget. A domain reaching more image
    /// bytes than the whole budget is not a table lookup: it stays unmodeled.
    fn table_load(&mut self, s: &mut Terms, access: Access, address: Term, fact: Option<AbsVal>) -> Option<Load> {
        if self.readonly.is_empty() {
            return None;
        }
        let count = byte_count(access)?;
        let width = Width::new(u16::try_from(s.width(address)).ok()?)?;
        if width.bits() > 64 || fact.is_some_and(|f| f.width() != width) {
            return None;
        }
        // `ReadOnlyImage::read` requires natural alignment as well as the declared one.
        if !count.is_power_of_two() {
            return None;
        }
        let align = count.max(u64::from(access.align));
        let mut fact = fact.unwrap_or_else(|| AbsVal::top(width));
        if let Some(domain) = s.domain(address).copied() {
            let mask = u64::MAX >> (64 - width.bits());
            fact = fact.restrict_known_bits(domain.zeros & mask, domain.ones & mask)?
                .restrict_unsigned(domain.lo, domain.hi.min(mask))?;
        }
        let (lo, hi) = fact.unsigned()?;
        let (zeros, _) = fact.known_bits()?;
        let last = hi.checked_add(count - 1)?;
        // Image slices overlapping the domain's numeric span: (range base, bytes, from, len).
        let mut slices = Vec::new();
        let mut needed = 0usize;
        // Accesses a whole range holds: (first, last) start address.
        let mut readable = Vec::new();
        for &(base, bytes) in self.readonly.ranges() {
            let end = base + (bytes.len() as u64 - 1);
            if end < lo || base > last {
                continue;
            }
            if let Some(final_start) = (end - base).checked_sub(count - 1).map(|span| base + span) {
                readable.push((base, final_start));
            }
            let (from, to) = (base.max(lo), end.min(last));
            let len = usize::try_from(to - from + 1).ok()?;
            needed = needed.checked_add(len)?;
            if needed <= self.table_bytes {
                slices.push((base, bytes, from, len));
            }
        }
        if needed > self.table_bytes {
            // Only the budget keeps a read of mapped bytes unmodeled; other addresses stay
            // unknown whatever the budget.
            let narrow = s.width(address);
            let wide = if narrow < 64 { s.zext(address, 64 - narrow) } else { address };
            let mut hits = Vec::with_capacity(readable.len());
            for (first, final_start) in readable {
                let (first, final_start) = (s.bv_u64(first, 64), s.bv_u64(final_start, 64));
                let (above, below) = (s.bvule(first, wide), s.bvule(wide, final_start));
                hits.push(s.and2(above, below));
            }
            let aligned = s.aligned(address, align);
            let any = s.or(&hits);
            let covered = s.and2(aligned, any);
            let word = s.bv_zero(u32::from(access.width.bits()));
            return Some(Load { word, covered, complete: false, capped: true });
        }
        let Some(left) = self.table_bytes_left.checked_sub(needed) else {
            self.exhausted = Some(Budget::TableBytes);
            return None;
        };
        self.table_bytes_left = left;
        let mut tables = Vec::new();
        let mut covered_span = 0u64;
        for (base, bytes, from, len) in slices {
            let end = base + (bytes.len() as u64 - 1);
            let offset = usize::try_from(from - base).ok()?;
            let slice: Arc<[u8]> = bytes[offset..offset + len].into();
            tables.push(s.add_rom(RomTable::new(from, slice)));
            if base <= lo && last <= end {
                covered_span = last - lo + 1;
            }
        }
        if tables.is_empty() {
            return Some(Load { word: s.bv_zero(u32::from(access.width.bits())), covered: s.ff(), complete: false, capped: false });
        }
        let aligned = s.aligned(address, align);
        // The IR reads bytes `address + k` of the zero-extended address; ROM reads wrap
        // at their address width, so give them all 64 bits.
        let narrow = s.width(address);
        let address = if narrow < 64 { s.zext(address, 64 - narrow) } else { address };
        let mut word = None;
        let mut hits = Vec::new();
        for rom in tables.into_iter().rev() {
            let inside = s.rom_in_bounds(rom, address, count as u32);
            let value = rom_value(s, rom, address, count, access.endian);
            word = Some(match word {
                None => value,
                Some(other) => s.ite(inside, value, other),
            });
            hits.push(inside);
        }
        let any = s.or(&hits);
        let covered = s.and2(aligned, any);
        // Complete: the whole numeric span lies in one range and the domain is
        // aligned, or every member of a small domain is a readable access.
        let complete = covered_span != 0 && zeros & (align - 1) == align - 1
            || self.members_readable(fact, access);
        Some(Load { word: word?, covered, complete, capped: false })
    }

    /// A model suggests where to look but proves nothing about coverage. Only
    /// UNSAT of `reach && !covered` permits this table to stand for the load.
    pub(super) fn prove_table_window(
        &mut self,
        s: &mut Solver,
        budget: &mut QueryBudget,
        access: Access,
        address: Term,
        reach: Term,
        mapped: Option<Term>,
    ) -> ResultOf<Option<Load>> {
        let width = s.width(address);
        let Some(count) = byte_count(access).filter(|n| n.is_power_of_two()) else { return Ok(None) };
        let span = self.table_bytes_left.min(PROVED_WINDOW_BYTES);
        if span < count as usize || width > 64 || self.readonly.is_empty() {
            return Ok(None);
        }
        let align = count.max(u64::from(access.align));
        let assume = [reach, mapped.unwrap_or_else(|| s.tt())];
        let model = match budget.solve(s, &assume).map_err(Stop::Solver)? {
            Answer::Sat(model) => model,
            Answer::Unsat => return Ok(None),
            Answer::Unknown(why) => return Err(query_stop(why)),
        };
        let Some(seed) = model.eval_bv(s, address).map(|v| v.low_u64()) else { return Ok(None) };
        if !seed.is_multiple_of(align) {
            return Ok(None);
        }
        let ranges = self.readonly.ranges();
        let Some(index) = ranges.partition_point(|&(base, _)| base <= seed).checked_sub(1) else {
            return Ok(None);
        };
        let (base, bytes) = ranges[index];
        let Ok(offset) = usize::try_from(seed - base) else { return Ok(None) };
        if offset.checked_add(count as usize).is_none_or(|end| end > bytes.len()) {
            return Ok(None);
        }
        let len = span.min(bytes.len());
        let start = offset.saturating_sub((len - count as usize) / 2).min(bytes.len() - len);
        let first = base + start as u64;
        let last = base + (start + len - count as usize) as u64;
        let aligned = s.aligned(address, align);
        let wide = if width < 64 { s.zext(address, 64 - width) } else { address };
        let lo = s.bv_u64(first, 64);
        let hi = s.bv_u64(last, 64);
        let above = s.bvule(lo, wide);
        let below = s.bvule(wide, hi);
        let inside = s.and(&[aligned, above, below]);
        let outside = s.not(inside);
        match budget.solve(s, &[reach, outside]).map_err(Stop::Solver)? {
            Answer::Unsat => {
                self.table_bytes_left -= len;
                let rom = s.add_rom(RomTable::new(first, &bytes[start..start + len]));
                let word = rom_value(s, rom, wide, count, access.endian);
                Ok(Some(Load { word, covered: inside, complete: true, capped: false }))
            }
            Answer::Sat(_) => Ok(None),
            Answer::Unknown(why) => Err(query_stop(why)),
        }
    }

    /// Whether every address of `fact` (at most `MEMBER_PROBES` of them) is readable.
    fn members_readable(&self, fact: AbsVal, access: Access) -> bool {
        const MEMBER_PROBES: usize = 4096;
        let Some((mut addr, end)) = fact.unsigned() else { return false };
        for _ in 0..MEMBER_PROBES {
            if self.readonly.read(addr, access).is_none() {
                return false;
            }
            if addr == end {
                return true;
            }
            // Jump over excluded signed ranges and fixed-bit holes without a linear scan.
            let Some(next) = fact.restrict_unsigned(addr + 1, end).and_then(AbsVal::unsigned) else {
                return false;
            };
            addr = next.0;
        }
        false
    }
}

fn query_stop(why: Unknown) -> Stop {
    match why {
        Unknown::Budget(budget) => Stop::Limit(budget),
        Unknown::Unsupported | Unknown::Loop | Unknown::Imprecise(_) | Unknown::Incomplete(_) | Unknown::Replay(_) => Stop::Unsupported,
    }
}

/// `count` bytes from `rom` at `address` in `endian` order (reads of at most 8 bytes each).
fn rom_value(s: &mut Terms, rom: sat_smt::RomId, address: Term, count: u64, endian: Endian) -> Term {
    let width = s.width(address);
    let chunks: Vec<Term> = (0..count.div_ceil(8)).map(|k| {
        let bytes = (count - 8 * k).min(8) as u32;
        let offset = s.bv_u64(8 * k, width);
        let at = s.bvadd(address, offset);
        let order = match endian { Endian::Little => RomEndian::Little, Endian::Big => RomEndian::Big };
        s.rom_read(rom, at, bytes, order)
    }).collect();
    let mut chunks = chunks.into_iter();
    let first = chunks.next().unwrap_or_else(|| s.bv_zero(8));
    // Little endian: later chunks are more significant; big endian: earlier ones.
    chunks.fold(first, |acc, next| match endian {
        Endian::Little => s.concat(next, acc),
        Endian::Big => s.concat(acc, next),
    })
}

fn index_frame(frame: &Frame, mut budget: usize) -> Result<HashMap<Site, FrameSite>, IndexError> {
    let mut sites = HashMap::new();
    for (&cell, slot) in &frame.slots {
        budget = budget.checked_sub(1).ok_or(IndexError::Limit)?;
        if cell != (slot.offset, slot.width) || !slot.width.bits().is_multiple_of(8) {
            return Err(IndexError::Invalid);
        }
        let private = slot.kind == SlotKind::Local
            && slot.lifetime == SlotLifetime::NonEscaping
            && slot.offset.checked_add(i64::from(slot.width.bits() / 8)).is_some_and(|end| end <= 0);
        let reads: &[Site] = if private { &slot.reads } else { &[] };
        budget = budget.checked_sub(reads.len())
            .and_then(|left| left.checked_sub(slot.writes.len()))
            .ok_or(IndexError::Limit)?;
        // Frame recovery compares all classified affine slots for overlap.
        // A remaining non-escaping cell cannot overlap other affine slots,
        // even those that are not themselves safe to track.
        for &site in reads.iter().chain(&slot.writes) {
            let entry = if private { FrameSite::Private(cell) } else { FrameSite::DisjointWrite };
            if sites.insert(site, entry).is_some() {
                return Err(IndexError::Invalid);
            }
        }
    }
    Ok(sites)
}

fn byte_count(access: Access) -> Option<u64> {
    (access.align.is_power_of_two() && access.width.bits().is_multiple_of(8))
        .then_some(u64::from(access.width.bits() / 8))
}

/// Whether an access completes in ordinary byte RAM at every address `fact` admits
/// (see [`valid_ram_access`]).
pub(super) fn never_faults(fact: AbsVal, access: Access) -> bool {
    let Some(bytes) = byte_count(access) else { return false };
    let width = fact.width().bits();
    let mask = u64::from(access.align) - 1;
    // Address bits above the operand's width are zero (the address is zero-extended).
    let above = if width >= 64 { 0 } else { u64::MAX << width };
    let aligned = mask == 0 || fact.known_bits().is_some_and(|(zero, _)| (zero | above) & mask == mask);
    let nonwrapping = width < 64
        || bytes <= u64::from(access.align)
        || fact.unsigned().is_some_and(|(_, hi)| hi <= u64::MAX - (bytes - 1));
    (1..=64).contains(&width) && aligned && nonwrapping
}

/// Where an access to ordinary byte RAM completes: aligned, and within the 64-bit
/// address space. `None` for accesses the model does not describe.
pub(super) fn valid_ram_access(s: &mut Terms, address: Term, access: Access) -> Option<Term> {
    let bytes = byte_count(access)?;
    let width = s.width(address);
    if !(1..=64).contains(&width) {
        return None;
    }
    let aligned = s.aligned(address, u64::from(access.align));
    if width < 64 || bytes <= u64::from(access.align) {
        return Some(aligned);
    }
    let limit = s.bv_u64(u64::MAX - (bytes - 1), 64);
    let nonwrapping = s.bvule(address, limit);
    Some(s.and2(aligned, nonwrapping))
}

/// Converts between a value and its bytes in address order. The conversion is its own
/// inverse and never swaps the significance of bits inside a byte.
fn byte_order(s: &mut Terms, word: Term, endian: Endian) -> Term {
    let width = s.width(word);
    if endian == Endian::Little || width <= 8 {
        return word;
    }
    // Byte 0 (least significant) becomes the most significant.
    let bytes: Vec<Term> = (0..width / 8).map(|k| s.extract(word, 8 * k + 7, 8 * k)).collect();
    let mut bytes = bytes.into_iter();
    let first = bytes.next().unwrap_or(word);
    bytes.fold(first, |acc, byte| s.concat(acc, byte))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_analysis::frame::Slot;

    const LITTLE: Access = Access { width: Width::B32, endian: Endian::Little, align: 4 };
    const BIG: Access = Access { endian: Endian::Big, ..LITTLE };
    const BYTE: Access = Access { width: Width::B8, endian: Endian::Little, align: 1 };
    const A: (BlockId, usize) = (BlockId(1), 0);
    const B: (BlockId, usize) = (BlockId(2), 0);
    const READ: (BlockId, usize) = (BlockId(3), 0);
    const READ_AGAIN: (BlockId, usize) = (BlockId(3), 1);
    const UNKNOWN: (BlockId, usize) = (BlockId(3), 2);
    const DISJOINT: (BlockId, usize) = (BlockId(3), 3);

    /// (covered, value) of `load` with `inputs` substituted for their variables.
    fn load_value(s: &mut Terms, load: &Load, inputs: &[(Term, u64)]) -> (bool, u64) {
        let pairs: Vec<(Term, Term)> = inputs.iter().map(|&(var, value)| (var, s.bv_u64(value, s.width(var)))).collect();
        let [covered, word] = s.substitute_pairs(&[load.covered, load.word], &pairs)[..] else { unreachable!() };
        (s.bool_value(covered) == Some(true), s.bv_value(word).map_or(u64::MAX, |v| v.low_u64()))
    }

    fn store_args(s: &mut Terms, address: u64, access: Access, value: u64) -> [Option<Term>; 2] {
        [Some(s.bv_u64(address, 32)), Some(s.bv_u64(value, u32::from(access.width.bits())))]
    }

    fn frame() -> Frame {
        let mut frame = Frame::default();
        frame.slots.insert((-4, Width::B32), Slot {
            offset: -4,
            width: Width::B32,
            kind: SlotKind::Local,
            lifetime: SlotLifetime::NonEscaping,
            reads: [READ, READ_AGAIN].map(|(b, n)| Site::Inst(b, n)).to_vec(),
            writes: [A, B].map(|(b, n)| Site::Inst(b, n)).to_vec(),
        });
        frame.slots.insert((0, Width::B32), Slot {
            offset: 0,
            width: Width::B32,
            kind: SlotKind::Incoming,
            lifetime: SlotLifetime::Escaping,
            reads: vec![],
            writes: vec![Site::Inst(DISJOINT.0, DISJOINT.1)],
        });
        frame
    }

    #[test]
    fn table_reads_cover_only_readable_domain_members_and_preserve_endian() -> Result<(), String> {
        let far = 1u64 << 63;
        let ranges = [(0, [0x12, 0x34, 0x56, 0x78].as_slice()), (far, &[1, 2, 3, 4])];
        let image = ReadOnlyImage::new(&ranges)?;
        let mut memory = Memory::new(&image, None, Limits { max_table_cells: 8, ..Limits::default() });
        let mut s = Terms::new();
        let (which, extra) = (s.declare_bv("which", 1), s.declare_bv("extra", 1));
        // Bit 63 is `which`, bit 3 is `extra`, the others are zero.
        let zeros = s.bv_zero(59);
        let high = s.concat(which, zeros);
        let low = s.bv_zero(3);
        let middle = s.concat(high, extra);
        let addr = s.concat(middle, low);
        let fact = AbsVal::constant(Width::B64, 0).join(AbsVal::constant(Width::B64, far));
        let load = memory.load(&mut s, &State::default(), READ, BIG, addr, Some(fact))
            .ok_or("expected two table reads")?;
        assert!(load.complete, "both domain members are readable");
        assert!(memory.exhausted().is_none());
        assert_eq!(load_value(&mut s, &load, &[(which, 0), (extra, 0)]), (true, 0x12345678));
        assert_eq!(load_value(&mut s, &load, &[(which, 1), (extra, 0)]), (true, 0x01020304));
        assert!(!load_value(&mut s, &load, &[(which, 1), (extra, 1)]).0);
        // The eight bytes used up the budget.
        assert!(memory.load(&mut s, &State::default(), READ, BIG, addr, Some(fact)).is_none());
        assert_eq!(memory.exhausted(), Some(Budget::TableBytes));
        Ok(())
    }

    #[test]
    fn narrow_addresses_read_consecutive_image_bytes() -> Result<(), String> {
        // A 1-bit address must not wrap the 4-byte read back onto bytes 0 and 1.
        let ranges = [(0, [1u8, 2, 3, 4].as_slice())];
        let image = ReadOnlyImage::new(&ranges)?;
        let mut memory = Memory::new(&image, None, Limits::default());
        let mut s = Terms::new();
        let a = s.declare_bv("a", 1);
        let load = memory.load(&mut s, &State::default(), READ, LITTLE, a, None).ok_or("expected a table read")?;
        assert_eq!(load_value(&mut s, &load, &[(a, 0)]), (true, 0x0403_0201));
        assert!(!load_value(&mut s, &load, &[(a, 1)]).0, "misaligned");
        Ok(())
    }

    #[test]
    fn missing_or_misaligned_rows_are_not_covered_and_cutoffs_return_none() -> Result<(), String> {
        let ranges = [(0, &[0xA1, 0xB2, 0xC3][..]), (4, &[0x3C][..])];
        let image = ReadOnlyImage::new(&ranges)?;
        let mut s = Terms::new();
        let (low, high) = (s.declare_bv("low", 1), s.declare_bv("high", 1));
        let zero = s.bv_zero(1);
        let upper = s.concat(high, zero);
        let address = s.concat(upper, low);
        let access = Access { width: Width::B16, ..BYTE };
        let mut memory = Memory::new(&image, None, Limits { max_table_cells: 4, ..Limits::default() });
        let load = memory.load(&mut s, &State::default(), READ, access, address, None)
            .ok_or("expected table reads")?;
        assert!(!load.complete);
        assert_eq!(load_value(&mut s, &load, &[(low, 0), (high, 0)]), (true, 0xB2A1));
        for (l, h) in [(1, 0), (0, 1), (1, 1)] {
            assert!(!load_value(&mut s, &load, &[(low, l), (high, h)]).0);
        }
        // Four image bytes are reachable: a three-byte budget leaves the load unmodeled,
        // where it reads mapped bytes, for the budget.
        let mut narrow = Memory::new(&image, None, Limits { max_table_cells: 3, ..Limits::default() });
        let capped = narrow.load(&mut s, &State::default(), READ, access, address, None).ok_or("capped read")?;
        assert!(capped.capped && !capped.complete);
        assert!(load_value(&mut s, &capped, &[(low, 0), (high, 0)]).0);
        for (l, h) in [(1, 0), (0, 1), (1, 1)] {
            assert!(!load_value(&mut s, &capped, &[(low, l), (high, h)]).0);
        }
        assert!(narrow.exhausted().is_none());
        // A budget used up by earlier loads cuts the projection off instead.
        let mut limited = Memory::new(&image, None, Limits { max_table_cells: 7, ..Limits::default() });
        assert!(limited.load(&mut s, &State::default(), READ, access, address, None).is_some());
        assert!(limited.load(&mut s, &State::default(), READ, access, address, None).is_none());
        assert_eq!(limited.exhausted(), Some(Budget::TableBytes));
        Ok(())
    }

    #[test]
    fn wide_table_reads_consume_the_byte_budget() -> Result<(), String> {
        let bytes: Vec<u8> = (0..32).collect();
        let ranges = [(0, bytes.as_slice())];
        let image = ReadOnlyImage::new(&ranges)?;
        let mut s = Terms::new();
        let bit = s.declare_bv("bit", 1);
        let zeros = s.bv_zero(4);
        let addr = s.concat(bit, zeros);
        let wide = Access { width: Width::new(128).ok_or("row width")?, ..BYTE };
        let mut memory = Memory::new(&image, None, Limits { max_table_cells: 32, ..Limits::default() });
        let load = memory.load(&mut s, &State::default(), READ, wide, addr, None).ok_or("expected a wide read")?;
        assert!(load.complete);
        let (covered, low) = load_value(&mut s, &load, &[(bit, 1)]);
        assert!(covered);
        assert_eq!(low, u64::from_le_bytes([16, 17, 18, 19, 20, 21, 22, 23]));
        let mut small = Memory::new(&image, None, Limits { max_table_cells: 31, ..Limits::default() });
        let capped = small.load(&mut s, &State::default(), READ, wide, addr, None).ok_or("capped read")?;
        assert!(small.exhausted().is_none(), "too wide to be a table, not a budget cut");
        assert!(capped.capped && !load.capped, "but unmodeled for the table byte budget");
        Ok(())
    }

    #[test]
    fn spills_join_by_edge_guard_and_later_stores_replace_bytes() -> Result<(), String> {
        let frame = frame();
        let image = ReadOnlyImage::new(&[])?;
        let mut memory = Memory::new(&image, Some(&frame), Limits::default());
        let mut s = Terms::new();
        let addr = s.bv_u64(0x100, 32);
        let which = s.declare_bool("which");
        let not_which = s.not(which);
        let mut left = State::default();
        let mut right = State::default();
        let tt = s.tt();
        let args = store_args(&mut s, 0x100, LITTLE, 0x12345678);
        assert_eq!(memory.store(&mut s, &mut left, A, LITTLE, &args), Some(tt));
        let args = store_args(&mut s, 0x100, BIG, 0x11223344);
        assert_eq!(memory.store(&mut s, &mut right, B, BIG, &args), Some(tt));
        let mut merged = memory.merge(&mut s, &[(which, &left), (not_which, &right)]);
        let load = memory.load(&mut s, &merged, READ, BIG, addr, None).ok_or("missing joined spill")?;
        let flag = |s: &mut Terms, b: bool| if b { s.tt() } else { s.ff() };
        let on = flag(&mut s, true);
        let off = flag(&mut s, false);
        let at = |s: &mut Terms, load: &Load, value: Term| -> (bool, u64) {
            let [covered, word] = s.substitute_pairs(&[load.covered, load.word], &[(which, value)])[..] else { unreachable!() };
            (s.bool_value(covered) == Some(true), s.bv_value(word).map_or(u64::MAX, |v| v.low_u64()))
        };
        assert_eq!(at(&mut s, &load, on), (true, 0x78563412));
        assert_eq!(at(&mut s, &load, off), (true, 0x11223344));
        let args = store_args(&mut s, 0x100, LITTLE, 0xAABBCCDD);
        assert_eq!(memory.store(&mut s, &mut merged, B, LITTLE, &args), Some(tt));
        let next = memory.load(&mut s, &merged, READ_AGAIN, BIG, addr, None).ok_or("missing overwritten spill")?;
        assert_eq!(at(&mut s, &next, on), (true, 0xDDCCBBAA));
        assert_eq!(at(&mut s, &load, on), (true, 0x78563412));
        Ok(())
    }

    #[test]
    fn spills_require_a_contract_and_are_killed_by_missing_arms_or_aliases() -> Result<(), String> {
        let frame = frame();
        let image = ReadOnlyImage::new(&[])?;
        let mut memory = Memory::new(&image, Some(&frame), Limits::default());
        let mut generic = Memory::new(&image, None, Limits { max_table_cells: 0, ..Limits::default() });
        let limited = Memory::new(&image, Some(&frame), Limits { max_ops: 1, ..Limits::default() });
        assert_eq!(limited.exhausted(), Some(Budget::Ops));
        assert_eq!(limited.stack_offset(READ), None);
        assert_eq!(memory.stack_offset(READ), Some(-4));
        assert_eq!(memory.stack_offset(DISJOINT), None);
        let mut s = Terms::new();
        let tt = s.tt();
        let ff = s.ff();
        let addr = s.bv_u64(0x100, 32);
        let unknown_addr = s.bv_u64(0x101, 32);
        let mut state = State::default();
        let write = store_args(&mut s, 0x100, LITTLE, 123);
        assert_eq!(generic.store(&mut s, &mut state, A, LITTLE, &write), Some(tt));
        assert!(generic.load(&mut s, &state, READ, LITTLE, addr, None).is_none());
        assert!(generic.exhausted().is_none());
        assert_eq!(memory.store(&mut s, &mut state, A, LITTLE, &write), Some(tt));
        let misaligned = memory.load(&mut s, &state, READ, LITTLE, unknown_addr, None)
            .ok_or("expected a checked spill")?;
        assert_eq!(misaligned.covered, ff);
        let which = s.declare_bool("which");
        let not_which = s.not(which);
        let empty = State::default();
        let maybe = memory.merge(&mut s, &[(which, &state), (not_which, &empty)]);
        assert!(memory.load(&mut s, &maybe, READ, LITTLE, addr, None).is_none());
        let present = memory.merge(&mut s, &[(which, &state), (ff, &empty)]);
        assert!(memory.load(&mut s, &present, READ, LITTLE, addr, None).is_some());
        assert_eq!(memory.store(&mut s, &mut state, UNKNOWN, LITTLE, &write), Some(tt));
        assert!(memory.load(&mut s, &state, READ, LITTLE, addr, None).is_none());
        assert_eq!(memory.store(&mut s, &mut state, B, LITTLE, &write), Some(tt));
        let unrelated = store_args(&mut s, 0x104, LITTLE, 456);
        assert_eq!(memory.store(&mut s, &mut state, DISJOINT, LITTLE, &unrelated), Some(tt));
        let retained = memory.load(&mut s, &state, READ, LITTLE, addr, None)
            .ok_or("classified disjoint store killed private slot")?;
        assert_eq!(load_value(&mut s, &retained, &[]), (true, 123));

        let unavailable = [Some(addr), None];
        assert_eq!(memory.store(&mut s, &mut state, B, LITTLE, &unavailable), Some(tt));
        assert!(memory.load(&mut s, &state, READ, LITTLE, addr, None).is_none());
        Ok(())
    }

    #[test]
    fn spill_access_checks_address_space_boundary() {
        let mut s = Terms::new();
        let access = Access { align: 1, ..LITTLE };
        let at_limit = s.bv_u64(u64::MAX - 3, 64);
        let wraps = s.bv_u64(u64::MAX - 2, 64);
        let (tt, ff) = (s.tt(), s.ff());
        assert_eq!(valid_ram_access(&mut s, at_limit, access), Some(tt));
        assert_eq!(valid_ram_access(&mut s, wraps, access), Some(ff));
    }
}
