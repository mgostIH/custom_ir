use std::{
    collections::{BTreeMap, HashMap},
    sync::Arc,
};

use ir_analysis::{
    frame::{Frame, FrameContract, SlotKind, SlotLifetime},
    value::AbsVal,
};
use ir_core::{
    ast::{Access, BlockId, Endian, Inst, Op, Operand, Width},
    memory::{MemoryContract, RegisterEffect},
    provenance::Site,
};
use ir_passes::ReadOnlyImage;

use super::Limits;
use crate::{Aig, Lit, Word};

type Cell = (i64, Width);

enum FrameSite {
    Private(Cell),
    DisjointWrite,
}

enum IndexError {
    Invalid,
    Limit,
}

/// Private spill values in ascending address order, least significant bit of each byte first.
/// Missing cells are unknown, not zero or free variables that qualify as exact reads.
#[derive(Clone, Default)]
pub(super) struct State(BTreeMap<Cell, Arc<Word>>);

impl State {
    pub(super) fn clear(&mut self) {
        self.0.clear();
    }
}

pub(super) struct Load {
    pub word: Word,
    /// A table word is usable only on this union of checked address rows. For a
    /// private spill this is the alignment and non-wrapping access precondition.
    pub covered: Lit,
    /// For tables, every address in the supplied domain was covered. An
    /// incomplete load requires a guarded precision loss on the uncovered arm.
    pub complete: bool,
}

pub(super) struct Memory<'a, 'i> {
    readonly: &'a ReadOnlyImage<'i>,
    frame: Option<&'a Frame>,
    sites: HashMap<Site, FrameSite>,
    table_cells_left: usize,
    table_bits_left: usize,
    exhausted: bool,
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
            Some(Ok(sites)) => (frame, sites, false),
            Some(Err(IndexError::Limit)) => (None, HashMap::new(), true),
            Some(Err(IndexError::Invalid)) | None => (None, HashMap::new(), false),
        };
        Self {
            readonly,
            frame,
            sites,
            table_cells_left: limits.max_table_cells,
            table_bits_left: limits.max_gates.saturating_mul(8).saturating_add(limits.max_ops),
            exhausted,
        }
    }

    pub(super) fn exhausted(&self) -> bool {
        self.exhausted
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
    pub(super) fn merge(&self, aig: &mut Aig, incoming: &[(Lit, &State)]) -> Option<State> {
        let reachable = || incoming.iter().copied().filter(|(guard, _)| *guard != Lit::FALSE);
        let Some((_, base)) = reachable().min_by_key(|(_, state)| state.0.len()) else {
            return Some(State::default());
        };
        let mut merged = BTreeMap::new();
        for (&cell, base_word) in &base.0 {
            if reachable().any(|(_, state)| !state.0.contains_key(&cell)) {
                continue;
            }
            let mut word = Arc::clone(base_word);
            for (guard, state) in reachable() {
                let other = state.0.get(&cell)?;
                // Disjoint guards make the base word a valid default for
                // every predecessor with that same word.
                if base_word.as_ref() != other.as_ref() {
                    if guard == Lit::TRUE {
                        word = Arc::clone(other);
                    } else {
                        for (out, &bit) in Arc::make_mut(&mut word).iter_mut().zip(other.iter()) {
                            *out = aig.mux(guard, bit, *out);
                        }
                    }
                }
            }
            merged.insert(cell, word);
        }
        (!aig.exhausted()).then_some(State(merged))
    }

    pub(super) fn load(
        &mut self,
        aig: &mut Aig,
        state: &State,
        site: (BlockId, usize),
        access: Access,
        address: &[Lit],
        fact: Option<AbsVal>,
    ) -> Option<Load> {
        if let Some(&FrameSite::Private(cell)) = self.sites.get(&Site::Inst(site.0, site.1)) {
            if cell.1 != access.width {
                return None;
            }
            let mut word = state.0.get(&cell)?.as_ref().clone();
            to_address_order(&mut word, access.endian);
            let covered = valid_stack_access(aig, address, access)?;
            return Some(Load { word, covered, complete: true });
        }
        self.table_load(aig, access, address, fact)
    }

    /// Apply a memory effect in instruction order. On normal completion, an
    /// arbitrary ordinary store does not affect the immutable image but kills
    /// the spill overlay unless the same frame certifies it disjoint. An opaque
    /// event both kills the overlay and has unmodeled behavior (`None`).
    pub(super) fn effect(
        &self,
        aig: &mut Aig,
        state: &mut State,
        site: (BlockId, usize),
        inst: &Inst,
        mut operand: impl FnMut(&mut Aig, &Operand) -> Option<Word>,
    ) -> Option<Lit> {
        if let Op::WriteMem(access) = inst.op {
            let site = Site::Inst(site.0, site.1);
            if let Some(&FrameSite::Private(cell)) = self.sites.get(&site) {
                // A store replaces the previous definition even if its value
                // was not included in the slice or couldn't be modeled.
                state.0.remove(&cell);
                if access.width != cell.1 {
                    return None;
                }
                let address = operand(aig, inst.args.first()?)?;
                let valid = valid_stack_access(aig, &address, access)?;
                if let Some(mut word) = inst.args.get(1).and_then(|arg| operand(aig, arg))
                    && word.len() == usize::from(access.width.bits())
                {
                    to_address_order(&mut word, access.endian);
                    state.0.insert(cell, Arc::new(word));
                }
                return Some(valid);
            }
            if !matches!(self.sites.get(&site), Some(FrameSite::DisjointWrite))
                && !self.frame.is_some_and(|frame| frame.is_disjoint_write(site))
            {
                state.clear();
            }
        } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
            state.clear();
            return None;
        }
        Some(Lit::TRUE)
    }

    fn table_load(
        &mut self,
        aig: &mut Aig,
        access: Access,
        address: &[Lit],
        fact: Option<AbsVal>,
    ) -> Option<Load> {
        if self.readonly.is_empty() {
            return None;
        }
        byte_count(access)?;
        let width = Width::new(u16::try_from(address.len()).ok()?)?;
        if width.bits() > 64 || fact.is_some_and(|f| f.width() != width) {
            return None;
        }
        let (mut zeros, mut ones) = (0, 0);
        for (i, &bit) in address.iter().enumerate() {
            match bit.as_const() {
                Some(false) => zeros |= 1u64 << i,
                Some(true) => ones |= 1u64 << i,
                None => (),
            }
        }
        let fact = fact.unwrap_or_else(|| AbsVal::top(width)).restrict_known_bits(zeros, ones)?;
        let (mut addr, end) = fact.unsigned()?;
        let (zeros, ones) = fact.known_bits()?;

        // Finish probing the *whole* finite domain before building gates. A
        // missing row is a hole, while a budget cutoff abandons this table.
        let mut complete = true;
        let mut rows = Vec::new();
        let row_bits = address.len() + usize::from(access.width.bits());
        loop {
            let (Some(cells), Some(bits)) = (
                self.table_cells_left.checked_sub(1),
                self.table_bits_left.checked_sub(row_bits),
            ) else {
                self.exhausted = true;
                return None;
            };
            self.table_cells_left = cells;
            self.table_bits_left = bits;
            if let Some(value) = self.readonly.read(addr, access) {
                rows.push((addr, value));
            } else {
                complete = false;
            }
            if addr == end {
                break;
            }
            // Reduction jumps over excluded signed ranges and fixed-bit holes
            // without a linear scan of the numeric span (even at width 64).
            addr = fact.restrict_unsigned(addr + 1, end)?.unsigned()?.0;
        }

        let fixed = zeros | ones;
        let varying = (u64::MAX >> (64 - width.bits())) & !fixed;
        let mut rows = rows.into_iter();
        let (first_addr, first_value) = rows.next()?;
        let mut word = Aig::constant(&first_value);
        let mut hits = masked_eq(aig, address, first_addr, varying);
        for (addr, value) in rows {
            let sel = masked_eq(aig, address, addr, varying);
            hits = aig.or(hits, sel);
            // The first value is already the default for all other indices,
            // since address selectors are mutually exclusive.
            if value != first_value {
                let wide = value.as_biguint();
                let low = value.low_u64();
                for (i, out) in word.iter_mut().enumerate() {
                    let bit = wide.map_or_else(|| (low >> i) & 1 != 0, |wide| wide.bit(i as u64));
                    *out = aig.mux(sel, Lit::constant(bit), *out);
                }
            }
            if aig.exhausted() {
                return None;
            }
        }
        let common = masked_eq(aig, address, ones, fixed);
        let covered = aig.and(common, hits);
        (!aig.exhausted()).then_some(Load { word, covered, complete })
    }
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

fn masked_eq(aig: &mut Aig, address: &[Lit], value: u64, mut mask: u64) -> Lit {
    let mut eq = Lit::TRUE;
    while mask != 0 {
        let i = mask.trailing_zeros() as usize;
        let bit = address[i];
        eq = aig.and(eq, if value >> i & 1 != 0 { bit } else { !bit });
        mask &= mask - 1;
    }
    eq
}

fn byte_count(access: Access) -> Option<u64> {
    (access.align.is_power_of_two() && access.width.bits().is_multiple_of(8))
        .then_some(u64::from(access.width.bits() / 8))
}

fn valid_stack_access(aig: &mut Aig, address: &[Lit], access: Access) -> Option<Lit> {
    let bytes = byte_count(access)?;
    if !(1..=64).contains(&address.len()) {
        return None;
    }
    let align_bits = (access.align.trailing_zeros() as usize).min(address.len());
    let mask = (1u64 << align_bits) - 1;
    let aligned = masked_eq(aig, address, 0, mask);
    if address.len() < 64 || bytes <= u64::from(access.align) {
        return Some(aligned);
    }
    let limit = u64::MAX - (bytes - 1);
    let nonwrapping = address.iter().enumerate().fold(Lit::TRUE, |le, (i, &bit)| {
        if limit >> i & 1 == 0 { aig.and(!bit, le) } else { aig.or(!bit, le) }
    });
    Some(aig.and(aligned, nonwrapping))
}

// The conversion is its own inverse, and never swaps the significance of bits inside a byte.
fn to_address_order(word: &mut [Lit], endian: Endian) {
    if endian == Endian::Big {
        word.as_chunks_mut::<8>().0.reverse();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_analysis::frame::Slot;
    use ir_core::ast::{BarrierReason, Bits};

    const LITTLE: Access = Access { width: Width::B32, endian: Endian::Little, align: 4 };
    const BIG: Access = Access { endian: Endian::Big, ..LITTLE };
    const BYTE: Access = Access { width: Width::B8, endian: Endian::Little, align: 1 };
    const A: (BlockId, usize) = (BlockId(1), 0);
    const B: (BlockId, usize) = (BlockId(2), 0);
    const READ: (BlockId, usize) = (BlockId(3), 0);
    const READ_AGAIN: (BlockId, usize) = (BlockId(3), 1);
    const UNKNOWN: (BlockId, usize) = (BlockId(3), 2);
    const DISJOINT: (BlockId, usize) = (BlockId(3), 3);

    fn word(width: Width, value: u64) -> Word {
        Aig::constant(&Bits::from_u64(width, value))
    }

    fn load_value(aig: &Aig, load: &Load, inputs: &[bool]) -> Result<(bool, u64), String> {
        let model = aig.evaluate(inputs)?;
        Ok((model.get(load.covered), model.bits(&load.word).low_u64()))
    }

    fn store(access: Access, value: u64) -> Inst {
        Inst {
            results: vec![],
            op: Op::WriteMem(access),
            args: vec![
                Operand::Imm(Bits::from_u64(Width::B32, 0x100)),
                Operand::Imm(Bits::from_u64(access.width, value)),
            ],
        }
    }

    fn literal(_: &mut Aig, operand: &Operand) -> Option<Word> {
        match operand {
            Operand::Imm(bits) => Some(Aig::constant(bits)),
            Operand::Value(_) => None,
        }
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
    fn strided_table_checks_only_domain_members_and_preserves_endian() -> Result<(), String> {
        let far = 1u64 << 63;
        let ranges = [(0, [0x12, 0x34, 0x56, 0x78].as_slice()), (far, &[1, 2, 3, 4])];
        let image = ReadOnlyImage::new(&ranges)?;
        let mut memory = Memory::new(&image, None, Limits { max_table_cells: 2, ..Limits::default() });
        let mut aig = Aig::default();
        let which = aig.input();
        let extra = aig.input();
        let mut addr = word(Width::B64, 0);
        addr[63] = which;
        addr[3] = extra;
        let fact = AbsVal::constant(Width::B64, 0).join(AbsVal::constant(Width::B64, far));
        let load = memory.load(&mut aig, &State::default(), READ, BIG, &addr, Some(fact))
            .ok_or("expected two checked rows")?;
        assert!(load.complete);
        assert!(!memory.exhausted());
        assert_eq!(load_value(&aig, &load, &[false, false])?, (true, 0x12345678));
        assert_eq!(load_value(&aig, &load, &[true, false])?, (true, 0x01020304));
        assert!(!load_value(&aig, &load, &[true, true])?.0);
        assert!(memory.load(&mut aig, &State::default(), READ, BIG, &addr, Some(fact)).is_none());
        assert!(memory.exhausted());
        Ok(())
    }

    #[test]
    fn missing_or_misaligned_rows_are_not_covered_and_cutoffs_return_none() -> Result<(), String> {
        let ranges = [(0, &[0xA1, 0xB2, 0xC3][..]), (4, &[0x3C][..])];
        let image = ReadOnlyImage::new(&ranges)?;
        let mut aig = Aig::default();
        let idx = aig.fresh(Width::new(2).ok_or("index width")?);
        let address = [idx[0], Lit::FALSE, idx[1]];
        let access = Access { width: Width::B16, ..BYTE };
        let mut memory = Memory::new(&image, None, Limits { max_table_cells: 4, ..Limits::default() });
        let load = memory.load(&mut aig, &State::default(), READ, access, &address, None)
            .ok_or("expected one checked row")?;
        assert!(!load.complete);
        assert_eq!(load_value(&aig, &load, &[false, false])?, (true, 0xB2A1));
        for inputs in [[true, false], [false, true], [true, true]] {
            assert!(!load_value(&aig, &load, &inputs)?.0);
        }
        let mut limited = Memory::new(&image, None, Limits { max_table_cells: 3, ..Limits::default() });
        let gates = aig.node_count();
        assert!(limited.load(&mut aig, &State::default(), READ, access, &address, None).is_none());
        assert!(limited.exhausted());
        assert_eq!(aig.node_count(), gates);
        Ok(())
    }

    #[test]
    fn wide_table_rows_also_consume_bit_work_before_muxing() -> Result<(), String> {
        let ranges = [(0, &[0xA1; 32][..])];
        let image = ReadOnlyImage::new(&ranges)?;
        let mut aig = Aig::default();
        let addr = [Lit::FALSE, Lit::FALSE, Lit::FALSE, Lit::FALSE, aig.input()];
        let wide = Access { width: Width::new(128).ok_or("row width")?, ..BYTE };
        let mut memory = Memory::new(&image, None, Limits {
            max_table_cells: 4, max_gates: 16, max_ops: 8, ..Limits::default()
        });
        // Two legal rows fit the cell cap, but only one fits the bit-work cap.
        let gates = aig.node_count();
        assert!(memory.load(&mut aig, &State::default(), READ, wide, &addr, None).is_none());
        assert!(memory.exhausted());
        assert_eq!(aig.node_count(), gates);
        Ok(())
    }

    #[test]
    fn spills_join_by_edge_guard_and_later_stores_replace_bytes() -> Result<(), String> {
        let frame = frame();
        let image = ReadOnlyImage::new(&[])?;
        let mut memory = Memory::new(&image, Some(&frame), Limits::default());
        let mut aig = Aig::default();
        let addr = word(Width::B32, 0x100);
        let which = aig.input();
        let mut left = State::default();
        let mut right = State::default();
        assert_eq!(memory.effect(&mut aig, &mut left, A, &store(LITTLE, 0x12345678), literal), Some(Lit::TRUE));
        assert_eq!(memory.effect(&mut aig, &mut right, B, &store(BIG, 0x11223344), literal), Some(Lit::TRUE));
        let mut merged = memory.merge(&mut aig, &[(which, &left), (!which, &right)])
            .ok_or("spill join exhausted")?;
        let load = memory.load(&mut aig, &merged, READ, BIG, &addr, None).ok_or("missing joined spill")?;
        assert_eq!(load_value(&aig, &load, &[true])?, (true, 0x78563412));
        assert_eq!(load_value(&aig, &load, &[false])?, (true, 0x11223344));
        assert_eq!(memory.effect(&mut aig, &mut merged, B, &store(LITTLE, 0xAABBCCDD), literal), Some(Lit::TRUE));
        let next = memory.load(&mut aig, &merged, READ_AGAIN, BIG, &addr, None).ok_or("missing overwritten spill")?;
        assert_eq!(load_value(&aig, &next, &[true])?, (true, 0xDDCCBBAA));
        assert_eq!(load_value(&aig, &load, &[true])?, (true, 0x78563412));
        Ok(())
    }

    #[test]
    fn spills_require_a_contract_and_are_killed_by_missing_arms_aliases_and_clobbers() -> Result<(), String> {
        let frame = frame();
        let image = ReadOnlyImage::new(&[])?;
        let mut memory = Memory::new(&image, Some(&frame), Limits::default());
        let mut generic = Memory::new(&image, None, Limits { max_table_cells: 0, ..Limits::default() });
        let limited = Memory::new(&image, Some(&frame), Limits { max_ops: 1, ..Limits::default() });
        assert!(limited.exhausted());
        assert_eq!(limited.stack_offset(READ), None);
        assert_eq!(memory.stack_offset(READ), Some(-4));
        assert_eq!(memory.stack_offset(DISJOINT), None);
        let mut aig = Aig::default();
        let addr = word(Width::B32, 0x100);
        let unknown_addr = word(Width::B32, 0x101);
        let mut state = State::default();
        let write = store(LITTLE, 123);
        assert_eq!(generic.effect(&mut aig, &mut state, A, &write, literal), Some(Lit::TRUE));
        assert!(generic.load(&mut aig, &state, READ, LITTLE, &addr, None).is_none());
        assert!(!generic.exhausted());
        assert_eq!(memory.effect(&mut aig, &mut state, A, &write, literal), Some(Lit::TRUE));
        let misaligned = memory.load(&mut aig, &state, READ, LITTLE, &unknown_addr, None)
            .ok_or("expected a checked spill")?;
        assert_eq!(misaligned.covered, Lit::FALSE);
        let which = aig.input();
        let empty = State::default();
        let maybe = memory.merge(&mut aig, &[(which, &state), (!which, &empty)])
            .ok_or("spill join exhausted")?;
        assert!(memory.load(&mut aig, &maybe, READ, LITTLE, &addr, None).is_none());
        let present = memory.merge(&mut aig, &[(which, &state), (Lit::FALSE, &empty)])
            .ok_or("spill join exhausted")?;
        assert!(memory.load(&mut aig, &present, READ, LITTLE, &addr, None).is_some());
        assert_eq!(memory.effect(&mut aig, &mut state, UNKNOWN, &write, literal), Some(Lit::TRUE));
        assert!(memory.load(&mut aig, &state, READ, LITTLE, &addr, None).is_none());
        assert_eq!(memory.effect(&mut aig, &mut state, B, &write, literal), Some(Lit::TRUE));
        let mut unrelated = store(LITTLE, 456);
        unrelated.args[0] = Operand::Imm(Bits::from_u64(Width::B32, 0x104));
        assert_eq!(memory.effect(&mut aig, &mut state, DISJOINT, &unrelated, literal), Some(Lit::TRUE));
        let retained = memory.load(&mut aig, &state, READ, LITTLE, &addr, None)
            .ok_or("classified disjoint store killed private slot")?;
        assert_eq!(load_value(&aig, &retained, &[true])?, (true, 123));

        let mut unavailable = store(LITTLE, 0);
        unavailable.args[1] = Operand::Value(ir_core::ast::ValueId(0));
        assert_eq!(memory.effect(&mut aig, &mut state, B, &unavailable, literal), Some(Lit::TRUE));
        assert!(memory.load(&mut aig, &state, READ, LITTLE, &addr, None).is_none());
        assert_eq!(memory.effect(&mut aig, &mut state, B, &write, literal), Some(Lit::TRUE));
        let barrier = Inst { results: vec![], op: Op::Barrier(BarrierReason::Fence), args: vec![] };
        assert!(memory.effect(&mut aig, &mut state, UNKNOWN, &barrier, literal).is_none());
        assert!(memory.load(&mut aig, &state, READ, LITTLE, &addr, None).is_none());
        Ok(())
    }

    #[test]
    fn spill_access_checks_address_space_boundary() {
        let mut aig = Aig::default();
        let access = Access { align: 1, ..LITTLE };
        let at_limit = word(Width::B64, u64::MAX - 3);
        let wraps = word(Width::B64, u64::MAX - 2);
        assert_eq!(valid_stack_access(&mut aig, &at_limit, access), Some(Lit::TRUE));
        assert_eq!(valid_stack_access(&mut aig, &wraps, access), Some(Lit::FALSE));
    }
}
