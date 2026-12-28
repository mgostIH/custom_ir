//! VR4300 direct-mapped primary caches: 512 × 32-byte I and 512 × 16-byte D.
//! KSEG0 and KSEG1 use the same bus coordinate; only KSEG0 allocates lines.
//! A line captures the physical identity of each backed lane. Filling does
//! not grant read or execute permission, which is checked on every access.

use std::collections::BTreeMap;

use arch_common::{Lifted, Lifter, Window};
use ir_core::{
    ast::{BarrierReason, BlockId, Op, RegId, Term, TrapReason},
    provenance::{Address, Bundle, Site, SourceInst},
};

use super::{
    DynamicExecError, Execution, MemoryAccess, PhysicalAddress, Result, UnknownVisibility,
    memory::{Ram, Span, StoreJournal},
};

/// Hit operations on the line containing the supplied KSEG0 address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CacheOp {
    InvalidateInstruction,
    InvalidateData,
    WritebackData,
    WritebackInvalidateData,
}

impl CacheOp {
    pub(super) fn decode(word: u32, state: &Execution, pc: u64) -> Result<(Self, u64)> {
        let unknown =
            || DynamicExecError::unknown(pc, UnknownVisibility::UnsupportedCacheOperation);
        if word >> 26 != 0x2f {
            return Err(unknown());
        }
        let op = match (word >> 16) & 31 {
            0x10 => Self::InvalidateInstruction,
            0x11 => Self::InvalidateData,
            0x15 => Self::WritebackInvalidateData,
            0x19 => Self::WritebackData,
            _ => return Err(unknown()),
        };
        let base = state
            .read(RegId(((word >> 21) & 31) as u16), None)?
            .low_u64();
        let address = base
            .checked_add_signed(i64::from(word as i16))
            .ok_or_else(unknown)?;
        Ok((op, address))
    }
}

/// CACHE has the same control and operand-free event shape as SYNC, but a
/// distinct host effect. Use the lifter for the branch, predicate, link and
/// slot (including likely annulment), then specialize that barrier and its
/// byte provenance. No synthetic opcode escapes into an owned unit.
pub(super) fn lift(lifter: &dyn Lifter, window: Window<'_>) -> Result<Lifted, String> {
    let Some((index, raw)) = window
        .bytes
        .as_chunks::<4>()
        .0
        .iter()
        .enumerate()
        .find(|(_, b)| b[0] >> 2 == 0x2f)
    else {
        return lifter.lift(window);
    };
    let word = u32::from_be_bytes(*raw);
    let mut template = [0; 8];
    let bytes = &mut template[..window.bytes.len()];
    bytes.copy_from_slice(window.bytes);
    bytes[index * 4..][..4].copy_from_slice(&0x0fu32.to_be_bytes());
    let mut lifted = lifter.lift(Window {
        address: window.address,
        bytes,
    })?;
    let address = Address {
        pc: window.address.pc + (index * 4) as u64,
        ..window.address
    };
    let source: Bundle = vec![SourceInst {
        address,
        bytes: raw.as_slice().into(),
    }]
    .into();
    let mut replaced = false;
    for (i, block) in lifted.function.blocks.iter_mut().enumerate() {
        let block_id = BlockId(i as u32);
        for (j, inst) in block.insts.iter_mut().enumerate() {
            let site = Site::Inst(block_id, j);
            if lifted
                .provenance
                .get(&site)
                .is_some_and(|s| s[0].address == address)
            {
                lifted.provenance.insert(site, source.clone());
                if inst.op == Op::Barrier(BarrierReason::Fence) {
                    inst.op = Op::Barrier(BarrierReason::Arch(word));
                    replaced = true;
                }
            }
        }
        let site = Site::Term(block_id);
        if lifted
            .provenance
            .get(&site)
            .is_some_and(|s| s[0].address == address)
        {
            lifted.provenance.insert(site, source.clone());
        }
    }
    if !replaced {
        return Err("CACHE has no ordered barrier site".into());
    }
    Ok(lifted)
}

/// Lower an inaccessible likely slot as a conditional instruction address
/// error. The lifter owns the predicate, pre-slot link and annulled exit.
/// BREAK supplies the trapping control shape only: no slot bytes, synthetic
/// provenance or breakpoint effects belong to the result.
pub(super) fn lift_slot_fault(lifter: &dyn Lifter, window: Window<'_>) -> Result<Lifted, String> {
    let mut template = [0; 8];
    template[..4].copy_from_slice(&window.bytes[..4]);
    template[4..].copy_from_slice(&0x0du32.to_be_bytes());
    let mut lifted = lifter.lift(Window {
        address: window.address,
        bytes: &template,
    })?;
    let fault = TrapReason::Arch(4); // VR4300 AdEL: instruction fetch
    let mut found = false;
    for block in &mut lifted.function.blocks {
        for inst in &mut block.insts {
            if matches!(inst.op, Op::Trap(_)) {
                inst.op = Op::Trap(fault);
                found = true;
            }
        }
        if matches!(block.term, Term::TrapExit(_)) {
            block.term = Term::TrapExit(fault);
        }
    }
    if !found {
        return Err("missing VR4300 delay-slot fault path".into());
    }
    let source: Bundle = vec![SourceInst {
        address: window.address,
        bytes: window.bytes[..4].into(),
    }]
    .into();
    let provenance = lifted
        .provenance
        .keys()
        .map(|&site| (site, source.clone()))
        .collect();
    Ok(Lifted::new(lifted.function, provenance, 4)
        .with_exits(lifted.exits)
        .with_traps(|_| false))
}

#[derive(Clone)]
struct Line<const N: usize> {
    tag: u64,
    lanes: [Option<PhysicalAddress>; N],
    bytes: [u8; N],
    dirty: bool,
}

impl<const N: usize> Line<N> {
    fn index(bus: u64) -> u64 {
        (bus / N as u64) % 512
    }
    fn tag(bus: u64) -> u64 {
        bus & !(N as u64 - 1)
    }
    fn lane(bus: u64) -> usize {
        (bus % N as u64) as usize
    }

    fn load(bus: u64, ram: &Ram) -> Box<Self> {
        let tag = Self::tag(bus);
        let lanes = std::array::from_fn(|i| ram.physical(tag + i as u64));
        let bytes = std::array::from_fn(|i| lanes[i].map_or(0, |p| ram.bytes(p)[0]));
        Box::new(Self {
            tag,
            lanes,
            bytes,
            dirty: false,
        })
    }

    fn read(&self, bus: u64, at: PhysicalAddress) -> Result<u8> {
        let lane = Self::lane(bus);
        if self.lanes[lane] != Some(at) {
            return Err(DynamicExecError::unknown(
                bus,
                UnknownVisibility::ChangedCacheLine,
            ));
        }
        Ok(self.bytes[lane])
    }

    fn writeback(&self, ram: &mut Ram, stores: &mut StoreJournal) {
        if self.dirty {
            // A writeback transfers the *whole* resident line. An intervening
            // uncached store need not survive even in an otherwise clean lane.
            for (at, byte) in self.lanes.iter().zip(&self.bytes) {
                if let Some(at) = at {
                    ram.store(*at, std::slice::from_ref(byte), stores);
                }
            }
        }
    }
}

type Undo<const N: usize> = Vec<(u64, Option<Box<Line<N>>>)>;

#[derive(Default)]
pub(super) struct CacheJournal {
    instruction: Undo<32>,
    data: Undo<16>,
}

impl CacheJournal {
    pub fn clear(&mut self) {
        self.instruction.clear();
        self.data.clear();
    }
}

#[derive(Clone, Default)]
struct Cache<const N: usize>(BTreeMap<u64, Box<Line<N>>>);

impl<const N: usize> Cache<N> {
    fn retained_bytes(&self) -> usize {
        self.0.len() * (128 + size_of::<Line<N>>())
    }

    fn intersects(&self, span: Span) -> bool {
        self.0
            .values()
            .any(|line| line.tag <= span.last && line.tag + N as u64 > span.start)
    }

    fn hit(&self, bus: u64) -> Option<&Line<N>> {
        self.0
            .get(&Line::<N>::index(bus))
            .map(Box::as_ref)
            .filter(|l| l.tag == Line::<N>::tag(bus))
    }

    fn peek(&self, bus: u64, at: PhysicalAddress, ram_byte: u8) -> Result<u8> {
        self.hit(bus)
            .map_or(Ok(ram_byte), |line| line.read(bus, at))
    }

    fn fill(&mut self, bus: u64, ram: &mut Ram, stores: &mut StoreJournal, undo: &mut Undo<N>) {
        if self.hit(bus).is_some() {
            return;
        }
        let index = Line::<N>::index(bus);
        if let Some(old) = self.0.get(&index) {
            old.writeback(ram, stores);
        }
        undo.push((index, self.0.insert(index, Line::load(bus, ram))));
    }

    fn edit(&mut self, bus: u64, undo: &mut Undo<N>) -> &mut Line<N> {
        let index = Line::<N>::index(bus);
        let line = self.0.get_mut(&index).expect("resident line");
        if undo.last().is_none_or(|(last, _)| *last != index) {
            undo.push((index, Some(line.clone())));
        }
        line
    }

    fn invalidate(&mut self, bus: u64, undo: &mut Undo<N>) {
        if self.hit(bus).is_some() {
            let index = Line::<N>::index(bus);
            undo.push((index, self.0.remove(&index)));
        }
    }

    fn rollback(&mut self, undo: &mut Undo<N>) {
        for (index, old) in undo.drain(..).rev() {
            if let Some(old) = old {
                self.0.insert(index, old);
            } else {
                self.0.remove(&index);
            }
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct Caches {
    instruction: Cache<32>,
    data: Cache<16>,
}

impl Caches {
    pub fn retained_bytes(&self) -> usize {
        self.instruction.retained_bytes() + self.data.retained_bytes()
    }

    pub fn rollback(&mut self, undo: &mut CacheJournal) {
        self.instruction.rollback(&mut undo.instruction);
        self.data.rollback(&mut undo.data);
    }

    pub fn check_remap(&self, span: Span) -> Result<()> {
        if self.instruction.intersects(span) || self.data.intersects(span) {
            return Err(DynamicExecError::unknown(
                span.start,
                UnknownVisibility::ChangedCacheLine,
            ));
        }
        Ok(())
    }

    pub fn instruction(&self, bus: u64, at: PhysicalAddress, ram_byte: u8) -> Result<u8> {
        self.instruction.peek(bus, at, ram_byte)
    }

    pub fn fetch(
        &mut self,
        span: Span,
        ram: &mut Ram,
        stores: &mut StoreJournal,
        undo: &mut CacheJournal,
    ) {
        self.instruction
            .fill(span.start, ram, stores, &mut undo.instruction);
        if Line::<32>::tag(span.start) != Line::<32>::tag(span.last) {
            self.instruction
                .fill(span.last, ram, stores, &mut undo.instruction);
        }
    }

    pub fn peek(&self, span: Span, ram: &Ram) -> Result<Vec<u8>> {
        (span.start..=span.last)
            .map(|bus| {
                let (at, bytes) = ram.resolve(bus, MemoryAccess::Read)?;
                self.data.peek(bus, at, bytes[0])
            })
            .collect()
    }

    pub fn load(
        &mut self,
        span: Span,
        ram: &mut Ram,
        stores: &mut StoreJournal,
        undo: &mut CacheJournal,
    ) -> Result<Vec<u8>> {
        for bus in span.start..=span.last {
            ram.resolve(bus, MemoryAccess::Read)?;
            self.data.fill(bus, ram, stores, &mut undo.data);
        }
        self.peek(span, ram)
    }

    pub fn write(
        &mut self,
        span: Span,
        bytes: &[u8],
        ram: &mut Ram,
        stores: &mut StoreJournal,
        undo: &mut CacheJournal,
    ) -> Result<()> {
        for (bus, byte) in (span.start..=span.last).zip(bytes) {
            let at = ram.resolve(bus, MemoryAccess::Write)?.0;
            self.data.fill(bus, ram, stores, &mut undo.data);
            let line = self.data.edit(bus, &mut undo.data);
            line.read(bus, at)?;
            line.bytes[Line::<16>::lane(bus)] = *byte;
            line.dirty = true;
        }
        Ok(())
    }

    pub fn maintain(
        &mut self,
        bus: u64,
        op: CacheOp,
        ram: &mut Ram,
        stores: &mut StoreJournal,
        undo: &mut CacheJournal,
    ) {
        // Hit operations compare index and tag, not the addressed byte's
        // mapping. A miss does not access RAM or allocate a line.
        match op {
            CacheOp::InvalidateInstruction => {
                self.instruction.invalidate(bus, &mut undo.instruction)
            }
            CacheOp::InvalidateData => self.data.invalidate(bus, &mut undo.data),
            CacheOp::WritebackData | CacheOp::WritebackInvalidateData => {
                if let Some(line) = self.data.hit(bus) {
                    line.writeback(ram, stores);
                    if op == CacheOp::WritebackInvalidateData {
                        self.data.invalidate(bus, &mut undo.data);
                    } else if line.dirty {
                        self.data.edit(bus, &mut undo.data).dirty = false;
                    }
                }
            }
        }
    }
}
