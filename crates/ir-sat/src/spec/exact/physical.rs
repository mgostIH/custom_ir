//! Invocation-entry coordinates and the single physical RAM shared by all aliases.
use super::*;
use crate::spec::{AddressRule, Base, ByteSpan};

#[derive(Clone, Copy)]
pub(super) struct Window {
    pub base: Term,
    pub index: Term,
    len: u64,
    kind: RegionKind,
    // Only statically disjoint absolute immutable intervals use a table.
    table: Option<Term>,
}

/// A change of index for the *entire* physical map, never a private stack.
/// Subtraction modulo 2^64 is bijective, including for aliases whose bases
/// aren't SP. CPU validity and nonwrapping checks stay in physical space.
/// This avoids encoding a quadratic family of symbolic array-index equalities
/// for the common PUSH/POP/RET sequence in a certified bit-level proof.
#[derive(Default)]
pub(super) struct Coordinates {
    pub origin: Option<Term>,
    offsets: HashMap<Term, u64>,
}
impl Coordinates {
    pub(super) fn index(&self, s: &mut Terms, p: Term) -> Term {
        let Some(origin) = self.origin else { return p };
        if let Some(&offset) = self.offsets.get(&p) { s.bv_u64(offset, 64) } else { s.bvsub(p, origin) }
    }

    pub(super) fn affine(&mut self, s: &mut Terms, op: Binary, base: Term, delta: Term) -> Option<Term> {
        let origin = self.origin?;
        let &offset = self.offsets.get(&base)?;
        let delta = s.bv_value(delta)?.low_u64();
        let n = if op == Binary::Add { offset.wrapping_add(delta) } else { offset.wrapping_sub(delta) };
        let p = add(s, origin, n);
        self.offsets.insert(p, n);
        Some(p)
    }
}

pub(super) fn add(s: &mut Terms, a: Term, n: u64) -> Term {
    let delta = s.bv_u64(n, 64);
    s.bvadd(a, delta)
}

pub(super) fn inside(s: &mut Terms, p: Term, start: Term, n: u64) -> Term {
    let off = s.bvsub(p, start);
    let len = s.bv_u64(n, 64);
    s.bvult(off, len)
}

pub(super) fn represented(s: &mut Terms, p: Term, rule: AddressRule) -> Term {
    let full = match rule {
        AddressRule::Flat64 => return s.tt(),
        AddressRule::GbaPhysical => {
            let high = s.extract(p, 63, 32);
            return equals_u64(s, high, 0);
        }
        AddressRule::X86Canonical48 => {
            let low = s.extract(p, 47, 0);
            s.sext(low, 16)
        }
        AddressRule::MipsSignExtended32 => {
            let low = s.extract(p, 31, 0);
            s.sext(low, 32)
        }
    };
    s.eq(full, p)
}

pub(super) fn gba_window(s: &mut Terms, start: Term, last: Term, kind: RegionKind) -> Term {
    let mut ok = s.ff();
    let mut allow = |lo, hi| {
        let lo = s.bv_u64(lo, 64);
        let hi = s.bv_u64(hi, 64);
        let a = s.bvule(lo, start);
        let b = s.bvule(last, hi);
        let hit = s.and2(a, b);
        ok = s.or2(ok, hit);
    };
    if kind == RegionKind::MmioWrite {
        allow(0x0400_0000, 0x0400_03ff);
    } else {
        allow(0x0200_0000, 0x0203_ffff);
        allow(0x0300_0000, 0x0300_7fff);
        if kind == RegionKind::ReadOnly {
            let mut first = 0x0800_0000;
            for gpio in [0x0800_00c4, 0x0a00_00c4, 0x0c00_00c4] {
                allow(first, gpio - 1);
                first = gpio + 6;
            }
            allow(first, 0x0cff_ffff);
        }
    }
    ok
}

impl Engine<'_> {
    /// A concrete coordinate goes through the same resolver used by replay. For
    /// symbolic bases prove the corresponding checked arithmetic at entry only.
    pub(super) fn resolve_span(&mut self, contract: &Contract, regs: &Registers, span: ByteSpan) -> Result<(Term, Term), String> {
        let span = contract.bound_span(span)?;
        let rule = contract.address_rule();
        let s = &mut self.s;
        let Base::EntryReg(reg) = span.base else {
            let base = contract.resolve(&BTreeMap::new(), span)?;
            return Ok((s.bv_u64(base, 64), s.tt()));
        };
        let raw = *regs.get(&reg).ok_or("missing entry base register")?;
        let w = s.width(raw);
        if w > 64 { return Err("wide address register".into()); }
        let base = if w == 32 && rule == AddressRule::MipsSignExtended32 {
            s.sext(raw, 32)
        } else { s.zext(raw, 64 - w) };
        let start = add(s, base, span.displacement as u64);
        if self.coordinates.origin == Some(base) { self.coordinates.offsets.insert(start, span.displacement as u64); }
        let end = add(s, start, span.len.get() - 1);
        let displacement_ok = if span.displacement < 0 { s.bvule(start, base) } else { s.bvule(base, start) };
        let nowrap = s.bvule(start, end);
        let mut valid = s.and2(displacement_ok, nowrap);
        for p in [base, start, end] {
            let ok = represented(s, p, rule);
            valid = s.and2(valid, ok);
        }
        if matches!(rule, AddressRule::X86Canonical48 | AddressRule::MipsSignExtended32) {
            let hi = s.extract(base, 63, 63);
            let last = s.extract(end, 63, 63);
            let first = s.extract(start, 63, 63);
            let same = s.eq(hi, last);
            let half = s.eq(hi, first);
            valid = s.and(&[valid, same, half]);
        }
        Ok((start, valid))
    }

    pub(super) fn init_memory(&mut self, registers: &Registers, domain: &mut Term, universal: bool) -> Result<Term, ExactError> {
        let c = self.contract;
        let ram = self.s.declare_array("entry_ram", 64, 8);
        self.entry_ram = Some(ram);
        if c.address_rule() == AddressRule::X86Canonical48 {
            let sp = c.machine.as_ref().and_then(|p| p.machine_body()).ok_or("missing machine SP")?.sp;
            let origin = *registers.get(&sp).ok_or("missing entry SP")?;
            self.coordinates.origin = Some(origin);
            self.coordinates.offsets.insert(origin, 0);
        }
        let tables = self.coordinates.origin.is_none() && !c.has_overlaps() && c.address_rule() != AddressRule::MipsSignExtended32;
        for (i, region) in c.regions.iter().enumerate() {
            self.spend(region.bytes.len())?;
            let (base, valid) = self.resolve_span(c, registers, region.span)?;
            let index = self.coordinates.index(&mut self.s, base);
            let s = &mut self.s;
            *domain = s.and2(*domain, valid);
            let len = region.span.len.get();
            if c.address_rule() == AddressRule::GbaPhysical {
                let last = add(s, base, len - 1);
                let mapped = gba_window(s, base, last, region.kind);
                *domain = s.and2(*domain, mapped);
            }
            let table = if tables && region.kind == RegionKind::ReadOnly && !(universal && large_table(region)) {
                let address = region.absolute_base()?;
                let values = s.add_rom(RomTable::new(address, region.bytes.iter().map(|b| b.value).collect::<Vec<_>>()));
                let overlay = region.bytes.iter().any(|b| b.free != 0).then(|| {
                    let masks = s.add_rom(RomTable::new(address, region.bytes.iter().map(|b| b.free).collect::<Vec<_>>()));
                    (masks, ram)
                });
                Some(s.rom_array(values, 64, overlay))
            } else {
                if region.kind != RegionKind::MmioWrite && !(universal && large_table(region)) {
                    for (j, b) in region.bytes.iter().enumerate().filter(|(_, b)| b.free != 255) {
                        let at = add(s, index, j as u64);
                        let byte = s.select(ram, at);
                        let mask = s.bv_u64(u64::from(!b.free), 8);
                        let fixed = s.bvand(byte, mask);
                        let holds = equals_u64(s, fixed, u64::from(b.value));
                        *domain = s.and2(*domain, holds);
                    }
                }
                None
            };
            for other in &self.windows {
                let incompatible = (other.kind == RegionKind::ReadOnly) != (region.kind == RegionKind::ReadOnly)
                    || other.kind == RegionKind::MmioWrite || region.kind == RegionKind::MmioWrite;
                if incompatible {
                    let a = inside(s, base, other.base, other.len);
                    let b = inside(s, other.base, base, len);
                    let overlap = s.or2(a, b);
                    if !is_false(s, overlap) { self.incompatible.push(overlap); }
                }
            }
            self.windows.push(Window { base, index, len, kind: region.kind, table });
            self.frozen.insert(region.span, base);
            debug_assert_eq!(i + 1, self.windows.len());
        }
        Ok(ram)
    }

    pub(super) fn address(&mut self, regs: &Registers, span: ByteSpan) -> Result<Term, String> {
        if let Some(&v) = self.frozen.get(&span) { return Ok(v); }
        // Validation proved this subspan is contained in an entry region in
        // the same coordinate, so its arithmetic is valid whenever that is.
        let (p, _) = self.resolve_span(self.contract, regs, span)?;
        self.frozen.insert(span, p);
        Ok(p)
    }

    pub(super) fn raw_word(&mut self, regs: &Registers, memory: Term, word: MemoryWord) -> Result<Term, String> {
        let at = self.address(regs, word.span)?;
        Ok(self.read(memory, at, word.span.len.get() as usize, word.endian))
    }

    pub(super) fn read(&mut self, ram: Term, p: Term, n: usize, endian: Endian) -> Term {
        let p = self.coordinates.index(&mut self.s, p);
        let mut out = self.cut_read(ram, p, n, endian);
        let s = &mut self.s;
        for window in &self.windows {
            if window.kind != RegionKind::ReadOnly { continue; }
            let backup = window.table.unwrap_or(self.entry_ram.expect("entry RAM"));
            if backup == ram { continue; }
            if window.table.is_none() {
                // Overlapping immutable windows can jointly cover an access.
                // Incompatible backing is separately proved disjoint.
                let hit = inside(s, p, window.index, window.len);
                let bytes = read_bytes(s, backup, p, n, endian);
                out = s.ite(hit, bytes, out);
                continue;
            }
            let Some(room) = window.len.checked_sub(n as u64) else { continue };
            let hit = inside(s, p, window.base, room + 1);
            if is_false(s, hit) { continue; }
            let bits = (64 - (window.len - 1).leading_zeros()).max(1);
            let offset = s.bvsub(p, window.base);
            let index = s.extract(offset, bits - 1, 0);
            let index = s.zext(index, 64 - bits);
            let at = s.bvadd(window.base, index);
            let bytes = read_bytes(s, backup, at, n, endian);
            out = s.ite(hit, bytes, out);
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn transfer(&mut self, memory: &mut Term, bus: Bus, access: Access, address: Term,
        write: Option<Term>, watched: bool, producer: bool) -> Result<Transfer, ExactError> {
        let len = usize::from(access.width.bits() / 8);
        if write.is_some() { self.telemetry.physical_store_bytes = self.telemetry.physical_store_bytes.saturating_add(len as u64); }
        self.spend((self.windows.len() + 8).saturating_mul(len))?;
        let s = &mut self.s;
        let none = s.ff();
        let mut result = Transfer { physical: none, valid: none, observed: none, read: None, touched: none, pending_hit: none };
        if bus.physical(0, access).is_err() { return Ok(result); }
        let rule = self.contract.address_rule();
        let w = s.width(address);
        let (cpu, fits) = if w > 64 {
            let high = s.extract(address, w - 1, 64);
            (s.extract(address, 63, 0), equals_u64(s, high, 0))
        } else if w == 32 && rule == AddressRule::MipsSignExtended32 {
            (s.sext(address, 32), s.tt())
        } else { (s.zext(address, 64 - w), s.tt()) };
        let aligned = s.aligned(cpu, u64::from(access.align));
        let representable = represented(s, cpu, rule);
        let p = if bus == Bus::Gba {
            let mask = s.bv_u64(!(len as u64 - 1), 64);
            s.bvand(cpu, mask)
        } else { cpu };
        result.physical = p;
        let last = add(s, p, len as u64 - 1);
        let room = s.bvule(p, last);
        result.valid = s.and(&[fits, aligned, representable, room]);
        if rule == AddressRule::X86Canonical48 && len > 1 {
            // A successful transfer cannot straddle the canonical hole.
            let end_ok = represented(s, last, rule);
            result.valid = s.and2(result.valid, end_ok);
        }
        let mut mmio = none;
        let index = self.coordinates.index(s, p);
        if producer && let Some(x) = self.pending_byte {
            result.pending_hit = inside(s, x, index, len as u64);
        }
        // Each adjacent pair must share a window. This is equivalent to
        // containment in one connected component of overlapping intervals;
        // merely adjacent windows never authorize a straddling transfer.
        for i in 0..len {
            let at = add(s, index, i as u64);
            let mut covered = none;
            let pair = u64::from(i + 1 < len);
            for window in &self.windows {
                let hit = inside(s, at, window.index, window.len);
                if matches!(window.kind, RegionKind::ObservedRam | RegionKind::MmioWrite) {
                    result.observed = s.or2(result.observed, hit);
                }
                if window.kind == RegionKind::MmioWrite { mmio = s.or2(mmio, hit); }
                if matches!((write.is_some(), window.kind), (true, RegionKind::ReadOnly) | (false, RegionKind::MmioWrite)) { continue; }
                let hit = if pair == 0 { hit } else { inside(s, at, window.index, window.len - pair) };
                covered = s.or2(covered, hit);
            }
            result.valid = s.and2(result.valid, covered);
            if producer && write.is_some() {
                for &slot in &self.protected {
                    let slot = self.coordinates.index(s, slot);
                    let overlap = inside(s, at, slot, 8);
                    let separate = s.not(overlap);
                    result.valid = s.and2(result.valid, separate);
                }
            }
        }
        if watched && let Some(watch) = &self.watch {
            for r in &watch.ranges {
                let first = s.bv_u64(r.start, 64);
                let end = s.bv_u64(r.end, 64);
                let above = s.bvule(first, last);
                let below = s.bvult(p, end);
                let hit = s.and2(above, below);
                result.touched = s.or2(result.touched, hit);
            }
        }
        if producer {
            let covered = self.covers(index, len, write.is_some());
            result.valid = self.s.and2(result.valid, covered);
        }
        let s = &mut self.s;
        if is_false(s, result.valid) { return Ok(result); }
        if let Some(value) = write {
            if s.bool_value(mmio) != Some(true) {
                let mut next = *memory;
                for i in 0..len {
                    let shift = byte_shift(access.endian, len, i);
                    let byte = s.extract(value, shift + 7, shift);
                    let at = add(s, index, i as u64);
                    next = s.store(next, at, byte);
                    self.telemetry.array_stores += 1;
                }
                *memory = s.ite(mmio, *memory, next);
            }
        } else {
            result.read = Some(self.read(*memory, p, len, access.endian));
        }
        Ok(result)
    }
}
