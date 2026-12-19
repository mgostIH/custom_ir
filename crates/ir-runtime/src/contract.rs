use std::{collections::BTreeMap, fmt, str::FromStr};

use arch_common::{
    BinaryFormat, ByteSpan, CoordError, ImagePlacement, Isa, MappedAddress, RuntimeVa, Rva, StaticVa,
    TargetProfile,
};
use ir_core::{ast::{Bits, ContextId, RegId, Width}, provenance::Address};

use crate::RuntimeError;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Arch { X86_64, Gba, MipsO32 }

/// Aggregate x86 status word. The IR also exposes individual flag registers.
pub const X86_RFLAGS: RegId = RegId(u16::MAX);

pub const X86_FLAGS: [(RegId, u32); 7] = [(arch_x86::CF, 0), (arch_x86::PF, 2), (arch_x86::AF, 4), (arch_x86::ZF, 6), (arch_x86::SF, 7), (arch_x86::DF, 10), (arch_x86::OF, 11)];

impl Arch {
    pub const fn isa(self) -> &'static str { self.isa_kind().as_str() }

    pub const fn isa_kind(self) -> Isa {
        match self { Self::X86_64 => Isa::X86_64, Self::Gba => Isa::Gba, Self::MipsO32 => Isa::MipsO32 }
    }

    pub const fn profile(self, format: BinaryFormat) -> Option<TargetProfile> {
        TargetProfile::for_format(self.isa_kind(), format)
    }

    pub const fn register_pointer_bits(self) -> Width {
        match self { Self::X86_64 | Self::MipsO32 => Width::B64, Self::Gba => Width::B32 }
    }

    pub const fn stored_pointer_bytes(self) -> u16 {
        match self { Self::X86_64 => 8, Self::Gba | Self::MipsO32 => 4 }
    }

    pub(crate) fn validate_position(self, coord: Coord, regs: &BTreeMap<RegId, Bits>, placement: Option<&Placement>) -> Result<(), RuntimeError> {
        if self == Self::Gba && (coord.context > 1 || regs.get(&arch_gba::T).is_some_and(|t| t.low_u64() != u64::from(coord.context))) {
            return Err(RuntimeError::InconsistentPosition(coord));
        }
        if let Some(placement) = placement
            && let Some(pc) = regs.get(&self.pc_register())
            && placement.to_runtime(StaticVa(coord.addr)) != Some(RuntimeVa(pc.low_u64()))
        {
            return Err(RuntimeError::InconsistentPosition(coord));
        }
        Ok(())
    }

    pub fn lifter(self) -> &'static dyn arch_common::Lifter {
        match self { Self::X86_64 => &arch_x86::X86, Self::Gba => &arch_gba::Gba, Self::MipsO32 => &arch_mips::Vr4300 }
    }

    pub fn register_name(self, reg: RegId) -> Option<&'static str> {
        if self == Self::X86_64 && reg == X86_RFLAGS { Some("rflags") } else { self.lifter().register(reg).map(|r| r.name) }
    }

    pub(crate) fn pc_register(self) -> RegId {
        match self { Self::X86_64 => arch_x86::RIP, Self::Gba => arch_gba::PC, Self::MipsO32 => arch_mips::PC }
    }

    pub(crate) fn register_width(self, reg: RegId) -> Option<Width> {
        if self == Self::X86_64 && reg == X86_RFLAGS { Some(Width::B64) } else { self.lifter().register(reg).map(|r| r.width) }
    }

    pub(crate) fn is_gpr(self, reg: RegId) -> bool {
        reg.0 < match self { Self::X86_64 | Self::Gba => 16, Self::MipsO32 => 32 }
    }

    pub(crate) fn validate_reg(self, reg: RegId, value: &Bits) -> Result<(), RuntimeError> {
        let expected = self.register_width(reg).ok_or(RuntimeError::UnknownRegister(reg))?;
        let actual = value.width();
        if expected != actual { return Err(RuntimeError::RegisterWidth { reg, expected, actual }); }
        Ok(())
    }

    pub(crate) fn validate_regs(self, regs: &BTreeMap<RegId, Bits>) -> Result<(), RuntimeError> {
        for (&reg, value) in regs { self.validate_reg(reg, value)?; }
        if self == Self::X86_64 && let Some(flags) = regs.get(&X86_RFLAGS) {
            for &(reg, bit) in &X86_FLAGS {
                if regs.get(&reg).is_some_and(|value| value.low_u64() != (flags.low_u64() >> bit & 1)) {
                    return Err(RuntimeError::ContradictoryFlags(reg));
                }
            }
        }
        Ok(())
    }

    /// Normalize an architectural return token, before comparing it with the
    /// taken transfer. GBA uses bit zero as an instruction-set tag.
    pub(crate) fn return_address(self, context: u32, addr: u64) -> Address {
        match self {
            Self::Gba => {
                let thumb = addr & 1 != 0;
                Address { context: ContextId(u32::from(thumb)), pc: addr & if thumb { !1 } else { !3 } }
            }
            Self::MipsO32 => Address { context: ContextId(context), pc: if addr <= u64::from(u32::MAX) { i64::from(addr as i32) as u64 } else { addr } },
            Self::X86_64 => Address { context: ContextId(context), pc: addr },
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ImageDigest(pub [u8; 20]);

/// Maximum retained loaded-object descriptors per session or recording.
pub const MAX_LOADED_OBJECTS: usize = 4096;

/// Adapter-assigned identifier for a runtime-loaded executable object.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ObjectId(pub u32);

/// Full 64-bit byte offset relative to a loaded object's runtime base.
/// Distinct from `arch_common::coord::Rva(u32)` so 64-bit offsets never truncate.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ObjectOffset(pub u64);

/// Descriptor for a dynamically loaded object (e.g., shared library or late `dlopen`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoadedObject {
    pub id: ObjectId,
    pub digest: ImageDigest,
    pub runtime_base: u64,
    pub spans: Vec<AddrSpan>,
    pub name: Option<String>,
}

impl LoadedObject {
    pub fn validate(&self) -> Result<(), RuntimeError> {
        if self.spans.is_empty() {
            return Err(RuntimeError::InvalidSpan(AddrSpan { start: self.runtime_base, len: 0 }));
        }
        for &span in &self.spans {
            span.validate()?;
            if span.start < self.runtime_base {
                return Err(RuntimeError::InvalidSpan(span));
            }
        }
        Ok(())
    }

    pub fn offset_of(&self, addr: u64) -> Option<ObjectOffset> {
        if self.spans.iter().any(|span| span.contains(addr)) {
            addr.checked_sub(self.runtime_base).map(ObjectOffset)
        } else {
            None
        }
    }
}

fn spans_overlap(a: AddrSpan, b: AddrSpan) -> bool {
    let a_end = a.start.saturating_add(a.len);
    let b_end = b.start.saturating_add(b.len);
    a.start < b_end && b.start < a_end
}

/// Validate a loaded-object table: bounded count, valid geometry, unique IDs,
/// and no overlapping spans across distinct objects.
pub fn validate_loaded_objects(objects: &[LoadedObject]) -> Result<(), RuntimeError> {
    if objects.len() > MAX_LOADED_OBJECTS {
        return Err(RuntimeError::EventQueueFull);
    }
    let mut table = Vec::with_capacity(objects.len());
    for object in objects {
        let _ = insert_loaded_object(&mut table, object.clone())?;
    }
    Ok(())
}

/// Insert a loaded-object descriptor into a session or comparison table.
/// Exact duplicate descriptors are ignored; monotonic span expansion for the
/// same `(id, digest, runtime_base, name)` updates the entry when it does not
/// overlap any other object. Conflicting IDs or overlaps are rejected.
pub fn insert_loaded_object(table: &mut Vec<LoadedObject>, object: LoadedObject) -> Result<bool, RuntimeError> {
    object.validate()?;
    if let Some(pos) = table.iter().position(|existing| existing.id == object.id) {
        let existing = &table[pos];
        if existing == &object {
            return Ok(false);
        }
        let same_identity = existing.digest == object.digest
            && existing.runtime_base == object.runtime_base
            && existing.name == object.name;
        let covers_existing = existing.spans.iter().all(|&old| {
            let old_end = old.start.saturating_add(old.len);
            object.spans.iter().any(|&new| new.start <= old.start && old_end <= new.start.saturating_add(new.len))
        });
        let overlaps_other = table.iter().enumerate().any(|(i, other)| {
            i != pos && other.spans.iter().any(|&a| object.spans.iter().any(|&b| spans_overlap(a, b)))
        });
        if same_identity && covers_existing && !overlaps_other {
            table[pos] = object;
            return Ok(true);
        }
        return Err(RuntimeError::InvalidSpan(object.spans[0]));
    }
    if table.len() >= MAX_LOADED_OBJECTS {
        return Err(RuntimeError::EventQueueFull);
    }
    if table.iter().any(|existing| {
        existing.spans.iter().any(|&a| object.spans.iter().any(|&b| spans_overlap(a, b)))
    }) {
        return Err(RuntimeError::InvalidSpan(object.spans[0]));
    }
    table.push(object);
    Ok(true)
}

/// Resolve a runtime virtual address against an active loaded-object table.
pub fn resolve_loaded_object(objects: &[LoadedObject], addr: u64) -> Option<(&LoadedObject, ObjectOffset)> {
    objects.iter().rev().find_map(|object| object.offset_of(addr).map(|offset| (object, offset)))
}

impl FromStr for ImageDigest {
    type Err = RuntimeError;

    fn from_str(hex: &str) -> Result<Self, Self::Err> {
        let mut bytes = [0; 20];
        if hex.len() != 40 { return Err(RuntimeError::InvalidDigest); }
        let digit = |b| match b {
            b'0'..=b'9' => Ok(b - b'0'),
            b'a'..=b'f' => Ok(b - b'a' + 10),
            b'A'..=b'F' => Ok(b - b'A' + 10),
            _ => Err(RuntimeError::InvalidDigest),
        };
        for (byte, &[hi, lo]) in bytes.iter_mut().zip(hex.as_bytes().as_chunks::<2>().0) {
            *byte = digit(hi)? << 4 | digit(lo)?;
        }
        Ok(Self(bytes))
    }
}

impl fmt::Display for ImageDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for b in self.0 { write!(f, "{b:02x}")?; }
        Ok(())
    }
}

/// A nonempty half-open interval when validated. It must have a representable exclusive end.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct AddrSpan { pub start: u64, pub len: u64 }

impl AddrSpan {
    pub fn new(start: u64, len: u64) -> Result<Self, RuntimeError> {
        let span = Self { start, len };
        span.validate()?;
        Ok(span)
    }

    pub const fn end(self) -> Option<u64> { self.start.checked_add(self.len) }

    pub fn validate(self) -> Result<(), RuntimeError> {
        if self.len == 0 || self.end().is_none() { Err(RuntimeError::InvalidSpan(self)) } else { Ok(()) }
    }

    pub fn contains(self, addr: u64) -> bool {
        self.start <= addr && self.end().is_some_and(|end| addr < end)
    }

    pub fn overlaps(self, other: Self) -> bool {
        self.len != 0 && other.len != 0 && self.end().zip(other.end())
            .is_some_and(|(a, b)| other.start < a && self.start < b)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Placement {
    pub static_base: u64,
    pub runtime_base: u64,
    /// Mapped image intervals in runtime address space (not process stack or heap).
    pub mapping_spans: Vec<AddrSpan>,
}

impl Placement {
    pub const fn static_to_rva(&self, addr: u64) -> Option<u64> { addr.checked_sub(self.static_base) }
    pub const fn rva_to_static(&self, rva: u64) -> Option<u64> { self.static_base.checked_add(rva) }
    pub const fn runtime_to_rva(&self, addr: u64) -> Option<u64> { addr.checked_sub(self.runtime_base) }
    pub const fn rva_to_runtime(&self, rva: u64) -> Option<u64> { self.runtime_base.checked_add(rva) }
    pub fn static_to_runtime(&self, addr: u64) -> Option<u64> { self.rva_to_runtime(self.static_to_rva(addr)?) }
    pub fn runtime_to_static(&self, addr: u64) -> Option<u64> { self.rva_to_static(self.runtime_to_rva(addr)?) }
    pub fn contains_runtime_addr(&self, addr: u64) -> bool { self.mapping_spans.iter().any(|span| span.contains(addr)) }

    pub fn to_runtime(&self, addr: StaticVa) -> Option<RuntimeVa> {
        self.static_to_runtime(addr.get()).map(RuntimeVa)
    }

    pub fn to_static(&self, addr: RuntimeVa) -> Option<StaticVa> {
        self.runtime_to_static(addr.get()).map(StaticVa)
    }

    pub fn static_to_rva_coord(&self, addr: StaticVa) -> Option<Rva> {
        Rva::try_from_u64(self.static_to_rva(addr.get())?)
    }

    pub fn rva_to_static_coord(&self, rva: Rva) -> Option<StaticVa> {
        self.rva_to_static(u64::from(rva.get())).map(StaticVa)
    }

    /// Require every span covering `addr` to have representable ends in both spaces.
    pub fn classify(&self, addr: RuntimeVa) -> MappedAddress {
        let mut covered = false;
        for &span in &self.mapping_spans {
            // Test coverage without computing the potentially overflowing exclusive end.
            if addr.get().checked_sub(span.start).is_some_and(|offset| offset < span.len) {
                if self.checked_mapping_span(span).is_err() { return MappedAddress::Unmapped(addr); }
                covered = true;
            }
        }
        if covered {
            self.to_static(addr).map_or(MappedAddress::Unmapped(addr), MappedAddress::Static)
        } else if self.mapping_spans.is_empty() {
            MappedAddress::Unmapped(addr)
        } else {
            MappedAddress::External(addr)
        }
    }

    pub fn to_image_placement(&self) -> Result<ImagePlacement, CoordError> {
        let spans = self.mapping_spans.iter().map(|&span| self.checked_mapping_span(span))
            .collect::<Result<_, _>>()?;
        Ok(ImagePlacement::new(StaticVa(self.static_base), RuntimeVa(self.runtime_base), spans))
    }

    /// Empty mapping metadata supplies no membership evidence. An execution
    /// backend can separately establish module membership with its code loader.
    pub fn target(&self, address: Address) -> TargetAddr {
        if self.contains_runtime_addr(address.pc) && let Some(addr) = self.runtime_to_static(address.pc) {
            TargetAddr::Module(Coord { context: address.context.0, addr })
        } else {
            TargetAddr::External { context: address.context.0, addr: address.pc }
        }
    }

    pub(crate) fn missing_mapping(&self, span: AddrSpan) -> Option<AddrSpan> {
        if self.mapping_spans.is_empty() { return None; }
        self.fragments(span, false).find_map(|(part, mapped)| (!mapped).then_some(part))
    }

    /// Partition a valid span at image mapping boundaries without a hull or a
    /// relocation guess. Fragments stay in their input address space.
    pub(crate) fn fragments(&self, span: AddrSpan, static_space: bool) -> impl Iterator<Item = (AddrSpan, bool)> {
        let end = span.end().unwrap_or(span.start);
        let mut start = span.start;
        std::iter::from_fn(move || {
            if start >= end { return None; }
            let mappings = || self.mapping_spans.iter().filter_map(|mapping| {
                let base = if static_space { self.runtime_to_static(mapping.start)? } else { mapping.start };
                Some((base, base.checked_add(mapping.len)?))
            });
            let mut covered = start;
            // Do not distinguish adjoining or overlapping mappings from a
            // single continuous image interval in normalized comparisons.
            while covered < end {
                let Some(next) = mappings().filter_map(|(base, limit)| (base <= covered && limit > covered).then_some(limit)).max() else { break; };
                covered = next;
            }
            let module = covered > start;
            let next = if module { covered.min(end) } else {
                mappings().map(|(base, _)| base).filter(|&base| base > start).min().unwrap_or(end).min(end)
            };
            let fragment = AddrSpan { start, len: next - start };
            start = next;
            Some((fragment, module))
        })
    }

    pub(crate) fn module_rva(&self, addr: u64) -> Option<u64> {
        let runtime = self.static_to_runtime(addr)?;
        (self.mapping_spans.is_empty() || self.contains_runtime_addr(runtime)).then_some(self.static_to_rva(addr)?)
    }

    pub fn validate(&self) -> Result<(), RuntimeError> {
        for &span in &self.mapping_spans {
            self.checked_mapping_span(span).map_err(|_| RuntimeError::InvalidSpan(span))?;
        }
        Ok(())
    }

    fn checked_mapping_span(&self, span: AddrSpan) -> Result<ByteSpan<RuntimeVa>, CoordError> {
        let span = ByteSpan::new(RuntimeVa(span.start), span.len)?;
        self.to_static(span.start()).and_then(|addr| addr.get().checked_add(span.len()))
            .ok_or(CoordError::SpanOverflow)?;
        Ok(span)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImageContract { pub arch: Arch, pub sha1: ImageDigest, pub placement: Placement }

impl ImageContract {
    pub fn verify_identity(&self, expected: &Self) -> Result<(), RuntimeError> {
        if self.arch != expected.arch {
            return Err(RuntimeError::ArchitectureMismatch { expected: expected.arch, actual: self.arch });
        }
        if self.sha1 != expected.sha1 {
            return Err(RuntimeError::DigestMismatch { expected: expected.sha1, actual: self.sha1 });
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Coord { pub context: u32, pub addr: u64 }

/// A taken destination is canonical only with mapping or loader evidence.
/// External values keep their runtime address and execution context.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum TargetAddr { Module(Coord), External { context: u32, addr: u64 } }

impl From<Coord> for TargetAddr {
    fn from(coord: Coord) -> Self { Self::Module(coord) }
}

impl From<ir_index::Pc> for Coord {
    fn from(ir_index::Pc(context, addr): ir_index::Pc) -> Self { Self { context, addr } }
}
impl From<Coord> for ir_index::Pc {
    fn from(coord: Coord) -> Self { Self(coord.context, coord.addr) }
}
impl From<Address> for Coord {
    fn from(address: Address) -> Self { Self { context: address.context.0, addr: address.pc } }
}
impl From<Coord> for Address {
    fn from(coord: Coord) -> Self { Self { context: ContextId(coord.context), pc: coord.addr } }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn digest_is_exact_and_hex_is_normalized() {
        let digest: ImageDigest = "ABCDEF0100000000000000000000000000000000".parse().expect("SHA-1");
        assert_eq!(digest.0[..5], [0xab, 0xcd, 0xef, 1, 0]);
        assert_eq!(digest.to_string(), "abcdef0100000000000000000000000000000000");
        assert!("g000000000000000000000000000000000000000".parse::<ImageDigest>().is_err());
        assert!("00".parse::<ImageDigest>().is_err());
    }

    #[test]
    fn relocation_is_checked_and_mapping_is_half_open() {
        let p = Placement { static_base: 0x5555_5555_4000, runtime_base: 0x5600_0000_0000,
            mapping_spans: vec![AddrSpan::new(0x5600_0000_0010, 0x10).expect("span")] };
        assert_eq!(p.static_to_runtime(0x5555_5555_4010), Some(0x5600_0000_0010));
        assert_eq!(p.runtime_to_static(0x5600_0000_001f), Some(0x5555_5555_401f));
        assert_eq!(p.static_to_runtime(p.static_base - 1), None);
        assert_eq!(p.rva_to_runtime(u64::MAX), None);
        assert!(p.contains_runtime_addr(0x5600_0000_001f));
        assert!(!p.contains_runtime_addr(0x5600_0000_0020));
        assert!(AddrSpan::new(u64::MAX, 1).is_err());
        assert!(AddrSpan::new(8, 0).is_err());
    }

    #[test]
    fn typed_placement_preserves_relocation_and_legacy_target_classification() {
        let large_rva = u64::from(u32::MAX) + 1;
        let p = Placement { static_base: 0x8000, runtime_base: 0x4000,
            mapping_spans: vec![AddrSpan::new(0x4010, 0x10).expect("span"),
                AddrSpan::new(0x4000 + large_rva, 1).expect("span")] };
        p.validate().expect("valid legacy placement");
        let image = p.to_image_placement().expect("valid placement");
        for (addr, expected) in [(0x3fff, MappedAddress::External(RuntimeVa(0x3fff))),
            (0x4010, MappedAddress::Static(StaticVa(0x8010))),
            (0x401f, MappedAddress::Static(StaticVa(0x801f))),
            (0x4020, MappedAddress::External(RuntimeVa(0x4020))),
            (0x4000 + large_rva, MappedAddress::Static(StaticVa(0x8000 + large_rva)))] {
            let runtime = RuntimeVa(addr);
            let translated = p.runtime_to_static(addr).map(StaticVa);
            assert_eq!(p.to_static(runtime), translated);
            assert_eq!(image.to_static(runtime), translated);
            assert_eq!(p.classify(runtime), expected);
            assert_eq!(image.classify(runtime), expected);
            let context = ContextId(1);
            let legacy = match expected {
                MappedAddress::Static(pc) => TargetAddr::Module(Coord { context: context.0, addr: pc.get() }),
                MappedAddress::External(pc) | MappedAddress::Unmapped(pc) => {
                    TargetAddr::External { context: context.0, addr: pc.get() }
                }
            };
            assert_eq!(p.target(Address { context, pc: addr }), legacy);
        }
        for addr in [0x7fff, 0x8010, 0x8000 + large_rva] {
            let pc = StaticVa(addr);
            let translated = p.static_to_runtime(addr).map(RuntimeVa);
            assert_eq!(p.to_runtime(pc), translated);
            assert_eq!(image.to_runtime(pc), translated);
        }
        assert_eq!(p.static_to_rva_coord(StaticVa(0x8010)), Some(Rva(0x10)));
        assert_eq!(p.rva_to_static_coord(Rva(0x10)), Some(StaticVa(0x8010)));
        assert_eq!(p.static_to_rva(0x8000 + large_rva), Some(large_rva));
        assert_eq!(p.static_to_rva_coord(StaticVa(0x8000 + large_rva)), None);
    }

    #[test]
    fn typed_placement_reports_absent_or_invalid_mapping_evidence() {
        let base = Placement { static_base: u64::MAX - 1, runtime_base: 0x4000, mapping_spans: vec![] };
        assert_eq!(base.classify(RuntimeVa(0x4000)), MappedAddress::Unmapped(RuntimeVa(0x4000)));
        assert_eq!(base.target(Address { context: ContextId(0), pc: 0x4000 }),
            TargetAddr::External { context: 0, addr: 0x4000 });
        for (span, error, expected) in [
            (AddrSpan { start: 0x4000, len: 0 }, CoordError::EmptySpan, MappedAddress::External(RuntimeVa(0x4000))),
            (AddrSpan { start: u64::MAX, len: 1 }, CoordError::SpanOverflow, MappedAddress::Unmapped(RuntimeVa(u64::MAX))),
            (AddrSpan { start: 0x3fff, len: 1 }, CoordError::SpanOverflow, MappedAddress::Unmapped(RuntimeVa(0x3fff))),
            (AddrSpan { start: 0x4000, len: 2 }, CoordError::SpanOverflow, MappedAddress::Unmapped(RuntimeVa(0x4000))),
            (AddrSpan { start: 0x4002, len: 1 }, CoordError::SpanOverflow, MappedAddress::Unmapped(RuntimeVa(0x4002))),
        ] {
            let p = Placement { mapping_spans: vec![span], ..base.clone() };
            assert!(matches!(p.validate(), Err(RuntimeError::InvalidSpan(bad)) if bad == span));
            assert_eq!(p.to_image_placement(), Err(error));
            assert_eq!(p.classify(RuntimeVa(span.start)), expected);
        }

        // A valid covering span must not hide an invalid overlapping one.
        let overlap = Placement { mapping_spans: vec![
            AddrSpan::new(0x4000, 1).expect("valid span"),
            AddrSpan::new(0x4000, 2).expect("runtime span with overflowing static end"),
        ], ..base };
        assert_eq!(overlap.classify(RuntimeVa(0x4000)), MappedAddress::Unmapped(RuntimeVa(0x4000)));
        assert_eq!(overlap.target(Address { context: ContextId(0), pc: 0x4000 }),
            TargetAddr::Module(Coord { context: 0, addr: u64::MAX - 1 }));
        assert_eq!(overlap.classify(RuntimeVa(0x4002)), MappedAddress::External(RuntimeVa(0x4002)));
    }

    #[test]
    fn profiles_match_lifter_code_pointer_rules() {
        for (arch, format, abi) in [
            (Arch::X86_64, BinaryFormat::Elf, &arch_x86::SYSV),
            (Arch::X86_64, BinaryFormat::Pe, &arch_x86::WIN64),
            (Arch::Gba, BinaryFormat::GbaRom, &arch_gba::AAPCS),
            (Arch::MipsO32, BinaryFormat::N64, &arch_mips::O32),
        ] {
            let profile = arch.profile(format).expect("supported target");
            assert_eq!(profile.register_pointer_width(), arch.register_pointer_bits());
            assert_eq!(profile.stored_pointer_bytes(), arch.stored_pointer_bytes());
            for pc in [0, 1, 2, 3, 4, 0x7fff_fffc, 0x8000_0000, 0xffff_ffff, 0x1_0000_0000,
                0x0000_7fff_ffff_ffff, 0x0000_8000_0000_0000, 0xffff_7fff_ffff_ffff,
                0xffff_8000_0000_0000, 0xffff_ffff_8000_0000, u64::MAX] {
                assert_eq!(profile.decode_code_pointer(pc).ok().map(|(context, pc)| Address { context, pc }),
                    abi.code_pointer.decode(pc), "{profile:?} {pc:#x}");
            }
        }
        assert_eq!(Arch::Gba.profile(BinaryFormat::Pe), None);
    }

    #[test]
    fn execution_and_return_tokens_are_not_abi_code_pointers() {
        let gba = TargetProfile::gba_rom();
        // BX LR clears bits 0 and 1 when returning to ARM; an ABI pointer
        // with that untagged value is misaligned and must be rejected.
        let token = 0x0800_0002;
        assert_eq!(arch_gba::AAPCS.code_pointer.decode(token), None);
        assert!(matches!(gba.decode_code_pointer(token), Err(CoordError::MisalignedPc { .. })));
        let arm = Arch::Gba.return_address(arch_gba::THUMB.0, token);
        assert_eq!(arm, Address { context: arch_gba::ARM, pc: 0x0800_0000 });
        assert_eq!(gba.canonicalize_pc(arm.context, arm.pc), Ok((arm.context, arm.pc)));

        let mips = TargetProfile::mips_o32_n64();
        let fr1 = arch_mips::MIPS_FR1;
        let pc = 0x1_8000_0000;
        let entry = Address { context: fr1, pc };
        let nop = arch_common::Window { address: entry, bytes: &[0; 4] };
        let lifted = Arch::MipsO32.lifter().lift(nop).expect("FR1 instruction at a wide PC");
        let lifted_entry = lifted.provenance.values().flat_map(|bundle| bundle.iter())
            .map(|source| source.address).next();
        assert_eq!(lifted_entry, Some(entry));
        assert_eq!(mips.canonicalize_pc(fr1, pc), Ok((fr1, pc)));
        assert_eq!(Arch::MipsO32.return_address(fr1.0, pc), entry);
        assert!(matches!(mips.decode_code_pointer(pc), Err(CoordError::NonCanonicalAddress { .. })));

        let word = 0x8000_0000;
        let ret = Arch::MipsO32.return_address(fr1.0, word);
        assert_eq!(ret, Address { context: fr1, pc: 0xffff_ffff_8000_0000 });
        assert_eq!(mips.decode_code_pointer(word), Ok((arch_mips::MIPS, ret.pc)));
    }
}
