use std::{collections::BTreeMap, fmt, str::FromStr};

use ir_core::{ast::{Bits, ContextId, RegId, Width}, provenance::Address};

use crate::RuntimeError;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Arch { X86_64, Gba, MipsO32 }

/// Aggregate x86 status word. The IR also exposes individual flag registers.
pub const X86_RFLAGS: RegId = RegId(u16::MAX);

pub(crate) const X86_FLAGS: [(RegId, u32); 7] = [(arch_x86::CF, 0), (arch_x86::PF, 2), (arch_x86::AF, 4), (arch_x86::ZF, 6), (arch_x86::SF, 7), (arch_x86::DF, 10), (arch_x86::OF, 11)];

impl Arch {
    pub const fn isa(self) -> &'static str {
        match self { Self::X86_64 => "x86", Self::Gba => "gba", Self::MipsO32 => "mips" }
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
            && placement.static_to_runtime(coord.addr) != Some(pc.low_u64())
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
            span.validate()?;
            if self.runtime_to_static(span.start).and_then(|start| start.checked_add(span.len)).is_none() {
                return Err(RuntimeError::InvalidSpan(span));
            }
        }
        Ok(())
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
}
