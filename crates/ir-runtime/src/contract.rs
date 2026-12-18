use std::{fmt, str::FromStr};

use ir_core::{ast::{ContextId, RegId, Width}, provenance::Address};

use crate::RuntimeError;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Arch { X86_64, Gba, MipsO32 }

/// Aggregate x86 status word. The IR also exposes individual flag registers.
pub const X86_RFLAGS: RegId = RegId(u16::MAX);

impl Arch {
    pub const fn isa(self) -> &'static str {
        match self { Self::X86_64 => "x86", Self::Gba => "gba", Self::MipsO32 => "mips" }
    }

    pub const fn pointer_width(self) -> Width {
        match self { Self::X86_64 => Width::B64, Self::Gba | Self::MipsO32 => Width::B32 }
    }

    pub fn lifter(self) -> &'static dyn arch_common::Lifter {
        match self { Self::X86_64 => &arch_x86::X86, Self::Gba => &arch_gba::Gba, Self::MipsO32 => &arch_mips::Vr4300 }
    }

    pub fn register_name(self, reg: RegId) -> Option<&'static str> {
        if self == Self::X86_64 && reg == X86_RFLAGS { Some("rflags") } else { self.lifter().register(reg).map(|r| r.name) }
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

    pub fn validate(&self) -> Result<(), RuntimeError> {
        for &span in &self.mapping_spans {
            span.validate()?;
            if self.runtime_to_static(span.start).is_none() || self.runtime_to_static(span.start + (span.len - 1)).is_none() {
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
