//! Checked addresses: a `StaticVa` cannot be passed as a `RuntimeVa` or `FileOffset`.

use std::fmt;

use ir_core::{ast::ContextId, provenance::Address};

use crate::target::{Isa, TargetProfile};

mod sealed {
    pub trait Sealed {}
}

/// A coordinate's raw representation, not a conversion between address spaces.
pub trait AddressSpace: sealed::Sealed + Copy + Ord {
    fn raw(self) -> u64;
    fn from_raw(raw: u64) -> Option<Self>;
}

/// A virtual address space that can represent a full-width instruction address.
pub trait VirtualAddress: AddressSpace + From<u64> {}

macro_rules! coordinate {
    ($name:ident, $raw:ty, $narrow:expr) => {
        #[repr(transparent)]
        #[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
        pub struct $name(pub $raw);

        impl $name {
            pub const fn new(raw: $raw) -> Self { Self(raw) }
            pub const fn get(self) -> $raw { self.0 }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{:#x}", self.0)
            }
        }

        impl sealed::Sealed for $name {}
        impl AddressSpace for $name {
            fn raw(self) -> u64 { self.0.into() }
            fn from_raw(raw: u64) -> Option<Self> { ($narrow)(raw).map(Self) }
        }
    };
}

coordinate!(StaticVa, u64, Some);
coordinate!(RuntimeVa, u64, Some);
coordinate!(LinkVa, u64, Some);
coordinate!(Rva, u32, |raw| u32::try_from(raw).ok());
coordinate!(FileOffset, u64, Some);

macro_rules! virtual_address {
    ($($name:ident),+ $(,)?) => {$(
        impl From<u64> for $name {
            fn from(raw: u64) -> Self { Self(raw) }
        }
        impl VirtualAddress for $name {}
    )+};
}

virtual_address!(StaticVa, RuntimeVa, LinkVa);

impl Rva {
    pub fn try_from_u64(raw: u64) -> Option<Self> { Self::from_raw(raw) }
}

/// A nonempty half-open interval with a representable exclusive end.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ByteSpan<A> {
    start: A,
    len: u64,
}

#[allow(clippy::len_without_is_empty, reason = "ByteSpan is nonempty by construction")]
impl<A: AddressSpace> ByteSpan<A> {
    pub fn new(start: A, len: u64) -> Result<Self, CoordError> {
        if len == 0 { return Err(CoordError::EmptySpan); }
        start.raw().checked_add(len).and_then(A::from_raw).ok_or(CoordError::SpanOverflow)?;
        Ok(Self { start, len })
    }

    pub const fn start(self) -> A { self.start }
    pub const fn len(self) -> u64 { self.len }
    pub fn end_raw(self) -> u64 { self.start.raw() + self.len }
    pub fn contains(self, addr: A) -> bool { self.start <= addr && addr.raw() < self.end_raw() }
    pub fn overlaps(self, other: Self) -> bool {
        self.start.raw() < other.end_raw() && other.start.raw() < self.end_raw()
    }
}

impl ByteSpan<FileOffset> {
    /// A file span never indexes guest memory, and must fit the host slice.
    pub fn slice(self, file: &[u8]) -> Option<&[u8]> {
        let start = usize::try_from(self.start.get()).ok()?;
        let end = usize::try_from(self.end_raw()).ok()?;
        file.get(start..end)
    }
}

/// An instruction address in a virtual address space. Relocate an RVA or map
/// a file offset to a virtual address before constructing it.
///
/// ```compile_fail
/// use arch_common::{CodeAddress, Rva, TargetProfile};
/// let _ = CodeAddress::canonical_from_pointer(TargetProfile::x86_64_elf(), Rva::new(0x1000));
/// ```
/// ```compile_fail
/// use arch_common::{CodeAddress, FileOffset, TargetProfile};
/// let _ = CodeAddress::canonical_from_pointer(TargetProfile::x86_64_elf(), FileOffset::new(0x1000));
/// ```
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct CodeAddress<A: VirtualAddress> {
    addr: A,
    context: ContextId,
}

impl<A: VirtualAddress> CodeAddress<A> {
    pub fn canonical(profile: TargetProfile, addr: A, context: ContextId) -> Result<Self, CoordError> {
        let (context, pc) = profile.canonicalize_pc(context, addr.raw())?;
        Ok(Self { addr: A::from(pc), context })
    }

    /// Decode an ABI pointer in the same address space, including GBA's Thumb tag.
    pub fn canonical_from_pointer(profile: TargetProfile, pointer: A) -> Result<Self, CoordError> {
        let (context, pc) = profile.decode_code_pointer(pointer.raw())?;
        Ok(Self { addr: A::from(pc), context })
    }

    pub const fn addr(self) -> A { self.addr }
    pub const fn context(self) -> ContextId { self.context }
    pub fn to_address(self) -> Address { Address { context: self.context, pc: self.addr.raw() } }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MappedAddress {
    Static(StaticVa),
    External(RuntimeVa),
    Unmapped(RuntimeVa),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImagePlacement {
    static_base: StaticVa,
    runtime_base: RuntimeVa,
    spans: Vec<ByteSpan<RuntimeVa>>,
}

impl ImagePlacement {
    pub fn new(static_base: StaticVa, runtime_base: RuntimeVa, spans: Vec<ByteSpan<RuntimeVa>>) -> Self {
        Self { static_base, runtime_base, spans }
    }

    /// Relocation preserves the full offset from the image base, even above `u32::MAX`.
    pub fn to_runtime(&self, addr: StaticVa) -> Option<RuntimeVa> {
        self.runtime_base.0.checked_add(addr.0.checked_sub(self.static_base.0)?).map(RuntimeVa)
    }

    pub fn to_static(&self, addr: RuntimeVa) -> Option<StaticVa> {
        self.static_base.0.checked_add(addr.0.checked_sub(self.runtime_base.0)?).map(StaticVa)
    }

    pub fn static_to_rva(&self, addr: StaticVa) -> Option<Rva> {
        Rva::try_from_u64(addr.0.checked_sub(self.static_base.0)?)
    }

    pub fn rva_to_static(&self, rva: Rva) -> Option<StaticVa> {
        self.static_base.0.checked_add(rva.raw()).map(StaticVa)
    }

    pub fn runtime_to_rva(&self, addr: RuntimeVa) -> Option<Rva> {
        Rva::try_from_u64(addr.0.checked_sub(self.runtime_base.0)?)
    }

    pub fn rva_to_runtime(&self, rva: Rva) -> Option<RuntimeVa> {
        self.runtime_base.0.checked_add(rva.raw()).map(RuntimeVa)
    }

    pub fn classify(&self, addr: RuntimeVa) -> MappedAddress {
        if self.spans.is_empty() {
            MappedAddress::Unmapped(addr)
        } else if self.spans.iter().any(|span| span.contains(addr)) {
            self.to_static(addr).map_or(MappedAddress::Unmapped(addr), MappedAddress::Static)
        } else {
            MappedAddress::External(addr)
        }
    }
}

/// Translate within a file-backed section, excluding its end and rejecting file-offset overflow.
pub fn static_to_file(section: ByteSpan<StaticVa>, file_offset: FileOffset, addr: StaticVa) -> Option<FileOffset> {
    if !section.contains(addr) { return None; }
    file_offset.0.checked_add(addr.0 - section.start.0).map(FileOffset)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CoordError {
    EmptySpan,
    SpanOverflow,
    InvalidContext { isa: Isa, context: ContextId },
    MisalignedPc { isa: Isa, context: ContextId, pc: u64 },
    NonCanonicalAddress { isa: Isa, pc: u64 },
    RvaOverflow(u64),
}

impl fmt::Display for CoordError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptySpan => f.write_str("empty byte span"),
            Self::SpanOverflow => f.write_str("byte span end is outside its address space"),
            Self::InvalidContext { isa, context } => write!(f, "invalid {isa} context {}", context.0),
            Self::MisalignedPc { isa, context, pc } => write!(f, "misaligned {isa} PC {pc:#x} in context {}", context.0),
            Self::NonCanonicalAddress { isa, pc } => write!(f, "noncanonical {isa} address {pc:#x}"),
            Self::RvaOverflow(raw) => write!(f, "RVA {raw:#x} exceeds 32 bits"),
        }
    }
}

impl std::error::Error for CoordError {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spans_have_representable_exclusive_ends() {
        assert_eq!(ByteSpan::new(StaticVa(8), 0), Err(CoordError::EmptySpan));
        assert_eq!(ByteSpan::new(RuntimeVa(u64::MAX), 1), Err(CoordError::SpanOverflow));
        assert_eq!(ByteSpan::new(Rva(u32::MAX), 1), Err(CoordError::SpanOverflow));
        let span = ByteSpan::new(Rva(u32::MAX - 2), 2).expect("span");
        assert_eq!((span.start(), span.len(), span.end_raw()), (Rva(u32::MAX - 2), 2, u32::MAX.into()));
        assert!(span.contains(Rva(u32::MAX - 2)));
        assert!(span.contains(Rva(u32::MAX - 1)));
        assert!(!span.contains(Rva(u32::MAX)));
        assert!(!span.contains(Rva(u32::MAX - 3)));
        let touching = ByteSpan::new(Rva(u32::MAX - 4), 2).expect("span");
        assert!(!span.overlaps(touching));
        assert!(!touching.overlaps(span));
        assert!(span.overlaps(ByteSpan::new(Rva(u32::MAX - 3), 2).expect("span")));
    }

    #[test]
    fn relocation_round_trips_at_varied_slides() {
        let mut seed = 0x7d89_2b6f_5aed_1243_u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for (static_base, runtime_base) in [
            (0x4000, 0x4000), (0x4000, 0x8000), (0x8000, 0x4000),
            (0x4000, u64::MAX - 0x2_0000_0000), (u64::MAX - 0x2_0000_0000, 0x4000),
        ] {
            let placement = ImagePlacement::new(StaticVa(static_base), RuntimeVa(runtime_base), vec![]);
            for i in 0..128 {
                let offset = next() & u64::from(u32::MAX) | ((i % 2) << 32);
                let static_va = StaticVa(static_base + offset);
                let runtime_va = RuntimeVa(runtime_base + offset);
                assert_eq!(placement.to_runtime(static_va), Some(runtime_va));
                assert_eq!(placement.to_static(runtime_va), Some(static_va));
                let rva = u32::try_from(offset).ok().map(Rva);
                assert_eq!(placement.static_to_rva(static_va), rva);
                assert_eq!(placement.runtime_to_rva(runtime_va), rva);
                if let Some(rva) = rva {
                    assert_eq!(placement.rva_to_static(rva), Some(static_va));
                    assert_eq!(placement.rva_to_runtime(rva), Some(runtime_va));
                }
            }
            assert_eq!(placement.to_runtime(StaticVa(static_base - 1)), None);
            assert_eq!(placement.to_static(RuntimeVa(runtime_base - 1)), None);
        }

        let high_static = ImagePlacement::new(StaticVa(u64::MAX - 1), RuntimeVa(0), vec![]);
        assert_eq!(high_static.rva_to_static(Rva(1)), Some(StaticVa(u64::MAX)));
        assert_eq!(high_static.rva_to_static(Rva(2)), None);
        assert_eq!(high_static.to_static(RuntimeVa(2)), None);
        let high_runtime = ImagePlacement::new(StaticVa(0), RuntimeVa(u64::MAX - 1), vec![]);
        assert_eq!(high_runtime.rva_to_runtime(Rva(1)), Some(RuntimeVa(u64::MAX)));
        assert_eq!(high_runtime.rva_to_runtime(Rva(2)), None);
        assert_eq!(high_runtime.to_runtime(StaticVa(2)), None);
        assert_eq!(Rva::try_from_u64(u32::MAX.into()), Some(Rva(u32::MAX)));
        assert_eq!(Rva::try_from_u64(u64::from(u32::MAX) + 1), None);
    }

    #[test]
    fn classification_separates_membership_from_translation() {
        let empty = ImagePlacement::new(StaticVa(0), RuntimeVa(4), vec![]);
        assert_eq!(empty.classify(RuntimeVa(4)), MappedAddress::Unmapped(RuntimeVa(4)));
        let span = ByteSpan::new(RuntimeVa(3), 4).expect("span");
        let placed = ImagePlacement::new(StaticVa(u64::MAX - 1), RuntimeVa(4), vec![span]);
        assert_eq!(placed.classify(RuntimeVa(3)), MappedAddress::Unmapped(RuntimeVa(3)));
        assert_eq!(placed.classify(RuntimeVa(4)), MappedAddress::Static(StaticVa(u64::MAX - 1)));
        assert_eq!(placed.classify(RuntimeVa(5)), MappedAddress::Static(StaticVa(u64::MAX)));
        assert_eq!(placed.classify(RuntimeVa(6)), MappedAddress::Unmapped(RuntimeVa(6)));
        assert_eq!(placed.classify(RuntimeVa(7)), MappedAddress::External(RuntimeVa(7)));
    }

    #[test]
    fn file_offset_conversion_checks_membership_and_overflow() {
        let section = ByteSpan::new(StaticVa(0x1000), 0x10).expect("section");
        assert_eq!(static_to_file(section, FileOffset(0x300), StaticVa(0x1000)), Some(FileOffset(0x300)));
        assert_eq!(static_to_file(section, FileOffset(0x300), StaticVa(0x100f)), Some(FileOffset(0x30f)));
        assert_eq!(static_to_file(section, FileOffset(0x300), StaticVa(0x0fff)), None);
        assert_eq!(static_to_file(section, FileOffset(0x300), StaticVa(0x1010)), None);
        assert_eq!(static_to_file(section, FileOffset(u64::MAX), StaticVa(0x1001)), None);
        let extent = ByteSpan::new(FileOffset(1), 2).expect("file extent");
        assert_eq!(extent.slice(b"abc"), Some(&b"bc"[..]));
        assert_eq!(extent.slice(b"ab"), None);
    }
}
