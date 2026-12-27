use arch_common::MachineTarget;
use ir_core::ast::Width;
use std::{num::NonZeroU64, ops::RangeInclusive};

/// Nonempty interval in physical byte coordinates. No exclusive endpoint has
/// to fit in a machine word: even the byte at `u64::MAX` is representable.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ByteRange {
    start: u64,
    size: NonZeroU64,
    mask: u64,
}

impl ByteRange {
    /// A flat, non-wrapping physical interval.
    pub fn checked(start: u64, bytes: u64) -> Result<Self, String> {
        let size = NonZeroU64::new(bytes).ok_or("empty physical range")?;
        start
            .checked_add(bytes - 1)
            .ok_or("wrapping physical range")?;
        Ok(Self {
            start,
            size,
            mask: u64::MAX,
        })
    }

    /// Physical addresses must already be canonical, not short literals that
    /// happen to admit sign extension. Both endpoints must be in one half.
    pub fn on_target(target: MachineTarget, start: u64, bytes: u64) -> Result<Self, String> {
        let range = Self::checked(start, bytes)?;
        if target.profile().canonicalize_data_span(start, bytes) != Ok(start) {
            return Err("noncanonical physical range".into());
        }
        Ok(range)
    }

    /// Explicit modular interval in a flat byte ring. This does not grant a
    /// machine permission to perform a transfer across its address boundary.
    pub fn wrapping(start: u64, bytes: u64, width: Width) -> Result<Self, String> {
        let mask = match width {
            Width::B32 => u64::from(u32::MAX),
            Width::B64 => u64::MAX,
            _ => return Err("expected a 32- or 64-bit physical byte ring".into()),
        };
        let size = NonZeroU64::new(bytes).ok_or("empty physical range")?;
        if start > mask || bytes - 1 > mask {
            return Err("physical interval exceeds the address space".into());
        }
        Ok(Self { start, size, mask })
    }

    pub fn start(self) -> u64 {
        self.start
    }
    pub fn size(self) -> u64 {
        self.size.get()
    }

    pub fn address(self, offset: u64) -> Option<u64> {
        (offset < self.size()).then(|| self.start.wrapping_add(offset) & self.mask)
    }

    /// One or two non-wrapping runs, in transfer order.
    pub fn runs(self) -> impl Iterator<Item = RangeInclusive<u64>> {
        let last = self.start.wrapping_add(self.size() - 1) & self.mask;
        let wraps = last < self.start;
        std::iter::once(self.start..=if wraps { self.mask } else { last })
            .chain(wraps.then_some(0..=last))
    }

    pub fn contains(self, byte: u64) -> bool {
        byte <= self.mask && (byte.wrapping_sub(self.start) & self.mask) < self.size()
    }

    pub fn overlaps(self, other: Self) -> bool {
        self.runs().any(|a| {
            other
                .runs()
                .any(|b| a.start() <= b.end() && b.start() <= a.end())
        })
    }

    fn covers(self, other: Self) -> bool {
        other.runs().all(|b| {
            self.runs()
                .any(|a| a.contains(b.start()) && a.contains(b.end()))
                || (self.size() - 1 == self.mask && *b.end() <= self.mask)
        })
    }

    pub fn alias(self, other: Self) -> Alias {
        if !self.overlaps(other) {
            Alias::Disjoint
        } else if self.size() == other.size() && self.covers(other) {
            Alias::Exact
        } else {
            Alias::Partial
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Alias {
    Disjoint,
    Partial,
    Exact,
}

/// Execute permission is independent of data access. Immutability is a
/// property of the backing bytes, stronger than a read-only view of RAM.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Permissions {
    pub readable: bool,
    pub writable: bool,
    pub executable: bool,
    pub immutable: bool,
}

impl Permissions {
    pub const RW: Self = Self {
        readable: true,
        writable: true,
        executable: false,
        immutable: false,
    };
    pub const RWX: Self = Self {
        executable: true,
        ..Self::RW
    };
    pub const RX: Self = Self {
        writable: false,
        ..Self::RWX
    };
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Operation {
    Read,
    Write,
    Fetch,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Mapping {
    bytes: ByteRange,
    permissions: Permissions,
}

impl Mapping {
    pub fn new(bytes: ByteRange, permissions: Permissions) -> Result<Self, String> {
        if permissions.immutable && permissions.writable {
            return Err("immutable backing cannot be writable".into());
        }
        Ok(Self { bytes, permissions })
    }

    pub fn bytes(self) -> ByteRange {
        self.bytes
    }
    pub fn permissions(self) -> Permissions {
        self.permissions
    }

    pub fn permits(self, operation: Operation, bytes: ByteRange) -> bool {
        let allowed = match operation {
            Operation::Read => self.permissions.readable,
            Operation::Write => self.permissions.writable,
            Operation::Fetch => self.permissions.executable,
        };
        allowed && self.bytes.covers(bytes)
    }

    pub fn alias(self, other: Self) -> Result<Alias, String> {
        let relation = self.bytes.alias(other.bytes);
        let (a, b) = (self.permissions, other.permissions);
        if relation != Alias::Disjoint && (a.immutable && b.writable || b.immutable && a.writable) {
            return Err("writable alias of immutable physical bytes".into());
        }
        Ok(relation)
    }
}
