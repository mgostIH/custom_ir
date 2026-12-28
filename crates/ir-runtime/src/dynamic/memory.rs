//! Disjoint virtual regions. Adjacent regions never coalesce: even equal
//! permissions today do not imply shared mapping lifetimes tomorrow.

use std::{borrow::Cow, collections::BTreeMap, fmt, sync::Arc};

use arch_common::TargetProfile;

/// The permission checked at the faulting byte. Fetch is not a data read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MemoryAccess {
    Read,
    Write,
    Execute,
}

/// Independent read, write and execute permissions on a dynamic RAM mapping.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Permissions(u8);

impl Permissions {
    pub const NONE: Self = Self(0);
    pub const R: Self = Self(1);
    pub const W: Self = Self(2);
    pub const X: Self = Self(4);
    pub const RW: Self = Self(Self::R.0 | Self::W.0);
    pub const RX: Self = Self(Self::R.0 | Self::X.0);
    pub const WX: Self = Self(Self::W.0 | Self::X.0);
    pub const RWX: Self = Self(Self::RW.0 | Self::X.0);

    pub fn allows(self, access: MemoryAccess) -> bool {
        let required = match access {
            MemoryAccess::Read => Self::R,
            MemoryAccess::Write => Self::W,
            MemoryAccess::Execute => Self::X,
        };
        self.0 & required.0 != 0
    }
}

/// Mapping and access failures retain the first inaccessible guest address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MemoryError {
    InvalidSpan {
        start: u64,
        len: usize,
    },
    Overlap {
        start: u64,
        len: usize,
    },
    NotMappingBase(u64),
    Unmapped {
        address: u64,
        access: MemoryAccess,
    },
    PermissionDenied {
        address: u64,
        access: MemoryAccess,
        permissions: Permissions,
    },
    Misaligned {
        address: u64,
        align: u16,
    },
}

impl fmt::Display for MemoryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidSpan { start, len } => write!(f, "invalid {len}-byte span at {start:#x}"),
            Self::Overlap { start, len } => {
                write!(f, "overlapping {len}-byte mapping at {start:#x}")
            }
            Self::NotMappingBase(base) => write!(f, "no mapping starts at {base:#x}"),
            Self::Unmapped { address, access } => write!(f, "unmapped {access:?} at {address:#x}"),
            Self::PermissionDenied {
                address, access, ..
            } => write!(f, "{access:?} denied at {address:#x}"),
            Self::Misaligned { address, align } => {
                write!(f, "unaligned access at {address:#x} (alignment {align})")
            }
        }
    }
}

impl std::error::Error for MemoryError {}

pub(super) fn end(start: u64, len: usize) -> Result<u64, MemoryError> {
    let invalid = MemoryError::InvalidSpan { start, len };
    let size = u64::try_from(len).map_err(|_| invalid)?;
    let limit = start
        .checked_add(size)
        .filter(|_| len != 0)
        .ok_or(invalid)?;
    TargetProfile::x86_64_elf()
        .canonicalize_data_span(start, size)
        .map_err(|_| invalid)?;
    Ok(limit)
}

#[derive(Clone)]
struct Region {
    end: u64,
    permissions: Permissions,
    // Shared only with checkpoints. Mapping identity is its virtual base.
    bytes: Arc<Vec<u8>>,
}

#[derive(Clone, Default)]
pub(super) struct Ram(BTreeMap<u64, Region>);

/// Before-images of guest stores in a single instruction. A repeated string
/// instruction may read its earlier stores and may touch the same byte twice.
#[derive(Default)]
pub(super) struct StoreJournal {
    spans: Vec<(u64, usize, usize)>, // mapping base, mapping offset, before-image offset
    before: Vec<u8>,
}

impl StoreJournal {
    pub(super) fn clear(&mut self) {
        self.spans.clear();
        self.before.clear();
    }

    pub(super) fn rollback(&mut self, ram: &mut Ram) {
        // Mappings cannot change inside an instruction. Undo bypasses guest
        // permissions, including for write-only memory.
        for (base, offset, start) in self.spans.drain(..).rev() {
            let region = ram.0.get_mut(&base).expect("journaled region");
            let old = &self.before[start..];
            Arc::make_mut(&mut region.bytes)[offset..][..old.len()].copy_from_slice(old);
            self.before.truncate(start);
        }
    }
}

impl Ram {
    pub(super) fn map(
        &mut self,
        start: u64,
        bytes: Vec<u8>,
        permissions: Permissions,
    ) -> Result<(), MemoryError> {
        let len = bytes.len();
        let end = end(start, len)?;
        if self
            .0
            .range(..end)
            .next_back()
            .is_some_and(|(_, region)| region.end > start)
        {
            return Err(MemoryError::Overlap { start, len });
        }
        self.0.insert(
            start,
            Region {
                end,
                permissions,
                bytes: Arc::new(bytes),
            },
        );
        Ok(())
    }

    pub(super) fn unmap(&mut self, base: u64) -> Result<(), MemoryError> {
        self.0
            .remove(&base)
            .ok_or(MemoryError::NotMappingBase(base))?;
        Ok(())
    }

    pub(super) fn protect(
        &mut self,
        base: u64,
        permissions: Permissions,
    ) -> Result<(), MemoryError> {
        self.0
            .get_mut(&base)
            .ok_or(MemoryError::NotMappingBase(base))?
            .permissions = permissions;
        Ok(())
    }

    fn locate(&self, address: u64) -> Option<(u64, &Region)> {
        let (&base, region) = self.0.range(..=address).next_back()?;
        (address < region.end).then_some((base, region))
    }

    pub(super) fn permissions(&self, address: u64) -> Option<Permissions> {
        self.locate(address).map(|(_, region)| region.permissions)
    }

    // Resolve only the contiguous part in one mapping. No caller may infer
    // permissions for the next byte from this slice.
    pub(super) fn resolve(&self, address: u64, access: MemoryAccess) -> Result<&[u8], MemoryError> {
        let (base, region) = self
            .locate(address)
            .ok_or(MemoryError::Unmapped { address, access })?;
        if !region.permissions.allows(access) {
            return Err(MemoryError::PermissionDenied {
                address,
                access,
                permissions: region.permissions,
            });
        }
        // locate proves base <= address < end = base + bytes.len().
        let offset = usize::try_from(address - base).expect("offset within mapped vector");
        Ok(&region.bytes[offset..])
    }

    pub(super) fn read(&self, start: u64, len: usize) -> Result<Cow<'_, [u8]>, MemoryError> {
        end(start, len)?;
        let first = self.resolve(start, MemoryAccess::Read)?;
        if let Some(bytes) = first.get(..len) {
            return Ok(Cow::Borrowed(bytes));
        }
        // Don't reserve an untrusted requested length before resolving it.
        let mut bytes = first.to_vec();
        while bytes.len() < len {
            let next = self.resolve(end(start, bytes.len())?, MemoryAccess::Read)?;
            bytes.extend_from_slice(&next[..next.len().min(len - bytes.len())]);
        }
        Ok(Cow::Owned(bytes))
    }

    pub(super) fn write(
        &mut self,
        start: u64,
        bytes: &[u8],
        mut journal: Option<&mut StoreJournal>,
    ) -> Result<(), MemoryError> {
        let limit = end(start, bytes.len())?;
        // Preflight even host patches, which have no instruction journal.
        let mut address = start;
        while address < limit {
            let chunk = self.resolve(address, MemoryAccess::Write)?;
            address = end(address, chunk.len())?;
        }
        let mut rest = bytes;
        let first = *self
            .0
            .range(..=start)
            .next_back()
            .expect("preflighted mapping")
            .0;
        for (&base, region) in self.0.range_mut(first..limit) {
            let offset = usize::try_from(start.saturating_sub(base)).expect("preflighted offset");
            let dst = &mut Arc::make_mut(&mut region.bytes)[offset..];
            let len = rest.len().min(dst.len());
            if let Some(log) = journal.as_deref_mut() {
                log.spans.push((base, offset, log.before.len()));
                log.before.extend_from_slice(&dst[..len]);
            }
            dst[..len].copy_from_slice(&rest[..len]);
            rest = &rest[len..];
        }
        debug_assert!(rest.is_empty());
        Ok(())
    }

    pub(super) fn retained_bytes(&self) -> usize {
        // Charge even shared buffers: the live branch may replace every byte.
        self.0.values().fold(0usize, |n, region| {
            n.saturating_add(128)
                .saturating_add(region.bytes.capacity())
        })
    }
}
