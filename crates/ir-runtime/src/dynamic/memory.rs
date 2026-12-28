//! Virtual extents name physical incarnations, never their own byte buffers.
//! An owner is a set of true aliases. A fork shares pages but is a new owner;
//! splitting an owner must redirect *all* its aliases, including split extents.

use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    fmt,
    sync::Arc,
};

use arch_common::TargetProfile;
use ir_protocol::RuntimeError;

use super::{DynamicExecError, Result, UnknownVisibility};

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

/// Mapping and access failures use the first inaccessible bus address after
/// translation of hardware aliases.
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
    MappingGap(u64),
    DiscontiguousBacking(u64),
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
            Self::MappingGap(at) => write!(f, "mapping gap at {at:#x}"),
            Self::DiscontiguousBacking(at) => write!(f, "discontiguous backing at {at:#x}"),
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

/// Machine-local allocation family. A COW child keeps its family's ID.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct BackingId(pub u64);

/// A nonzero machine-local physical lifetime, never recycled, even on restore.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct Incarnation(pub u64);

/// Resolved physical byte. Neither permissions nor the virtual PC are part of
/// this identity. The incarnation alone is unique within this session.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct PhysicalAddress {
    pub backing_id: BackingId,
    pub incarnation: Incarnation,
    pub offset: usize,
}

/// Contiguous bytes of one physical incarnation, in increasing offset order.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct PhysicalExtent {
    pub start: PhysicalAddress,
    pub len: usize,
}

/// One virtual extent and its current physical coordinates. Hardware mirrors
/// share a canonical bus mapping; software aliases have separate entries.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DynamicMapping {
    pub start: u64,
    pub physical: PhysicalExtent,
    pub permissions: Permissions,
}

type Key = (BackingId, Incarnation);

impl PhysicalAddress {
    fn key(self) -> Key {
        (self.backing_id, self.incarnation)
    }
}

/// Inclusive last byte. An extent ending at u64::MAX has no successor.
#[derive(Clone, Copy)]
pub(super) struct Span {
    pub start: u64,
    pub last: u64,
}

impl Span {
    pub fn new(start: u64, len: usize) -> Result<Self, MemoryError> {
        let invalid = MemoryError::InvalidSpan { start, len };
        let size = u64::try_from(len).map_err(|_| invalid)?;
        let last = start
            .checked_add(size.checked_sub(1).ok_or(invalid)?)
            .ok_or(invalid)?;
        // Console buses have already been translated to low 32-bit addresses.
        TargetProfile::x86_64_elf()
            .canonicalize_data_span(start, size)
            .map_err(|_| invalid)?;
        Ok(Self { start, last })
    }

    pub fn len(self) -> usize {
        usize::try_from(self.last - self.start).expect("validated span") + 1
    }
}

#[derive(Clone, Copy)]
struct Region {
    last: u64,
    key: Key,
    owner: Incarnation,
    offset: usize,
    permissions: Permissions,
}

impl Region {
    fn at(self, base: u64, address: u64) -> PhysicalAddress {
        PhysicalAddress {
            backing_id: self.key.0,
            incarnation: self.key.1,
            offset: self.offset + usize::try_from(address - base).expect("within backing"),
        }
    }
}

const PAGE: usize = 4096;
type Page = Arc<Vec<u8>>;

#[derive(Clone)]
struct Backing {
    pages: Vec<Page>,
    shared: bool,
    unpublished: bool,
}

impl Backing {
    fn new(bytes: Vec<u8>) -> Self {
        let pages = if bytes.len() <= PAGE {
            vec![Arc::new(bytes)]
        } else {
            bytes.chunks(PAGE).map(|p| Arc::new(p.to_vec())).collect()
        };
        Self {
            pages,
            shared: false,
            unpublished: false,
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct Ram {
    mappings: BTreeMap<u64, Region>,
    backings: BTreeMap<Key, Backing>,
    serial: u64,
}

/// Before-images are *physical*, including for write-only memory. Retain the
/// original page instead of copying a before-image when a write detaches it.
#[derive(Default)]
pub(super) struct StoreJournal {
    spans: Vec<(PhysicalAddress, usize)>,
    before: Vec<u8>,
    pages: Vec<(PhysicalAddress, Page)>,
    splits: Vec<(Key, Key)>,
}

impl StoreJournal {
    pub fn clear(&mut self) {
        self.spans.clear();
        self.before.clear();
        self.pages.clear();
        self.splits.clear();
    }

    pub fn rollback(&mut self, ram: &mut Ram) {
        for (at, start) in self.spans.drain(..).rev() {
            let old = &self.before[start..];
            let page = ram.page_mut(at);
            Arc::make_mut(page)[at.offset % PAGE..][..old.len()].copy_from_slice(old);
            self.before.truncate(start);
        }
        for (at, page) in self.pages.drain(..).rev() {
            *ram.page_mut(at) = page;
        }
        for (old, new) in self.splits.drain(..).rev() {
            for region in ram.mappings.values_mut().filter(|r| r.key == new) {
                region.key = old;
            }
            ram.backings.remove(&new);
            ram.backings.get_mut(&old).expect("fork parent").shared = true;
        }
    }
}

impl Ram {
    fn fresh(&mut self) -> Result<Incarnation> {
        self.serial = self
            .serial
            .checked_add(1)
            .ok_or(RuntimeError::IdExhausted)?;
        Ok(Incarnation(self.serial))
    }

    pub fn restore(&mut self, saved: &Self) {
        // The allocator's high-water mark is not execution state.
        self.mappings.clone_from(&saved.mappings);
        self.backings.clone_from(&saved.backings);
    }

    fn vacant(&self, span: Span) -> Result<()> {
        if self
            .mappings
            .range(..=span.last)
            .next_back()
            .is_some_and(|(_, r)| r.last >= span.start)
        {
            return Err(MemoryError::Overlap {
                start: span.start,
                len: span.len(),
            }
            .into());
        }
        Ok(())
    }

    pub fn map(
        &mut self,
        span: Span,
        bytes: Vec<u8>,
        permissions: Permissions,
        replace: bool,
    ) -> Result<()> {
        if !replace {
            self.vacant(span)?;
        }
        let id = self.fresh()?;
        if replace {
            self.change(span, None)?;
        }
        let key = (BackingId(id.0), id);
        self.backings.insert(key, Backing::new(bytes));
        self.mappings.insert(
            span.start,
            Region {
                last: span.last,
                key,
                owner: id,
                offset: 0,
                permissions,
            },
        );
        Ok(())
    }

    pub fn alias(
        &mut self,
        source: Span,
        dest: Span,
        permissions: Permissions,
        fork: bool,
    ) -> Result<()> {
        self.vacant(dest)?;
        let (base, first) = self
            .locate(source.start)
            .ok_or(MemoryError::MappingGap(source.start))?;
        let at = first.at(base, source.start);
        self.cover(source, |address, region| {
            let delta = usize::try_from(address - source.start).expect("validated span");
            if region.key != first.key
                || region.owner != first.owner
                || at.offset.checked_add(delta) != Some(region.offset)
            {
                return Err(MemoryError::DiscontiguousBacking(address));
            }
            Ok(())
        })?;
        let owner = if fork {
            let owner = self.fresh()?;
            self.backings
                .get_mut(&first.key)
                .expect("mapped backing")
                .shared = true;
            owner
        } else {
            first.owner
        };
        self.mappings.insert(
            dest.start,
            Region {
                last: dest.last,
                key: first.key,
                owner,
                offset: at.offset,
                permissions,
            },
        );
        Ok(())
    }

    pub fn extent(&self, base: u64) -> Result<Span> {
        let last = self
            .mappings
            .get(&base)
            .ok_or(MemoryError::NotMappingBase(base))?
            .last;
        Ok(Span { start: base, last })
    }

    fn locate(&self, address: u64) -> Option<(u64, Region)> {
        let (&base, &region) = self.mappings.range(..=address).next_back()?;
        (address <= region.last).then_some((base, region))
    }

    // Validate the entire interval before splitting anything. The first
    // fragment may start in the middle of a mapping.
    fn cover(
        &self,
        span: Span,
        mut visit: impl FnMut(u64, Region) -> Result<(), MemoryError>,
    ) -> Result<(), MemoryError> {
        let mut address = span.start;
        loop {
            let (base, mut region) = self
                .locate(address)
                .ok_or(MemoryError::MappingGap(address))?;
            region.offset = region.at(base, address).offset;
            visit(address, region)?;
            if region.last >= span.last {
                return Ok(());
            }
            address = region.last + 1;
        }
    }

    fn split_at(&mut self, address: u64) {
        if let Some((base, mut right)) = self.locate(address)
            && base != address
        {
            self.mappings.get_mut(&base).expect("located mapping").last = address - 1;
            right.offset = right.at(base, address).offset;
            self.mappings.insert(address, right);
        }
    }

    /// None removes a fully mapped interval. Protect preserves owner and
    /// backing offsets; removing the last view releases the backing.
    pub fn change(&mut self, span: Span, permissions: Option<Permissions>) -> Result<()> {
        self.cover(span, |_, _| Ok(()))?;
        self.split_at(span.start);
        if let Some(after) = span.last.checked_add(1) {
            self.split_at(after);
        }
        if let Some(permissions) = permissions {
            for (_, region) in self.mappings.range_mut(span.start..=span.last) {
                region.permissions = permissions;
            }
        } else {
            self.mappings
                .retain(|&base, _| base < span.start || base > span.last);
            let keys: BTreeSet<_> = self.mappings.values().map(|r| r.key).collect();
            self.backings.retain(|key, _| keys.contains(key));
        }
        Ok(())
    }

    pub fn mappings(&self) -> impl Iterator<Item = DynamicMapping> + '_ {
        self.mappings.iter().map(|(&start, region)| DynamicMapping {
            start,
            physical: PhysicalExtent {
                start: region.at(start, start),
                len: Span {
                    start,
                    last: region.last,
                }
                .len(),
            },
            permissions: region.permissions,
        })
    }

    /// Page fragments in mapping order. Do not expose unmapped backing holes.
    pub fn mapped_storage(&self) -> impl Iterator<Item = (PhysicalAddress, &[u8])> {
        self.mappings().flat_map(move |mapping| {
            let mut extent = mapping.physical;
            std::iter::from_fn(move || {
                if extent.len == 0 {
                    return None;
                }
                let at = extent.start;
                let page = self.bytes(at);
                let len = page.len().min(extent.len);
                extent.start.offset += len;
                extent.len -= len;
                Some((at, &page[..len]))
            })
        })
    }

    pub fn permissions(&self, address: u64) -> Option<Permissions> {
        self.locate(address).map(|(_, region)| region.permissions)
    }

    pub fn physical(&self, address: u64) -> Option<PhysicalAddress> {
        self.locate(address).map(|(base, r)| r.at(base, address))
    }

    pub fn bytes(&self, at: PhysicalAddress) -> &[u8] {
        &self.backings[&at.key()].pages[at.offset / PAGE][at.offset % PAGE..]
    }

    fn page_mut(&mut self, at: PhysicalAddress) -> &mut Page {
        &mut self
            .backings
            .get_mut(&at.key())
            .expect("live backing")
            .pages[at.offset / PAGE]
    }

    /// Stop at both virtual and page boundaries. Lookahead cannot confer
    /// access to the next mapping, even if it aliases the very same page.
    pub fn resolve(&self, address: u64, access: MemoryAccess) -> Result<(PhysicalAddress, &[u8])> {
        let (base, region) = self
            .locate(address)
            .ok_or(MemoryError::Unmapped { address, access })?;
        if !region.permissions.allows(access) {
            return Err(MemoryError::PermissionDenied {
                address,
                access,
                permissions: region.permissions,
            }
            .into());
        }
        if access != MemoryAccess::Write && self.backings[&region.key].unpublished {
            return Err(DynamicExecError::unknown(
                address,
                UnknownVisibility::UnpublishedWrite,
            ));
        }
        let at = region.at(base, address);
        let bytes = self.bytes(at);
        let remaining = usize::try_from(region.last - address).expect("within backing") + 1;
        Ok((at, &bytes[..bytes.len().min(remaining)]))
    }

    pub fn read(&self, span: Span) -> Result<Cow<'_, [u8]>> {
        let (_, first) = self.resolve(span.start, MemoryAccess::Read)?;
        let len = span.len();
        if let Some(bytes) = first.get(..len) {
            return Ok(Cow::Borrowed(bytes));
        }
        // Never reserve an untrusted request before resolving it.
        let mut bytes = first.to_vec();
        while bytes.len() < len {
            let (_, next) = self.resolve(span.start + bytes.len() as u64, MemoryAccess::Read)?;
            bytes.extend_from_slice(&next[..next.len().min(len - bytes.len())]);
        }
        Ok(Cow::Owned(bytes))
    }

    fn split_owner(&mut self, region: Region, log: &mut StoreJournal) -> Result<()> {
        let old = region.key;
        if !self.backings[&old].shared {
            return Ok(());
        }
        if !self
            .mappings
            .values()
            .any(|r| r.key == old && r.owner != region.owner)
        {
            self.backings.get_mut(&old).expect("mapped backing").shared = false;
            return Ok(());
        }
        let new = (old.0, self.fresh()?);
        let mut child = self.backings[&old].clone();
        child.shared = false;
        self.backings.insert(new, child);
        for r in self
            .mappings
            .values_mut()
            .filter(|r| r.owner == region.owner)
        {
            r.key = new;
        }
        log.splits.push((old, new));
        Ok(())
    }

    /// Physical stores (including D-cache writeback) never re-check another
    /// alias's virtual permissions. Each call stays within one physical page.
    pub fn store(&mut self, at: PhysicalAddress, bytes: &[u8], log: &mut StoreJournal) {
        let page = self.page_mut(at);
        let offset = at.offset % PAGE;
        if Arc::get_mut(page).is_none() {
            log.pages.push((at, page.clone()));
        } else {
            log.spans.push((at, log.before.len()));
            log.before.extend_from_slice(&page[offset..][..bytes.len()]);
        }
        Arc::make_mut(page)[offset..][..bytes.len()].copy_from_slice(bytes);
    }

    pub fn write(&mut self, span: Span, bytes: &[u8], log: &mut StoreJournal) -> Result<()> {
        let mut done = 0;
        while done < bytes.len() {
            let address = span.start + done as u64;
            let count = self
                .resolve(address, MemoryAccess::Write)?
                .1
                .len()
                .min(bytes.len() - done);
            let (base, region) = self.locate(address).expect("resolved mapping");
            self.split_owner(region, log)?;
            let at = self.mappings[&base].at(base, address);
            self.store(at, &bytes[done..][..count], log);
            done += count;
        }
        Ok(())
    }

    pub fn mark_unpublished(&mut self, span: Span) {
        let first = self.locate(span.start).expect("written mapping").0;
        for (_, region) in self.mappings.range(first..=span.last) {
            self.backings
                .get_mut(&region.key)
                .expect("written backing")
                .unpublished = true;
        }
    }

    pub fn serialize(&mut self) {
        for backing in self.backings.values_mut() {
            backing.unpublished = false;
        }
    }

    pub fn metadata_bytes(&self) -> usize {
        self.backings
            .values()
            .fold(self.mappings.len().saturating_mul(128), |n, b| {
                n.saturating_add(128)
                    .saturating_add(b.pages.capacity() * size_of::<Page>())
            })
    }

    /// Pointer identity is used only while the matching Arc is retained.
    /// A snapshot or a fork can share any subset of the pages of a backing.
    pub fn pages(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.backings
            .values()
            .flat_map(|b| b.pages.iter())
            .map(|page| {
                (
                    Arc::as_ptr(page) as usize,
                    page.capacity().saturating_add(64),
                )
            })
    }

    pub fn retained_bytes(&self) -> usize {
        self.pages()
            .collect::<BTreeMap<_, _>>()
            .into_values()
            .fold(self.metadata_bytes(), usize::saturating_add)
    }
}
