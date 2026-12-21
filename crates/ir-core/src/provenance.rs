//! Instruction bytes and locations belong to an immutable L0 artifact, not its algebraic AST.
use crate::ast::{BlockId, ContextId, Pc};
use std::{collections::BTreeMap, sync::Arc};

/// An address in one architecture's address space. Context IDs distinguish modes within it;
/// they are not globally unique architecture IDs. Keep different address spaces in separate maps.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub struct Address {
    pub context: ContextId,
    pub pc: Pc,
}
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub enum Site {
    Inst(BlockId, usize),
    Term(BlockId),
}
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct SourceInst {
    pub address: Address,
    pub bytes: Box<[u8]>,
}
/// A bundle lists original instructions in execution order; micro-ops can share one bundle.
pub type Bundle = Arc<[SourceInst]>;
/// Identity in the original window, before linking, dispatch expansion or CFG cleanup.
/// Phase is the starting byte offset within that window (e.g. 4 for a MIPS slot).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct MachineOrigin {
    pub window_address: Address,
    pub original_local_site: Site,
    pub phase: u32,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ExitRole {
    Taken, Fallthrough, Call, Resume, Internal,
    /// A dispatch descendant, numbered in the expanding window before linking.
    /// Its machine origin groups the family; its role selects one exact site.
    Dispatch(BlockId),
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct TransferOrigin {
    pub machine: MachineOrigin,
    pub exit_role: ExitRole,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum SiteOrigin { Original(MachineOrigin), Derived(MachineOrigin), Synthetic }

impl SiteOrigin {
    pub fn machine(self) -> Option<MachineOrigin> {
        match self { Self::Original(m) | Self::Derived(m) => Some(m), Self::Synthetic => None }
    }
}

/// Provenance identity record distinguishing instructions from terminators so
/// only terminator sites can carry an [`ExitRole`].
///
/// ```compile_fail,E0559
/// use ir_core::provenance::{OriginRecord, SiteOrigin};
/// let _bad = OriginRecord::Inst { origin: SiteOrigin::Synthetic, role: None };
/// ```
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum OriginRecord {
    Inst { origin: SiteOrigin },
    Term { origin: SiteOrigin, role: Option<ExitRole> },
}

impl OriginRecord {
    pub fn origin(self) -> SiteOrigin {
        match self { Self::Inst { origin } | Self::Term { origin, .. } => origin }
    }

    pub fn role(self) -> Option<ExitRole> {
        match self { Self::Inst { .. } => None, Self::Term { role, .. } => role }
    }
}

/// The ordinals are local to this table, never compared across bodies. Only
/// resolved records participate in equality and persistence. Unsourced IR and
/// byte-only annotations have no machine identity.
#[derive(Clone, Default)]
pub struct Provenance {
    bytes: BTreeMap<Site, Bundle>,
    ordinals: BTreeMap<Site, u32>,
    origins: Vec<OriginRecord>,
}

impl Provenance {
    pub fn new() -> Self { Self::default() }

    pub fn origin(&self, site: Site) -> SiteOrigin {
        self.ordinals.get(&site).map_or(SiteOrigin::Synthetic, |&i| self.origins[i as usize].origin())
    }

    pub fn transfer(&self, block: BlockId) -> Option<TransferOrigin> {
        let record = *self.origins.get(*self.ordinals.get(&Site::Term(block))? as usize)?;
        Some(TransferOrigin { machine: record.origin().machine()?, exit_role: record.role()? })
    }

    pub fn phase(&self, site: Site) -> Option<(Address, u32)> {
        let m = self.origin(site).machine()?;
        Some((m.window_address, m.phase))
    }

    pub fn records(&self) -> impl Iterator<Item = (Site, OriginRecord)> + '_ {
        self.ordinals.iter().map(|(&site, &i)| (site, self.origins[i as usize]))
    }

    fn insert_record(&mut self, site: Site, record: OriginRecord) {
        if record.origin() == SiteOrigin::Synthetic {
            self.ordinals.remove(&site);
            return;
        }
        if let Some(&i) = self.ordinals.get(&site) {
            self.origins[i as usize] = record;
        } else {
            let i = u32::try_from(self.origins.len()).expect("machine origin table exceeds u32");
            self.origins.push(record);
            self.ordinals.insert(site, i);
        }
    }

    pub fn set_inst_origin(&mut self, block: BlockId, index: usize, origin: SiteOrigin) {
        self.insert_record(Site::Inst(block, index), OriginRecord::Inst { origin });
    }

    pub fn set_term_origin(&mut self, block: BlockId, origin: SiteOrigin, role: Option<ExitRole>) {
        self.insert_record(Site::Term(block), OriginRecord::Term { origin, role });
    }

    pub fn copy_within(&mut self, from: Site, to: Site) {
        if let Some(bytes) = self.get(&from).cloned() { self.insert(to, bytes); }
        if let Some(&i) = self.ordinals.get(&from) {
            let record = self.origins[i as usize];
            match to {
                Site::Inst(block, index) => self.set_inst_origin(block, index, record.origin()),
                Site::Term(block) => self.set_term_origin(block, record.origin(), record.role()),
            }
        }
    }

    pub fn derive_exit(&mut self, from: BlockId, to: BlockId, role: Option<ExitRole>) {
        if let Some(bytes) = self.get(&Site::Term(from)).cloned() { self.insert(Site::Term(to), bytes); }
        if let Some(t) = self.transfer(from) {
            self.set_term_origin(to, SiteOrigin::Derived(t.machine), role.or(Some(t.exit_role)));
        }
    }

    /// Remap the source and its identity together, even for an unsourced exit.
    pub fn copy_site(&mut self, source: &Self, from: Site, to: Site) {
        if let Some(bytes) = source.get(&from) { self.bytes.insert(to, bytes.clone()); }
        else { self.bytes.remove(&to); }
        if let Some(&i) = source.ordinals.get(&from) {
            let record = source.origins[i as usize];
            match to {
                Site::Inst(block, index) => self.set_inst_origin(block, index, record.origin()),
                Site::Term(block) => self.set_term_origin(block, record.origin(), record.role()),
            }
        } else {
            self.ordinals.remove(&to);
        }
    }

    /// Visit each present site exactly once, in site order. Bytes and machine
    /// origins are independent optional components of the same relocation.
    pub fn remap(&self, mut map: impl FnMut(Site) -> Option<Site>) -> Self {
        let mut result = Self::new();
        let mut bytes = self.bytes.keys().copied().peekable();
        let mut records = self.ordinals.keys().copied().peekable();
        loop {
            let from = match (bytes.peek(), records.peek()) {
                (Some(a), Some(b)) => *a.min(b),
                (Some(a), None) | (None, Some(a)) => *a,
                (None, None) => break,
            };
            bytes.next_if_eq(&from);
            records.next_if_eq(&from);
            if let Some(to) = map(from) { result.copy_site(self, from, to); }
        }
        result
    }

    pub fn merge(&mut self, other: Self) {
        for (site, record) in other.records() {
            match (site, record) {
                (Site::Inst(block, index), OriginRecord::Inst { origin }) => self.set_inst_origin(block, index, origin),
                (Site::Term(block), OriginRecord::Term { origin, role }) => self.set_term_origin(block, origin, role),
                (Site::Inst(block, index), OriginRecord::Term { origin, .. }) => self.set_inst_origin(block, index, origin),
                (Site::Term(block), OriginRecord::Inst { origin }) => self.set_term_origin(block, origin, None),
            }
        }
        self.bytes.extend(other.bytes);
    }

    pub fn insert(&mut self, site: Site, bytes: Bundle) -> Option<Bundle> { self.bytes.insert(site, bytes) }
    pub fn remove(&mut self, site: &Site) -> Option<Bundle> {
        self.ordinals.remove(site);
        self.bytes.remove(site)
    }
    pub fn clear(&mut self) { self.bytes.clear(); self.ordinals.clear(); self.origins.clear(); }
}

impl std::ops::Deref for Provenance {
    type Target = BTreeMap<Site, Bundle>;
    fn deref(&self) -> &Self::Target { &self.bytes }
}
impl std::fmt::Debug for Provenance {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map().entries(&self.bytes).finish()
    }
}
impl PartialEq for Provenance {
    fn eq(&self, other: &Self) -> bool { self.bytes == other.bytes && self.records().eq(other.records()) }
}
impl Eq for Provenance {}
impl<'a> IntoIterator for &'a Provenance {
    type Item = (&'a Site, &'a Bundle);
    type IntoIter = std::collections::btree_map::Iter<'a, Site, Bundle>;
    fn into_iter(self) -> Self::IntoIter { self.bytes.iter() }
}
impl FromIterator<(Site, Bundle)> for Provenance {
    fn from_iter<I: IntoIterator<Item = (Site, Bundle)>>(iter: I) -> Self {
        Self { bytes: iter.into_iter().collect(), ..Self::default() }
    }
}
impl<const N: usize> From<[(Site, Bundle); N]> for Provenance {
    fn from(entries: [(Site, Bundle); N]) -> Self { entries.into_iter().collect() }
}
impl Extend<(Site, Bundle)> for Provenance {
    fn extend<I: IntoIterator<Item = (Site, Bundle)>>(&mut self, iter: I) { self.bytes.extend(iter); }
}
