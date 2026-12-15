//! Machine-readable premises for an index. The snapshot schema versions this contract.
use ir_analysis::{Pc, frame::FrameContract, project::CodeRange};
use ir_core::memory::MemoryContract;
use serde::{Deserialize, Serialize};

use crate::{is_sha1, whole::LinkedLibrary};

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SemanticContract {
    pub sha1: String,
    pub placement: ImagePlacement,
    pub admission: ImageAdmission,
    /// Disjoint loader/hardware regions. Adjacent boundaries are significant.
    pub memory_regions: Vec<crate::GlobalRegion>,
    pub code_ranges: Vec<(u64, u64)>,
    /// Effective half-open ROM-backed spans, never inferred from boot bytes.
    pub boot_rodata: Vec<(u64, u64)>,
    pub isa: String,
    pub execution_mode: ExecutionMode,
    pub abi: String,
    pub view: SnapshotView,
    pub assumptions: AnalysisAssumptions,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub immutable_vtables: Vec<u64>,
    pub declared: Vec<EntryIdentity>,
    /// Typed allocation declarations, a sorted subset of `declared`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub allocators: Vec<(Pc, ir_analysis::project::Allocation)>,
    pub proved: Vec<EntryIdentity>,
    pub linked_exports: Vec<LinkedLibrary>,
    /// Placed identity of each bound, declaration-backed factory, sorted by import PC.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub linked_factories: Vec<(crate::LinkedStamp, ir_analysis::memory::Freshness)>,
    /// Separate from allocator contracts; each binding has exactly one returned table.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub conditional_imports: Vec<crate::LinkedStamp>,
}

impl SemanticContract {
    pub fn new(sha1: &str, isa: &str, abi: &str, placement: ImagePlacement) -> Self {
        Self {
            sha1: sha1.to_owned(), isa: isa.to_owned(), abi: abi.to_owned(), placement,
            execution_mode: placement.execution_mode(), ..Self::default()
        }
    }

    /// Synthetic export windows name another image, not main-module RVAs.
    pub fn library_for(&self, pc: u64) -> Option<&LinkedLibrary> {
        self.linked_exports.iter().find(|lib| {
            let p = lib.placement;
            pc.checked_sub(p.window).is_some_and(|off| off < p.end - p.start)
        })
    }

    pub fn has_declarations(&self) -> bool {
        !self.declared.is_empty() || self.linked_exports.iter().any(|library| library.declared)
    }

    pub(crate) fn exclusive_allocator(&self, entry: Pc) -> bool {
        self.allocators.binary_search_by_key(&entry, |pair| pair.0).is_ok_and(|i| self.allocators[i].1.exclusive())
    }

    pub(crate) fn matches_factory(&self, witness: &crate::LinkedStamp, origin: &ir_analysis::memory::Freshness) -> bool {
        let key = |link: &crate::LinkedStamp| (link.binding, link.stamp.offset);
        let Ok(i) = self.linked_factories.binary_search_by_key(&key(witness), |(link, _)| key(link)) else { return false };
        let (link, exported) = &self.linked_factories[i];
        // A forwarding wrapper can change the return aliases and add a null
        // exit, but cannot change the allocation or increase its extent.
        link == witness && match (&origin.fresh_except_escaped_to, &exported.fresh_except_escaped_to) {
            (Some(current), Some(old)) => current.publications == old.publications && current.extends(old),
            (None, None) => true,
            _ => false,
        } && (origin.depth == exported.depth && origin.aliases == exported.aliases && origin.nullable == exported.nullable
            || origin.depth > exported.depth)
            && origin.allocator == exported.allocator && origin.bits == exported.bits && origin.register == exported.register
            && origin.min_bytes == exported.min_bytes && (!exported.nullable || origin.nullable)
    }

    pub(crate) fn validate(&self, objects: &[crate::ObjectName]) -> Result<(), String> {
        if !is_sha1(&self.sha1) { return Err("invalid index image SHA-1".into()); }
        if self.isa.trim().is_empty() || self.abi.trim().is_empty() {
            return Err("index header must identify ISA and ABI".into());
        }
        if self.execution_mode != self.placement.execution_mode() {
            return Err("index execution mode disagrees with image placement".into());
        }
        if let ImagePlacement::MappedBoot { memory, .. } = self.placement
            && (memory != BootMemory::Mutable) != self.admission.readonly_sha256.is_some()
        {
            return Err("index boot memory policy disagrees with effective readonly admission".into());
        }
        if self.admission.elf_views_sha256 != self.admission.split_digest()
            || self.admission.elf_views_sha256.is_some() && (!matches!(self.placement, ImagePlacement::Elf64 { .. })
                || self.admission.readonly_sha256.is_none() || self.admission.code_sha256.is_none())
        {
            return Err("unbound concrete readonly admission".into());
        }
        if self.memory_regions.iter().any(|r| r.start >= r.end)
            || self.memory_regions.windows(2).any(|p| p[0].end > p[1].start)
            || [&self.code_ranges, &self.boot_rodata].into_iter().any(|ranges|
                ranges.iter().any(|&(a, b)| a >= b) || ranges.windows(2).any(|p| p[0].1 > p[1].0)) {
            return Err("invalid or overlapping index regions".into());
        }
        if let ImagePlacement::MappedBoot { entry, memory } = self.placement {
            if (memory == BootMemory::Mutable) != self.boot_rodata.is_empty() {
                return Err("boot policy and immutable range inventory disagree".into());
            }
            if memory != BootMemory::Mutable {
                let [payload] = &self.memory_regions[..] else { return Err("missing unique mapped boot payload".into()) };
                if payload.start != entry || memory == BootMemory::ImmutablePayload && self.boot_rodata != [(entry, payload.end)] {
                    return Err("invalid immutable boot payload coverage".into());
                }
            }
            let geometry: Vec<_> = self.boot_rodata.iter().flat_map(|&(start, end)|
                start.to_le_bytes().into_iter().chain((end - start).to_le_bytes())).collect();
            if matches!(memory, BootMemory::ImmutableRanges { ranges_sha1 } if ranges_sha1 != arch_common::image_sha1(&geometry))
                || self.boot_rodata.iter().any(|&(start, end)| !self.memory_regions.iter().any(|r| r.start <= start && end <= r.end)) {
                return Err("boot ranges disagree with mapped memory contract".into());
            }
        } else if !self.boot_rodata.is_empty() {
            return Err("boot ranges on non-boot image".into());
        }
        for (label, identities) in [("declared", &self.declared), ("proved", &self.proved)] {
            if !identities.is_sorted_by(|a, b| a.entry < b.entry) || !identities.iter().all(|id| is_sha1(&id.sha1)) {
                return Err(format!("invalid {label} identities in index header"));
            }
        }
        if !self.allocators.is_sorted_by(|a, b| a.0 < b.0)
            || self.allocators.iter().any(|(entry, _)| self.declared.binary_search_by_key(entry, |id| id.entry).is_err()) {
            return Err("unbound or duplicate allocator declaration in index header".into());
        }
        if self.assumptions.vptr_immutable_post_ctor {
            let mut rtti: Vec<_> = objects.iter().filter(|o| o.provenance == Some(crate::ObjectProvenance::Rtti)).map(|o| o.base).collect();
            rtti.sort_unstable();
            rtti.dedup();
            if self.isa != "x86" || self.immutable_vtables != rtti {
                return Err("immutable vptr contract disagrees with RTTI directory".into());
            }
        } else if !self.immutable_vtables.is_empty() {
            return Err("immutable vtables without opt-in contract".into());
        }
        for library in &self.linked_exports { library.validate()?; }
        if !self.conditional_imports.is_empty() {
            let (_, abi) = crate::query::contract_model(self).ok_or("conditional factory without ABI")?;
            let imports: std::collections::BTreeSet<_> = objects.iter().filter(|o| o.size == 0 && !o.name.trim().is_empty())
                .filter_map(|o| o.import_entry()).collect();
            if !self.assumptions.vptr_immutable_post_ctor || !self.conditional_imports.is_sorted_by(|a,b| a.binding < b.binding)
                || self.conditional_imports.iter().any(|link| {
                    let s = link.stamp;
                    !link.vptr_immutable_post_ctor || !imports.contains(&link.binding) || !s.returned || !s.open_call_preservation
                        || s.offset != 0 || abi.results.first().is_none_or(|r| r.0 != s.register)
                        || self.linked_factories.iter().any(|(l,_)| l.binding == link.binding)
                        || self.library_for(s.table).is_none_or(|lib| lib.bound == 0 || [link.entry, s.writer, s.store].iter()
                            .any(|p| p.0 != link.entry.0 || self.library_for(p.1) != Some(lib)))
                }) { return Err("invalid conditional factory import".into()); }
        }
        if !self.linked_factories.is_sorted_by(|a, b| a.0.binding < b.0.binding || a.0.binding == b.0.binding
            && a.0.entry == b.0.entry && a.1 == b.1 && a.0.stamp.offset < b.0.stamp.offset)
            || self.linked_factories.iter().any(|(link, origin)| {
            let s = link.stamp;
            link.vptr_immutable_post_ctor || !s.returned || !origin.valid_escape() || !origin.contains_slot(s.offset) || s.register != origin.register
                || !(1..=8).contains(&origin.depth) || !origin.fresh_unaliased || !matches!(origin.bits, 32 | 64)
                || !self.linked_exports.iter().any(|lib| {
                    let p = lib.placement;
                    lib.declared && lib.bound != 0 && [link.entry.1, s.writer.1, s.store.1, s.table, origin.allocator.1].iter()
                        .all(|pc| pc.checked_sub(p.window).is_some_and(|off| off < p.end - p.start))
                        && origin.escape_in_window(p.window, p.window + (p.end - p.start))
                })
        }) {
            return Err("invalid linked factory binding in index header".into());
        }
        if !self.linked_factories.is_empty() {
            let (_, abi) = crate::query::contract_model(self).ok_or("linked factory without a known ABI")?;
            for group in self.linked_factories.chunk_by(|a,b| a.0.binding == b.0.binding) {
                let origin = &group[0].1;
                if group.len() > 16 || !origin.valid_for(abi)
                    || origin.fresh_except_escaped_to.as_ref().is_some_and(|e|
                        !e.slots_preserved.iter().copied().eq(group.iter().map(|(link, _)| link.stamp.offset))) {
                    return Err("invalid linked factory ABI or preserved slot scope".into());
                }
            }
            let mut bound = vec![false; self.linked_factories.len()];
            for object in objects {
                if let Some(pc) = object.import_entry() && object.size == 0 && !object.name.trim().is_empty()
                {
                    let i = self.linked_factories.partition_point(|(link, _)| link.binding < pc);
                    for (j, _) in self.linked_factories[i..].iter().take_while(|(link, _)| link.binding == pc).enumerate() {
                        bound[i + j] = true;
                    }
                }
            }
            if bound.contains(&false) { return Err("linked factory binding has no import record".into()); }
        }
        Ok(())
    }
}

/// Identities of effective admitted bytes and instruction ranges, after any
/// project restriction. Boundaries are included because a decode or load
/// spanning adjacent ranges need not be admitted.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ImageAdmission {
    /// Static discovery, including any analysis-only dispatch bindings.
    pub readonly_sha256: Option<[u8; 32]>,
    /// Effective numeric input. Require an explicit null for an empty view:
    /// a pre-split archive cannot certify how its numeric rows were produced.
    #[serde(deserialize_with = "Deserialize::deserialize")]
    pub eval_readonly_sha256: Option<[u8; 32]>,
    /// An ELF with distinct views commits to the ordered pair. This lets
    /// image-free readers reject a substituted or missing half of the pair.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub elf_views_sha256: Option<[u8; 32]>,
    pub code_sha256: Option<[u8; 32]>,
}

impl ImageAdmission {
    fn split_digest(&self) -> Option<[u8; 32]> {
        (self.readonly_sha256 != self.eval_readonly_sha256).then(||
            // Earlier split snapshots did not separate static-only register
            // transfers and exports. They cannot establish this contract.
            crate::session::sha256::serialized(("elf-views-v2", self.readonly_sha256, self.eval_readonly_sha256)))
    }

    /// The caller must enforce this view during analysis, not merely when
    /// consuming the archive. Static-only substitutions are not numeric facts.
    pub fn with_eval_readonly(mut self, spans: &[(u64, &[u8])]) -> Self {
        self.eval_readonly_sha256 = Self::from_ranges(&[], spans).readonly_sha256;
        self.elf_views_sha256 = self.split_digest();
        self
    }

    pub fn from_ranges(code: &[CodeRange], readonly: &[(u64, &[u8])]) -> Self {
        Self::from_scoped_ranges(code, &[], readonly)
    }

    /// Also records root-specific decode windows as (owner, start, end).
    pub fn from_scoped_ranges(code: &[CodeRange], scopes: &[(Pc, u64, u64)], readonly: &[(u64, &[u8])]) -> Self {
        use crate::session::sha256::Sha256;
        use std::{borrow::Cow, io::Write as _};
        let code = if code.is_sorted() { Cow::Borrowed(code) } else {
            let mut sorted = code.to_vec();
            sorted.sort_unstable();
            Cow::Owned(sorted)
        };
        let readonly = if readonly.is_sorted_by_key(|&(start, _)| start) { Cow::Borrowed(readonly) } else {
            let mut sorted = readonly.to_vec();
            sorted.sort_unstable_by_key(|&(start, _)| start);
            Cow::Owned(sorted)
        };
        let code_sha256 = (!code.is_empty() || !scopes.is_empty()).then(|| {
            let mut digest = Sha256::new();
            digest.write_all(&(code.len() as u64).to_le_bytes()).expect("hash write");
            for range in code.iter() {
                digest.write_all(&range.context.to_le_bytes()).expect("hash write");
                digest.write_all(&range.start.to_le_bytes()).expect("hash write");
                digest.write_all(&range.end.to_le_bytes()).expect("hash write");
            }
            let mut scopes = scopes.to_vec();
            scopes.sort_unstable();
            scopes.dedup();
            for (owner, start, end) in scopes {
                digest.write_all(&owner.0.to_le_bytes()).expect("hash write");
                digest.write_all(&owner.1.to_le_bytes()).expect("hash write");
                digest.write_all(&start.to_le_bytes()).expect("hash write");
                digest.write_all(&end.to_le_bytes()).expect("hash write");
            }
            digest.finish()
        });
        let readonly_sha256 = readonly.iter().any(|(_, bytes)| !bytes.is_empty()).then(|| {
            let mut digest = Sha256::new();
            for &(start, bytes) in readonly.iter().filter(|(_, bytes)| !bytes.is_empty()) {
                digest.write_all(&start.to_le_bytes()).expect("hash write");
                digest.write_all(&(bytes.len() as u64).to_le_bytes()).expect("hash write");
                digest.write_all(bytes).expect("hash write");
            }
            digest.finish()
        });
        Self { readonly_sha256, eval_readonly_sha256: readonly_sha256, elf_views_sha256: None, code_sha256 }
    }
}

/// Ordinary-memory interaction with the host bus, independently of register
/// visibility when an access faults.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MemoryBusPolicy {
    #[default]
    PlainRam,
    GenericBus,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum ImagePlacement {
    #[default]
    Unmapped,
    Elf64 { mode: ElfPlacement, load_base: u64, relro: RelroModel, pltgot: PltGotModel },
    Pe32Plus { load_base: u64, loader: PeLoaderModel },
    Cartridge { load_base: u64 },
    MappedBoot { entry: u64, memory: BootMemory },
}

impl ImagePlacement {
    pub const fn execution_mode(self) -> ExecutionMode {
        match self {
            Self::Unmapped => ExecutionMode::Unspecified,
            Self::Elf64 { .. } | Self::Pe32Plus { .. } => ExecutionMode::X86Long,
            Self::Cartridge { .. } => ExecutionMode::ArmThumbInterworking,
            Self::MappedBoot { .. } => ExecutionMode::Mips64,
        }
    }

    /// Address bias relative to the runtime image, not its first mapped page.
    pub const fn load_base(self) -> u64 {
        match self {
            Self::Elf64 { load_base, .. } | Self::Pe32Plus { load_base, .. } | Self::Cartridge { load_base } => load_base,
            Self::MappedBoot { .. } | Self::Unmapped => 0,
        }
    }

    /// Byte-reading does not assume the boot payload stays immutable at run time.
    pub fn same_mapping(self, other: Self) -> bool {
        match (self, other) {
            (Self::MappedBoot { entry: a, .. }, Self::MappedBoot { entry: b, .. }) => a == b,
            (a, b) => a == b,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ElfPlacement { Fixed, PositionIndependent }

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RelroModel { NotAssumed, ProtectedFullPages }

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PltGotModel { BoundPltMutableResolverSlots }

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PeLoaderModel { BoundIatMutableDelayAndLoaderSlots }

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "policy", rename_all = "snake_case", deny_unknown_fields)]
pub enum BootMemory { Mutable, ImmutablePayload, ImmutableRanges { ranges_sha1: [u8; 20] } }

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ExecutionMode { #[default] Unspecified, X86Long, ArmThumbInterworking, Mips64 }

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SnapshotView { #[default] Canonical, Unconditional, FactGuided }

impl SnapshotView {
    pub const fn as_str(self) -> &'static str {
        match self { Self::Canonical => "canonical", Self::Unconditional => "unconditional", Self::FactGuided => "fact_guided" }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MxcsrAssumption {
    #[default]
    Checked,
    /// A precondition at each modeled operation, not just at function entry.
    DefaultControlsAtOpSites,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnalysisAssumptions {
    #[serde(with = "Frame")]
    pub frame: FrameContract,
    /// Register visibility on faults; not an access bus or RAM policy.
    #[serde(with = "Memory")]
    pub memory: MemoryContract,
    pub memory_bus: MemoryBusPolicy,
    pub assume_aligned_loads: bool,
    pub assume_default_mxcsr: MxcsrAssumption,
    pub private_stack_values: bool,
    pub sat_indirect: bool,
    pub leaf_vtables: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub vptr_immutable_post_ctor: bool,
    pub seed_parameter_tables: bool,
    pub rtti_catalog_truncated: bool,
}

impl AnalysisAssumptions {
    pub(crate) fn conservative_host_observations(self) -> bool {
        self.frame == FrameContract::StrictFlatMemory || self.memory == MemoryContract::PreciseFaults
    }
}

#[derive(Serialize, Deserialize)]
#[serde(remote = "FrameContract", rename_all = "snake_case")]
enum Frame { AbiPrivateLocals, StrictFlatMemory }

#[derive(Serialize, Deserialize)]
#[serde(remote = "MemoryContract", rename_all = "snake_case")]
enum Memory { Normal, PreciseFaults }

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EntryIdentity {
    pub entry: Pc,
    pub sha1: String,
}
