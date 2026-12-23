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
    #[serde(flatten, with = "observation")]
    pub assumptions: AnalysisAssumptions,
    pub declared: Vec<EntryIdentity>,
    /// Typed allocation declarations, a sorted subset of `declared`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub allocators: Vec<(Pc, ir_analysis::project::Allocation)>,
    pub proved: Vec<EntryIdentity>,
    pub linked_exports: Vec<LinkedLibrary>,
    /// Placed identity of each bound, declaration-backed factory, sorted by import PC.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub linked_factories: Vec<(crate::LinkedStamp, ir_analysis::memory::Freshness)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub linked_installations: Vec<(Pc, crate::InstalledProducer)>,
    /// Placed identity of each bound, modeled, non-retiring linked import
    /// eligible as a post-capture `CapturedTarget` crossing, sorted by binding PC.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub linked_captured_helpers: Vec<LinkedCapturedHelper>,
}

/// Replay-bound identity of a linked import eligible as a post-capture
/// `CapturedTarget` crossing.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LinkedCapturedHelper {
    pub binding: Pc,
    pub entry: Pc,
}

/// Query-time authority. None of these decisions is part of the archive.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IdentityMismatch { Digest, Isa, Abi }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AdmissionRejection {
    Placement, ImageAdmission, Mxcsr, Alignment, PrivateValues,
    Memory, Frame, View, Declarations, Receipts, Replaced, NoObserver,
}

pub type Capability = Result<(), AdmissionRejection>;

/// Only a matched analysis contract and concrete loader evidence can grant
/// authority to consume numeric premises. This is not a readonly-memory grant.
#[derive(Clone, Copy)]
pub struct AdmittedNumeric<'a>(&'a [crate::PublishedSummary]);

#[derive(Clone, Copy)]
pub enum NumericAdmission<'a> {
    Admitted(AdmittedNumeric<'a>),
    Withheld(NumericRejection),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NumericRejection {
    MissingMatchedElf,
    MissingConcreteEvidence,
    Contract(AdmissionRejection),
}

impl std::fmt::Display for NumericRejection {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MissingMatchedElf => out.write_str("missing matched cartridge ELF"),
            Self::MissingConcreteEvidence => out.write_str("missing concrete immutable bytes or verified code"),
            Self::Contract(reason) => write!(out, "numeric contract mismatch: {reason:?}"),
        }
    }
}

impl Serialize for NumericRejection {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

impl<'a> NumericAdmission<'a> {
    pub fn token(self) -> Option<AdmittedNumeric<'a>> {
        match self { Self::Admitted(token) => Some(token), Self::Withheld(_) => None }
    }

    pub fn rejection(self) -> Option<NumericRejection> {
        match self { Self::Admitted(_) => None, Self::Withheld(reason) => Some(reason) }
    }
}

impl AdmittedNumeric<'_> {
    // Row identity, not PC or structural equality: two indexes can have the
    // same entries and different premises. Borrowing keeps the slice stable.
    fn contains(self, row: &crate::PublishedSummary) -> bool {
        self.0.as_ptr_range().contains(&std::ptr::from_ref(row))
    }

    pub fn callers(self, row: &crate::PublishedSummary) -> Option<&crate::CallerRanges> {
        self.contains(row).then_some(row).and_then(|f| f.joined().caller_ranges.as_ref())
    }

    pub fn returns(self, row: &crate::PublishedSummary) -> Option<&crate::ReturnRange> {
        self.contains(row).then_some(row).and_then(|f| f.transfers().return_range.as_ref())
    }
}

/// Each consumer asks for the premises it needs. In particular a positive
/// observation is not permission to change register dataflow.
#[derive(Clone, Copy)]
pub struct AdmissionCapabilities<'a>(pub &'a SemanticContract);

pub struct RegisterContext<'a> {
    pub placement: ImagePlacement,
    pub admission: Option<ImageAdmission>,
    pub view: ir_analysis::view::IrView,
    pub aligned: bool,
    pub mxcsr: MxcsrAssumption,
    pub memory: MemoryContract,
    pub bus: MemoryBusPolicy,
    pub frame: FrameContract,
    pub declared: &'a [EntryIdentity],
    pub declaration_count: Option<usize>,
}

impl AdmissionCapabilities<'_> {
    pub fn identity(self, sha1: &str, isa: &str, abi: &str) -> Result<(), IdentityMismatch> {
        if !self.0.sha1.eq_ignore_ascii_case(sha1) { return Err(IdentityMismatch::Digest); }
        if self.0.isa != isa { return Err(IdentityMismatch::Isa); }
        if self.0.abi != abi { return Err(IdentityMismatch::Abi); }
        Ok(())
    }

    pub fn placement(self, placement: ImagePlacement) -> Capability {
        (self.0.placement == placement).then_some(()).ok_or(AdmissionRejection::Placement)
    }

    pub fn executable(self, placement: ImagePlacement, mxcsr: MxcsrAssumption) -> Capability {
        self.placement(placement)?;
        (self.0.assumptions.assume_default_mxcsr == mxcsr).then_some(()).ok_or(AdmissionRejection::Mxcsr)
    }

    /// Check cheap premises before requesting hashes of the live image.
    fn numeric_requirements(self, placement: ImagePlacement, aligned: bool,
        mxcsr: MxcsrAssumption) -> Result<ImageAdmission, AdmissionRejection> {
        self.executable(placement, mxcsr)?;
        let a = self.0.assumptions;
        if a.assume_aligned_loads != aligned { return Err(AdmissionRejection::Alignment); }
        if a.private_stack_values { return Err(AdmissionRejection::PrivateValues); }
        if a.memory != MemoryContract::Normal || a.memory_bus != MemoryBusPolicy::PlainRam { return Err(AdmissionRejection::Memory); }
        if a.frame != FrameContract::AbiPrivateLocals { return Err(AdmissionRejection::Frame); }
        Ok(self.0.admission)
    }

    pub fn numeric(index: &crate::Index, placement: ImagePlacement, aligned: bool, mxcsr: MxcsrAssumption,
        evidence: impl FnOnce() -> Result<ImageAdmission, NumericRejection>) -> NumericAdmission<'_> {
        let caps = AdmissionCapabilities(&index.header.semantic_contract);
        let expected = match caps.numeric_requirements(placement, aligned, mxcsr) {
            Ok(expected) if expected.code_sha256.is_some() => expected,
            Ok(_) => return NumericAdmission::Withheld(NumericRejection::MissingConcreteEvidence),
            Err(reason) => return NumericAdmission::Withheld(NumericRejection::Contract(reason)),
        };
        match evidence() {
            Ok(actual) if actual == expected => NumericAdmission::Admitted(AdmittedNumeric(&index.functions)),
            Ok(_) => NumericAdmission::Withheld(NumericRejection::Contract(AdmissionRejection::ImageAdmission)),
            Err(reason) => NumericAdmission::Withheld(reason),
        }
    }

    /// Fault and frame policy required before policy-dependent architectural
    /// host-observer bits (`arch_host_observer`) apply to a live module.
    pub fn observer_contract(self, memory: MemoryContract, bus: MemoryBusPolicy, frame: FrameContract,
        aligned: bool, mxcsr: MxcsrAssumption) -> Capability {
        let a = self.0.assumptions;
        if a.memory != memory || a.memory_bus != bus { return Err(AdmissionRejection::Memory); }
        if a.frame != frame { return Err(AdmissionRejection::Frame); }
        if a.assume_aligned_loads != aligned { return Err(AdmissionRejection::Alignment); }
        if a.assume_default_mxcsr != mxcsr { return Err(AdmissionRejection::Mxcsr); }
        Ok(())
    }

    /// Positive host evidence survives an incompatible analysis contract for
    /// unconditional callbacks; policy-dependent `arch_host_observer` requires
    /// matching fault/frame assumptions. A locally substituted body supersedes it.
    pub fn observer(row: &crate::PublishedSummary, link_mode: Option<bool>, replaced: bool, matching_policy: bool) -> Capability {
        if replaced { return Err(AdmissionRejection::Replaced); }
        let e = &row.machine().effects;
        let mode = row.local().effects_mode.filter(|mode| Some(mode.bit) == link_mode);
        (e.barrier || e.device_read || e.device_write || e.trap_resumes
            || matching_policy && mode.map_or(e.arch_host_observer, |mode| mode.arch_host_observer))
            .then_some(()).ok_or(AdmissionRejection::NoObserver)
    }

    pub fn register_transfer(self, live: RegisterContext<'_>) -> Capability {
        let c = self.0;
        if live.view != ir_analysis::view::IrView::Canonical || c.view != SnapshotView::Canonical {
            return Err(AdmissionRejection::View);
        }
        self.executable(live.placement, live.mxcsr)?;
        if live.admission != Some(c.admission) { return Err(AdmissionRejection::ImageAdmission); }
        if live.aligned || c.assumptions.assume_aligned_loads { return Err(AdmissionRejection::Alignment); }
        if live.bus != MemoryBusPolicy::PlainRam || c.assumptions.memory_bus != live.bus
            || live.memory != MemoryContract::Normal || c.assumptions.memory != live.memory {
            return Err(AdmissionRejection::Memory);
        }
        if c.assumptions.frame != live.frame { return Err(AdmissionRejection::Frame); }
        if c.declared != live.declared || live.declaration_count.is_some_and(|n| n != c.declared.len()) {
            return Err(AdmissionRejection::Declarations);
        }
        if !c.proved.is_empty() {
            return Err(AdmissionRejection::Receipts);
        }
        Ok(())
    }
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

    pub(crate) fn linked_captured_helper(&self, binding: Pc) -> Option<LinkedCapturedHelper> {
        let i = self.linked_captured_helpers.binary_search_by_key(&binding, |h| h.binding).ok()?;
        Some(self.linked_captured_helpers[i])
    }

    pub(crate) fn exclusive_allocator(&self, entry: Pc) -> bool {
        self.allocators.binary_search_by_key(&entry, |pair| pair.0).is_ok_and(|i| self.allocators[i].1.exclusive())
    }

    pub(crate) fn factory_origin(&self, witness: &crate::LinkedStamp) -> Option<&ir_analysis::memory::Freshness> {
        let key = |link: &crate::LinkedStamp| (link.binding, link.stamp.offset);
        let i = self.linked_factories.binary_search_by_key(&key(witness), |(link, _)| key(link)).ok()?;
        let (link, exported) = &self.linked_factories[i];
        (link == witness).then_some(exported)
    }

    pub(crate) fn matches_factory(&self, witness: &crate::LinkedStamp, origin: &ir_analysis::memory::Freshness) -> bool {
        let Some(exported) = self.factory_origin(witness) else { return false };
        // A forwarding wrapper can change the return aliases and add a null
        // exit, but cannot change the allocation or increase its extent.
        (match (&origin.fresh_except_escaped_to, &exported.fresh_except_escaped_to) {
            (Some(current), Some(old)) => current.publications == old.publications && current.extends(old),
            (None, None) => true,
            _ => false,
        }) && (origin.depth == exported.depth && origin.aliases == exported.aliases && origin.nullable == exported.nullable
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
        let a = self.admission;
        let bound = match a.split_views_sha256 {
            Some(digest) => matches!(self.placement, ImagePlacement::Elf64 { .. } | ImagePlacement::Pe32Plus { .. })
                && a.code_sha256.is_some() && (a.readonly_sha256.is_some() || a.eval_readonly_sha256.is_none())
                && digest == a.split_digest(),
            None => a.readonly_sha256 == a.eval_readonly_sha256,
        };
        if !bound { return Err("unbound concrete readonly admission".into()); }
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
        for library in &self.linked_exports { library.validate()?; }
        self.validate_installed_bindings(objects)?;
        if !self.linked_factories.is_sorted_by(|a, b| a.0.binding < b.0.binding || a.0.binding == b.0.binding
            && a.0.entry == b.0.entry && a.1 == b.1 && a.0.stamp.offset < b.0.stamp.offset)
            || self.linked_factories.iter().any(|(link, origin)| {
            let s = link.stamp;
            !s.returned || !origin.valid_escape() || !origin.contains_slot(s.offset) || s.register != origin.register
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
    /// Distinct loader policies commit to the ordered pair even if project
    /// restrictions leave the same byte spans in both views.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub split_views_sha256: Option<[u8; 32]>,
    pub code_sha256: Option<[u8; 32]>,
}

impl ImageAdmission {
    fn split_digest(&self) -> [u8; 32] {
        crate::session::sha256::serialized(("executable-views-v3", self.readonly_sha256, self.eval_readonly_sha256))
    }

    /// The caller must enforce this view during analysis, not merely when
    /// consuming the archive. Static-only substitutions are not numeric facts.
    pub fn with_eval_readonly(mut self, spans: &[(u64, &[u8])]) -> Self {
        self.eval_readonly_sha256 = Self::from_ranges(&[], spans).readonly_sha256;
        // A literal call can still use a synthetic binding after every
        // import word has been clipped out of the dispatch view.
        self.split_views_sha256 = Some(self.split_digest());
        self
    }

    pub fn from_ranges(code: &[CodeRange], readonly: &[(u64, &[u8])]) -> Self {
        Self::from_scoped_ranges(code, &[], readonly)
    }

    /// Also records root-specific decode windows as (owner, start, end).
    pub fn from_scoped_ranges(code: &[CodeRange], scopes: &[(Pc, u64, u64)], readonly: &[(u64, &[u8])]) -> Self {
        use arch_common::sha256::Sha256;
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
        let readonly_sha256 = arch_common::sha256::readonly_spans(readonly.iter().copied());
        Self { readonly_sha256, eval_readonly_sha256: readonly_sha256, split_views_sha256: None, code_sha256 }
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
    #[serde(default, skip_serializing_if = "super::is_false")]
    pub observed_vptr_stability: bool,
    pub seed_parameter_tables: bool,
    pub rtti_catalog_truncated: bool,
}

// Derive the descriptor from the live policy instead of keeping a second,
// independently mutable copy of the observation contract in the header.
mod observation {
    use super::*;

    #[derive(Serialize, Deserialize)]
    struct Bound {
        assumptions: AnalysisAssumptions,
        observation_descriptor: Vec<u8>,
    }

    pub(super) fn serialize<S: serde::Serializer>(a: &AnalysisAssumptions, s: S) -> Result<S::Ok, S::Error> {
        Bound { assumptions: *a, observation_descriptor: a.observation_descriptor() }.serialize(s)
    }

    pub(super) fn deserialize<'de, D: serde::Deserializer<'de>>(d: D) -> Result<AnalysisAssumptions, D::Error> {
        let Bound { assumptions, observation_descriptor } = Bound::deserialize(d)?;
        if observation_descriptor != assumptions.observation_descriptor() {
            return Err(serde::de::Error::custom("observation descriptor disagrees with analysis assumptions"));
        }
        Ok(assumptions)
    }
}

impl AnalysisAssumptions {
    pub(crate) fn observation_descriptor(self) -> Vec<u8> {
        use ir_core::observation::{HostBus, ObservationContract};
        let bus = match self.memory_bus {
            MemoryBusPolicy::PlainRam => HostBus::PlainRam,
            MemoryBusPolicy::GenericBus => HostBus::GenericBus,
        };
        ObservationContract::canonical(self.memory, bus).descriptor()
    }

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

#[test]
fn admission_separates_numeric_and_register_authority_from_observation() {
    let mut contract = SemanticContract::new(&"a".repeat(40), "gba", "aapcs", ImagePlacement::Cartridge { load_base: 0 });
    contract.assumptions.frame = FrameContract::AbiPrivateLocals;
    let live = || RegisterContext {
        placement: contract.placement, admission: Some(contract.admission), view: ir_analysis::view::IrView::Canonical,
        aligned: false, mxcsr: MxcsrAssumption::Checked, memory: MemoryContract::Normal,
        frame: FrameContract::AbiPrivateLocals, bus: MemoryBusPolicy::PlainRam,
        declared: &[], declaration_count: None,
    };
    let caps = AdmissionCapabilities(&contract);
    assert_eq!(caps.identity(&"A".repeat(40), "gba", "aapcs"), Ok(()));
    assert_eq!(caps.identity(&contract.sha1, "gba", "o32"), Err(IdentityMismatch::Abi));
    assert_eq!(caps.placement(ImagePlacement::Unmapped), Err(AdmissionRejection::Placement));
    assert_eq!(caps.register_transfer(live()), Ok(()));
    assert_eq!(caps.register_transfer(RegisterContext { declaration_count: Some(1), ..live() }), Err(AdmissionRejection::Declarations));
    fn numeric(index: &crate::Index) -> NumericAdmission<'_> {
        let c = &index.header.semantic_contract;
        AdmissionCapabilities::numeric(index, c.placement, false, MxcsrAssumption::Checked, || Ok(c.admission))
    }
    let mut index = crate::Index::default();
    index.header.semantic_contract = contract.clone();
    assert_eq!(numeric(&index).rejection(), Some(NumericRejection::MissingConcreteEvidence));
    index.header.semantic_contract.admission.code_sha256 = Some([7; 32]);
    index.functions.push({
        let mut fixture = crate::PublishedSummary::fixture();
        fixture.edit_joined().caller_ranges = Some(crate::CallerRanges { sites: 1, callers_closed: false, registers: vec![] });
        fixture.edit_transfers().return_range = Some(crate::ReturnRange { registers: vec![], link_mode: None });
        fixture
    });
    let foreign = index.functions.clone();
    let token = numeric(&index).token().expect("verified code");
    assert!(token.callers(&index.functions[0]).is_some() && token.returns(&index.functions[0]).is_some());
    assert!(token.callers(&foreign[0]).is_none() && token.returns(&foreign[0]).is_none());
    index.header.semantic_contract.view = SnapshotView::FactGuided;
    assert!(numeric(&index).token().is_some());
    assert_eq!(AdmissionCapabilities(&index.header.semantic_contract).register_transfer(live()), Err(AdmissionRejection::View));
    index.header.semantic_contract.assumptions.private_stack_values = true;
    assert_eq!(numeric(&index).rejection(), Some(NumericRejection::Contract(AdmissionRejection::PrivateValues)));
    let mut row = crate::PublishedSummary::fixture();
    row.edit_machine().effects.device_read = true;
    assert_eq!(AdmissionCapabilities::observer(&row, None, false, false), Ok(()));
    assert_eq!(AdmissionCapabilities::observer(&row, None, true, true), Err(AdmissionRejection::Replaced));
    let mut policy_row = crate::PublishedSummary::fixture();
    policy_row.edit_machine().effects.arch_host_observer = true;
    assert_eq!(AdmissionCapabilities::observer(&policy_row, None, false, false), Err(AdmissionRejection::NoObserver));
    assert_eq!(AdmissionCapabilities::observer(&policy_row, None, false, true), Ok(()));
}
