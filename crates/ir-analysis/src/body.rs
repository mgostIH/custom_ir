//! Verified bodies, analysis contexts, and owner-scoped views of module analysis facts.
//!
//! Only module analysis can lend facts, and only for the life of its owner.
//! ```compile_fail
//! use ir_analysis::body::{AnalyzedBody, CanonicalBody};
//! fn skip_analysis(body: CanonicalBody) -> AnalyzedBody<'static> { body.into() }
//! ```
//! ```compile_fail
//! use ir_analysis::body::AnalyzedBody;
//! fn leak<'a>(body: AnalyzedBody<'a>) -> AnalyzedBody<'static> { body }
//! ```
//! ```compile_fail
//! use ir_analysis::body::CanonicalBody;
//! use ir_core::provenance::Provenance;
//! fn replace(body: &mut CanonicalBody, p: Provenance) { body.provenance = p; }
//! ```
//! ```compile_fail
//! use ir_analysis::body::{CanonicalBody, LiftedBody};
//! fn promote(declared: CanonicalBody) -> LiftedBody { declared.into() }
//! ```
//! ```compile_fail
//! use ir_analysis::body::LiftedBody;
//! fn bypass(raw: ir_core::ast::Function) -> LiftedBody { raw.into() }
//! ```
//! ```
//! use ir_analysis::body::{AnalyzedBody, AnalyzedModule, BodyOrigin, CanonicalBody, LiftedBody};
//! use ir_core::{ast::Function, provenance::{Address, Provenance}};
//! fn borrow(m: &AnalyzedModule, at: Address) -> Option<AnalyzedBody<'_>> { m.analyzed_body(at) }
//! fn retain<'a>(view: AnalyzedBody<'a>) -> AnalyzedBody<'a> { view }
//! fn source(body: &CanonicalBody) -> &Provenance { body.provenance() }
//! fn declared(at: Address, f: Function) -> Result<(), ir_analysis::BodyError> {
//!     assert_eq!(CanonicalBody::declared(at, f)?.origin(), BodyOrigin::Declared);
//!     Ok(())
//! }
//! fn lift(decoded: LiftedBody) -> CanonicalBody { decoded.into_canonical() }
//! ```
use std::{
    collections::{BTreeMap, BTreeSet, btree_map::Entry},
    fmt,
    sync::Arc,
};

use arch_common::Abi;
use crate::encoding::Encoder;
use ir_core::{
    ast::{BlockId, Function, ValueId},
    provenance::{Address, Bundle, ExitRole, Provenance, Site, SiteOrigin},
    verified::{OwnedVerifiedFunction, VerifyError},
};
use ir_passes::{ObservationContract, ReadOnlyImage};

use crate::{
    Analysis, AnalysisError, CallInfo, ConstantAccess, ImmutableLiteral, Node, Signature, StridedAccess, frame,
    module, value,
};

/// Which IR representation an analysis consumed.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum BodyView {
    #[default]
    Canonical,
    Rewritten,
    Declared,
    Guarded,
}

impl BodyView {
    const fn tag(self) -> u8 {
        match self {
            Self::Canonical => 0,
            Self::Rewritten => 1,
            Self::Declared => 2,
            Self::Guarded => 3,
        }
    }
}

/// Identity of the semantic contract under which a body was analyzed.
/// Kept separate from [`BodyId`] so identical IR analyzed under a different ABI,
/// frame contract, memory contract, read-only image, or view is never conflated.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct AnalysisContext {
    digest: [u8; 32],
}

fn abi_context_digest(a: &Abi<'_>) -> [u8; 32] {
    use arch_common::{ArgBankLayout, CodePointerKind, PointerDisplacement, ReturnAddress};
    // Frozen V31 analysis-context ABI encoding: matches pre-cutover `abi_key(abi, &[])`
    // byte-for-byte so Receipt version bumps never perturb V31 `AnalysisContext` or SCC keys.
    let mut e = Encoder(arch_common::sha256::Sha256::new());
    e.0.update(b"custom-ir-receipts-v3\0");
    e.u32(1);
    e.bytes(b"abi");
    e.u16(a.stack_pointer.0);
    e.option(a.program_counter, |e, r| e.u16(r.0));
    e.u16(a.stack_alignment);
    e.option(a.entry_stack, |e, c| {
        e.u16(c.modulus);
        e.u16(c.residue);
    });
    e.regs(a.open_call_flags);
    e.u16(a.call_return_stack_adjust);
    e.u16(a.call_stack_home);
    e.u16(a.pointer_width.bits());
    match a.pointer_displacement {
        PointerDisplacement::Native => e.tag(0),
        PointerDisplacement::SignExtended(w) => {
            e.tag(1);
            e.u16(w.bits());
        }
    }
    match a.return_address {
        ReturnAddress::None => e.tag(0),
        ReturnAddress::Stack { context, endian } => {
            e.tag(1);
            e.u32(context.0);
            e.endian(endian);
        }
        ReturnAddress::Link { reg, contexts } => {
            e.tag(2);
            e.u16(reg.0);
            e.seq(contexts, |e, c| e.u32(c.0));
        }
        ReturnAddress::Interwork { reg } => {
            e.tag(3);
            e.u16(reg.0);
        }
    }
    e.tag(match a.code_pointer {
        CodePointerKind::None => 0,
        CodePointerKind::X86Long => 1,
        CodePointerKind::GbaInterwork => 2,
        CodePointerKind::MipsO32 => 3,
    });
    e.tag(match a.literal_pool_address {
        None => 0,
        Some(arch_common::LiteralPoolKind::GbaPcRelativeWord) => 1,
    });
    for bank in [a.args, a.results, a.fp_args, a.fp_results, a.callee_saved] {
        e.regs(bank);
    }
    e.tag(match a.arg_banks {
        ArgBankLayout::Independent => 0,
        ArgBankLayout::PositionalPaired => 1,
        ArgBankLayout::LeadingFpPrefix => 2,
    });
    // Trailing empty register-bank sequence from `abi_key(abi, &[])`.
    e.u64(0);
    e.digest()
}

impl AnalysisContext {
    /// Compute a context digest hashing the full read-only image contents (when present).
    pub fn from_image(
        abi: &Abi<'_>,
        frame_contract: frame::FrameContract,
        observation: &ObservationContract,
        image: Option<&ReadOnlyImage<'_>>,
        view: BodyView,
    ) -> Self {
        let mut e = Encoder::domain(b"custom-ir-analysis-context-v1");
        e.bytes(abi.name.as_bytes());
        e.bytes(&abi_context_digest(abi));
        e.tag(match frame_contract {
            frame::FrameContract::AbiPrivateLocals => 0,
            frame::FrameContract::StrictFlatMemory => 1,
        });
        e.bytes(&observation.descriptor());
        e.tag(view.tag());
        e.option(image, |e, img| e.seq(img.ranges(), |e, &(base, bytes)| {
            e.u64(base);
            e.bytes(bytes);
        }));
        Self { digest: e.digest() }
    }

    pub fn digest(&self) -> &[u8; 32] { &self.digest }
}

/// Semantic identity, not an analysis key or a live proof owner. Like receipt
/// IR, it deliberately excludes `function.name`: names belong to catalog
/// metadata, and renaming a symbol must not change the body it identifies.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct BodyId {
    address: Address,
    digest: [u8; 32],
}

impl BodyId {
    pub fn digest(&self) -> &[u8; 32] { &self.digest }

    fn compute(
        address: Address,
        function: &Function,
        provenance: &Provenance,
        metadata: &BodyMetadata,
        explicit_map: Option<&BTreeMap<ValueId, ValueId>>,
    ) -> ([u8; 32], Self) {
        let mut e = Encoder::domain(b"custom-ir-body-source-v1");
        e.address(address);
        e.ir(function);
        e.tag(match metadata.origin {
            BodyOrigin::Decoded => 0, BodyOrigin::Declared => 1, BodyOrigin::Standalone => 2,
        });
        e.len(provenance.len());
        for (&site, bundle) in provenance {
            e.site(site);
            e.seq(bundle, |e, source| {
                e.address(source.address);
                e.bytes(&source.bytes);
            });
        }
        // Resolve local ordinals, including origins with no corresponding bytes.
        e.len(provenance.records().count());
        for (site, record) in provenance.records() {
            let (origin, role) = (record.origin(), record.role());
            e.site(site);
            e.tag(match origin {
                SiteOrigin::Original(_) => 0, SiteOrigin::Derived(_) => 1, SiteOrigin::Synthetic => 2,
            });
            if let Some(machine) = origin.machine() {
                e.address(machine.window_address);
                e.site(machine.original_local_site);
                e.u32(machine.phase);
            }
            e.option(role, |e, role| match role {
                ExitRole::Taken => e.tag(0),
                ExitRole::Fallthrough => e.tag(1),
                ExitRole::Call => e.tag(2),
                ExitRole::Resume => e.tag(3),
                ExitRole::Internal => e.tag(4),
                ExitRole::Dispatch(block) => { e.tag(5); e.u32(block.0); }
            });
        }
        e.seq(&metadata.windows, |e, &(start, last)| { e.address(start); e.u64(last); });
        e.len(metadata.folded_writes.len());
        for (&site, value) in &metadata.folded_writes {
            e.site(site);
            e.u32(value.0);
        }
        e.tag(metadata.static_only_reads as u8);
        // Includes the normalized replay layout bound during verification.
        e.bytes(&metadata.observation.descriptor());
        let source_digest = e.digest();
        let mut e = Encoder::domain(b"custom-ir-canonical-body-v1");
        e.bytes(&source_digest);
        // The verified definition inventory already occurs in IR order. A
        // complete explicit identity map has the same encoding as an implicit one.
        e.option(explicit_map.filter(|map| !identity_map(function, map)), |e, entries| {
            e.len(entries.len());
            for (from, to) in entries {
                e.u32(from.0);
                e.u32(to.0);
            }
        });
        (source_digest, Self { address, digest: e.digest() })
    }
}

fn identity_map(f: &Function, map: &BTreeMap<ValueId, ValueId>) -> bool {
    let count = f.params.len() + f.blocks.iter().map(|b| {
        b.params.len() + b.insts.iter().map(|i| i.results.len()).sum::<usize>()
    }).sum::<usize>();
    // CanonicalMap::new checked that all keys exist and are unique.
    map.len() == count && map.iter().all(|(from, to)| from == to)
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub enum BodyError {
    Verify(VerifyError),
    InvalidProvenanceSite { address: Address, site: Site },
    InvalidProvenanceRole { address: Address, site: Site },
    InvalidCanonicalMap { address: Address, value: ValueId },
    DuplicateBody { address: Address },
    BodyMismatch { expected: BodyId, actual: BodyId },
    ContextMismatch { expected: AnalysisContext, actual: AnalysisContext },
    MissingBody { address: Address },
    Analysis(AnalysisError),
}

impl fmt::Display for BodyError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Verify(err) => write!(out, "invalid IR: {err}"),
            Self::InvalidProvenanceSite { address, site } => {
                write!(out, "invalid provenance site {site:?} in body at {address:?}")
            }
            Self::InvalidProvenanceRole { address, site } => {
                write!(out, "exit role is only valid on terminators, not {site:?} in body at {address:?}")
            }
            Self::InvalidCanonicalMap { address, value } => {
                write!(out, "undefined or duplicate canonical value {value:?} in body at {address:?}")
            }
            Self::DuplicateBody { address } => write!(out, "duplicate body at {address:?}"),
            Self::BodyMismatch { expected, actual } => {
                write!(out, "body mismatch: expected {expected:?}, got {actual:?}")
            }
            Self::ContextMismatch { expected, actual } => {
                write!(out, "analysis context mismatch: expected {expected:?}, got {actual:?}")
            }
            Self::MissingBody { address } => write!(out, "missing body at {address:?}"),
            Self::Analysis(err) => write!(out, "analysis failed: {err}"),
        }
    }
}

impl std::error::Error for BodyError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Verify(err) => Some(err),
            Self::Analysis(err) => Some(err),
            Self::InvalidProvenanceSite { .. }
            | Self::InvalidProvenanceRole { .. }
            | Self::InvalidCanonicalMap { .. }
            | Self::DuplicateBody { .. }
            | Self::BodyMismatch { .. }
            | Self::ContextMismatch { .. }
            | Self::MissingBody { .. } => None,
        }
    }
}

/// An explicit SSA remapping within one canonical body. Each source and each target is unique.
/// For unremapped bodies (`CanonicalBody::new`), no map is allocated on the heap.
#[derive(Clone, Debug)]
pub struct CanonicalMap {
    owner: BodyId,
    source_digest: [u8; 32],
    entries: Option<Arc<BTreeMap<ValueId, ValueId>>>,
}

impl CanonicalMap {
    /// Validate an explicit, possibly partial remapping against this body's definitions.
    pub fn new(
        body: &CanonicalBody,
        mappings: impl IntoIterator<Item = (ValueId, ValueId)>,
    ) -> Result<Self, BodyError> {
        let mut entries = BTreeMap::new();
        let mut targets = BTreeSet::new();
        let invalid = |value| BodyError::InvalidCanonicalMap {
            address: body.address(),
            value,
        };
        for (from, to) in mappings {
            if body.verified().value_def(from).is_none() {
                return Err(invalid(from));
            }
            if body.verified().value_def(to).is_none() || !targets.insert(to) {
                return Err(invalid(to));
            }
            match entries.entry(from) {
                Entry::Vacant(entry) => {
                    entry.insert(to);
                }
                Entry::Occupied(_) => return Err(invalid(from)),
            }
        }
        Ok(Self {
            owner: body.id(),
            source_digest: body.canonical_map.source_digest,
            entries: Some(Arc::new(entries)),
        })
    }

    pub fn is_identity(&self) -> bool {
        self.entries.is_none()
    }

    pub fn get(&self, value: ValueId) -> Option<ValueId> {
        match &self.entries {
            Some(entries) => entries.get(&value).copied(),
            None => Some(value),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum BodyOrigin { Decoded, Declared, Standalone }

#[derive(Debug, Eq, PartialEq)]
struct BodyMetadata {
    origin: BodyOrigin,
    // Run-local admission authority, not part of the L1 content digest. Kept
    // on the sealed owner so projecting a new Discovery cannot shed it.
    snapshot_bound: bool,
    observation: ObservationContract,
    windows: Vec<(Address, u64)>,
    folded_writes: BTreeMap<Site, ValueId>,
    static_only_reads: bool,
}

/// The verified output of machine discovery. There is deliberately no public
/// constructor from IR, site annotations, or a declaration.
pub struct LiftedBody {
    address: Address,
    verified: OwnedVerifiedFunction,
    provenance: Provenance,
    metadata: BodyMetadata,
}

impl LiftedBody {
    pub(crate) fn decoded(address: Address, body: ir_passes::VerifiedBody, windows: Vec<(Address, u64)>,
        folded_writes: BTreeMap<Site, ValueId>, static_only_reads: bool) -> Self {
        let (verified, provenance, observation) = body.into_verified();
        Self { address, verified, provenance, metadata: BodyMetadata {
            origin: BodyOrigin::Decoded, snapshot_bound: false, observation, windows, folded_writes, static_only_reads,
        } }
    }

    pub fn into_canonical(self) -> CanonicalBody {
        CanonicalBody::assemble(self.address, self.verified, self.provenance, self.metadata, None)
            .expect("an identity map cannot mismatch its own verified body")
    }
}

pub type BodyMap = BTreeMap<Address, std::sync::Arc<CanonicalBody>>;

/// Read-only, zero-copy projections used by generic IR consumers. Raw IR
/// maps remain valid inputs; a body map never projects mutable references.
pub trait BodyTable<T> {
    fn get(&self, address: &Address) -> Option<&T>;
    fn iter(&self) -> TableIter<'_, T>;
    fn first_at_or_after(&self, address: Address) -> Option<&Address>;
    fn body_id(&self, _address: &Address) -> Option<BodyId> { None }
    /// Retain the verified allocation behind a projection, never a reconstructed raw map.
    fn owner(&self, _address: &Address) -> Option<&Arc<CanonicalBody>> { None }
}

pub enum TableIter<'a, T> {
    Raw(std::collections::btree_map::Iter<'a, Address, T>),
    Bodies(std::collections::btree_map::Iter<'a, Address, std::sync::Arc<CanonicalBody>>, fn(&CanonicalBody) -> &T),
}

impl<'a, T> Iterator for TableIter<'a, T> {
    type Item = (&'a Address, &'a T);
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Raw(iter) => iter.next(),
            Self::Bodies(iter, project) => iter.next().map(|(a, body)| (a, project(body))),
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        match self { Self::Raw(iter) => iter.size_hint(), Self::Bodies(iter, _) => iter.size_hint() }
    }
}
impl<T> ExactSizeIterator for TableIter<'_, T> {}

impl<T> BodyTable<T> for BTreeMap<Address, T> {
    fn get(&self, a: &Address) -> Option<&T> { self.get(a) }
    fn iter(&self) -> TableIter<'_, T> { TableIter::Raw(self.iter()) }
    fn first_at_or_after(&self, address: Address) -> Option<&Address> { self.range(address..).next().map(|(a, _)| a) }
}

macro_rules! projection {
    ($owner:ty, $value:ty, $project:ident) => {
        impl BodyTable<$value> for $owner {
            fn get(&self, a: &Address) -> Option<&$value> { self.bodies.get(a).map(|body| body.$project()) }
            fn iter(&self) -> TableIter<'_, $value> { TableIter::Bodies(self.bodies.iter(), CanonicalBody::$project) }
            fn first_at_or_after(&self, address: Address) -> Option<&Address> {
                self.bodies.range(address..).next().map(|(a, _)| a)
            }
            fn body_id(&self, a: &Address) -> Option<BodyId> {
                self.bodies.get(a).map(|body| body.id())
            }
            fn owner(&self, a: &Address) -> Option<&Arc<CanonicalBody>> {
                self.bodies.get(a)
            }
        }
    };
}
/// An analysis region owns exactly one table of verified bodies. Raw IR and
/// provenance views borrow the same entries, including during SCC splitting.
#[derive(Default)]
pub struct BodyRegion {
    pub bodies: BodyMap,
}
projection!(BodyRegion, Function, function);
projection!(BodyRegion, Provenance, provenance);
projection!(crate::discover::Discovery, Function, function);
projection!(crate::discover::Discovery, Provenance, provenance);
projection!(crate::view::PreparedModule<'_>, Function, function);
projection!(crate::view::PreparedModule<'_>, Provenance, provenance);

impl<T> dyn BodyTable<T> + '_ {
    pub fn keys(&self) -> impl ExactSizeIterator<Item = &Address> { self.iter().map(|(a, _)| a) }
    pub fn values(&self) -> impl ExactSizeIterator<Item = &T> { self.iter().map(|(_, v)| v) }
    pub fn len(&self) -> usize { self.iter().len() }
    pub fn is_empty(&self) -> bool { self.len() == 0 }
    pub fn contains_key(&self, a: &Address) -> bool { self.get(a).is_some() }
}
impl<T> std::ops::Index<&Address> for dyn BodyTable<T> + '_ {
    type Output = T;
    fn index(&self, a: &Address) -> &T { self.get(a).expect("body table entry") }
}
impl<'a, T: 'a> IntoIterator for &'a (dyn BodyTable<T> + '_) {
    type Item = (&'a Address, &'a T);
    type IntoIter = TableIter<'a, T>;
    fn into_iter(self) -> Self::IntoIter { self.iter() }
}

/// Verified IR and its site-indexed provenance. Site validation checks that each
/// key exists in the IR; the caller must still supply the correct source bytes.
#[derive(Debug)]
pub struct CanonicalBody {
    id: BodyId,
    verified: Arc<OwnedVerifiedFunction>,
    provenance: Arc<Provenance>,
    metadata: Arc<BodyMetadata>,
    canonical_map: CanonicalMap,
}

/// Run-local admission witness. Retains neither IR nor source bytes. Only
/// the exact verified content can recover the admitted body's authority.
pub struct BodySeal {
    metadata: Arc<BodyMetadata>,
    map: CanonicalMap,
}

impl BodySeal {
    pub fn id(&self) -> BodyId { self.map.owner }
    pub fn admitted_windows(&self) -> &[(Address, u64)] { &self.metadata.windows }

    pub fn restore(&self, function: Function, source: Provenance) -> Result<CanonicalBody, BodyError> {
        let verified = OwnedVerifiedFunction::bind(function, self.metadata.observation.layout().cloned())
            .map_err(BodyError::Verify)?;
        let body = CanonicalBody::assemble(self.id().address, verified, source,
            Arc::clone(&self.metadata), Some(self.map.clone()))?;
        if body.id() != self.id() {
            return Err(BodyError::BodyMismatch { expected: self.id(), actual: body.id() });
        }
        Ok(body)
    }
}

impl AsRef<CanonicalBody> for CanonicalBody {
    fn as_ref(&self) -> &Self { self }
}

impl CanonicalBody {
    pub fn new(
        address: Address,
        function: Function,
        provenance: Provenance,
    ) -> Result<Self, BodyError> {
        Self::build(address, function, provenance, None)
    }

    pub fn with_canonical_map(
        address: Address,
        function: Function,
        provenance: Provenance,
        canonical_map: CanonicalMap,
    ) -> Result<Self, BodyError> {
        Self::build(address, function, provenance, Some(canonical_map))
    }

    fn build(
        address: Address,
        function: Function,
        provenance: Provenance,
        canonical_map: Option<CanonicalMap>,
    ) -> Result<Self, BodyError> {
        let verified = OwnedVerifiedFunction::verify(function).map_err(BodyError::Verify)?;
        let metadata = BodyMetadata { origin: BodyOrigin::Standalone, snapshot_bound: false, observation: ir_passes::CANONICAL.clone(),
            windows: Vec::new(), folded_writes: BTreeMap::new(), static_only_reads: false };
        Self::assemble(address, verified, provenance, metadata, canonical_map)
    }

    pub fn declared(address: Address, function: Function) -> Result<Self, BodyError> {
        let verified = OwnedVerifiedFunction::verify(function).map_err(BodyError::Verify)?;
        let metadata = BodyMetadata { origin: BodyOrigin::Declared, snapshot_bound: false, observation: ir_passes::CANONICAL.clone(),
            windows: Vec::new(), folded_writes: BTreeMap::new(), static_only_reads: false };
        Self::assemble(address, verified, Provenance::new(), metadata, None)
    }

    pub fn standalone(address: Address, body: ir_passes::VerifiedBody) -> Self {
        Self::standalone_with_authority(address, body, false)
    }

    pub fn standalone_with_authority(address: Address, body: ir_passes::VerifiedBody, static_only_reads: bool) -> Self {
        let (verified, provenance, observation) = body.into_verified();
        let metadata = BodyMetadata { origin: BodyOrigin::Standalone, snapshot_bound: false, observation,
            windows: Vec::new(), folded_writes: BTreeMap::new(), static_only_reads };
        Self::assemble(address, verified, provenance, metadata, None).expect("verified standalone body")
    }

    fn assemble(address: Address, verified: OwnedVerifiedFunction, provenance: Provenance,
        metadata: impl Into<Arc<BodyMetadata>>, canonical_map: Option<CanonicalMap>) -> Result<Self, BodyError> {
        let metadata = metadata.into();
        let function = verified.function();
        for (site, record) in provenance.records() {
            if matches!((site, record), (Site::Inst(..), ir_core::provenance::OriginRecord::Term { .. })) {
                return Err(BodyError::InvalidProvenanceRole { address, site });
            }
        }
        for site in provenance.keys().copied().chain(provenance.records().map(|(site, ..)| site)) {
            let valid = match site {
                Site::Inst(block, idx) => function.blocks.get(block.0 as usize).is_some_and(|b| idx < b.insts.len()),
                Site::Term(block) => (block.0 as usize) < function.blocks.len(),
            };
            if !valid { return Err(BodyError::InvalidProvenanceSite { address, site }); }
        }
        let entries = canonical_map.as_ref().and_then(|map| map.entries.as_deref());
        let (source_digest, id) = BodyId::compute(address, function, &provenance, &metadata, entries);
        if let Some(map) = &canonical_map && (map.owner.address != address || map.source_digest != source_digest) {
            return Err(BodyError::BodyMismatch { expected: id, actual: map.owner });
        }
        Ok(Self { id, verified: Arc::new(verified), provenance: Arc::new(provenance), metadata,
            canonical_map: CanonicalMap { owner: id, source_digest, entries: canonical_map.and_then(|m| m.entries) } })
    }

    pub fn seal(&self) -> BodySeal {
        BodySeal { metadata: Arc::clone(&self.metadata), map: self.canonical_map.clone() }
    }

    pub(crate) fn shared_verified(&self) -> Arc<OwnedVerifiedFunction> { Arc::clone(&self.verified) }

    pub fn origin(&self) -> BodyOrigin { self.metadata.origin }

    /// A snapshot decode is still `Decoded`, but cannot admit static image facts.
    pub fn is_snapshot_bound(&self) -> bool { self.metadata.snapshot_bound }

    /// Called only on fresh machine discovery, before any owner or seal escapes.
    pub(crate) fn bind_snapshot(body: &mut Arc<Self>) {
        let body = Arc::get_mut(body).expect("unpublished discovery body");
        Arc::get_mut(&mut body.metadata).expect("unpublished body metadata").snapshot_bound = true;
    }

    pub fn observation(&self) -> &ObservationContract { &self.metadata.observation }
    pub fn admitted_windows(&self) -> &[(Address, u64)] { &self.metadata.windows }
    pub fn static_only_reads(&self) -> bool { self.metadata.static_only_reads }
    pub fn folded_writes(&self) -> &BTreeMap<Site, ValueId> { &self.metadata.folded_writes }
    pub fn shared_provenance(&self) -> std::sync::Arc<Provenance> { self.provenance.clone() }

    pub fn unwrap_parts(body: std::sync::Arc<Self>) -> (Function, Provenance) {
        match std::sync::Arc::try_unwrap(body) {
            Ok(body) => body.into_parts(),
            Err(body) => (body.function().clone(), body.provenance().clone()),
        }
    }

    pub fn id(&self) -> BodyId {
        self.id
    }

    pub fn address(&self) -> Address {
        self.id.address
    }

    pub fn verified(&self) -> &OwnedVerifiedFunction {
        &self.verified
    }

    pub fn function(&self) -> &Function {
        self.verified.function()
    }

    pub fn into_parts(self) -> (Function, Provenance) {
        let function = Arc::try_unwrap(self.verified)
            .map_or_else(|v| v.function().clone(), OwnedVerifiedFunction::into_function);
        (function, Arc::unwrap_or_clone(self.provenance))
    }

    pub fn provenance(&self) -> &Provenance {
        &self.provenance
    }

    pub fn canonical_map(&self) -> &CanonicalMap {
        &self.canonical_map
    }

    /// Resolve a value through the canonical map, returning `None` if `value` is
    /// not defined in this body (even for unremapped identity bodies).
    pub fn canonical_value(&self, value: ValueId) -> Option<ValueId> {
        self.verified.value_def(value)?;
        self.canonical_map.get(value)
    }

    pub fn lookup_provenance(&self, site: Site) -> Option<&Bundle> {
        self.provenance.get(&site)
    }
}

/// Module analysis identity, not a proof owner or a persistent cache key.
/// AnalyzedModule has no external imports or invocation specializations.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct AnalysisKey {
    pub body: BodyId,
    pub context: AnalysisContext,
    peers: [u8; 32],
    max_nodes: usize,
}

/// A zero-copy view of the facts produced for this module's exact canonical body
/// and analysis context.
pub struct AnalyzedBody<'m> {
    body: &'m CanonicalBody,
    key: AnalysisKey,
    analysis: &'m Analysis,
}

impl<'m> AnalyzedBody<'m> {
    pub fn key(&self) -> AnalysisKey { self.key }

    pub fn body(&self) -> &'m CanonicalBody {
        self.body
    }

    pub fn context(&self) -> AnalysisContext {
        self.key.context
    }

    pub fn address(&self) -> Address {
        self.body.address()
    }

    pub fn id(&self) -> BodyId {
        self.body.id()
    }

    pub fn signature(&self) -> Option<&'m Signature> {
        self.analysis.signatures.get(&self.address())
    }

    pub fn frame(&self) -> Option<&'m frame::Frame> {
        self.analysis.frames.get(&self.address())
    }

    pub fn return_stack_delta(&self) -> Option<i64> {
        self.analysis.return_stack_delta(self.address())
    }

    pub fn value_node(&self, value: ValueId) -> Option<Node> {
        self.body.verified().value_def(value)?;
        self.analysis.values.get(&(self.address(), value)).copied()
    }

    pub fn call(&self, block: BlockId) -> Option<&'m CallInfo> {
        self.analysis.calls.get(&(self.address(), block))
    }

    pub fn constant_access(&self, site: Site) -> Option<&'m ConstantAccess> {
        self.analysis.constant_accesses.get(&(self.address(), site))
    }

    pub fn immutable_literal(&self, site: Site) -> Option<&'m ImmutableLiteral> {
        self.analysis.immutable_literals.get(&(self.address(), site))
    }

    pub fn strided(&self, site: Site) -> Option<&'m StridedAccess> {
        self.analysis.strided.get(&(self.address(), site))
    }

    pub fn values(&self) -> Option<&'m value::ValueAnalysis> {
        self.analysis.ranges.get(&self.address())
    }

    pub fn return_values(&self) -> Option<&'m value::ReturnValues> {
        self.analysis.return_values.get(&self.address()).map(AsRef::as_ref)
    }

    pub fn is_unmodeled(&self) -> bool {
        self.analysis.unmodeled.contains(&self.address())
    }

    pub fn verify_owner(&self, expected: &CanonicalBody) -> Result<(), BodyError> {
        let actual = self.body;
        if expected.id() != actual.id() {
            return Err(BodyError::BodyMismatch {
                expected: expected.id(),
                actual: actual.id(),
            });
        }
        if std::ptr::eq(expected, actual) {
            return Ok(());
        }
        let same_map = match (&expected.canonical_map.entries, &actual.canonical_map.entries) {
            (None, None) => true,
            (Some(a), Some(b)) => a == b,
            (Some(explicit), None) | (None, Some(explicit)) => identity_map(expected.function(), explicit),
        };
        let (a, b) = (expected.function(), actual.function());
        if a.params == b.params && a.returns == b.returns && a.blocks == b.blocks
            && expected.metadata == actual.metadata
            && expected.provenance == actual.provenance
            && same_map
        {
            Ok(())
        } else {
            Err(BodyError::BodyMismatch {
                expected: expected.id(),
                actual: actual.id(),
            })
        }
    }

    pub fn verify_context(&self, expected: AnalysisContext) -> Result<(), BodyError> {
        if self.key.context == expected {
            Ok(())
        } else {
            Err(BodyError::ContextMismatch {
                expected,
                actual: self.key.context,
            })
        }
    }

    /// Verify that the view matches this owner body and analysis context.
    /// Does not bind interprocedural peer bodies; not a cross-module reuse key.
    pub fn verify_owner_and_context(
        &self,
        expected_body: &CanonicalBody,
        expected_context: AnalysisContext,
    ) -> Result<(), BodyError> {
        self.verify_owner(expected_body)?;
        self.verify_context(expected_context)
    }
}

/// Analyzed facts, their contract context, and the canonical bodies they were derived from.
pub struct AnalyzedModule {
    bodies: BTreeMap<Address, CanonicalBody>,
    peers: [u8; 32],
    max_nodes: usize,
    context: AnalysisContext,
    analysis: Analysis,
}

impl fmt::Debug for AnalyzedModule {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        struct BodyIds<'a>(&'a BTreeMap<Address, CanonicalBody>);
        impl fmt::Debug for BodyIds<'_> {
            fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
                out.debug_map()
                    .entries(self.0.iter().map(|(addr, body)| (addr, body.id())))
                    .finish()
            }
        }
        out.debug_struct("AnalyzedModule")
            .field("context", &self.context)
            .field("body_ids", &BodyIds(&self.bodies))
            .finish_non_exhaustive()
    }
}

impl AnalyzedModule {
    pub fn analyze(
        bodies: Vec<CanonicalBody>,
        abi: &Abi<'_>,
        max_nodes: usize,
        frame_contract: frame::FrameContract,
        readonly: &[(u64, &[u8])],
    ) -> Result<Self, BodyError> {
        Self::analyze_with_contracts(
            bodies,
            abi,
            max_nodes,
            frame_contract,
            &ir_passes::CANONICAL,
            BodyView::Canonical,
            readonly,
        )
    }

    pub fn analyze_with_contracts(
        bodies: Vec<CanonicalBody>,
        abi: &Abi<'_>,
        max_nodes: usize,
        frame_contract: frame::FrameContract,
        observation: &ObservationContract,
        view: BodyView,
        readonly: &[(u64, &[u8])],
    ) -> Result<Self, BodyError> {
        let mut by_address = BTreeMap::new();
        for body in bodies {
            let address = body.address();
            match by_address.entry(address) {
                Entry::Vacant(entry) => {
                    entry.insert(body);
                }
                Entry::Occupied(_) => return Err(BodyError::DuplicateBody { address }),
            }
        }
        let image = ReadOnlyImage::new(readonly)
            .map_err(|error| BodyError::Analysis(AnalysisError::Internal(error)))?;
        let image = (!image.is_empty()).then_some(&image);
        let context = AnalysisContext::from_image(abi, frame_contract, observation, image, view);
        let analysis =
            module::analyze_canonical(&by_address, abi, max_nodes, frame_contract, image)
                .map_err(BodyError::Analysis)?;
        let mut peers = Encoder::domain(b"custom-ir-analysis-peers-v1");
        peers.len(by_address.len());
        for body in by_address.values() { peers.bytes(body.id().digest()); }
        Ok(Self {
            peers: peers.digest(), max_nodes,
            bodies: by_address,
            context,
            analysis,
        })
    }

    pub fn context(&self) -> AnalysisContext {
        self.context
    }

    pub fn bodies(&self) -> &BTreeMap<Address, CanonicalBody> {
        &self.bodies
    }

    pub fn body(&self, addr: Address) -> Option<&CanonicalBody> {
        self.bodies.get(&addr)
    }

    pub fn analyzed_body(&self, addr: Address) -> Option<AnalyzedBody<'_>> {
        self.body(addr).map(|body| AnalyzedBody {
            body,
            key: AnalysisKey { body: body.id(), context: self.context, peers: self.peers, max_nodes: self.max_nodes },
            analysis: &self.analysis,
        })
    }

    pub fn analysis(&self) -> &Analysis {
        &self.analysis
    }

    pub fn into_analysis(self) -> Analysis {
        self.analysis
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::{ast::ContextId, text::parse};

    #[test]
    fn origin_alone_distinguishes_decoded_declared_and_standalone() -> Result<(), Box<dyn std::error::Error>> {
        let at = Address { context: ContextId(0), pc: 0x1000 };
        let f = parse("fn @empty() -> () { entry: ret }")?;
        let verified = ir_passes::VerifiedBody::canonical(f.clone(), Provenance::new())?;
        let decoded = LiftedBody::decoded(at, verified, Vec::new(), BTreeMap::new(), false).into_canonical();
        let declared = CanonicalBody::declared(at, f.clone())?;
        let standalone = CanonicalBody::new(at, f, Provenance::new())?;
        assert_ne!(decoded.id().digest(), declared.id().digest());
        assert_ne!(decoded.id().digest(), standalone.id().digest());
        assert_ne!(declared.id().digest(), standalone.id().digest());
        Ok(())
    }

    #[test]
    fn owner_check_rejects_colliding_ids_with_different_contents()
    -> Result<(), Box<dyn std::error::Error>> {
        let address = Address {
            context: ContextId(0),
            pc: 0x1000,
        };
        let function = parse("fn @original(%0: bv32) -> bv32 {\n bb0:\n ret %0\n}")?;
        let original = CanonicalBody::new(address, function.clone(), Provenance::new())?;
        let mut other_function = function.clone();
        other_function.blocks[0].term = ir_core::ast::Term::TrapExit(ir_core::ast::TrapReason::Unimplemented);
        let different_ir = CanonicalBody::new(address, other_function, Provenance::new())?;
        let different_provenance = CanonicalBody::new(
            address,
            function.clone(),
            Provenance::from([(Site::Term(BlockId(0)), Bundle::default())]),
        )?;
        let map = CanonicalMap::new(&original, [])?;
        let different_map =
            CanonicalBody::with_canonical_map(address, function, Provenance::new(), map)?;
        let module = AnalyzedModule::analyze(
            vec![original],
            &arch_common::abi::AAPCS,
            1_000,
            frame::FrameContract::default(),
            &[],
        )?;
        let analyzed = module.analyzed_body(address).ok_or("missing analyzed body")?;
        for mut different in [different_ir, different_provenance, different_map] {
            different.id = analyzed.id();
            assert_eq!(
                analyzed.verify_owner(&different),
                Err(BodyError::BodyMismatch {
                    expected: analyzed.id(),
                    actual: analyzed.id(),
                })
            );
        }
        Ok(())
    }

    #[test]
    fn context_check_rejects_same_ir_under_different_contracts()
    -> Result<(), Box<dyn std::error::Error>> {
        let address = Address {
            context: ContextId(0),
            pc: 0x1000,
        };
        let function = parse("fn @same(%0: bv32) -> bv32 {\n bb0:\n ret %0\n}")?;
        let body = CanonicalBody::new(address, function, Provenance::new())?;
        let module = AnalyzedModule::analyze(
            vec![body],
            &arch_common::abi::AAPCS,
            1_000,
            frame::FrameContract::AbiPrivateLocals,
            &[],
        )?;
        let analyzed = module.analyzed_body(address).ok_or("missing analyzed body")?;
        let expected_body = analyzed.body();
        let exact = AnalysisContext::from_image(
            &arch_common::abi::AAPCS,
            frame::FrameContract::AbiPrivateLocals,
            &ir_passes::CANONICAL,
            None,
            BodyView::Canonical,
        );
        analyzed.verify_owner_and_context(expected_body, exact)?;

        let diff_frame = AnalysisContext::from_image(
            &arch_common::abi::AAPCS,
            frame::FrameContract::StrictFlatMemory,
            &ir_passes::CANONICAL,
            None,
            BodyView::Canonical,
        );
        let diff_mem = AnalysisContext::from_image(
            &arch_common::abi::AAPCS,
            frame::FrameContract::AbiPrivateLocals,
            &ObservationContract::canonical(ir_core::MemoryContract::PreciseFaults, ir_passes::HostBus::GenericBus),
            None,
            BodyView::Canonical,
        );
        let diff_view = AnalysisContext::from_image(
            &arch_common::abi::AAPCS,
            frame::FrameContract::AbiPrivateLocals,
            &ir_passes::CANONICAL,
            None,
            BodyView::Guarded,
        );
        let ro_bytes = [0x11u8, 0x22, 0x33, 0x44];
        let ro_ranges = [(0x0800_0000u64, ro_bytes.as_slice())];
        let ro_img = ReadOnlyImage::new(&ro_ranges)?;
        let diff_ro = AnalysisContext::from_image(
            &arch_common::abi::AAPCS,
            frame::FrameContract::AbiPrivateLocals,
            &ir_passes::CANONICAL,
            Some(&ro_img),
            BodyView::Canonical,
        );
        for wrong in [diff_frame, diff_mem, diff_view, diff_ro] {
            assert_eq!(
                analyzed.verify_owner_and_context(expected_body, wrong),
                Err(BodyError::ContextMismatch {
                    expected: wrong,
                    actual: exact,
                })
            );
        }
        Ok(())
    }
}
