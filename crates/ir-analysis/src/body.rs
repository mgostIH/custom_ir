//! Verified bodies, analysis contexts, and owner-scoped views of module analysis facts.
use std::{
    collections::{BTreeMap, BTreeSet, btree_map::Entry},
    fmt,
    hash::{Hash, Hasher},
};

use arch_common::{Abi, ArgBankLayout, PointerDisplacement, ReturnAddress, Sha1};
use ir_core::{
    ast::{BlockId, Function, ValueId},
    provenance::{Address, Bundle, Provenance, Site},
    verified::{OwnedVerifiedFunction, VerifyError},
};
use ir_passes::{MemoryContract, ReadOnlyImage};

use crate::{
    Analysis, AnalysisError, CallInfo, ConstantAccess, ImmutableLiteral, Node, Signature, StridedAccess, frame,
    module, value,
};

struct Sha1Hasher(Sha1);

impl Hasher for Sha1Hasher {
    fn write(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
    }

    fn finish(&self) -> u64 {
        unreachable!("use finish_digest instead")
    }
}

/// Which IR representation an analysis consumed.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum BodyView {
    #[default]
    Canonical,
    Rewritten,
    Declared,
    Guarded,
    Stateful,
}

impl BodyView {
    const fn tag(self) -> u8 {
        match self {
            Self::Canonical => 0,
            Self::Rewritten => 1,
            Self::Declared => 2,
            Self::Guarded => 3,
            Self::Stateful => 4,
        }
    }
}

/// Identity of the semantic contract under which a body was analyzed.
/// Kept separate from [`BodyId`] so identical IR analyzed under a different ABI,
/// frame contract, memory contract, read-only image, or view is never conflated.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct AnalysisContext {
    digest: [u8; 20],
}

impl AnalysisContext {
    /// Compute a context digest hashing the full read-only image contents (when present).
    pub fn from_image(
        abi: &Abi<'_>,
        frame_contract: frame::FrameContract,
        memory_contract: MemoryContract,
        image: Option<&ReadOnlyImage<'_>>,
        view: BodyView,
    ) -> Self {
        let mut h = Sha1::new();
        hash_abi(&mut h, abi);
        hash_contracts(&mut h, frame_contract, memory_contract, view);
        match image {
            None => h.update_u8(0),
            Some(img) => {
                h.update_u8(1);
                h.update_u64(img.ranges().len() as u64);
                for &(base, bytes) in img.ranges() {
                    h.update_u64(base);
                    h.update_bytes(bytes);
                }
            }
        }
        Self { digest: h.finish() }
    }

    pub fn digest(&self) -> &[u8; 20] {
        &self.digest
    }
}

fn hash_abi(h: &mut Sha1, abi: &Abi<'_>) {
    h.update_bytes(abi.name.as_bytes());
    h.update_u32(u32::from(abi.stack_pointer.0));
    match abi.program_counter {
        None => h.update_u8(0),
        Some(pc) => {
            h.update_u8(1);
            h.update_u32(u32::from(pc.0));
        }
    }
    h.update_u32(u32::from(abi.stack_alignment));
    match abi.entry_stack {
        None => h.update_u8(0),
        Some(c) => {
            h.update_u8(1);
            h.update_u32(u32::from(c.modulus));
            h.update_u32(u32::from(c.residue));
        }
    }
    hash_regs(h, abi.open_call_flags);
    h.update_u32(u32::from(abi.call_return_stack_adjust));
    h.update_u32(u32::from(abi.call_stack_home));
    h.update_u32(u32::from(abi.pointer_width.bits()));
    match abi.pointer_displacement {
        PointerDisplacement::Native => h.update_u8(0),
        PointerDisplacement::SignExtended(width) => {
            h.update_u8(1);
            h.update_u32(u32::from(width.bits()));
        }
    }
    match abi.return_address {
        ReturnAddress::None => h.update_u8(0),
        ReturnAddress::Stack { context, endian } => {
            h.update_u8(1);
            h.update_u32(context.0);
            h.update_u8(match endian {
                ir_core::ast::Endian::Little => 0,
                ir_core::ast::Endian::Big => 1,
            });
        }
        ReturnAddress::Link { reg, contexts } => {
            h.update_u8(2);
            h.update_u32(u32::from(reg.0));
            h.update_u64(contexts.len() as u64);
            for ctx in contexts {
                h.update_u32(ctx.0);
            }
        }
        ReturnAddress::Interwork { reg } => {
            h.update_u8(3);
            h.update_u32(u32::from(reg.0));
        }
    }
    hash_code_pointer(h, abi.code_pointer);
    hash_literal_pool(h, abi.literal_pool_address);
    hash_regs(h, abi.args);
    hash_regs(h, abi.results);
    hash_regs(h, abi.fp_args);
    hash_regs(h, abi.fp_results);
    h.update_u8(match abi.arg_banks {
        ArgBankLayout::Independent => 0,
        ArgBankLayout::PositionalPaired => 1,
        ArgBankLayout::LeadingFpPrefix => 2,
    });
    hash_regs(h, abi.callee_saved);
}

pub(crate) const CODE_POINTER_PROBES: [u64; 14] = [
    0,
    1,
    2,
    3,
    4,
    5,
    0xffff_fffe,
    0xffff_ffff,
    0x1_0000_0000,
    0x1_0000_0001,
    0x0000_7fff_ffff_ffff,
    0x0000_8000_0000_0000,
    0xffff_8000_0000_0000,
    u64::MAX,
];

/// Compare `code_pointer` callbacks behaviorally rather than by raw pointer
/// address, which `rustc` may duplicate across codegen units in release builds.
pub(crate) fn same_code_pointer(
    a: arch_common::CodePointer,
    b: arch_common::CodePointer,
    entry: Address,
) -> bool {
    CODE_POINTER_PROBES
        .into_iter()
        .chain([entry.pc, entry.pc | 1, entry.pc & !3])
        .all(|probe| a(probe) == b(probe))
}

fn hash_code_pointer(h: &mut Sha1, f: arch_common::CodePointer) {
    for probe in CODE_POINTER_PROBES {
        match f(probe) {
            None => h.update_u8(0),
            Some(addr) => {
                h.update_u8(1);
                h.update_u32(addr.context.0);
                h.update_u64(addr.pc);
            }
        }
    }
}

fn hash_literal_pool(h: &mut Sha1, f: Option<arch_common::LiteralPoolAddress>) {
    let Some(f) = f else {
        h.update_u8(0);
        return;
    };
    h.update_u8(1);
    let thumb = ir_core::provenance::SourceInst {
        address: Address { context: ir_core::ast::ContextId(1), pc: 0x0800_0000 },
        bytes: Box::from([0x00u8, 0x48]),
    };
    let arm = ir_core::provenance::SourceInst {
        address: Address { context: ir_core::ast::ContextId(0), pc: 0x0800_0000 },
        bytes: Box::from([0x00u8, 0x00, 0x9f, 0xe5]),
    };
    let access = ir_core::ast::Access {
        width: ir_core::ast::Width::B32,
        endian: ir_core::ast::Endian::Little,
        align: 1,
    };
    for probe in [&thumb, &arm] {
        match f(probe, access) {
            None => h.update_u8(0),
            Some(addr) => {
                h.update_u8(1);
                h.update_u64(addr);
            }
        }
    }
}

fn hash_regs(h: &mut Sha1, regs: &[ir_core::ast::RegId]) {
    h.update_u64(regs.len() as u64);
    for reg in regs {
        h.update_u32(u32::from(reg.0));
    }
}

fn hash_contracts(
    h: &mut Sha1,
    frame_contract: frame::FrameContract,
    memory_contract: MemoryContract,
    view: BodyView,
) {
    h.update_u8(match frame_contract {
        frame::FrameContract::AbiPrivateLocals => 0,
        frame::FrameContract::StrictFlatMemory => 1,
    });
    h.update_u8(match memory_contract {
        MemoryContract::Normal => 0,
        MemoryContract::PreciseFaults => 1,
    });
    h.update_u8(view.tag());
}

/// The address and content identity of a canonical IR body, provenance, and SSA map.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct BodyId {
    address: Address,
    digest: [u8; 20],
}

impl BodyId {
    fn compute(
        address: Address,
        function: &Function,
        provenance: &Provenance,
        explicit_map: Option<&BTreeMap<ValueId, ValueId>>,
    ) -> ([u8; 20], Self) {
        let mut h = Sha1::new();
        h.update_u32(address.context.0);
        h.update_u64(address.pc);
        {
            let mut hasher = Sha1Hasher(h);
            function.hash(&mut hasher);
            h = hasher.0;
        }
        h.update_u64(provenance.len() as u64);
        for (&site, bundle) in provenance {
            match site {
                Site::Inst(block, idx) => {
                    h.update_u8(1);
                    h.update_u32(block.0);
                    h.update_u64(idx as u64);
                }
                Site::Term(block) => {
                    h.update_u8(0);
                    h.update_u32(block.0);
                }
            }
            h.update_u64(bundle.len() as u64);
            for source in &**bundle {
                h.update_u32(source.address.context.0);
                h.update_u64(source.address.pc);
                h.update_bytes(&source.bytes);
            }
        }
        let source_digest = h.clone().finish();
        match explicit_map {
            None => {
                let mut ids: Vec<ValueId> = function
                    .params
                    .iter()
                    .chain(function.blocks.iter().flat_map(|b| {
                        b.params
                            .iter()
                            .chain(b.insts.iter().flat_map(|i| &i.results))
                    }))
                    .map(|b| b.id)
                    .collect();
                ids.sort_unstable();
                ids.dedup();
                h.update_u64(ids.len() as u64);
                for id in ids {
                    h.update_u32(id.0);
                    h.update_u32(id.0);
                }
            }
            Some(entries) => {
                h.update_u64(entries.len() as u64);
                for (from, to) in entries {
                    h.update_u32(from.0);
                    h.update_u32(to.0);
                }
            }
        }
        (
            source_digest,
            Self {
                address,
                digest: h.finish(),
            },
        )
    }
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub enum BodyError {
    Verify(VerifyError),
    InvalidProvenanceSite { address: Address, site: Site },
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
    source_digest: [u8; 20],
    entries: Option<BTreeMap<ValueId, ValueId>>,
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
            entries: Some(entries),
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

/// Verified IR and its site-indexed provenance. Site validation checks that each
/// key exists in the IR; the caller must still supply the correct source bytes.
#[derive(Debug)]
pub struct CanonicalBody {
    id: BodyId,
    verified: OwnedVerifiedFunction,
    provenance: Provenance,
    canonical_map: CanonicalMap,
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
        let function = verified.function();
        for &site in provenance.keys() {
            let (block, inst) = match site {
                Site::Inst(block, idx) => (block, Some(idx)),
                Site::Term(block) => (block, None),
            };
            if !function
                .blocks
                .get(block.0 as usize)
                .is_some_and(|b| inst.is_none_or(|i| i < b.insts.len()))
            {
                return Err(BodyError::InvalidProvenanceSite { address, site });
            }
        }
        let (source_digest, id) = match canonical_map {
            None => BodyId::compute(address, function, &provenance, None),
            Some(map) => {
                let (source_digest, computed_id) =
                    BodyId::compute(address, function, &provenance, map.entries.as_ref());
                if map.owner.address != address || map.source_digest != source_digest {
                    return Err(BodyError::BodyMismatch {
                        expected: computed_id,
                        actual: map.owner,
                    });
                }
                return Ok(Self {
                    id: computed_id,
                    verified,
                    provenance,
                    canonical_map: CanonicalMap {
                        owner: computed_id,
                        source_digest,
                        entries: map.entries,
                    },
                });
            }
        };
        Ok(Self {
            id,
            verified,
            provenance,
            canonical_map: CanonicalMap {
                owner: id,
                source_digest,
                entries: None,
            },
        })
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
        (self.verified.into_function(), self.provenance)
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

/// A zero-copy view of the facts produced for this module's exact canonical body
/// and analysis context.
pub struct AnalyzedBody<'m> {
    body: &'m CanonicalBody,
    context: AnalysisContext,
    analysis: &'m Analysis,
}

impl<'m> AnalyzedBody<'m> {
    pub fn body(&self) -> &'m CanonicalBody {
        self.body
    }

    pub fn context(&self) -> AnalysisContext {
        self.context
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
            (Some(explicit), None) | (None, Some(explicit)) => {
                let mut count = 0usize;
                let mut all_id = true;
                for id in expected
                    .function()
                    .params
                    .iter()
                    .chain(expected.function().blocks.iter().flat_map(|b| {
                        b.params
                            .iter()
                            .chain(b.insts.iter().flat_map(|i| &i.results))
                    }))
                    .map(|b| b.id)
                {
                    if explicit.get(&id) != Some(&id) {
                        all_id = false;
                        break;
                    }
                    count += 1;
                }
                all_id && explicit.len() == count
            }
        };
        if expected.function() == actual.function()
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
        if self.context == expected {
            Ok(())
        } else {
            Err(BodyError::ContextMismatch {
                expected,
                actual: self.context,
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
            MemoryContract::Normal,
            BodyView::Canonical,
            readonly,
        )
    }

    pub fn analyze_with_contracts(
        bodies: Vec<CanonicalBody>,
        abi: &Abi<'_>,
        max_nodes: usize,
        frame_contract: frame::FrameContract,
        memory_contract: MemoryContract,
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
        let context = AnalysisContext::from_image(abi, frame_contract, memory_contract, image, view);
        let analysis =
            module::analyze_canonical(&by_address, abi, max_nodes, frame_contract, image)
                .map_err(BodyError::Analysis)?;
        Ok(Self {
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
            context: self.context,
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
    fn owner_check_rejects_colliding_ids_with_different_contents()
    -> Result<(), Box<dyn std::error::Error>> {
        let address = Address {
            context: ContextId(0),
            pc: 0x1000,
        };
        let function = parse("fn @original(%0: bv32) -> bv32 {\n bb0:\n ret %0\n}")?;
        let original = CanonicalBody::new(address, function.clone(), Provenance::new())?;
        let mut other_function = function.clone();
        other_function.name.push_str("_other");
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
            &arch_gba::AAPCS,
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
            &arch_gba::AAPCS,
            1_000,
            frame::FrameContract::AbiPrivateLocals,
            &[],
        )?;
        let analyzed = module.analyzed_body(address).ok_or("missing analyzed body")?;
        let expected_body = analyzed.body();
        let exact = AnalysisContext::from_image(
            &arch_gba::AAPCS,
            frame::FrameContract::AbiPrivateLocals,
            MemoryContract::Normal,
            None,
            BodyView::Canonical,
        );
        analyzed.verify_owner_and_context(expected_body, exact)?;

        let diff_frame = AnalysisContext::from_image(
            &arch_gba::AAPCS,
            frame::FrameContract::StrictFlatMemory,
            MemoryContract::Normal,
            None,
            BodyView::Canonical,
        );
        let diff_mem = AnalysisContext::from_image(
            &arch_gba::AAPCS,
            frame::FrameContract::AbiPrivateLocals,
            MemoryContract::PreciseFaults,
            None,
            BodyView::Canonical,
        );
        let diff_view = AnalysisContext::from_image(
            &arch_gba::AAPCS,
            frame::FrameContract::AbiPrivateLocals,
            MemoryContract::Normal,
            None,
            BodyView::Guarded,
        );
        let ro_bytes = [0x11u8, 0x22, 0x33, 0x44];
        let ro_ranges = [(0x0800_0000u64, ro_bytes.as_slice())];
        let ro_img = ReadOnlyImage::new(&ro_ranges)?;
        let diff_ro = AnalysisContext::from_image(
            &arch_gba::AAPCS,
            frame::FrameContract::AbiPrivateLocals,
            MemoryContract::Normal,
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
