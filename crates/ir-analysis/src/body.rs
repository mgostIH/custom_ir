//! Verified bodies and owner-scoped views of module analysis facts.
use std::{
    collections::{BTreeMap, BTreeSet, btree_map::Entry},
    fmt,
    io::Write as _,
};

use arch_common::{Abi, image_sha1};
use ir_core::{
    ast::{BlockId, Function, ValueId},
    provenance::{Address, Bundle, Provenance, Site},
    verified::{OwnedVerifiedFunction, VerifyError},
};
use ir_passes::ReadOnlyImage;

use crate::{
    Analysis, AnalysisError, CallInfo, ConstantAccess, ImmutableLiteral, Node, Signature, StridedAccess, frame,
    module, value,
};

/// The address and content identity of a canonical IR body, provenance, and SSA map.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct BodyId {
    address: Address,
    digest: [u8; 20],
}

impl BodyId {
    fn with_map(
        address: Address,
        mut bytes: Vec<u8>,
        entries: &BTreeMap<ValueId, ValueId>,
    ) -> Self {
        bytes.extend_from_slice(&(entries.len() as u64).to_le_bytes());
        for (from, to) in entries {
            bytes.extend_from_slice(&from.0.to_le_bytes());
            bytes.extend_from_slice(&to.0.to_le_bytes());
        }
        Self {
            address,
            digest: image_sha1(&bytes),
        }
    }
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub enum BodyError {
    Verify(VerifyError),
    InvalidProvenanceSite { address: Address, site: Site },
    InvalidCanonicalMap { address: Address, value: ValueId },
    DuplicateBody { address: Address },
    BodyMismatch { expected: BodyId, actual: BodyId },
    MissingBody { address: Address },
    Analysis(AnalysisError),
}

impl fmt::Display for BodyError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Verify(err) => write!(out, "invalid IR: {err}"),
            Self::InvalidProvenanceSite { address, site } => {
                write!(
                    out,
                    "invalid provenance site {site:?} in body at {address:?}"
                )
            }
            Self::InvalidCanonicalMap { address, value } => {
                write!(
                    out,
                    "undefined or duplicate canonical value {value:?} in body at {address:?}"
                )
            }
            Self::DuplicateBody { address } => write!(out, "duplicate body at {address:?}"),
            Self::BodyMismatch { expected, actual } => {
                write!(out, "body mismatch: expected {expected:?}, got {actual:?}")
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
            | Self::MissingBody { .. } => None,
        }
    }
}

/// An SSA remapping within one canonical body. Each source and each target is unique.
#[derive(Clone, Debug)]
pub struct CanonicalMap {
    owner: BodyId,
    // The address and pre-map content identify where these remappings are valid.
    source_digest: [u8; 20],
    entries: BTreeMap<ValueId, ValueId>,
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
            entries,
        })
    }

    pub fn get(&self, value: ValueId) -> Option<ValueId> {
        self.entries.get(&value).copied()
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
        // Length-prefix the canonical IR text in place, followed by counted
        // provenance records and, later, the sorted, counted SSA map.
        let mut bytes = vec![0; 8];
        write!(bytes, "{function}").expect("writing to a Vec is infallible");
        let text_len = (bytes.len() - 8) as u64;
        bytes[..8].copy_from_slice(&text_len.to_le_bytes());
        bytes.extend_from_slice(&(provenance.len() as u64).to_le_bytes());
        for (&site, bundle) in &provenance {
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
            bytes.extend_from_slice(&block.0.to_le_bytes());
            bytes.push(u8::from(inst.is_some()));
            if let Some(idx) = inst {
                bytes.extend_from_slice(&(idx as u64).to_le_bytes());
            }
            bytes.extend_from_slice(&(bundle.len() as u64).to_le_bytes());
            for source in &**bundle {
                bytes.extend_from_slice(&source.address.context.0.to_le_bytes());
                bytes.extend_from_slice(&source.address.pc.to_le_bytes());
                bytes.extend_from_slice(&(source.bytes.len() as u64).to_le_bytes());
                bytes.extend_from_slice(&source.bytes);
            }
        }
        let source_digest = image_sha1(&bytes);
        let entries = if let Some(map) = canonical_map {
            if map.owner.address != address || map.source_digest != source_digest {
                return Err(BodyError::BodyMismatch {
                    expected: BodyId::with_map(address, bytes, &map.entries),
                    actual: map.owner,
                });
            }
            map.entries
        } else {
            function
                .params
                .iter()
                .chain(function.blocks.iter().flat_map(|b| {
                    b.params
                        .iter()
                        .chain(b.insts.iter().flat_map(|i| &i.results))
                }))
                .map(|b| (b.id, b.id))
                .collect()
        };
        let id = BodyId::with_map(address, bytes, &entries);
        Ok(Self {
            id,
            verified,
            provenance,
            canonical_map: CanonicalMap {
                owner: id,
                source_digest,
                entries,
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

    pub fn provenance(&self) -> &Provenance {
        &self.provenance
    }

    pub fn canonical_map(&self) -> &CanonicalMap {
        &self.canonical_map
    }

    pub fn lookup_provenance(&self, site: Site) -> Option<&Bundle> {
        self.provenance.get(&site)
    }
}

/// A zero-copy view of the facts produced for this module's exact canonical body.
pub struct AnalyzedBody<'m> {
    body: &'m CanonicalBody,
    analysis: &'m Analysis,
}

impl<'m> AnalyzedBody<'m> {
    pub fn body(&self) -> &'m CanonicalBody {
        self.body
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
        self.analysis
            .immutable_literals
            .get(&(self.address(), site))
    }

    pub fn strided(&self, site: Site) -> Option<&'m StridedAccess> {
        self.analysis.strided.get(&(self.address(), site))
    }

    pub fn values(&self) -> Option<&'m value::ValueAnalysis> {
        self.analysis.ranges.get(&self.address())
    }

    pub fn return_values(&self) -> Option<&'m value::ReturnValues> {
        self.analysis
            .return_values
            .get(&self.address())
            .map(AsRef::as_ref)
    }

    pub fn is_unmodeled(&self) -> bool {
        self.analysis.unmodeled.contains(&self.address())
    }

    pub fn verify_owner(&self, expected: &CanonicalBody) -> Result<(), BodyError> {
        let actual = self.body;
        if expected.id() == actual.id()
            && (std::ptr::eq(expected, actual)
                || (expected.function() == actual.function()
                    && expected.provenance == actual.provenance
                    && expected.canonical_map.entries == actual.canonical_map.entries))
        {
            Ok(())
        } else {
            Err(BodyError::BodyMismatch {
                expected: expected.id(),
                actual: actual.id(),
            })
        }
    }
}

/// Analyzed facts and the canonical bodies they were derived from.
pub struct AnalyzedModule {
    bodies: BTreeMap<Address, CanonicalBody>,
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
        let analysis =
            module::analyze_canonical(&by_address, abi, max_nodes, frame_contract, image)
                .map_err(BodyError::Analysis)?;
        Ok(Self {
            bodies: by_address,
            analysis,
        })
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
        let analyzed = module
            .analyzed_body(address)
            .ok_or("missing analyzed body")?;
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
}
