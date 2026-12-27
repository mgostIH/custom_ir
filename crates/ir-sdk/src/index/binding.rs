//! Image identity and placement, independent of analysis contracts and live execution.

use std::fmt;

use arch_common::{ImagePlacement, RuntimeVa, Rva, StaticVa, TargetProfile};
use ir_index::Header;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TargetBindError {
    DigestMismatch { expected: String, actual: String },
    IsaMismatch { expected: String, actual: String },
    BaseMismatch { expected: u64, actual: u64 },
    LiveRuntimeRequired,
}

impl fmt::Display for TargetBindError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DigestMismatch { expected, actual } => {
                write!(f, "image SHA-1 mismatch: expected {expected}, got {actual}")
            }
            Self::IsaMismatch { expected, actual } => {
                write!(f, "image ISA mismatch: expected {expected}, got {actual}")
            }
            Self::BaseMismatch { expected, actual } => write!(
                f,
                "image base mismatch: expected {expected:#x}, got {actual:#x}"
            ),
            Self::LiveRuntimeRequired => {
                f.write_str("live runtime requires an explicit execution target")
            }
        }
    }
}

impl std::error::Error for TargetBindError {}

#[derive(Debug)]
pub struct BoundTarget<'i, 'b> {
    profile: TargetProfile,
    placement: ImagePlacement,
    digest: String,
    bytes: &'b [u8],
    index: Option<&'i Header>,
}

impl<'i, 'b> BoundTarget<'i, 'b> {
    pub fn bind(
        profile: TargetProfile,
        placement: ImagePlacement,
        bytes: &'b [u8],
        index: Option<&'i Header>,
    ) -> Result<Self, TargetBindError> {
        let digest = ir_image::hex_digest(arch_common::image_sha1(bytes));
        Self::bind_precomputed(profile, placement, digest, bytes, index)
    }

    /// The digest must be the loader's lowercase SHA-1 of these exact bytes.
    pub(crate) fn bind_precomputed(
        profile: TargetProfile,
        placement: ImagePlacement,
        digest: String,
        bytes: &'b [u8],
        index: Option<&'i Header>,
    ) -> Result<Self, TargetBindError> {
        if let Some(header) = index {
            Self::check_index(profile, &digest, placement.rva_to_static(Rva(0)), header)?;
        }
        Ok(Self {
            profile,
            placement,
            digest,
            bytes,
            index,
        })
    }

    /// The same gate for loaders that retain the file's fingerprint but release the
    /// raw bytes. Only consumers normalizing to link coordinates may omit the base.
    pub(crate) fn check_index(
        profile: TargetProfile,
        digest: &str,
        static_base: Option<StaticVa>,
        header: &Header,
    ) -> Result<(), TargetBindError> {
        let contract = &header.semantic_contract;
        if !contract.sha1.eq_ignore_ascii_case(digest) {
            return Err(TargetBindError::DigestMismatch {
                expected: contract.sha1.clone(),
                actual: digest.into(),
            });
        }
        let isa = profile.isa().as_str();
        if contract.isa != isa {
            return Err(TargetBindError::IsaMismatch {
                expected: contract.isa.clone(),
                actual: isa.into(),
            });
        }
        if let (Some(expected), Some(actual)) = (index_static_base(contract.placement), static_base)
            && expected != actual
        {
            return Err(TargetBindError::BaseMismatch {
                expected: expected.get(),
                actual: actual.get(),
            });
        }
        Ok(())
    }

    pub fn profile(&self) -> TargetProfile {
        self.profile
    }
    pub fn placement(&self) -> &ImagePlacement {
        &self.placement
    }
    pub fn digest(&self) -> &str {
        &self.digest
    }
    pub fn bytes(&self) -> &'b [u8] {
        self.bytes
    }
    pub fn index(&self) -> Option<&'i Header> {
        self.index
    }
    pub fn static_to_runtime(&self, addr: StaticVa) -> Option<RuntimeVa> {
        self.placement.to_runtime(addr)
    }
    pub fn runtime_to_static(&self, addr: RuntimeVa) -> Option<StaticVa> {
        self.placement.to_static(addr)
    }

    pub fn as_analysis(&self) -> AnalysisTarget<'_> {
        AnalysisTarget(self)
    }

    pub fn for_execution(&self, _permission: ExecutionPermission) -> ExecutionTarget<'_> {
        ExecutionTarget(self)
    }
}

pub(crate) fn index_static_base(placement: ir_index::ImagePlacement) -> Option<StaticVa> {
    use ir_index::ImagePlacement::{Cartridge, Elf64, MappedBoot, Pe32Plus, Unmapped};

    match placement {
        Unmapped => None,
        MappedBoot { entry, .. } => Some(StaticVa(entry)),
        Elf64 { load_base, .. } | Pe32Plus { load_base, .. } | Cartridge { load_base } => {
            Some(StaticVa(load_base))
        }
    }
}

/// Static consumers can read the binding but cannot turn it into a live target.
///
/// ```compile_fail
/// use ir_sdk::index::binding::{AnalysisTarget, ExecutionPermission};
/// fn run(target: AnalysisTarget<'_>, permission: ExecutionPermission) {
///     target.for_execution(permission);
/// }
/// ```
#[derive(Clone, Copy)]
pub struct AnalysisTarget<'a>(&'a BoundTarget<'a, 'a>);

impl<'a> AnalysisTarget<'a> {
    pub fn profile(&self) -> TargetProfile {
        self.0.profile()
    }
    pub fn placement(&self) -> &'a ImagePlacement {
        self.0.placement()
    }
    pub fn digest(&self) -> &'a str {
        self.0.digest()
    }
    pub fn bytes(&self) -> &'a [u8] {
        self.0.bytes()
    }
    pub fn index(&self) -> Option<&'a Header> {
        self.0.index()
    }
}

/// Created by the consumer after an explicit opt-in to live execution.
pub struct ExecutionPermission {
    _private: (),
}

impl ExecutionPermission {
    pub fn opt_in() -> Self {
        Self { _private: () }
    }
}

/// Only an explicitly authorized binding can be passed to live execution.
///
/// ```compile_fail
/// use ir_sdk::index::binding::BoundTarget;
/// fn run(target: &BoundTarget<'_, '_>) {
///     target.for_execution();
/// }
/// ```
#[derive(Clone, Copy)]
pub struct ExecutionTarget<'a>(&'a BoundTarget<'a, 'a>);

impl<'a> ExecutionTarget<'a> {
    pub fn as_analysis(&self) -> AnalysisTarget<'a> {
        AnalysisTarget(self.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_index::{ElfPlacement, PltGotModel, RelroModel, SemanticContract};

    const BYTES: &[u8] = b"abc";
    const SHA1: &str = "a9993e364706816aba3e25717850c26c9cd0d89d";
    const PROFILE: TargetProfile = TargetProfile::x86_64_elf();
    const STATIC: StaticVa = StaticVa(0x4000);
    const RUNTIME: RuntimeVa = RuntimeVa(0x8000);

    fn placement() -> ImagePlacement {
        ImagePlacement::new(STATIC, RUNTIME, vec![])
    }

    fn header() -> Header {
        Header {
            semantic_contract: SemanticContract::new(
                &SHA1.to_ascii_uppercase(),
                "x86",
                "sysv",
                ir_index::ImagePlacement::Elf64 {
                    mode: ElfPlacement::PositionIndependent,
                    load_base: STATIC.get(),
                    relro: RelroModel::NotAssumed,
                    pltgot: PltGotModel::BoundPltMutableResolverSlots,
                },
            ),
            ..Header::default()
        }
    }

    #[test]
    fn binds_bytes_to_index_and_translates_at_a_slide() -> Result<(), TargetBindError> {
        let header = header();
        let target = BoundTarget::bind(PROFILE, placement(), BYTES, Some(&header))?;
        let analysis: AnalysisTarget<'_> = target.as_analysis();
        assert_eq!(analysis.profile(), PROFILE);
        assert_eq!(analysis.placement(), &placement());
        assert_eq!(analysis.digest(), SHA1);
        assert_eq!(analysis.bytes(), BYTES);
        assert_eq!(analysis.index(), Some(&header));
        assert_eq!(
            target.static_to_runtime(StaticVa(0x4001)),
            Some(RuntimeVa(0x8001))
        );
        assert_eq!(
            target.runtime_to_static(RuntimeVa(0x8001)),
            Some(StaticVa(0x4001))
        );
        assert_eq!(target.static_to_runtime(StaticVa(0x3fff)), None);
        assert_eq!(target.runtime_to_static(RuntimeVa(0x7fff)), None);
        let execution: ExecutionTarget<'_> = target.for_execution(ExecutionPermission::opt_in());
        assert_eq!(execution.as_analysis().digest(), SHA1);
        Ok(())
    }

    #[test]
    fn rejects_digest_isa_and_static_base_mismatches() {
        let mut header = header();
        header.semantic_contract.sha1 = "0".repeat(40);
        assert_eq!(
            BoundTarget::bind(PROFILE, placement(), BYTES, Some(&header)).expect_err("wrong bytes"),
            TargetBindError::DigestMismatch {
                expected: "0".repeat(40),
                actual: SHA1.into()
            }
        );
        header.semantic_contract.sha1 = SHA1.into();
        header.semantic_contract.isa = "X86".into();
        assert_eq!(
            BoundTarget::bind(PROFILE, placement(), BYTES, Some(&header)).expect_err("wrong ISA"),
            TargetBindError::IsaMismatch {
                expected: "X86".into(),
                actual: "x86".into()
            }
        );
        header.semantic_contract.isa = "x86".into();
        let wrong_base = ImagePlacement::new(StaticVa(0x8000), STATIC.get().into(), vec![]);
        assert_eq!(
            BoundTarget::bind(PROFILE, wrong_base, BYTES, Some(&header))
                .expect_err("wrong static base"),
            TargetBindError::BaseMismatch {
                expected: STATIC.get(),
                actual: 0x8000
            }
        );
    }

    #[test]
    fn unplaced_index_does_not_impose_a_base() -> Result<(), TargetBindError> {
        let mut header = header();
        header.semantic_contract.placement = ir_index::ImagePlacement::Unmapped;
        let target = BoundTarget::bind(PROFILE, placement(), BYTES, Some(&header))?;
        assert_eq!(target.index(), Some(&header));
        Ok(())
    }
}
