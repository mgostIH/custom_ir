//! Typed guest programs (`Program<T>`) and immutable patched revisions (`Revision<T>`).
//!
//! `Base` and `Patched` are distinct type-level states. [`Program::apply_patch`]
//! rejects empty [`PatchSet`]s so a [`Revision<T>`] always represents at least
//! one validated byte edit against its base image.

use std::{marker::PhantomData, path::Path, sync::Arc};

use arch_common::target::{ExecutionPc, MachineTarget};
use ir_core::ast::ContextId;
use ir_image::{
    AdmittedImage, AdmissionPolicy, ImageBytes, ImageRevision, ImageSource, PatchSet, Placement,
    PlacementRequest, RevisionId, admit,
};
use ir_index::GuestDataAddr;

const MAX_IMAGE_FILE_BYTES: u64 = 256 * 1024 * 1024;

use crate::{
    error::{Result, SdkError},
    inspect::{self, ByteSlice, TextSearch, WordFormat, WordsPreview},
    options::ByteLen,
    target::{Elf64, Gba, N64, Pe64, Target, X86Target},
    view::FuncRef,
};

/// Shared immutable backing storage for an admitted base image and its source bytes.
pub(crate) struct BaseData {
    admitted: AdmittedImage,
    /// Original file bytes for ELF/PE or normalized big-endian `.z64` bytes for N64.
    /// `None` for GBA cartridges (owned directly inside `ImageBytes::Gba`).
    source: Option<Arc<[u8]>>,
}

impl BaseData {
    pub(crate) fn new(admitted: AdmittedImage, source: Option<Vec<u8>>) -> Self {
        Self {
            admitted,
            source: source.map(Arc::from),
        }
    }

    pub(crate) fn admitted(&self) -> &AdmittedImage { &self.admitted }
    pub(crate) fn source(&self) -> Option<&Arc<[u8]>> { self.source.as_ref() }
}

mod sealed {
    use ir_image::AdmittedImage;

    pub trait CodeState {
        fn patched_image(&self) -> Option<&AdmittedImage>;
    }
}

/// Sealed state marker distinguishing unmodified [`Base`] images from
/// validated non-empty [`Patched`] revisions.
pub trait CodeState: sealed::CodeState + 'static {}

/// Marker state for an unmodified base image.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Base;

impl sealed::CodeState for Base {
    fn patched_image(&self) -> Option<&AdmittedImage> {
        None
    }
}

impl CodeState for Base {}

/// State holding a validated, non-empty [`ImageRevision`] derived from a base image.
/// Fields are private so callers cannot forge an empty or unvalidated revision.
#[derive(Clone)]
pub struct Patched(Arc<ImageRevision>);

impl sealed::CodeState for Patched {
    fn patched_image(&self) -> Option<&AdmittedImage> {
        Some(self.0.admitted_image())
    }
}

impl CodeState for Patched {}

impl std::fmt::Debug for Patched {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Patched")
            .field("revision_id", &self.0.revision_id())
            .field("effective_sha1", &self.0.effective_sha1())
            .finish()
    }
}

/// A guest image parameterized by target marker `T` and revision state `K`.
pub struct Code<T: Target, K: CodeState> {
    pub(crate) base: Arc<BaseData>,
    pub(crate) kind: K,
    target: PhantomData<T>,
}

/// An unmodified admitted guest program.
pub type Program<T> = Code<T, Base>;

/// An immutable patched revision derived from a [`Program<T>`].
pub type Revision<T> = Code<T, Patched>;

impl<T: Target, K: CodeState + Clone> Clone for Code<T, K> {
    fn clone(&self) -> Self {
        Self {
            base: Arc::clone(&self.base),
            kind: self.kind.clone(),
            target: PhantomData,
        }
    }
}

impl<T: Target, K: CodeState> Code<T, K> {
    /// Borrow the active [`AdmittedImage`] view (base or patched).
    pub fn image(&self) -> &AdmittedImage {
        self.kind.patched_image().unwrap_or_else(|| self.base.admitted())
    }

    /// Bind and revalidate an [`ExecutionPc`] against target `T` within this program or revision.
    pub fn function_at(&self, entry: ExecutionPc) -> Result<FuncRef<'_, T, K>> {
        let addr = entry.address();
        let checked = T::MACHINE
            .pc(addr.context, addr.pc)
            .map_err(|e| SdkError::target(e.to_string()))?;
        Ok(FuncRef::new(self, checked))
    }

    /// Resolve a unique function symbol name from the image's catalog.
    pub fn function_by_name(&self, name: &str) -> Result<FuncRef<'_, T, K>> {
        resolve_symbol(self.image(), T::MACHINE, name).map(|pc| FuncRef::new(self, pc))
    }

    /// Read mapped initial image bytes at `addr` without crossing a section boundary.
    pub fn read_bytes_at(&self, addr: u64, len: ByteLen) -> Result<ByteSlice> {
        let resolved = GuestDataAddr::resolve(self.image().abi(), addr).map_err(SdkError::target)?;
        let preview = inspect::read_bytes(self.image(), resolved, len)?;
        Ok(ByteSlice::from(preview))
    }

    /// Read mapped initial image bytes at `addr` and decode target-endian words.
    pub fn read_words_at(&self, addr: u64, len: ByteLen, format: WordFormat) -> Result<WordsPreview> {
        let resolved = GuestDataAddr::resolve(self.image().abi(), addr).map_err(SdkError::target)?;
        inspect::read_words(self.image(), resolved, len, format)
    }

    /// Start a fluent text literal search over this program or revision.
    pub fn search_text(&self, pattern: impl Into<String>) -> TextSearch<'_, T, K> {
        TextSearch::new(self, pattern)
    }

    /// Start materializing a dynamically generated code snapshot by evaluating
    /// `producer` in the concrete sandbox.
    pub fn materialize<'a>(
        &'a self,
        producer: FuncRef<'a, T, K>,
    ) -> Result<crate::frozen::MaterializeBuilder<'a, T, K>> {
        crate::frozen::materialize(self, producer)
    }
}

impl<T: Target> Code<T, Base> {
    pub(crate) fn from_base(base: BaseData) -> Self {
        Self {
            base: Arc::new(base),
            kind: Base,
            target: PhantomData,
        }
    }

    /// Borrow the base source bytes backing this image (normalized `.z64` bytes for N64).
    pub fn source_bytes(&self) -> &[u8] {
        if let Some(bytes) = self.base.source() {
            return bytes;
        }
        match self.base.admitted().bytes() {
            ImageBytes::Gba { rom, .. } => rom,
            ImageBytes::Elf(_) | ImageBytes::Pe(_) | ImageBytes::N64(_) => &[],
        }
    }

    /// Lowercase SHA-1 digest of the base image.
    pub fn digest(&self) -> &str {
        self.base.admitted().digest()
    }

    /// Revision identifier ([`RevisionId::BASE`]).
    pub fn revision_id(&self) -> RevisionId {
        RevisionId::BASE
    }

    /// Loader placement model verified during admission.
    pub fn placement(&self) -> Placement {
        self.base.admitted().mapping().placement()
    }

    /// Apply a non-empty [`PatchSet`] in memory to produce a [`Revision<T>`].
    ///
    /// Empty patch sets are rejected so `Revision<T>` always differs from `Base`.
    pub fn apply_patch(&self, patches: PatchSet) -> Result<Revision<T>> {
        if patches.is_empty() {
            return Err(SdkError::invalid_argument(
                "cannot create a Patched revision from an empty PatchSet",
            ));
        }
        let rev = self.base.admitted().with_patch_set(patches)?;
        Ok(Code {
            base: Arc::clone(&self.base),
            kind: Patched(Arc::new(rev)),
            target: PhantomData,
        })
    }
}

impl<T: Target> Code<T, Patched> {
    /// Borrow the full [`ImageRevision`] metadata.
    pub fn revision(&self) -> &ImageRevision {
        &self.kind.0
    }

    /// Patch edits that distinguish this revision from its base program.
    pub fn patches(&self) -> &PatchSet {
        self.kind.0.patches()
    }

    /// Original unpatched base image SHA-1 digest.
    pub fn base_digest(&self) -> &str {
        self.kind.0.base_sha1()
    }

    /// Domain-separated effective digest of this patched revision.
    pub fn effective_digest(&self) -> &str {
        self.kind.0.effective_sha1()
    }

    /// Stable revision identifier for this patched revision.
    pub fn revision_id(&self) -> RevisionId {
        self.kind.0.revision_id()
    }

    /// Loader placement model inherited from the base image.
    pub fn placement(&self) -> Placement {
        self.kind.0.admitted_image().mapping().placement()
    }

    /// Recover the unmodified base [`Program<T>`] sharing the same backing storage.
    pub fn base(&self) -> Program<T> {
        Code {
            base: Arc::clone(&self.base),
            kind: Base,
            target: PhantomData,
        }
    }
}

impl<T: X86Target> Code<T, Base> {
    /// Bind a canonical 48-bit x86-64 address on this base program.
    pub fn function(&self, pc: u64) -> Result<FuncRef<'_, T, Base>> {
        let entry = T::MACHINE
            .pc(ContextId(0), pc)
            .map_err(|e| SdkError::target(e.to_string()))?;
        Ok(FuncRef::new(self, entry))
    }
}

impl<T: X86Target> Code<T, Patched> {
    /// Bind a canonical 48-bit x86-64 address on this patched revision.
    pub fn function(&self, pc: u64) -> Result<FuncRef<'_, T, Patched>> {
        let entry = T::MACHINE
            .pc(ContextId(0), pc)
            .map_err(|e| SdkError::target(e.to_string()))?;
        Ok(FuncRef::new(self, entry))
    }
}

impl Code<Elf64, Base> {
    /// Open and admit an x86-64 SysV ELF64 file from disk.
    pub fn open_elf(path: impl AsRef<Path>) -> Result<Self> {
        let bytes = read_file(path.as_ref())?;
        Self::from_elf_bytes(bytes)
    }

    /// Admit an x86-64 SysV ELF64 image from in-memory bytes.
    pub fn from_elf_bytes(bytes: Vec<u8>) -> Result<Self> {
        Self::from_elf_bytes_at(bytes, PlacementRequest::default())
    }

    /// Admit an x86-64 SysV ELF64 image with an explicit placement request.
    pub fn from_elf_bytes_at(bytes: Vec<u8>, placement: PlacementRequest<'_>) -> Result<Self> {
        let admitted = admit(ImageSource::Elf(&bytes), placement, AdmissionPolicy::AllowRawCartridge)?;
        Ok(Self::from_base(BaseData::new(admitted, Some(bytes))))
    }
}

impl Code<Pe64, Base> {
    /// Open and admit an x86-64 Win64 PE32+ file from disk.
    pub fn open_pe(path: impl AsRef<Path>) -> Result<Self> {
        let bytes = read_file(path.as_ref())?;
        Self::from_pe_bytes(bytes)
    }

    /// Admit an x86-64 Win64 PE32+ image from in-memory bytes.
    pub fn from_pe_bytes(bytes: Vec<u8>) -> Result<Self> {
        Self::from_pe_bytes_at(bytes, PlacementRequest::default())
    }

    /// Admit an x86-64 Win64 PE32+ image with an explicit placement request.
    pub fn from_pe_bytes_at(bytes: Vec<u8>, placement: PlacementRequest<'_>) -> Result<Self> {
        let admitted = admit(ImageSource::Pe(&bytes), placement, AdmissionPolicy::AllowRawCartridge)?;
        Ok(Self::from_base(BaseData::new(admitted, Some(bytes))))
    }
}

impl Code<Gba, Base> {
    /// Open and admit a GBA ROM and optional matched ELF symbol file from disk.
    pub fn open_gba(rom_path: impl AsRef<Path>, elf_path: Option<&Path>) -> Result<Self> {
        let rom = read_file(rom_path.as_ref())?;
        let elf = elf_path.map(read_file).transpose()?;
        let policy = if elf.is_some() {
            AdmissionPolicy::RequireMatchedCartridge
        } else {
            AdmissionPolicy::AllowRawCartridge
        };
        Self::from_gba_bytes(rom, elf, policy)
    }

    /// Admit a GBA ROM and optional matched ELF from in-memory bytes without extra copies.
    pub fn from_gba_bytes(
        rom: Vec<u8>,
        symbols: Option<Vec<u8>>,
        policy: AdmissionPolicy,
    ) -> Result<Self> {
        let admitted = ir_image::admit_cartridge(rom, symbols, PlacementRequest::default(), policy)?;
        Ok(Self::from_base(BaseData::new(admitted, None)))
    }
}

impl<K: CodeState> Code<Gba, K> {
    /// Bind an ARM (context 0, 4-byte aligned) entry address.
    pub fn arm_function(&self, pc: u64) -> Result<FuncRef<'_, Gba, K>> {
        let entry = MachineTarget::GBA
            .pc(arch_common::registers::gba::ARM, pc)
            .map_err(|e| SdkError::target(e.to_string()))?;
        Ok(FuncRef::new(self, entry))
    }

    /// Bind a Thumb (context 1, 2-byte aligned) entry address.
    pub fn thumb_function(&self, pc: u64) -> Result<FuncRef<'_, Gba, K>> {
        let entry = MachineTarget::GBA
            .pc(arch_common::registers::gba::THUMB, pc)
            .map_err(|e| SdkError::target(e.to_string()))?;
        Ok(FuncRef::new(self, entry))
    }
}

impl Code<N64, Base> {
    /// Open and admit an N64 ROM file from disk.
    pub fn open_n64(path: impl AsRef<Path>) -> Result<Self> {
        let bytes = read_file(path.as_ref())?;
        Self::from_n64_bytes(bytes)
    }

    /// Admit an N64 ROM from in-memory bytes (`.z64`, `.v64`, or `.n64`), storing
    /// normalized big-endian `.z64` bytes so SHA-1 checks stay consistent.
    pub fn from_n64_bytes(bytes: Vec<u8>) -> Result<Self> {
        let admitted = admit(
            ImageSource::N64(bytes),
            PlacementRequest::default(),
            AdmissionPolicy::AllowRawCartridge,
        )?;
        let normalized = match admitted.bytes() {
            ImageBytes::N64(n64) => n64.normalized_bytes().to_vec(),
            ImageBytes::Elf(_) | ImageBytes::Pe(_) | ImageBytes::Gba { .. } => {
                unreachable!("admitted N64 image")
            }
        };
        Ok(Self::from_base(BaseData::new(admitted, Some(normalized))))
    }
}

impl<K: CodeState> Code<N64, K> {
    /// Bind an FR0 (context 0, 4-byte aligned) VR4300 entry address.
    pub fn fr0_function(&self, pc: u64) -> Result<FuncRef<'_, N64, K>> {
        let entry = MachineTarget::MIPS_O32
            .pc(arch_common::registers::mips::MIPS, pc)
            .map_err(|e| SdkError::target(e.to_string()))?;
        Ok(FuncRef::new(self, entry))
    }

    /// Bind an FR1 (context 1, 4-byte aligned) VR4300 entry address.
    pub fn fr1_function(&self, pc: u64) -> Result<FuncRef<'_, N64, K>> {
        let entry = MachineTarget::MIPS_O32
            .pc(arch_common::registers::mips::MIPS_FR1, pc)
            .map_err(|e| SdkError::target(e.to_string()))?;
        Ok(FuncRef::new(self, entry))
    }
}

fn read_file(path: &Path) -> Result<Vec<u8>> {
    let limit = usize::try_from(MAX_IMAGE_FILE_BYTES).unwrap_or(usize::MAX);
    ir_core::io::read_file(path, limit)
        .map_err(|source| SdkError::io(path.display().to_string(), source))
}

fn resolve_symbol(image: &AdmittedImage, target: MachineTarget, name: &str) -> Result<ExecutionPc> {
    let mut matches = image
        .symbols()
        .functions()
        .iter()
        .filter(|(_, (sym, _))| sym == name)
        .map(|(&addr, _)| addr);
    let Some(first) = matches.next() else {
        return Err(SdkError::target(format!("symbol {name:?} not found in image catalog")));
    };
    if matches.next().is_some() {
        return Err(SdkError::target(format!("symbol {name:?} is ambiguous in image catalog")));
    }
    target
        .pc(first.context, first.pc)
        .map_err(|e| SdkError::target(e.to_string()))
}
