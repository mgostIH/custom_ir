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
use ir_workbench::index_build::OriginFile;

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
    origin_files: Vec<OriginFile>,
}

impl BaseData {
    pub(crate) fn new(admitted: AdmittedImage, source: Option<Vec<u8>>) -> Self {
        Self {
            admitted,
            source: source.map(Arc::from),
            origin_files: Vec::new(),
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
    /// Absolute input identities (including Unix `(dev, ino)` captured from the
    /// opened descriptor) shared by all revisions, image before symbols.
    /// Byte-only admissions have no filesystem origins.
    pub(crate) fn origin_files(&self) -> &[OriginFile] {
        &self.base.origin_files
    }

    #[cfg(test)]
    pub(crate) fn source_paths(&self) -> Vec<&Path> {
        self.base.origin_files.iter().map(|f| f.path.as_path()).collect()
    }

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
    fn from_file(path: &Path, admit_bytes: fn(Vec<u8>) -> Result<Self>) -> Result<Self> {
        let (path, bytes) = read_file(path)?;
        Ok(admit_bytes(bytes)?.with_origins(vec![path]))
    }

    fn with_origins(mut self, files: Vec<OriginFile>) -> Self {
        debug_assert!(self.origin_files().is_empty(), "cannot replace admission origins");
        Arc::get_mut(&mut self.base).expect("fresh admission").origin_files = files;
        self
    }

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
        Self::from_file(path.as_ref(), Self::from_elf_bytes)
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
        Self::from_file(path.as_ref(), Self::from_pe_bytes)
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
        let (rom_path, rom) = read_file(rom_path.as_ref())?;
        let (paths, elf, policy) = if let Some(path) = elf_path {
            let (path, elf) = read_file(path)?;
            (vec![rom_path, path], Some(elf), AdmissionPolicy::RequireMatchedCartridge)
        } else {
            (vec![rom_path], None, AdmissionPolicy::AllowRawCartridge)
        };
        Ok(Self::from_gba_bytes(rom, elf, policy)?.with_origins(paths))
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
        Self::from_file(path.as_ref(), Self::from_n64_bytes)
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

fn read_file(path: &Path) -> Result<(OriginFile, Vec<u8>)> {
    use std::io::Read;
    let limit = usize::try_from(MAX_IMAGE_FILE_BYTES).unwrap_or(usize::MAX);
    // Resolve before opening so a later chdir or symlink retarget cannot
    // redirect the recorded path, and capture inode identity from the opened
    // descriptor so renaming the file after admission still blocks overwrites.
    let origin_path = path.canonicalize().map_err(|e| SdkError::io(path.display().to_string(), e))?;
    let file = std::fs::File::open(&origin_path).map_err(|e| SdkError::io(path.display().to_string(), e))?;
    let meta = file.metadata().map_err(|e| SdkError::io(path.display().to_string(), e))?;
    let origin = OriginFile::from_metadata(origin_path.clone(), &meta);
    let mut bytes = Vec::new();
    file.take(limit.saturating_add(1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|e| SdkError::io(path.display().to_string(), e))?;
    if bytes.len() > limit {
        return Err(SdkError::io(
            path.display().to_string(),
            std::io::Error::new(std::io::ErrorKind::InvalidData, format!("file exceeds {limit} bytes")),
        ));
    }
    Ok((origin, bytes))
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

#[cfg(test)]
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
mod pe_fixture;

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn source_paths_follow_elf_revisions_and_gba_symbol_admission() -> std::result::Result<(), Box<dyn std::error::Error>> {
        let crate_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
        let host = crate_dir.join("../../tests/fixtures/link/host.elf");
        let elf = Program::<Elf64>::open_elf(&host)?;
        let host = host.canonicalize()?;
        assert_eq!(elf.source_paths(), [host.as_path()]);
        let pc = elf.function_by_name("host_fill")?.pc();
        let before = elf.read_bytes_at(pc, ByteLen::new(1))?.bytes;
        let replacement = vec![before[0] ^ 1];
        let edit = ir_image::PatchEdit::new(pc, before, replacement, None)?;
        let revision = elf.apply_patch(PatchSet::from_edits(vec![edit])?)?;
        assert_eq!(revision.source_paths(), elf.source_paths());
        assert_eq!(revision.base().source_paths(), elf.source_paths());
        assert!(Program::<Elf64>::from_elf_bytes(fs::read(host)?)?.source_paths().is_empty());

        let pair = crate_dir.join("../ir-analysis/tests/fixtures/two-build");
        let rom = pair.join("A.gba").canonicalize()?;
        let symbols = pair.join("A.elf").canonicalize()?;
        let gba = Program::<Gba>::open_gba(&rom, Some(&symbols))?;
        assert_eq!(Program::<Gba>::open_gba(&rom, None)?.source_paths(), [rom.as_path()]);
        let from_memory = Program::<Gba>::from_gba_bytes(
            fs::read(&rom)?, Some(fs::read(&symbols)?), AdmissionPolicy::RequireMatchedCartridge,
        )?;
        assert_eq!(gba.source_paths(), [rom.as_path(), symbols.as_path()]);
        assert!(from_memory.source_paths().is_empty());
        Ok(())
    }

    #[test]
    fn source_paths_distinguish_pe_and_n64_files_from_bytes() -> std::result::Result<(), Box<dyn std::error::Error>> {
        let dir = std::env::temp_dir().join(format!("ir-sdk-origins-{}-{}",
            std::process::id(), std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_nanos()));
        fs::create_dir(&dir)?;
        let pe = pe_fixture::fixture(false);
        let mut n64 = vec![0; 0x1004];
        n64[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
        n64[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
        let exe = dir.join("input.exe");
        let rom = dir.join("input.z64");
        fs::write(&exe, &pe)?;
        fs::write(&rom, &n64)?;
        let from_pe = Program::<Pe64>::open_pe(&exe)?;
        let from_rom = Program::<N64>::open_n64(&rom)?;
        assert_eq!(from_pe.source_paths(), [exe.canonicalize()?.as_path()]);
        assert_eq!(from_rom.source_paths(), [rom.canonicalize()?.as_path()]);
        fs::remove_dir_all(dir)?;
        assert!(Program::<Pe64>::from_pe_bytes(pe)?.source_paths().is_empty());
        assert!(Program::<N64>::from_n64_bytes(n64)?.source_paths().is_empty());
        Ok(())
    }
}
