//! Checked, owned machine images. File access is not evidence of placement,
//! executable code, or immutable runtime values.
//!
//! ```compile_fail,E0308
//! use ir_image::*;
//! fn substitute(v: StaticDispatchView<'_>) -> NumericView<'_> { v }
//! ```
//! ```compile_fail,E0308
//! use ir_image::*;
//! fn evaluate(_: NumericView<'_>) {}
//! fn misuse(image: &AdmittedImage) { evaluate(image.static_dispatch()); }
//! ```
//! ```compile_fail,E0277
//! use ir_image::*;
//! fn mint(bytes: Vec<u8>) -> AdmittedImage { bytes.into() }
//! ```
//! ```
//! use ir_image::*;
//! fn numeric(image: &AdmittedImage) -> NumericView<'_> { image.numeric() }
//! fn dispatch(image: &AdmittedImage) -> StaticDispatchView<'_> { image.static_dispatch() }
//! fn evaluate(_: NumericView<'_>) {}
//! let image = admit(ImageSource::Gba { rom: &[0; 260], symbols: None },
//!     PlacementRequest::default(), AdmissionPolicy::AllowRawCartridge)?;
//! assert_eq!(numeric(&image).spans(), dispatch(&image).spans());
//! evaluate(image.numeric());
//! # Ok::<(), AdmissionError>(())
//! ```
use std::{collections::BTreeMap, fmt, sync::Arc};

use arch_common::{ByteSpan, ImagePlacement, Lifted, Lifter, MachineTarget, RuntimeVa, StaticVa, Window, image_sha1};
use arch_common::registers::gba::{ARM, THUMB};
use gba_image::{FOLDABLE_START, HEADER_END, OVERLAY_START, ROM};
use ir_analysis::project::CodeRange;
use ir_core::provenance::Address;

pub use arch_common::target::ExecutionPc;
pub mod auth;
pub mod cartridge;
pub mod dwarf;
pub mod elf;
pub mod fixture;
pub mod n64;
mod patch;
pub mod pe;
mod view;
pub use patch::{ImageRevision, MAX_PATCH_EDITS, MAX_PATCH_LABEL_BYTES, MAX_PATCH_TOTAL_BYTES, PatchEdit, PatchError, PatchSet, RevisionId};
pub use view::{ImageSpan, LoadedExecutable, NumericView, ReadonlyPurpose, Span, SpanScope, StaticDispatchView, foldable_rom, guard_instruction};
use view::{ReadView, reject_unverified};

pub enum ImageSource<'a> {
    Elf(&'a [u8]),
    Pe(&'a [u8]),
    N64(Vec<u8>),
    Gba { rom: &'a [u8], symbols: Option<&'a [u8]> },
}

/// The format-specific inventory can only be borrowed from an admitted subject.
/// ELF and PE own their mapped segments, including zero fill and loader fixups.
pub enum ImageBytes {
    Elf(Box<elf::Executable>),
    Pe(Box<pe::Executable>),
    N64(n64::Image),
    Gba { rom: Vec<u8>, symbols: Option<Vec<u8>> },
}

pub type SnapshotBinding<'a> = &'a mut dyn FnMut(&str) -> Result<u64, String>;

/// A snapshot may select the base only after header and placement checks.
#[derive(Default)]
pub struct PlacementRequest<'a> {
    base: Option<u64>,
    auto: bool,
    bind: Option<SnapshotBinding<'a>>,
}

impl<'a> PlacementRequest<'a> {
    pub fn at(base: u64) -> Self { Self { base: Some(base), ..Self::default() } }

    pub fn bound(base: Option<u64>, auto: bool, bind: Option<SnapshotBinding<'a>>) -> Self {
        Self { base, auto, bind }
    }

    fn cartridge(&mut self, digest: &str) -> Result<(), String> {
        if self.base.is_some() { return Err("--base requires --pe or --elf".into()); }
        if self.auto { return Err("--base auto requires a relocatable image".into()); }
        if let Some(bind) = &mut self.bind { bind(digest)?; }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum AdmissionPolicy {
    #[default]
    AllowRawCartridge,
    RequireMatchedCartridge,
}

#[derive(Debug)]
pub struct AdmissionError(String);
impl fmt::Display for AdmissionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(&self.0) }
}
impl std::error::Error for AdmissionError {}
impl From<String> for AdmissionError {
    fn from(message: String) -> Self { Self(message) }
}

#[derive(Debug)]
pub struct DecodeError(String);
impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(&self.0) }
}
impl std::error::Error for DecodeError {}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Placement {
    Elf { load_base: u64, pie: bool, protected_relro: bool },
    Pe { preferred: u64, load_base: u64 },
    MappedBoot { entry: u64 },
    Cartridge { load_base: u64 },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ImageMapping {
    pub guest: Address,
    pub file_offset: u64,
    pub len: u64,
}

pub struct CheckedMapping {
    placement: Placement,
    coordinates: ImagePlacement,
    file: Vec<ImageMapping>,
}
impl CheckedMapping {
    pub fn placement(&self) -> Placement { self.placement }
    pub fn coordinates(&self) -> &ImagePlacement { &self.coordinates }
    pub fn file_mappings(&self) -> &[ImageMapping] { &self.file }
}

pub struct ExecutableExtents {
    ranges: Vec<CodeRange>,
    scopes: Vec<(ir_analysis::Pc, u64, u64)>,
}
impl ExecutableExtents {
    pub fn ranges(&self) -> &[CodeRange] { &self.ranges }
    pub fn scopes(&self) -> &[(ir_analysis::Pc, u64, u64)] { &self.scopes }
}

pub type Functions = BTreeMap<Address, (String, u64)>;
pub struct DataSymbol {
    pub base: u64,
    pub size: u64,
    pub name: String,
    pub import: bool,
}

pub struct SymbolCatalog {
    functions: Arc<Functions>,
    objects: Arc<[DataSymbol]>,
}
impl SymbolCatalog {
    pub fn functions(&self) -> &Functions { &self.functions }
    pub fn objects(&self) -> &[DataSymbol] { &self.objects }
}

pub struct ImageIdentity {
    digest: String,
    matched_symbols: bool,
    revision_id: RevisionId,
}
impl ImageIdentity {
    /// Lowercase SHA-1 of the original file, or of normalized bytes for N64,
    /// or a domain-separated effective digest for a patched `ImageRevision`.
    pub fn digest(&self) -> &str { &self.digest }
    pub fn matched_symbols(&self) -> bool { self.matched_symbols }
    pub fn revision_id(&self) -> RevisionId { self.revision_id }
    pub fn is_patched(&self) -> bool { !self.revision_id.is_base() }
}

pub struct AdmittedImage {
    bytes: ImageBytes,
    target: MachineTarget,
    identity: ImageIdentity,
    mapping: CheckedMapping,
    executable: ExecutableExtents,
    static_dispatch: ReadView,
    numeric: ReadView,
    symbols: SymbolCatalog,
}

pub fn admit(source: ImageSource<'_>, mut placement: PlacementRequest<'_>, policy: AdmissionPolicy)
    -> Result<AdmittedImage, AdmissionError> {
    let (bytes, target, digest, mapping, executable, symbols) = match source {
        ImageSource::Elf(file) => {
            let image = elf::Executable::load_bound(file, placement.base, placement.auto, placement.bind)?;
            let mapping = CheckedMapping { placement: image.placement_model(), coordinates: image.placement(), file: image.mappings() };
            let executable = ExecutableExtents { ranges: image.decode_ranges(), scopes: image.decode_scopes() };
            let symbols = SymbolCatalog { functions: image.functions.clone(), objects: image.objects.clone() };
            let digest = image.digest.clone();
            (ImageBytes::Elf(Box::new(image)), MachineTarget::X86_SYSV, digest, mapping, executable, symbols)
        }
        ImageSource::Pe(file) => {
            let image = pe::Executable::load_bound(file, placement.base, placement.auto, placement.bind)?;
            let mapping = CheckedMapping { placement: image.placement_model(), coordinates: image.placement(), file: image.mappings() };
            let executable = ExecutableExtents { ranges: image.decode_ranges(), scopes: image.decode_scopes() };
            let symbols = SymbolCatalog { functions: image.functions.clone(), objects: image.imports.iter().map(|(&base, name)|
                DataSymbol { base, size: 0, name: name.clone(), import: true }).collect() };
            let digest = image.digest.clone();
            (ImageBytes::Pe(Box::new(image)), MachineTarget::X86_WIN64, digest, mapping, executable, symbols)
        }
        ImageSource::N64(rom) => {
            let image = n64::Image::parse(rom)?;
            let digest = hex_digest(image.sha1);
            placement.cartridge(&digest)?;
            let range = image.kernel_range();
            let mapping = CheckedMapping {
                placement: Placement::MappedBoot { entry: image.entry.pc }, coordinates: image.placement(),
                file: vec![ImageMapping { guest: image.entry, file_offset: n64::BOOT_START as u64, len: range.end - range.start }],
            };
            let executable = ExecutableExtents {
                ranges: vec![CodeRange { context: image.entry.context.0, start: range.start, end: range.end }], scopes: Vec::new(),
            };
            let symbols = SymbolCatalog { functions: Default::default(), objects: Default::default() };
            (ImageBytes::N64(image), MachineTarget::MIPS_O32, digest, mapping, executable, symbols)
        }
        ImageSource::Gba { rom, symbols } => {
            check_cartridge(rom, symbols, policy)?;
            return load_cartridge(rom.to_vec(), symbols.map(<[u8]>::to_vec), placement);
        }
    };
    let (static_dispatch, numeric) = if target == MachineTarget::MIPS_O32 {
        (ReadView::MutableBoot, ReadView::MutableBoot)
    } else {
        (ReadView::Executable(ReadonlyPurpose::StaticDispatch), ReadView::Executable(ReadonlyPurpose::EvalNumeric))
    };
    Ok(AdmittedImage { bytes, target, identity: ImageIdentity { digest, matched_symbols: false, revision_id: RevisionId::BASE }, mapping,
        executable, static_dispatch, numeric, symbols })
}

fn check_cartridge(rom: &[u8], symbols: Option<&[u8]>, policy: AdmissionPolicy) -> Result<(), AdmissionError> {
    if rom.is_empty() { return Err(AdmissionError("empty cartridge ROM".into())); }
    if rom.len() > gba_image::MAX_ROM_BYTES { return Err(AdmissionError("ROM exceeds the primary Game Pak window".into())); }
    if symbols.is_some_and(|s| s.len() > gba_image::MAX_ELF_BYTES) { return Err(AdmissionError("cartridge ELF exceeds size limit".into())); }
    if symbols.is_none() && policy == AdmissionPolicy::RequireMatchedCartridge {
        return Err(AdmissionError("guest analysis requires a matched cartridge ELF and ROM".into()));
    }
    Ok(())
}

/// Owned counterpart to `ImageSource::Gba` for callers that already read the files.
pub fn admit_cartridge(rom: Vec<u8>, symbols: Option<Vec<u8>>, placement: PlacementRequest<'_>, policy: AdmissionPolicy)
    -> Result<AdmittedImage, AdmissionError> {
    check_cartridge(&rom, symbols.as_deref(), policy)?;
    load_cartridge(rom, symbols, placement)
}

fn load_cartridge(rom: Vec<u8>, symbols: Option<Vec<u8>>, mut placement: PlacementRequest<'_>)
    -> Result<AdmittedImage, AdmissionError> {
    let len = rom.len() as u64;
    let (ranges, catalog, static_dispatch) = if let Some(file) = &symbols {
        let elf = gba_image::parse_elf(file)?;
        let matched = gba_image::ExecutableRom::new(&elf, &rom)?;
        let ranges = matched.code_ranges().map(|(at, end)| CodeRange { context: at.context.0, start: at.pc, end }).collect();
        let catalog = SymbolCatalog {
            functions: Arc::new(matched.function_catalog()),
            objects: matched.data_objects().map(|s| DataSymbol { name: s.name.into(), base: s.base, size: s.size, import: false }).collect(),
        };
        let verified = matched.readonly().iter().map(|&(start, bytes)| (start, bytes.len())).collect();
        (ranges, catalog, ReadView::MatchedCartridge(verified))
    } else {
        let catalog = SymbolCatalog { functions: Default::default(), objects: Default::default() };
        (raw_cartridge_ranges(rom.len(), None), catalog, ReadView::FoldableRom)
    };
    let scopes = catalog.functions.iter().filter(|(_, (_, len))| *len != 0)
        .map(|(&at, (_, len))| (at.into(), at.pc, at.pc.saturating_add(*len))).collect();
    let file = ranges.iter().map(|r| ImageMapping { guest: Address { context: ir_core::ast::ContextId(r.context), pc: r.start },
        file_offset: r.start - ROM, len: r.end - r.start }).collect();
    let span = ByteSpan::new(RuntimeVa(ROM), len).expect("bounded, nonempty cartridge");
    let mapping = CheckedMapping { placement: Placement::Cartridge { load_base: ROM }, file,
        coordinates: ImagePlacement::new(StaticVa(ROM), RuntimeVa(ROM), vec![span]) };
    let digest = hex_digest(image_sha1(&rom));
    placement.cartridge(&digest)?;
    let identity = ImageIdentity { digest, matched_symbols: symbols.is_some(), revision_id: RevisionId::BASE };
    Ok(AdmittedImage { bytes: ImageBytes::Gba { rom, symbols }, target: MachineTarget::GBA, identity, mapping,
        executable: ExecutableExtents { ranges, scopes }, static_dispatch, numeric: ReadView::FoldableRom, symbols: catalog })
}

/// Candidate raw instruction windows. Reachability still requires explicit roots or direct exits.
pub fn raw_cartridge_ranges(len: usize, mode: Option<ir_core::ast::ContextId>) -> Vec<CodeRange> {
    let mut code = Vec::new();
    let end = ROM + len.min(gba_image::MAX_ROM_BYTES) as u64;
    if mode.is_none_or(|mode| mode == ARM) && end >= OVERLAY_START {
        code.push(CodeRange { context: ARM.0, start: ROM, end: OVERLAY_START });
    }
    code.extend([ARM, THUMB].into_iter().filter(|&context| end > HEADER_END && mode.is_none_or(|mode| context == mode))
        .map(|context| CodeRange { context: context.0, start: HEADER_END, end }));
    code
}

/// A raw ROM is not a symbol map. Only expose complete instructions outside the header.
pub fn raw_cartridge_window(rom: &[u8], address: Address, mode: Option<ir_core::ast::ContextId>) -> Option<Window<'_>> {
    let width = if address.context == THUMB { 2 } else { 4 };
    if !matches!(address.context, ARM | THUMB) || mode.is_some_and(|mode| mode != address.context)
        || !address.pc.is_multiple_of(width) { return None; }
    let offset = usize::try_from(address.pc.checked_sub(ROM)?).ok()?;
    let bytes = if address.pc == ROM && address.context == ARM {
        rom.get(..(OVERLAY_START - ROM) as usize)?
    } else if address.pc >= HEADER_END {
        rom.get(offset..)?
    } else {
        return None;
    };
    (bytes.len() >= width as usize).then_some(Window { address, bytes })
}

impl AdmittedImage {
    pub fn bytes(&self) -> &ImageBytes { &self.bytes }
    pub fn target(&self) -> MachineTarget { self.target }
    pub fn identity(&self) -> &ImageIdentity { &self.identity }
    pub fn mapping(&self) -> &CheckedMapping { &self.mapping }
    pub fn executable(&self) -> &ExecutableExtents { &self.executable }
    pub fn symbols(&self) -> &SymbolCatalog { &self.symbols }
    pub fn abi(&self) -> &'static arch_common::Abi<'static> { self.target.abi() }
    pub fn digest(&self) -> &str { self.identity.digest() }
    pub fn revision_id(&self) -> RevisionId { self.identity.revision_id() }
    pub fn is_patched(&self) -> bool { self.identity.is_patched() }

    /// All file-backed mappings (code and data) for raw-file patch export.
    pub fn file_backed_mappings(&self) -> Vec<ImageMapping> {
        match &self.bytes {
            ImageBytes::Elf(elf) => elf.file_backed_mappings(),
            ImageBytes::Pe(pe) => pe.file_backed_mappings(),
            ImageBytes::N64(image) => {
                let range = image.kernel_range();
                vec![ImageMapping {
                    guest: image.entry,
                    file_offset: n64::BOOT_START as u64,
                    len: range.end - range.start,
                }]
            }
            ImageBytes::Gba { rom, .. } => vec![ImageMapping {
                guest: Address { context: ARM, pc: ROM },
                file_offset: 0,
                len: rom.len() as u64,
            }],
        }
    }
    pub fn load_base(&self) -> u64 {
        match self.mapping.placement {
            Placement::Pe { load_base, .. } | Placement::Elf { load_base, .. } => load_base,
            Placement::Cartridge { .. } | Placement::MappedBoot { .. } => 0,
        }
    }
    pub fn target_identity(&self) -> (&'static str, &'static str) { self.target.identity() }

    pub fn decode(&self, at: ExecutionPc) -> Result<Option<Lifted>, DecodeError> {
        let address = at.address();
        if self.target.pc(address.context, address.pc) != Ok(at) { return Ok(None); }
        match &self.bytes {
            ImageBytes::Elf(image) => guard_instruction(|len| image.overlaps_unverified_bytes(address.pc, len),
                || image.decode(address, None, &elf::analysis_lifter(false)), reject_unverified),
            ImageBytes::Pe(image) => image.decode_admitted(address, address, &pe::analysis_lifter(false)),
            ImageBytes::N64(image) => image.decode(address, None),
            ImageBytes::Gba { rom, symbols: None } => raw_cartridge_window(rom, address, None)
                .map(|window| arch_gba::Gba.lift(window)).transpose(),
            ImageBytes::Gba { rom, symbols: Some(_) } => {
                let ranges = self.executable.ranges();
                let past = ranges.partition_point(|r| r.start <= address.pc);
                let Some(range) = ranges[..past].last().filter(|r| address.pc < r.end && r.context == address.context.0)
                    else { return Ok(None) };
                let bytes = &rom[(address.pc - ROM) as usize..(range.end - ROM) as usize];
                arch_gba::Gba.lift(Window { address, bytes }).map(Some)
            }
        }.map_err(DecodeError)
    }
}

pub fn hex_digest(digest: [u8; 20]) -> String {
    let mut repr = String::with_capacity(40);
    for byte in digest {
        use std::fmt::Write;
        let _ = write!(repr, "{byte:02x}");
    }
    repr
}
