//! Inspect only mapped bytes in an explicitly supplied guest image.
use std::{fs, io::{self, Write}, path::{Path, PathBuf}};

use ir_index::{GuestDataAddr, Header, display::ImagePreview};
use arch_common::{StaticVa, TargetProfile};

use crate::target::{BoundTarget, index_static_base};

pub(crate) const DEFAULT_LENGTH: usize = 64;
pub(crate) const MAX_LENGTH: usize = 4096;
const IMAGE_CONFLICT: &str = "--pe, --elf, --real and --n64 are mutually exclusive";
pub(super) const N64_PATH: &str = "use --n64 PATH to select an N64 ROM";
pub(crate) const USAGE: &str = "Usage: custom-ir read-bytes ((--pe|--elf|--n64) PATH | --real [PATH]) --address ADDR \
[--length N] [--format text|json] [--base HEX]\n\
Read initial guest image bytes (default 64, maximum 4096). --real accepts a cartridge ROM or a matched image directory.\n\
--real DIR accepts a matched cartridge pair (also --real --checkout DIR; omit DIR to use the configured checkout).";

pub(crate) struct Span<'a> {
    pub name: &'a str,
    pub start: u64,
    pub end: u64,
    /// From the requested address, within this section (or load span).
    pub bytes: &'a [u8],
}

pub(super) type SnapshotBinding<'a> = &'a mut dyn FnMut(&str) -> Result<u64, String>;

#[derive(Clone, Copy)]
enum Kind { Pe, Elf, Real, Checkout, N64 }

// Only a directly supplied path may designate a raw ROM. An explicit checkout
// (even if it repeats the direct path) and the environment both require a pair.
pub(super) enum RealPath {
    Direct(PathBuf),
    Checkout(Option<PathBuf>),
}

impl RealPath {
    pub(super) fn new(direct: Option<PathBuf>, checkout: Option<PathBuf>) -> Result<Self, String> {
        match (direct, checkout) {
            (Some(path), None) => Ok(Self::Direct(path)),
            (direct, checkout) => Ok(Self::Checkout(real_dir(direct, checkout)?)),
        }
    }
}

pub(super) fn real_dir<P: AsRef<Path>>(direct: Option<P>, checkout: Option<P>) -> Result<Option<P>, String> {
    if let (Some(a), Some(b)) = (&direct, &checkout) && a.as_ref() != b.as_ref() {
        return Err("conflicting image directories for --real DIR and --checkout DIR".into());
    }
    Ok(direct.or(checkout))
}

pub(super) fn is_value(arg: &str) -> bool { !arg.is_empty() && arg != "-h" && !arg.starts_with("--") }

pub(super) fn nonempty_path<S: AsRef<str>>(flag: &str, path: S) -> Result<S, String> {
    if path.as_ref().is_empty() { return Err(format!("{flag} requires a nonempty path")); }
    Ok(path)
}

fn next_path<S: AsRef<str>>(args: &mut std::iter::Peekable<impl Iterator<Item = S>>) -> Option<S> {
    args.next_if(|arg| !arg.as_ref().starts_with('-'))
}

pub(super) fn optional_path<S: AsRef<str>>(args: &mut std::iter::Peekable<impl Iterator<Item = S>>) -> Result<Option<S>, String> {
    next_path(args).map(|path| nonempty_path("--real", path)).transpose()
}

pub(super) fn checkout_path<S: AsRef<str>>(args: &mut std::iter::Peekable<impl Iterator<Item = S>>) -> Result<S, String> {
    nonempty_path("--checkout", next_path(args).ok_or("--checkout requires a directory path")?)
}

#[test]
fn cartridge_paths_do_not_swallow_options_or_accept_empty_arguments() {
    for flag in ["-h", "--help", "--checkout"] {
        let mut args = std::iter::once(flag).peekable();
        assert_eq!(optional_path(&mut args), Ok(None));
        assert_eq!(args.peek(), Some(&flag));
        assert!(checkout_path(&mut args).is_err());
    }
    assert!(optional_path(&mut std::iter::once("").peekable()).is_err());
    assert!(checkout_path(&mut std::iter::once("").peekable()).is_err());
}

#[derive(Default)]
pub(crate) struct Options {
    image: Option<(Kind, PathBuf)>,
    real: Option<Option<PathBuf>>,
    require_pair: bool,
    checkout: Option<PathBuf>,
    base: Option<u64>,
}

impl Options {
    pub(super) fn matched_cartridge_only() -> Self { Self { require_pair: true, ..Self::default() } }

    pub(crate) fn take(&mut self, flag: &str, args: &mut std::iter::Peekable<impl Iterator<Item = String>>) -> Result<bool, String> {
        let kind = match flag {
            "--pe" => Kind::Pe, "--elf" => Kind::Elf, "--n64" => Kind::N64,
            "--checkout" => {
                if self.checkout.replace(checkout_path(args)?.into()).is_some() { return Err("repeated --checkout".into()); }
                return Ok(true);
            }
            "--real" => {
                if self.real.replace(optional_path(args)?.map(PathBuf::from)).is_some() { return Err("repeated --real".into()); }
                if self.image.is_some() { return Err(IMAGE_CONFLICT.into()); }
                return Ok(true);
            }
            "--rom" => return Err(N64_PATH.into()),
            "--base" => {
                let base = parse_address(&value(flag, args)?).ok_or("--base expects a hexadecimal load address")?;
                if self.base.replace(base).is_some() { return Err("repeated --base".into()); }
                return Ok(true);
            }
            _ => return Ok(false),
        };
        let path = value(flag, args)?;
        if self.real.is_some() || self.image.replace((kind, path.into())).is_some() {
            return Err(IMAGE_CONFLICT.into());
        }
        Ok(true)
    }

    pub(crate) fn is_set(&self) -> bool { self.image.is_some() || self.real.is_some() || self.checkout.is_some() || self.base.is_some() }

    pub(super) fn base(&self) -> Option<u64> { self.base }

    pub(crate) fn load(self) -> Result<Option<Image>, String> {
        self.load_bound(false, None)
    }

    pub(super) fn load_bound(self, auto: bool, bind: Option<SnapshotBinding<'_>>) -> Result<Option<Image>, String> {
        self.load_with_data(auto, bind, false).map(|(image, _)| image)
    }

    pub(super) fn load_for_project(self, retain_file: bool) -> Result<(Option<Image>, Option<Vec<u8>>), String> {
        self.load_with_data(false, None, retain_file)
    }

    pub(super) fn executable(&self) -> bool { matches!(self.image, Some((Kind::Elf | Kind::Pe, _))) }

    pub(super) fn elf_path(&self) -> Option<&Path> {
        match &self.image { Some((Kind::Elf, path)) => Some(path), _ => None }
    }

    pub(super) fn load_with_data(self, auto: bool, bind: Option<SnapshotBinding<'_>>, retain_file: bool)
        -> Result<(Option<Image>, Option<Vec<u8>>), String> {
        let image = if let Some(direct) = self.real {
            Some(match RealPath::new(direct, self.checkout)? {
                RealPath::Direct(path) if self.require_pair => (Kind::Checkout, path),
                RealPath::Direct(path) => (Kind::Real, path),
                RealPath::Checkout(dir) => (Kind::Checkout, gba_image::checkout(dir)?),
            })
        } else {
            if self.checkout.is_some() { return Err("--checkout requires --real".into()); }
            self.image
        };
        let Some((kind, path_text)) = image else {
            return if self.base.is_some() { Err("--base requires --pe or --elf".into()) } else { Ok((None, None)) };
        };
        if self.base.is_some() && !matches!(kind, Kind::Pe | Kind::Elf) { return Err("--base requires --pe or --elf".into()); }
        if auto && !matches!(kind, Kind::Pe | Kind::Elf) { return Err("--base auto requires a relocatable image".into()); }
        let path = Path::new(&path_text);
        let meta = fs::metadata(path).map_err(|error| format!("{}: {error}", path.display()))?;
        if matches!(kind, Kind::Checkout) && !meta.is_dir() {
            return Err(format!("{}: expected a matched cartridge directory", path.display()));
        }
        if !meta.is_file() && !(matches!(kind, Kind::Real | Kind::Checkout) && meta.is_dir()) {
            return Err(format!("{}: expected a guest image file", path.display()));
        }
        let read = || fs::read(path).map_err(|error| format!("{}: {error}", path.display()));
        let mut source = None;
        let image = match kind {
            Kind::Pe | Kind::Elf => {
                let bytes = read()?;
                let image = if matches!(kind, Kind::Pe) {
                    Image::Pe(crate::pe::Executable::load_bound(&bytes, self.base, auto, bind)?)
                } else {
                    Image::Elf(crate::elf::Executable::load_bound(&bytes, self.base, auto, bind)?)
                };
                source = retain_file.then_some(bytes);
                image
            }
            Kind::Real | Kind::Checkout => {
                let (bytes, elf) = if meta.is_dir() {
                    let images = gba_image::read_images(path)?.ok_or("guest image directory lacks its cartridge ELF or ROM")?;
                    let elf = gba_image::parse_elf(&images.elf)?;
                    gba_image::verified_rom(&elf, &images.rom)?;
                    (images.rom, Some(images.elf))
                } else {
                    (ir_core::io::read_file(path, gba_image::MAX_ROM_BYTES).map_err(|e| format!("{}: {e}", path.display()))?, None)
                };
                if bytes.is_empty() { return Err("empty cartridge ROM".into()); }
                let digest = digest(&bytes);
                if let Some(bind) = bind { bind(&digest)?; }
                Image::Real { digest, bytes, elf, path: path_text }
            }
            Kind::N64 => {
                let image = crate::n64::image::Image::read(path)?;
                let digest = crate::inspect::target::hex_digest(image.sha1);
                if let Some(bind) = bind { bind(&digest)?; }
                Image::N64 { image, digest }
            }
        };
        Ok((Some(image), source))
    }
}

/// Dispatch admits loader-bound symbols; evaluation and numeric proofs
/// require actual immutable bytes, never synthetic addresses.
#[derive(Clone, Copy, Eq, PartialEq)]
pub(crate) enum ReadonlyPurpose { StaticDispatch, EvalNumeric }

#[derive(Clone, Copy)]
pub(crate) enum LoadedExecutable<'a> {
    Elf(&'a crate::elf::Executable),
    Pe(&'a crate::pe::Executable),
}

impl<'a> LoadedExecutable<'a> {
    pub(crate) fn readonly(self, purpose: ReadonlyPurpose) -> Vec<(u64, &'a [u8])> {
        match self {
            Self::Elf(image) => image.readonly(purpose),
            Self::Pe(image) => image.readonly(purpose),
        }
    }

    pub(crate) fn split_readonly(self) -> bool {
        match self {
            Self::Elf(image) => image.split_readonly(),
            Self::Pe(image) => !image.import_table.is_empty(),
        }
    }

    pub(crate) fn numeric_subset(self, project: Option<&ir_analysis::project::Project>) -> Option<Vec<(u64, &'a [u8])>> {
        self.split_readonly().then(|| {
            let spans = self.readonly(ReadonlyPurpose::EvalNumeric);
            if let Some(p) = project.filter(|p| !p.manifest.memory.is_empty()) { p.readonly(&spans) } else { spans }
        })
    }

    pub(crate) fn admits_numeric(self, code: &[ir_analysis::project::CodeRange], concrete: &[(u64, &[u8])]) -> bool {
        match self {
            Self::Elf(image) => image.admits_numeric(code, concrete),
            Self::Pe(image) => !concrete.is_empty() && !code.iter().any(|r|
                image.overlaps_import_slot(r.start, (r.end - r.start) as usize)),
        }
    }
}

pub(crate) enum Image {
    Pe(crate::pe::Executable),
    Elf(crate::elf::Executable),
    Real { bytes: Vec<u8>, digest: String, elf: Option<Vec<u8>>, path: std::path::PathBuf },
    N64 { image: crate::n64::image::Image, digest: String },
}

/// The exact normalized slices and loader admission used together by both
/// audit modes. A mutable boot mapping has no immutable slices.
pub(crate) struct VerifiedBoot<'a> {
    pub spans: Vec<(u64, &'a [u8])>,
    pub admission: ir_index::ImageAdmission,
    pub placement: ir_index::ImagePlacement,
}

impl Image {
    pub(crate) fn abi(&self) -> &'static arch_common::Abi<'static> {
        match self {
            Self::Real { .. } => &arch_common::abi::AAPCS,
            Self::N64 { .. } => &arch_common::abi::O32,
            Self::Elf(_) => &arch_common::abi::SYSV,
            Self::Pe(_) => &arch_common::abi::WIN64,
        }
    }

    pub(crate) fn data_address(&self, raw: u64) -> Result<GuestDataAddr, String> {
        GuestDataAddr::resolve(self.abi(), raw)
    }

    pub(crate) fn digest(&self) -> &str {
        match self {
            Self::Pe(image) => &image.digest,
            Self::Elf(image) => &image.digest,
            Self::Real { digest, .. } | Self::N64 { digest, .. } => digest,
        }
    }

    pub(crate) fn load_base(&self) -> u64 {
        match self {
            Self::Pe(image) => image.base,
            Self::Elf(image) => image.base,
            Self::Real { .. } | Self::N64 { .. } => 0,
        }
    }

    pub(crate) fn placement(&self) -> ir_index::ImagePlacement {
        use ir_index::{BootMemory, ImagePlacement};
        match self {
            Self::Pe(image) => image.index_placement(),
            Self::Elf(image) => image.index_placement(),
            Self::Real { .. } => ImagePlacement::Cartridge { load_base: gba_image::ROM },
            Self::N64 { image, .. } => ImagePlacement::MappedBoot { entry: image.entry.pc, memory: BootMemory::Mutable },
        }
    }

    pub(crate) fn target_identity(&self) -> (&'static str, &'static str) {
        match self {
            Self::Pe(_) => arch_common::MachineTarget::X86_WIN64.identity(),
            Self::Elf(_) => arch_common::MachineTarget::X86_SYSV.identity(),
            Self::Real { .. } => arch_common::MachineTarget::GBA.identity(),
            Self::N64 { .. } => arch_common::MachineTarget::MIPS_O32.identity(),
        }
    }

    fn profile(&self) -> TargetProfile {
        match self {
            Self::Pe(image) => image.profile(),
            Self::Elf(image) => image.profile(),
            Self::Real { .. } => TargetProfile::gba_rom(),
            Self::N64 { image, .. } => image.profile(),
        }
    }

    pub(crate) fn check_index(&self, header: &Header) -> Result<(), String> {
        let placement = self.placement();
        let contract = &header.semantic_contract;
        if BoundTarget::check_index(self.profile(), self.digest(), index_static_base(placement), header).is_err()
            || self.target_identity().1 != contract.abi
            || !placement.same_mapping(contract.placement)
        {
            return Err("guest image digest, target or load placement does not match the index".into());
        }
        Ok(())
    }

    fn locate(&self, address: u64) -> Option<(u64, Span<'_>)> {
        let span = match self {
            Self::Pe(image) => image.byte_span(address)?,
            Self::Elf(image) => image.byte_span(address)?,
            Self::Real { bytes, .. } => {
                let start = gba_image::ROM;
                let end = start + bytes.len() as u64;
                let offset = usize::try_from(address.checked_sub(start)?).ok()?;
                Span { name: "cartridge ROM", start, end, bytes: bytes.get(offset..).filter(|bytes| !bytes.is_empty())? }
            }
            Self::N64 { image, .. } => {
                let range = image.kernel_range();
                let start = image.file_offset_of(StaticVa(address))?.get() as usize;
                return Some((address, Span { name: "boot payload", start: range.start, end: range.end,
                    bytes: &image.normalized[start..start + (range.end - address) as usize] }));
            }
        };
        Some((address, span))
    }

    pub(crate) fn read(&self, address: GuestDataAddr, length: usize) -> Result<ImagePreview, String> {
        check_length(length)?;
        let address = address.get();
        let (address, span) = self.locate(address).ok_or_else(|| format!("address {address:#x} is not mapped in the guest image"))?;
        if length > span.bytes.len() {
            return Err(format!("range at {address:#x} of {length} bytes crosses section {:?} ending at {:#x}", span.name, span.end));
        }
        Ok(self.preview(address, span, length))
    }

    pub(crate) fn preview_at(&self, address: GuestDataAddr, length: usize) -> Option<ImagePreview> {
        let (address, span) = self.locate(address.get())?;
        let length = length.min(span.bytes.len()).min(MAX_LENGTH);
        Some(self.preview(address, span, length))
    }

    /// Recompute admission against the actual, normalized boot payload, not
    /// just the policy name or a range list supplied by the index.
    pub(crate) fn audit_boot_ranges(&self, header: &Header) -> Result<Option<VerifiedBoot<'_>>, String> {
        self.check_index(header)?;
        let Self::N64 { image, .. } = self else { return Ok(None) };
        let c = &header.semantic_contract;
        let payload = image.kernel_range();
        if c.memory_regions != [ir_index::GlobalRegion { start: payload.start, end: payload.end }] {
            return Err("index differs from mapped boot payload".into());
        }
        let spans = c.boot_rodata.iter().map(|&(start, end)| {
            let (_, span) = self.locate(start).ok_or("unmapped boot contract")?;
            Ok((start, span.bytes.get(..(end - start) as usize).ok_or("boot range exceeds payload")?))
        }).collect::<Result<Vec<_>, &str>>()?;
        let code = [ir_analysis::project::CodeRange {
            context: arch_common::registers::mips::MIPS.0, start: payload.start, end: payload.end,
        }];
        let admission = ir_index::ImageAdmission::from_ranges(&code, &spans);
        if admission.readonly_sha256 != c.admission.readonly_sha256
            || admission.eval_readonly_sha256 != c.admission.eval_readonly_sha256 {
            return Err("boot contract bytes disagree with index admission".into());
        }
        Ok(Some(VerifiedBoot { spans, admission, placement: c.placement }))
    }

    pub(crate) fn read_readonly_word(&self, address: u64, bytes: usize, big_endian: bool, boot: &[(u64, u64)]) -> Option<u64> {
        if !matches!(bytes, 4 | 8) { return None; }
        let (placed, span) = self.locate(address)?;
        let immutable = match self {
            Self::Pe(image) => image.immutable_bytes(placed, bytes),
            Self::Elf(image) => image.immutable_bytes(placed, bytes),
            Self::Real { .. } => placed >= gba_image::FOLDABLE_START,
            Self::N64 { .. } => boot.get(boot.partition_point(|&(_, end)| end <= placed))
                .is_some_and(|&(start, end)| start <= placed && placed.checked_add(bytes as u64).is_some_and(|past| past <= end)),
        };
        if !immutable { return None; }
        let raw = span.bytes.get(..bytes)?;
        Some(match (bytes, big_endian) {
            (4, false) => u64::from(u32::from_le_bytes(raw.try_into().ok()?)),
            (4, true) => u64::from(u32::from_be_bytes(raw.try_into().ok()?)),
            (8, false) => u64::from_le_bytes(raw.try_into().ok()?),
            (8, true) => u64::from_be_bytes(raw.try_into().ok()?),
            _ => unreachable!(),
        })
    }

    /// Whether `address` lies inside a verified runtime-writable RAM region.
    pub(crate) fn writable_ram_region(&self, address: u64) -> Option<&'static str> {
        match self {
            Self::Pe(image) => image.writable_ram_region(address),
            Self::Elf(image) => image.writable_ram_region(address),
            Self::Real { .. } => match address {
                0x0200_0000..0x0204_0000 => Some("ewram"),
                0x0300_0000..0x0300_8000 => Some("iwram"),
                _ => None,
            },
            Self::N64 { .. } => {
                let rdram = (0xffff_ffff_8000_0000..0xffff_ffff_8080_0000).contains(&address)
                    || (0xffff_ffff_a000_0000..0xffff_ffff_a080_0000).contains(&address);
                rdram.then_some("rdram")
            }
        }
    }

    /// Decode and validate a raw table entry word into an ISA `(context, pc)` target
    /// using the consuming transfer's ISA context and instruction mode (e.g. on ARMv4T
    /// GBA, `LDR pc` does not interwork while `BX` interworks on bit 0).
    pub(crate) fn decode_code_target(
        &self, raw: u64, ptr_bits: u16, site: Option<ir_analysis::Pc>, function_ctx: u32,
    ) -> Option<ir_core::provenance::Address> {
        use ir_core::{ast::ContextId, provenance::Address};
        match self {
            Self::Real { .. } => {
                if ptr_bits != 32 || raw > u64::from(u32::MAX) { return None; }
                let ctx = site.map_or(function_ctx, |s| s.0);
                let interworks = match site {
                    Some(s) if s.0 == arch_common::registers::gba::ARM.0 => self.locate(s.1)
                        .and_then(|(_, span)| span.bytes.get(..4))
                        .and_then(|b| b.try_into().ok().map(u32::from_le_bytes))
                        .is_some_and(|w| (w & 0x0fff_fff0) == 0x012f_ff10),
                    Some(s) if s.0 == arch_common::registers::gba::THUMB.0 => self.locate(s.1)
                        .and_then(|(_, span)| span.bytes.get(..2))
                        .and_then(|b| b.try_into().ok().map(u16::from_le_bytes))
                        .is_some_and(|hw| (hw & 0xff87) == 0x4700),
                    _ => false,
                };
                if interworks {
                    if raw & 1 != 0 {
                        Some(Address { context: arch_common::registers::gba::THUMB, pc: raw & !1 })
                    } else {
                        Some(Address { context: arch_common::registers::gba::ARM, pc: raw & !3 })
                    }
                } else if ctx == arch_common::registers::gba::THUMB.0 {
                    Some(Address { context: arch_common::registers::gba::THUMB, pc: raw & !1 })
                } else {
                    Some(Address { context: arch_common::registers::gba::ARM, pc: raw & !3 })
                }
            }
            Self::N64 { .. } => {
                let addr = match ptr_bits {
                    32 if raw <= u64::from(u32::MAX) => i64::from(raw as u32 as i32) as u64,
                    64 => {
                        let lo = i64::from(raw as u32 as i32) as u64;
                        if raw != lo { return None; }
                        raw
                    }
                    _ => return None,
                };
                (addr & 3 == 0).then_some(Address { context: ContextId(0), pc: addr })
            }
            Self::Pe(_) | Self::Elf(_) => {
                if ptr_bits != 64 { return None; }
                let hi = (raw as i64) >> 47;
                (hi == 0 || hi == -1).then_some(Address { context: ContextId(0), pc: raw })
            }
        }
    }

    fn preview(&self, address: u64, span: Span<'_>, length: usize) -> ImagePreview {
        let immutable = match self {
            Self::Pe(image) => image.immutable_bytes(address, length),
            Self::Elf(image) => image.immutable_bytes(address, length),
            Self::Real { .. } => address >= gba_image::FOLDABLE_START,
            Self::N64 { .. } => false,
        };
        let bytes = &span.bytes[..length];
        let mut hex = String::with_capacity(bytes.len() * 2);
        let digits = b"0123456789abcdef";
        for &byte in bytes {
            hex.push(char::from(digits[usize::from(byte >> 4)]));
            hex.push(char::from(digits[usize::from(byte & 15)]));
        }
        let valid = std::str::from_utf8(bytes).unwrap_or_else(|error| {
            std::str::from_utf8(&bytes[..error.valid_up_to()]).expect("UTF-8 validator's prefix")
        });
        let utf8 = valid.chars().take_while(|&ch| printable(ch)).collect();
        let words = bytes.as_chunks::<2>().0.iter().map(|&word| u16::from_le_bytes(word));
        let utf16le = char::decode_utf16(words).map_while(|ch| ch.ok().filter(|&ch| printable(ch))).collect();
        let section = span.name.chars().map(|ch| if printable(ch) { ch } else { '\u{fffd}' }).collect();
        ImagePreview { address, length, section, section_start: span.start, section_end: span.end, immutable, hex, utf8, utf16le }
    }
}

pub(crate) const SELECTOR_BYTES: usize = 1024;

pub(crate) fn validate_selector(target: &str) -> Result<(), String> {
    if target.trim().is_empty() || target.len() > SELECTOR_BYTES || !target.chars().all(printable) {
        return Err(format!("expected a printable nonempty selector up to {SELECTOR_BYTES} bytes"));
    }
    Ok(())
}

pub(crate) fn printable(ch: char) -> bool {
    !ch.is_control() && !matches!(ch, '\u{ad}' | '\u{61c}' | '\u{200b}'..='\u{200f}'
        | '\u{2028}'..='\u{202e}' | '\u{2060}'..='\u{206f}' | '\u{feff}' | '\u{fff9}'..='\u{fffb}' | '\u{e0000}'..='\u{e007f}')
}

fn digest(bytes: &[u8]) -> String { crate::inspect::target::hex_digest(arch_common::image_sha1(bytes)) }

pub(crate) fn parse_address(text: &str) -> Option<u64> {
    let digits = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")).unwrap_or(text);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_hexdigit()) { return None; }
    u64::from_str_radix(digits, 16).ok()
}

pub(crate) fn check_length(length: usize) -> Result<(), String> {
    if !(1..=MAX_LENGTH).contains(&length) { return Err(format!("length must be in 1..={MAX_LENGTH} bytes")); }
    Ok(())
}

pub(crate) fn value(flag: &str, args: &mut impl Iterator<Item = String>) -> Result<String, String> {
    args.next().filter(|value| is_value(value)).ok_or_else(|| {
        if flag == "--n64" { N64_PATH.into() } else { format!("{flag} requires a value") }
    })
}

pub(crate) fn run(args: impl IntoIterator<Item = String>, out: &mut impl Write) -> Result<(), String> {
    let (mut options, mut address, mut length, mut json) = (Options::default(), None, None, None);
    let mut args = args.into_iter().peekable();
    while let Some(flag) = args.next() {
        if options.take(&flag, &mut args)? { continue; }
        match (flag.as_str(), value(&flag, &mut args)?) {
            ("--address", text) if address.is_none() => address = Some(parse_address(&text).ok_or("--address expects a hexadecimal guest address")?),
            ("--length", text) if length.is_none() => length = Some(text.parse().map_err(|_| "--length expects a decimal byte count")?),
            ("--format", format) if json.is_none() => json = Some(match format.as_str() {
                "text" => false, "json" => true, _ => return Err("--format expects text or json".into()),
            }),
            _ => return Err(format!("unknown or repeated {flag}\n{USAGE}")),
        }
    }
    let address = address.ok_or("read-bytes requires --address ADDR")?;
    let length = length.unwrap_or(DEFAULT_LENGTH);
    check_length(length)?;
    let image = options.load()?.ok_or("read-bytes requires --pe, --elf, --real or --n64")?;
    write_preview(out, &image.read(image.data_address(address)?, length)?, json.unwrap_or(false)).map_err(|e| e.to_string())
}

pub(crate) fn write_preview(out: &mut impl Write, preview: &ImagePreview, json: bool) -> io::Result<()> {
    if json { serde_json::to_writer(&mut *out, preview)?; writeln!(out) } else { writeln!(out, "{preview}") }
}
