//! Inspect only mapped bytes in an explicitly supplied guest image.
use std::{fs, io::{self, Write}, path::{Path, PathBuf}};

use ir_index::{GuestDataAddr, Header, display::ImagePreview};
use ir_image::{AdmittedImage, AdmissionPolicy, ImageBytes, ImageSource, Placement, PlacementRequest, SnapshotBinding, Span};

use crate::target::{BoundTarget, index_static_base};

pub(crate) const DEFAULT_LENGTH: usize = 64;
pub(crate) const MAX_LENGTH: usize = 4096;
const IMAGE_CONFLICT: &str = "--pe, --elf, --real and --n64 are mutually exclusive";
pub(super) const N64_PATH: &str = "use --n64 PATH to select an N64 ROM";
pub(crate) const USAGE: &str = "Usage: custom-ir read-bytes ((--pe|--elf|--n64) PATH | --real [PATH]) --address ADDR \
[--length N] [--format text|json] [--base HEX]\n\
Read initial guest image bytes (default 64, maximum 4096). --real accepts a cartridge ROM or a matched image directory.\n\
--real DIR accepts a matched cartridge pair (also --real --checkout DIR; omit DIR to use the configured checkout).";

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
        let placement = PlacementRequest::bound(self.base, auto, bind);
        let mut source = None;
        let admitted = match kind {
            Kind::Pe | Kind::Elf => {
                let bytes = read()?;
                let input = if matches!(kind, Kind::Pe) { ImageSource::Pe(&bytes) } else { ImageSource::Elf(&bytes) };
                let image = ir_image::admit(input, placement, AdmissionPolicy::default());
                source = retain_file.then_some(bytes);
                image
            }
            Kind::Real | Kind::Checkout => {
                let (rom, symbols) = if meta.is_dir() {
                    let images = gba_image::read_images(path)?.ok_or("guest image directory lacks its cartridge ELF or ROM")?;
                    (images.rom, Some(images.elf))
                } else {
                    (ir_core::io::read_file(path, gba_image::MAX_ROM_BYTES).map_err(|e| format!("{}: {e}", path.display()))?, None)
                };
                let policy = if self.require_pair { AdmissionPolicy::RequireMatchedCartridge } else { AdmissionPolicy::AllowRawCartridge };
                ir_image::admit_cartridge(rom, symbols, placement, policy)
            }
            Kind::N64 => {
                let rom = ir_core::io::read_file(path, ir_image::n64::MAX_ROM_BYTES).map_err(|e| format!("{}: {e}", path.display()))?;
                ir_image::admit(ImageSource::N64(rom), placement, AdmissionPolicy::default())
            }
        }.map_err(|e| e.to_string())?;
        Ok((Some(Image { admitted, path: path_text }), source))
    }
}

/// The path is presentation metadata, never a source of loader authority.
pub(crate) struct Image {
    admitted: AdmittedImage,
    pub path: PathBuf,
}

impl std::ops::Deref for Image {
    type Target = AdmittedImage;
    fn deref(&self) -> &AdmittedImage { &self.admitted }
}

pub(crate) fn index_placement(model: Placement) -> ir_index::ImagePlacement {
    use ir_index::{BootMemory, ElfPlacement, ImagePlacement, PeLoaderModel, PltGotModel, RelroModel};
    match model {
        Placement::Elf { load_base, pie, protected_relro } => ImagePlacement::Elf64 {
            mode: if pie { ElfPlacement::PositionIndependent } else { ElfPlacement::Fixed }, load_base,
            relro: if protected_relro { RelroModel::ProtectedFullPages } else { RelroModel::NotAssumed },
            pltgot: PltGotModel::BoundPltMutableResolverSlots,
        },
        Placement::Pe { load_base, .. } => ImagePlacement::Pe32Plus {
            load_base, loader: PeLoaderModel::BoundIatMutableDelayAndLoaderSlots,
        },
        Placement::Cartridge { load_base } => ImagePlacement::Cartridge { load_base },
        Placement::MappedBoot { entry } => ImagePlacement::MappedBoot { entry, memory: BootMemory::Mutable },
    }
}

pub(crate) fn report_mappings(image: &AdmittedImage) -> Vec<ir_report::dossier::ImageMapping> {
    image.mapping().file_mappings().iter().map(|m| ir_report::dossier::ImageMapping {
        guest: m.guest, file_offset: m.file_offset, len: m.len,
    }).collect()
}

/// The exact normalized slices and loader admission used together by both
/// audit modes. A mutable boot mapping has no immutable slices.
pub(crate) struct VerifiedBoot<'a> {
    pub spans: Vec<(u64, &'a [u8])>,
    pub admission: ir_index::ImageAdmission,
    pub placement: ir_index::ImagePlacement,
}

impl Image {
    pub(crate) fn admit(path: &Path, source: ImageSource<'_>, base: Option<u64>) -> Result<Self, String> {
        let admitted = ir_image::admit(source, PlacementRequest::bound(base, false, None), AdmissionPolicy::default())
            .map_err(|e| e.to_string())?;
        Ok(Self { admitted, path: path.into() })
    }

    pub(crate) fn cartridge(path: PathBuf, rom: Vec<u8>, elf: Vec<u8>) -> Result<Self, String> {
        let admitted = ir_image::admit_cartridge(rom, Some(elf), PlacementRequest::default(), AdmissionPolicy::RequireMatchedCartridge)
            .map_err(|e| e.to_string())?;
        Ok(Self { admitted, path })
    }

    pub(crate) fn data_address(&self, raw: u64) -> Result<GuestDataAddr, String> {
        GuestDataAddr::resolve(self.abi(), raw)
    }

    pub(crate) fn placement(&self) -> ir_index::ImagePlacement { index_placement(self.mapping().placement()) }

    pub(crate) fn check_index(&self, header: &Header) -> Result<(), String> {
        let placement = self.placement();
        let contract = &header.semantic_contract;
        if BoundTarget::check_index(self.target().profile(), self.digest(), index_static_base(placement), header).is_err()
            || self.target_identity().1 != contract.abi
            || !placement.same_mapping(contract.placement)
        {
            return Err("guest image digest, target or load placement does not match the index".into());
        }
        Ok(())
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
        let ImageBytes::N64(image) = self.bytes() else { return Ok(None) };
        let c = &header.semantic_contract;
        let payload = image.kernel_range();
        if c.memory_regions != [ir_index::GlobalRegion { start: payload.start, end: payload.end }] {
            return Err("index differs from mapped boot payload".into());
        }
        let spans = c.boot_rodata.iter().map(|&(start, end)| {
            if !payload.contains(&start) { return Err("unmapped boot contract"); }
            Ok((start, image.payload_slice(start..end).ok_or("boot range exceeds payload")?))
        }).collect::<Result<Vec<_>, &str>>()?;
        let admission = ir_index::ImageAdmission::from_ranges(self.executable().ranges(), &spans);
        if admission.readonly_sha256 != c.admission.readonly_sha256
            || admission.eval_readonly_sha256 != c.admission.eval_readonly_sha256 {
            return Err("boot contract bytes disagree with index admission".into());
        }
        Ok(Some(VerifiedBoot { spans, admission, placement: c.placement }))
    }

    fn preview(&self, address: u64, span: Span<'_>, length: usize) -> ImagePreview {
        let immutable = self.immutable_bytes(address, length);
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
