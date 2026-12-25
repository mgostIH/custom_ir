//! Inspect only mapped bytes in an explicitly supplied guest image.
use std::{fs, io::{self, Write}, path::{Path, PathBuf}};

use ir_index::{GuestDataAddr, Header, display::ImagePreview};
use ir_image::{AdmittedImage, AdmissionPolicy, ImageSource, PlacementRequest, SnapshotBinding, Span};

use ir_workbench::workspace::Identity;

pub(crate) const DEFAULT_LENGTH: usize = 64;
pub(crate) const MAX_LENGTH: usize = 4096;
const IMAGE_CONFLICT: &str = "--pe, --elf, --real and --n64 are mutually exclusive";
pub(super) const N64_PATH: &str = "use --n64 PATH to select an N64 ROM";
pub(crate) const USAGE: &str = "\
Read initial image bytes at a guest address, with hex and text previews.
Usage: custom-ir read-bytes IMAGE --address HEX [--length N] [--words u32|u64]
       [--base HEX] [--patch FILE] [--format text|json]
Example: custom-ir read-bytes --elf crates/ir-cli/tests/fixtures/link/host.elf --address 0x555555555040 --length 16

Choose one IMAGE
  --elf PATH | --pe PATH   Load an x86-64 ELF64 or PE32+ image.
  --base HEX               Set its 4 KiB-aligned load address. Defaults: 0x555555554000
                           for position-independent ELF, preferred base for PE.
                           Fixed ELF cannot move. Moving PE requires DIR64 relocations.
  --real [PATH]            GBA ROM at 0x08000000 or a matched cartridge ELF/ROM directory.
                           Omit PATH for the configured checkout or use --real --checkout DIR.
  --n64 PATH               Read the normalized boot payload, not the entire ROM.

  --address HEX            Loaded guest address, not a file offset. The 0x prefix is optional.
  --length N               Decimal byte count, 1 to 4096 (default 64). Stay in one section.
  --words u32|u64          Also decode 4- or 8-byte words starting at --address, in target
                           byte order. Trailing bytes stay separate. Values are not proven pointers.
  --patch FILE             Apply a matching patch_set v1 JSON in memory. Leaves the image intact.
  --format text|json       Print a text preview (default) or one JSON object.
  -h, --help               Show this help.

The loader may relocate bytes or supply synthetic import addresses. This is not live memory.";

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Deserialize)]
#[serde(rename_all = "lowercase")]
pub(crate) enum WordFormat {
    U32,
    U64,
}

impl WordFormat {
    pub(crate) fn parse(text: &str) -> Result<Self, String> {
        match text {
            "u32" => Ok(Self::U32),
            "u64" => Ok(Self::U64),
            _ => Err(format!("invalid --words value {text:?}; use u32 for 4-byte words or u64 for 8-byte words")),
        }
    }

    pub(crate) const fn size(self) -> usize {
        match self {
            Self::U32 => 4,
            Self::U64 => 8,
        }
    }

    pub(crate) const fn label(self, endian: ir_core::ast::Endian) -> &'static str {
        match (self, endian) {
            (Self::U32, ir_core::ast::Endian::Little) => "u32.le",
            (Self::U32, ir_core::ast::Endian::Big) => "u32.be",
            (Self::U64, ir_core::ast::Endian::Little) => "u64.le",
            (Self::U64, ir_core::ast::Endian::Big) => "u64.be",
        }
    }
}

#[derive(serde::Serialize)]
pub(crate) struct DecodedWord {
    pub(crate) address: u64,
    pub(crate) hex: String,
    pub(crate) raw_hex: String,
}

#[derive(serde::Serialize)]
pub(crate) struct WordsPreview {
    #[serde(flatten)]
    pub(crate) preview: ImagePreview,
    pub(crate) source: &'static str,
    pub(crate) pointer_bytes: usize,
    pub(crate) word_format: &'static str,
    pub(crate) qualification: &'static str,
    pub(crate) words: Vec<DecodedWord>,
    pub(crate) trailing_bytes: usize,
    #[serde(skip_serializing_if = "String::is_empty")]
    pub(crate) trailing_hex: String,
}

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
        return Err("conflicting image directories for --real DIR and --checkout DIR; specify one directory with --real DIR".into());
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
            return Err(format!("{}: expected a matched cartridge directory containing both the ELF and ROM", path.display()));
        }
        if !meta.is_file() && !(matches!(kind, Kind::Real | Kind::Checkout) && meta.is_dir()) {
            return Err(format!("{}: expected a guest image file", path.display()));
        }
        let read = || ir_core::io::read_file(path, ir_core::io::MAX_EXECUTABLE_BYTES)
            .map_err(|error| format!("{}: {error}", path.display()));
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
                    let images = gba_image::read_images(path)?.ok_or_else(|| format!("{}: missing GBA cartridge ELF or ROM; select a directory containing the matched pair", path.display()))?;
                    (images.rom, Some(images.elf))
                } else {
                    (ir_core::io::read_file(path, gba_image::MAX_ROM_BYTES).map_err(|e| format!("{}: {e}", path.display()))?, None)
                };
                let policy = if self.require_pair { AdmissionPolicy::RequireMatchedCartridge } else { AdmissionPolicy::AllowRawCartridge };
                ir_image::admit_cartridge(rom, symbols, placement, policy)
            }
            Kind::N64 => {
                let rom = ir_core::io::read_file(path, ir_image::n64::MAX_ROM_BYTES).map_err(|e| format!("{}: {e}", path.display()))?;
                source = retain_file.then(|| rom.clone());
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

impl Image {
    pub(crate) fn from_admitted(path: PathBuf, admitted: AdmittedImage) -> Self {
        Self { admitted, path }
    }

    pub(crate) fn into_admitted(self) -> AdmittedImage { self.admitted }
}

impl std::borrow::Borrow<AdmittedImage> for Image {
    fn borrow(&self) -> &AdmittedImage { &self.admitted }
}

impl std::ops::Deref for Image {
    type Target = AdmittedImage;
    fn deref(&self) -> &AdmittedImage { &self.admitted }
}

pub(crate) fn report_mappings(image: &AdmittedImage) -> Vec<ir_report::dossier::ImageMapping> {
    image.mapping().file_mappings().iter().map(|m| ir_report::dossier::ImageMapping {
        guest: m.guest, file_offset: m.file_offset, len: m.len,
    }).collect()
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

    pub(crate) fn placement(&self) -> ir_index::ImagePlacement { ir_workbench::claim::index_placement(self.mapping().placement()) }

    pub(crate) fn check_index(&self, header: &Header) -> Result<(), String> {
        Identity::image(self).check_index(&header.semantic_contract)
    }

    pub(crate) fn read(&self, address: GuestDataAddr, length: usize) -> Result<ImagePreview, String> {
        check_length(length)?;
        let address = address.get();
        let (address, span) = self.locate(address).ok_or_else(|| format!("address {address:#x} is not mapped in the guest image; check the load base and use a guest address, not a file offset"))?;
        if length > span.bytes.len() {
            return Err(format!("range at {address:#x} of {length} bytes crosses section {:?} ending at {:#x}; read at most {} bytes from this address", span.name, span.end, span.bytes.len()));
        }
        Ok(self.preview(address, span, length))
    }

    pub(crate) fn read_words(&self, address: GuestDataAddr, length: usize, format: WordFormat) -> Result<WordsPreview, String> {
        check_length(length)?;
        let addr = address.get();
        let (addr, span) = self.locate(addr).ok_or_else(|| format!("address {addr:#x} is not mapped in the guest image; check the load base and use a guest address, not a file offset"))?;
        if length > span.bytes.len() {
            return Err(format!("range at {addr:#x} of {length} bytes crosses section {:?} ending at {:#x}; read at most {} bytes from this address", span.name, span.end, span.bytes.len()));
        }
        let bytes = &span.bytes[..length];
        let preview = self.preview(addr, span, length);
        let endian = self.target().profile().endian();
        let word_bytes = format.size();
        let full = bytes.len() / word_bytes;
        let mut words = Vec::with_capacity(full);
        for i in 0..full {
            let start = i * word_bytes;
            let chunk = &bytes[start..start + word_bytes];
            let value = match (format, endian) {
                (WordFormat::U32, ir_core::ast::Endian::Little) => u64::from(u32::from_le_bytes(chunk.try_into().expect("4 bytes"))),
                (WordFormat::U32, ir_core::ast::Endian::Big) => u64::from(u32::from_be_bytes(chunk.try_into().expect("4 bytes"))),
                (WordFormat::U64, ir_core::ast::Endian::Little) => u64::from_le_bytes(chunk.try_into().expect("8 bytes")),
                (WordFormat::U64, ir_core::ast::Endian::Big) => u64::from_be_bytes(chunk.try_into().expect("8 bytes")),
            };
            let hex = if format == WordFormat::U64 { format!("{value:#018x}") } else { format!("{value:#010x}") };
            words.push(DecodedWord {
                address: addr.wrapping_add(start as u64),
                hex,
                raw_hex: ir_eval::bytes::encode_hex(chunk),
            });
        }
        let tail = &bytes[full * word_bytes..];
        Ok(WordsPreview {
            preview,
            source: "initial-image",
            pointer_bytes: usize::from(self.target().profile().stored_pointer_bytes()),
            word_format: format.label(endian),
            qualification: "numeric values decoded in target endianness; not proved pointers",
            words,
            trailing_bytes: tail.len(),
            trailing_hex: ir_eval::bytes::encode_hex(tail),
        })
    }

    pub(crate) fn preview_at(&self, address: GuestDataAddr, length: usize) -> Option<ImagePreview> {
        let (address, span) = self.locate(address.get())?;
        let max_len = length.min(span.bytes.len()).min(MAX_LENGTH);
        let length = self.admitted.concrete_prefix(address, max_len)?;
        if length == 0 { return None; }
        Some(self.preview(address, span, length))
    }

    /// Exact-address preview for archive queries: never re-resolves a raw
    /// coordinate to a different guest address.
    pub(crate) fn exact_preview(&self, at: u64, length: usize) -> Option<ImagePreview> {
        let address = self.data_address(at).ok().filter(|address| address.get() == at)?;
        self.preview_at(address, length)
    }

    fn preview(&self, address: u64, span: Span<'_>, length: usize) -> ImagePreview {
        let immutable = self.immutable_bytes(address, length);
        let bytes = &span.bytes[..length];
        let hex = ir_eval::bytes::encode_hex(bytes);
        let policy = ir_eval::bytes::DecodePolicy {
            min_chars: 0,
            max_bytes: length,
            terminator: ir_eval::bytes::TerminatorPolicy::BoundedPrefix,
            allow_whitespace_controls: false,
            reject_format_chars: true,
        };
        let utf8 = ir_eval::bytes::decode_text(bytes, ir_eval::bytes::TextEncoding::Utf8, policy)
            .map(|d| d.text).unwrap_or_default();
        let utf16le = ir_eval::bytes::decode_text(bytes, ir_eval::bytes::TextEncoding::Utf16Le, policy)
            .map(|d| d.text).unwrap_or_default();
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
    ir_eval::bytes::is_safe_printable(ch)
}

pub(crate) fn parse_address(text: &str) -> Option<u64> {
    let digits = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")).unwrap_or(text);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_hexdigit()) { return None; }
    u64::from_str_radix(digits, 16).ok()
}

pub(crate) fn check_length(length: usize) -> Result<(), String> {
    if !(1..=MAX_LENGTH).contains(&length) { return Err(format!("length must be in 1..={MAX_LENGTH} bytes; requested {length}")); }
    Ok(())
}

pub(crate) fn value(flag: &str, args: &mut impl Iterator<Item = String>) -> Result<String, String> {
    args.next().filter(|value| is_value(value)).ok_or_else(|| {
        if flag == "--n64" { N64_PATH.into() } else { format!("{flag} requires a value") }
    })
}

pub(crate) fn run(args: impl IntoIterator<Item = String>, out: &mut impl Write) -> Result<(), String> {
    let (mut options, mut address, mut length, mut words, mut json, mut patch) = (Options::default(), None, None, None, None, None);
    let mut args = args.into_iter().peekable();
    while let Some(flag) = args.next() {
        if options.take(&flag, &mut args)? { continue; }
        match (flag.as_str(), value(&flag, &mut args)?) {
            ("--address", text) if address.is_none() => address = Some(parse_address(&text).ok_or("--address expects a hexadecimal guest address")?),
            ("--length", text) if length.is_none() => length = Some(text.parse().map_err(|_| "--length expects a decimal byte count")?),
            ("--words", text) if words.is_none() => words = Some(WordFormat::parse(&text)?),
            ("--patch", path) if patch.is_none() => patch = Some(PathBuf::from(path)),
            ("--format", format) if json.is_none() => json = Some(match format.as_str() {
                "text" => false, "json" => true, _ => return Err("--format expects text or json".into()),
            }),
            _ => return Err(format!("unknown or repeated {flag}\n{USAGE}")),
        }
    }
    let address = address.ok_or("read-bytes requires --address HEX; use the loaded guest address, not a file offset")?;
    let length = length.unwrap_or(DEFAULT_LENGTH);
    check_length(length)?;
    let base_image = options.load()?.ok_or("read-bytes requires --pe, --elf, --real or --n64")?;
    let (image, patch_meta) = match patch.as_deref() {
        Some(path) => {
            let (patched, meta) = crate::patch::apply_to_image(base_image, path)?;
            (patched, Some(meta))
        }
        None => (base_image, None),
    };
    let addr = image.data_address(address)?;
    let as_json = json.unwrap_or(false);
    let mut buf = Vec::new();
    if let Some(format) = words {
        write_words_preview(&mut buf, &image.read_words(addr, length, format)?, as_json).map_err(|e| e.to_string())?;
    } else {
        write_preview(&mut buf, &image.read(addr, length)?, as_json).map_err(|e| e.to_string())?;
    }
    if let Some(meta) = patch_meta.as_ref().filter(|m| m.is_patched()) {
        if as_json {
            let mut val: serde_json::Value = serde_json::from_slice(&buf).map_err(|e| e.to_string())?;
            if let Some(obj) = val.as_object_mut() {
                obj.insert("revision_id".into(), serde_json::json!(meta.revision_id.to_id_string()));
                obj.insert("patched".into(), serde_json::json!(true));
            }
            serde_json::to_writer(&mut *out, &val).map_err(|e| e.to_string())?;
            return writeln!(out).map_err(|e| e.to_string());
        }
        writeln!(out, "# image_revision: {} (patched=true)", meta.revision_id.short()).map_err(|e| e.to_string())?;
    }
    out.write_all(&buf).map_err(|e| e.to_string())
}

pub(crate) fn write_preview(out: &mut impl Write, preview: &ImagePreview, json: bool) -> io::Result<()> {
    if json { serde_json::to_writer(&mut *out, preview)?; writeln!(out) } else { writeln!(out, "{preview}") }
}

pub(crate) fn write_words_preview(out: &mut impl Write, preview: &WordsPreview, json: bool) -> io::Result<()> {
    if json {
        ir_index::display::write_address_json(&mut *out, preview)?;
        return writeln!(out);
    }
    writeln!(out, "{}", preview.preview)?;
    writeln!(
        out,
        "words: {} ({}; {}; pointer_bytes={}; numeric values, not proved pointers)",
        preview.word_format,
        preview.source,
        if preview.preview.immutable { "immutable bytes" } else { "initial mapped bytes (not proved immutable)" },
        preview.pointer_bytes
    )?;
    for word in &preview.words {
        writeln!(out, "{:#x}  {}  {}  [raw: {}]", word.address, preview.word_format, word.hex, word.raw_hex)?;
    }
    if preview.trailing_bytes != 0 {
        writeln!(out, "trailing partial word: {} byte(s) [raw: {}]", preview.trailing_bytes, preview.trailing_hex)?;
    }
    Ok(())
}

#[cfg(test)]
mod words_tests {
    use super::*;

    #[test]
    fn words_decode_target_endian_and_keep_trailing_bytes_explicit() {
        let mut rom = vec![0u8; 260];
        // GBA ROM is little-endian, pointer_bytes=4.
        rom[0x10..0x1b].copy_from_slice(&[0x78, 0x56, 0x34, 0x12, 0xf0, 0xde, 0xbc, 0x9a, 0xaa, 0xbb, 0xcc]);
        let gba = Image::admit(Path::new("test.gba"), ImageSource::Gba { rom: &rom, symbols: None }, None).expect("admit gba");
        let addr = gba.data_address(0x0800_0010).expect("gba addr");
        let w32 = gba.read_words(addr, 11, WordFormat::U32).expect("gba u32");
        assert_eq!(w32.word_format, "u32.le");
        assert_eq!(w32.pointer_bytes, 4);
        assert_eq!(w32.words.iter().map(|w| w.hex.as_str()).collect::<Vec<_>>(), vec!["0x12345678", "0x9abcdef0"]);
        assert_eq!(w32.trailing_bytes, 3);
        assert_eq!(w32.trailing_hex, "aabbcc");

        let mut text = Vec::new();
        write_words_preview(&mut text, &w32, false).expect("text");
        let text = String::from_utf8(text).expect("utf8");
        assert!(text.contains("0x8000010  u32.le  0x12345678"), "{text}");
        assert!(text.contains("trailing partial word: 3 byte(s) [raw: aabbcc]"), "{text}");

        // Existing no-option JSON stays exact ImagePreview keys only.
        let raw = gba.read(addr, 8).expect("raw read");
        let mut raw_json = Vec::new();
        write_preview(&mut raw_json, &raw, true).expect("raw json");
        let val: serde_json::Value = serde_json::from_slice(&raw_json).expect("parse");
        assert!(val.get("words").is_none() && val.get("word_format").is_none());

        // N64 ROM is big-endian, pointer_bytes=4.
        let mut n64 = vec![0u8; 0x1010];
        n64[0..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
        n64[8..12].copy_from_slice(&0x8024_6000u32.to_be_bytes());
        n64[0x1000..0x1008].copy_from_slice(&0x0123_4567_89ab_cdefu64.to_be_bytes());
        let n64 = Image::admit(Path::new("test.n64"), ImageSource::N64(n64), None).expect("admit n64");
        let n64_addr = n64.data_address(0x8024_6000).expect("n64 addr");
        let w64 = n64.read_words(n64_addr, 8, WordFormat::U64).expect("n64 u64");
        assert_eq!(w64.word_format, "u64.be");
        assert_eq!(w64.words[0].hex, "0x0123456789abcdef");
        assert_eq!(w64.trailing_bytes, 0);
        let mut wjson = Vec::new();
        write_words_preview(&mut wjson, &w64, true).expect("wjson");
        let wval: serde_json::Value = serde_json::from_slice(&wjson).expect("parse wjson");
        assert_eq!(wval["word_format"], "u64.be");
        assert_eq!(wval["qualification"], "numeric values decoded in target endianness; not proved pointers");
        assert_eq!(wval["words"][0]["hex"], "0x0123456789abcdef");
        assert_eq!(wval["words"][0]["address"], "0xffffffff80246000");
    }
}
