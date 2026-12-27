//! Raw guest byte/word reading, symbol resolution, and scoped decode admission.

use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, Write},
};

use arch_common::{Lifted, Lifter, registers::x86::LONG};
use ir_core::provenance::Address;
use ir_eval::bytes::{self, DecodePolicy, TerminatorPolicy, TextEncoding};
use ir_image::{AdmittedImage, Span, elf, pe};
use ir_index::{
    GuestDataAddr,
    display::{ImagePreview, write_address_json},
    overlay::PcSelector,
};
use ir_report::dossier::ImageMapping;
use serde::{Deserialize, Serialize};

use crate::{
    error::{Result, SdkError},
    program::{Code, CodeState},
    target::Target,
};

/// Default byte count for [`read_bytes`] when callers do not pick a length.
pub const DEFAULT_BYTE_LENGTH: usize = 64;
/// Maximum byte count accepted by [`read_bytes`] and [`read_words`].
pub const MAX_BYTE_LENGTH: usize = 4096;
/// Maximum UTF-8 byte length for printable selectors.
pub const SELECTOR_BYTES: usize = 1024;

/// Word width requested when decoding raw guest bytes as numeric words.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum WordFormat {
    /// 4-byte words decoded in target endianness.
    U32,
    /// 8-byte words decoded in target endianness.
    U64,
}

impl WordFormat {
    /// Parse `"u32"` or `"u64"`.
    pub fn parse(text: &str) -> Result<Self> {
        match text {
            "u32" => Ok(Self::U32),
            "u64" => Ok(Self::U64),
            other => Err(SdkError::invalid_argument(format!(
                "invalid --words value {other:?}; use u32 for 4-byte words or u64 for 8-byte words"
            ))),
        }
    }

    /// Word width in bytes.
    pub const fn size(self) -> usize {
        match self {
            Self::U32 => 4,
            Self::U64 => 8,
        }
    }

    /// Endian-qualified display label (for example `"u32.le"` or `"u64.be"`).
    pub const fn label(self, endian: ir_core::ast::Endian) -> &'static str {
        match (self, endian) {
            (Self::U32, ir_core::ast::Endian::Little) => "u32.le",
            (Self::U32, ir_core::ast::Endian::Big) => "u32.be",
            (Self::U64, ir_core::ast::Endian::Little) => "u64.le",
            (Self::U64, ir_core::ast::Endian::Big) => "u64.be",
        }
    }
}

/// Owned byte slice returned by [`read_bytes_at`].
#[derive(Clone, Debug, Serialize)]
pub struct ByteSlice {
    /// Guest virtual address of the first byte.
    pub address: u64,
    /// Number of bytes read.
    pub length: usize,
    /// Printable sanitized section or mapping name.
    pub section: String,
    /// Start address of the containing mapping.
    pub section_start: u64,
    /// Exclusive end address of the containing mapping.
    pub section_end: u64,
    /// True when the loader marks the entire range immutable at runtime.
    pub immutable: bool,
    /// Raw bytes copied from the initial mapped image.
    pub bytes: Vec<u8>,
    /// Lowercase hex preview matching [`ImagePreview::hex`].
    pub hex: String,
    /// Printable UTF-8 prefix preview.
    pub utf8: String,
    /// Printable UTF-16LE prefix preview.
    pub utf16le: String,
}

impl From<ImagePreview> for ByteSlice {
    fn from(preview: ImagePreview) -> Self {
        let bytes = bytes::decode_hex_bytes(&preview.hex).unwrap_or_default();
        Self {
            address: preview.address,
            length: preview.length,
            section: preview.section,
            section_start: preview.section_start,
            section_end: preview.section_end,
            immutable: preview.immutable,
            bytes,
            hex: preview.hex,
            utf8: preview.utf8,
            utf16le: preview.utf16le,
        }
    }
}

/// Single target-endian numeric word decoded from mapped image bytes.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct DecodedWord {
    /// Loaded guest virtual address of the word.
    pub address: u64,
    /// Zero-padded hex representation in target endianness.
    pub hex: String,
    /// Raw on-image byte sequence in lowercase hex.
    pub raw_hex: String,
}

/// Byte preview extended with decoded target-endian numeric words.
#[derive(Serialize)]
pub struct WordsPreview {
    /// Underlying raw byte preview (flattened for CLI JSON parity).
    #[serde(flatten)]
    pub preview: ImagePreview,
    /// Origin label (`"initial-image"`).
    pub source: &'static str,
    /// Stored pointer width in bytes for the target ABI.
    pub pointer_bytes: usize,
    /// Endian-qualified word format label.
    pub word_format: &'static str,
    /// Explicit qualification warning that words are not proved pointers.
    pub qualification: &'static str,
    /// Full decoded words starting at `preview.address`.
    pub words: Vec<DecodedWord>,
    /// Trailing byte count shorter than one full word.
    pub trailing_bytes: usize,
    /// Lowercase hex of trailing bytes, omitted in JSON when empty.
    #[serde(skip_serializing_if = "String::is_empty")]
    pub trailing_hex: String,
}

/// Return whether `ch` is safe for printable CLI/JSON previews.
pub fn printable(ch: char) -> bool {
    bytes::is_safe_printable(ch)
}

/// Validate a printable nonempty selector up to [`SELECTOR_BYTES`].
pub fn validate_selector(target: &str) -> Result<()> {
    if target.trim().is_empty() || target.len() > SELECTOR_BYTES || !target.chars().all(printable) {
        return Err(SdkError::invalid_argument(format!(
            "expected a printable nonempty selector up to {SELECTOR_BYTES} bytes"
        )));
    }
    Ok(())
}

/// Parse a hexadecimal guest address with optional `0x` / `0X` prefix.
pub fn parse_address(text: &str) -> Option<u64> {
    let digits = text
        .strip_prefix("0x")
        .or_else(|| text.strip_prefix("0X"))
        .unwrap_or(text);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    u64::from_str_radix(digits, 16).ok()
}

/// Check that a byte read length is within `1..=MAX_BYTE_LENGTH`.
pub fn check_byte_length(length: usize) -> Result<()> {
    if !(1..=MAX_BYTE_LENGTH).contains(&length) {
        return Err(SdkError::invalid_argument(format!(
            "length must be in 1..={MAX_BYTE_LENGTH} bytes; requested {length}"
        )));
    }
    Ok(())
}

/// Convert loader file mappings from an [`AdmittedImage`] into dossier records.
pub fn report_mappings(image: &AdmittedImage) -> Vec<ImageMapping> {
    image
        .mapping()
        .file_mappings()
        .iter()
        .map(|m| ImageMapping {
            guest: m.guest,
            file_offset: m.file_offset,
            len: m.len,
        })
        .collect()
}

fn build_preview(image: &AdmittedImage, address: u64, span: Span<'_>, length: usize) -> ImagePreview {
    let immutable = image.immutable_bytes(address, length);
    let slice = &span.bytes[..length];
    let hex = bytes::encode_hex(slice);
    let policy = DecodePolicy {
        min_chars: 0,
        max_bytes: length,
        terminator: TerminatorPolicy::BoundedPrefix,
        allow_whitespace_controls: false,
        reject_format_chars: true,
    };
    let utf8 = bytes::decode_text(slice, TextEncoding::Utf8, policy)
        .map(|d| d.text)
        .unwrap_or_default();
    let utf16le = bytes::decode_text(slice, TextEncoding::Utf16Le, policy)
        .map(|d| d.text)
        .unwrap_or_default();
    let section = span
        .name
        .chars()
        .map(|ch| if printable(ch) { ch } else { '\u{fffd}' })
        .collect();
    ImagePreview {
        address,
        length,
        section,
        section_start: span.start,
        section_end: span.end,
        immutable,
        hex,
        utf8,
        utf16le,
    }
}

/// Read mapped initial image bytes into an [`ImagePreview`] without leaving one section.
pub fn read_bytes(
    image: &AdmittedImage,
    address: GuestDataAddr,
    length: usize,
) -> Result<ImagePreview> {
    check_byte_length(length)?;
    let addr = address.get();
    let (addr, span) = image.locate(addr).ok_or_else(|| {
        SdkError::target(format!(
            "address {addr:#x} is not mapped in the guest image; check the load base and use a guest address, not a file offset"
        ))
    })?;
    if length > span.bytes.len() {
        return Err(SdkError::invalid_argument(format!(
            "range at {addr:#x} of {length} bytes crosses section {:?} ending at {:#x}; read at most {} bytes from this address",
            span.name,
            span.end,
            span.bytes.len()
        )));
    }
    Ok(build_preview(image, addr, span, length))
}

/// Typed convenience wrapper reading owned [`ByteSlice`] from a [`Code<T, K>`].
pub fn read_bytes_at<T: Target, K: CodeState>(
    code: &Code<T, K>,
    address: u64,
    length: usize,
) -> Result<ByteSlice> {
    let addr = GuestDataAddr::resolve(code.image().abi(), address).map_err(SdkError::target)?;
    let preview = read_bytes(code.image(), addr, length)?;
    Ok(ByteSlice::from(preview))
}

/// Read mapped initial image bytes and decode aligned target-endian words.
pub fn read_words(
    image: &AdmittedImage,
    address: GuestDataAddr,
    length: usize,
    format: WordFormat,
) -> Result<WordsPreview> {
    check_byte_length(length)?;
    let addr = address.get();
    let (addr, span) = image.locate(addr).ok_or_else(|| {
        SdkError::target(format!(
            "address {addr:#x} is not mapped in the guest image; check the load base and use a guest address, not a file offset"
        ))
    })?;
    if length > span.bytes.len() {
        return Err(SdkError::invalid_argument(format!(
            "range at {addr:#x} of {length} bytes crosses section {:?} ending at {:#x}; read at most {} bytes from this address",
            span.name,
            span.end,
            span.bytes.len()
        )));
    }
    let slice = &span.bytes[..length];
    let preview = build_preview(image, addr, span, length);
    let endian = image.target().profile().endian();
    let word_bytes = format.size();
    let full = slice.len() / word_bytes;
    let mut words = Vec::with_capacity(full);
    for i in 0..full {
        let start = i * word_bytes;
        let chunk = &slice[start..start + word_bytes];
        let value = match (format, endian) {
            (WordFormat::U32, ir_core::ast::Endian::Little) => {
                let Ok(arr) = <[u8; 4]>::try_from(chunk) else { continue };
                u64::from(u32::from_le_bytes(arr))
            }
            (WordFormat::U32, ir_core::ast::Endian::Big) => {
                let Ok(arr) = <[u8; 4]>::try_from(chunk) else { continue };
                u64::from(u32::from_be_bytes(arr))
            }
            (WordFormat::U64, ir_core::ast::Endian::Little) => {
                let Ok(arr) = <[u8; 8]>::try_from(chunk) else { continue };
                u64::from_le_bytes(arr)
            }
            (WordFormat::U64, ir_core::ast::Endian::Big) => {
                let Ok(arr) = <[u8; 8]>::try_from(chunk) else { continue };
                u64::from_be_bytes(arr)
            }
        };
        let hex = if format == WordFormat::U64 {
            format!("{value:#018x}")
        } else {
            format!("{value:#010x}")
        };
        words.push(DecodedWord {
            address: addr.wrapping_add(start as u64),
            hex,
            raw_hex: bytes::encode_hex(chunk),
        });
    }
    let tail = &slice[full * word_bytes..];
    Ok(WordsPreview {
        preview,
        source: "initial-image",
        pointer_bytes: usize::from(image.target().profile().stored_pointer_bytes()),
        word_format: format.label(endian),
        qualification: "numeric values decoded in target endianness; not proved pointers",
        words,
        trailing_bytes: tail.len(),
        trailing_hex: bytes::encode_hex(tail),
    })
}

/// Typed convenience wrapper decoding words from a [`Code<T, K>`].
pub fn read_words_at<T: Target, K: CodeState>(
    code: &Code<T, K>,
    address: u64,
    length: usize,
    format: WordFormat,
) -> Result<WordsPreview> {
    let addr = GuestDataAddr::resolve(code.image().abi(), address).map_err(SdkError::target)?;
    read_words(code.image(), addr, length, format)
}

/// Best-effort concrete prefix preview for a validated data address.
pub fn preview_at(image: &AdmittedImage, address: GuestDataAddr, length: usize) -> Option<ImagePreview> {
    let (addr, span) = image.locate(address.get())?;
    let max_len = length.min(span.bytes.len()).min(MAX_BYTE_LENGTH);
    let len = image.concrete_prefix(addr, max_len)?;
    if len == 0 {
        return None;
    }
    Some(build_preview(image, addr, span, len))
}

/// Exact-address preview for archive queries without re-resolving coordinates.
pub fn exact_preview(image: &AdmittedImage, at: u64, length: usize) -> Option<ImagePreview> {
    let address = GuestDataAddr::resolve(image.abi(), at)
        .ok()
        .filter(|addr| addr.get() == at)?;
    preview_at(image, address, length)
}

/// Write an [`ImagePreview`] as text or single-line JSON.
pub fn write_preview(out: &mut impl Write, preview: &ImagePreview, json: bool) -> io::Result<()> {
    if json {
        serde_json::to_writer(&mut *out, preview)?;
        writeln!(out)
    } else {
        writeln!(out, "{preview}")
    }
}

/// Write a [`WordsPreview`] as text or single-line JSON.
pub fn write_words_preview(
    out: &mut impl Write,
    preview: &WordsPreview,
    json: bool,
) -> io::Result<()> {
    if json {
        write_address_json(&mut *out, preview)?;
        return writeln!(out);
    }
    writeln!(out, "{}", preview.preview)?;
    writeln!(
        out,
        "words: {} ({}; {}; pointer_bytes={}; numeric values, not proved pointers)",
        preview.word_format,
        preview.source,
        if preview.preview.immutable {
            "immutable bytes"
        } else {
            "initial mapped bytes (not proved immutable)"
        },
        preview.pointer_bytes
    )?;
    for word in &preview.words {
        writeln!(
            out,
            "{:#x}  {}  {}  [raw: {}]",
            word.address, preview.word_format, word.hex, word.raw_hex
        )?;
    }
    if preview.trailing_bytes != 0 {
        writeln!(
            out,
            "trailing partial word: {} byte(s) [raw: {}]",
            preview.trailing_bytes, preview.trailing_hex
        )?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Symbol resolution and admitted ELF decoding shared with `patch` and `ir-cli`
// ---------------------------------------------------------------------------

/// Iterator over `(name, address)` function symbols and aliases in an ELF image.
pub fn elf_symbols(image: &elf::Executable) -> impl Iterator<Item = (&str, Address)> {
    image
        .functions
        .iter()
        .map(|(&at, (name, _))| (name.as_str(), at))
        .chain(image.function_aliases.iter().map(|(name, at)| (name.as_str(), *at)))
}

pub(crate) fn pe_entry(image: &pe::Executable, export: &pe::Export) -> Option<Address> {
    let pe::ExportTarget::Address(pc) = export.target else {
        return None;
    };
    let entry = Address { context: LONG, pc };
    image.functions.contains_key(&entry).then_some(entry)
}

/// Iterator over `(name, address)` code exports in a PE32+ image.
pub fn pe_symbols(image: &pe::Executable) -> impl Iterator<Item = (&str, Address)> {
    image
        .exports
        .iter()
        .filter_map(|export| Some((export.name.as_deref()?, pe_entry(image, export)?)))
}

/// Match symbols by exact name, trailing C++ scope components, or substring.
///
/// Multiple matches at the highest non-empty tier are returned so callers can
/// report ambiguity explicitly.
pub fn symbol_matches<'a>(
    wanted: &str,
    coordinate: Option<PcSelector>,
    symbols: impl Iterator<Item = (&'a str, Address)>,
) -> BTreeMap<Address, BTreeSet<&'a str>> {
    let scoped = ir_index::symbol::query_path(wanted);
    let mut best = 3;
    let mut found = BTreeMap::<Address, BTreeSet<&str>>::new();
    for (name, at) in symbols {
        let tier = if name == wanted {
            0
        } else if scoped
            .as_ref()
            .is_some_and(|path| ir_index::symbol::matches(name, path))
        {
            1
        } else if coordinate.is_none() && name.contains(wanted) {
            2
        } else {
            continue;
        };
        if tier < best {
            best = tier;
            found.clear();
        }
        if tier == best {
            found.entry(at).or_default().insert(name);
        }
    }
    if let Some(pc) = coordinate {
        found.retain(|at, _| {
            at.pc == pc.pc && pc.context.is_none_or(|context| context == at.context.0)
        });
    }
    found
}

fn find_symbol<'a>(
    wanted: &str,
    symbols: impl Iterator<Item = (&'a str, Address)>,
) -> Result<Address> {
    let found = symbol_matches(wanted, None, symbols);
    if found.len() > 1 {
        let candidates: Vec<_> = found
            .iter()
            .take(12)
            .map(|(at, names)| {
                format!(
                    "{} at {:#x}",
                    names.iter().copied().collect::<Vec<_>>().join(" / "),
                    at.pc
                )
            })
            .collect();
        let more = found.len().saturating_sub(candidates.len());
        let more = if more == 0 {
            String::new()
        } else {
            format!(" and {more} more")
        };
        return Err(SdkError::target(format!(
            "multiple function symbols match {wanted:?}: {}{more}; give the exact name or select a listed guest address",
            candidates.join(", ")
        )));
    }
    found.into_keys().next().ok_or_else(|| {
        SdkError::target(format!(
            "no function symbol named or containing {wanted:?}; check the ELF function or PE code export name, or select a loaded guest address"
        ))
    })
}

/// Resolve an ELF function symbol or alias uniquely.
pub fn elf_symbol(image: &elf::Executable, wanted: &str) -> Result<Address> {
    find_symbol(wanted, elf_symbols(image))
}

/// Resolve a PE32+ code export symbol uniquely.
pub fn pe_symbol(image: &pe::Executable, wanted: &str) -> Result<Address> {
    find_symbol(wanted, pe_symbols(image))
}

/// True when `at` is a loader-known executable start in an ELF image.
pub fn elf_start(image: &elf::Executable, at: Address) -> bool {
    image.code_end(at.pc).is_some()
        && (image.functions.contains_key(&at)
            || at == image.entry
            || (at.context == LONG
                && (image.constructors.contains(&at.pc) || image.unwind.contains_key(&at.pc))))
}

/// Guard instruction decoding so unverified loader bytes cannot be lifted.
pub fn admitted_decode(
    overlaps: impl Fn(usize) -> bool,
    decode: impl FnOnce() -> std::result::Result<Option<Lifted>, String>,
) -> std::result::Result<Option<Lifted>, String> {
    ir_image::guard_instruction(overlaps, decode, |_| {
        Err("instruction overlaps unverified loader bytes".into())
    })
}

/// Decode one instruction inside an ELF function scope while refusing unverified bytes.
pub fn admitted_elf_decode(
    image: &elf::Executable,
    root: Address,
    at: Address,
    lifter: &dyn Lifter,
) -> std::result::Result<Option<Lifted>, String> {
    admitted_decode(
        |len| image.overlaps_unverified_bytes(at.pc, len),
        || ir_workbench::claim::receipts::elf_decode(image, root, at, lifter),
    )
}
