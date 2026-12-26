//! Read-only image inspection: bytes, words, pattern/pointer search,
//! disassembly, symbol resolution, and discipline-preserving IR, CFG, pseudo-C,
//! slice, and specialization helpers.
//!
//! Raw image reads, literal hits, and pointer candidates are presentation and
//! discovery aids only; they never promote unproved dispatch edges or alter
//! proof authority. Lifting helpers explicitly preserve [`LiftDiscipline`].

use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    io::{self, Write},
};

use arch_common::{Isa, Lifted, Lifter, Window, registers::x86::LONG};
use ir_analysis::{
    Pc,
    discover::{self, Discovery, Limits},
    frame::FrameContract,
    slice::{MemoryPolicy, Seed, Slice, SliceGraph},
    view::IrView,
};
use ir_core::{
    ast::{BlockId, ContextId, Function, Op, ValueId},
    memory::MemoryContract,
    observation::HostBus,
    provenance::{Address, Provenance, Site},
};
use ir_eval::bytes::{self, DecodePolicy, TerminatorPolicy, TextEncoding};
use ir_image::{AdmittedImage, ImageBytes, ImageSpan, Span, SpanScope, elf, pe};
use ir_index::{
    GuestDataAddr, LiteralJoinIndex, ReferencePoint, WorkspaceSession,
    display::{ImagePreview, write_address_json},
    overlay::PcSelector,
    pointer_word_format,
};
use ir_passes::{
    ReadOnlyImage,
    specialize::{self, Budget},
};
use ir_report::{
    dossier::{Image as DossierImage, ImageMapping, Input as DossierInput, ReadonlyContract},
    pseudo::{PseudoOptions, render_pseudo_to_string},
};
use serde::{Deserialize, Serialize};

use crate::{
    error::{Result, SdkError},
    program::{Code, CodeState},
    target::Target,
    view::{FuncRef, LiftDiscipline},
};

/// Default byte count for [`read_bytes`] when callers do not pick a length.
pub const DEFAULT_BYTE_LENGTH: usize = 64;
/// Maximum byte count accepted by [`read_bytes`] and [`read_words`].
pub const MAX_BYTE_LENGTH: usize = 4096;
/// Maximum UTF-8 byte length for printable selectors.
pub const SELECTOR_BYTES: usize = 1024;

/// Default instruction count displayed before the target PC in [`disassemble`].
pub const DEFAULT_BEFORE: usize = 5;
/// Default instruction count displayed after the target PC in [`disassemble`].
pub const DEFAULT_AFTER: usize = 12;
/// Default total machine-byte budget for [`disassemble`].
pub const DEFAULT_MAX_BYTES: usize = 512;
/// Maximum instruction count accepted before the target PC.
pub const MAX_BEFORE: usize = 128;
/// Maximum instruction count accepted after the target PC.
pub const MAX_AFTER: usize = 256;
/// Maximum total machine-byte budget accepted by [`disassemble`].
pub const MAX_BYTES_CAP: usize = 4096;
const MAX_ANCHOR_SWEEP_INSTS: usize = 65_536;

/// Default JSON pagination limit for image search.
pub const DEFAULT_SEARCH_LIMIT: usize = 50;
/// Maximum encoded pattern length accepted by image search.
pub const MAX_LITERAL_BYTES: usize = 512;
/// Maximum matches retained in a single scan before marking `scan_capped`.
pub const MAX_SCAN_MATCHES: usize = 4096;
/// Maximum reference or overlap witnesses attached to one literal hit.
pub const MAX_WITNESSES_PER_HIT: usize = 5;
/// Work budget for strided overlap checks against literal hits.
pub const MAX_STRIDED_POINT_CHECKS: usize = 1_000_000;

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

fn pe_entry(image: &pe::Executable, export: &pe::Export) -> Option<Address> {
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

// ---------------------------------------------------------------------------
// Disassembly
// ---------------------------------------------------------------------------

/// Request parameters for [`disassemble`].
#[derive(Clone, Debug)]
pub struct DisasmRequest {
    /// Target instruction PC and optional architectural context.
    pub selector: PcSelector,
    /// Maximum instructions to decode before `selector`.
    pub before: usize,
    /// Maximum instructions to decode after `selector`.
    pub after: usize,
    /// Maximum total machine bytes emitted.
    pub max_bytes: usize,
    /// Include low-level L0 IR operations or lift diagnostics per instruction.
    pub include_l0: bool,
}

/// One decoded instruction entry inside a [`DisasmListing`].
#[derive(Clone, Debug, Serialize)]
pub struct DisasmInst {
    /// Hex-formatted instruction PC.
    pub pc: String,
    /// Architectural context ID (0 on x86-64/MIPS FR0, 1 on Thumb/MIPS FR1).
    pub context: u32,
    /// Instruction encoding length in bytes.
    pub len: usize,
    /// Raw machine bytes in lowercase hex.
    pub bytes_hex: String,
    /// Formatted disassembly text.
    pub text: String,
    /// True for the requested center instruction.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub target: bool,
    /// True for a MIPS branch delay-slot instruction.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub delay_slot: bool,
    /// Optional L0 IR operations lifted from this instruction.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub l0_ops: Option<Vec<String>>,
}

/// Structured instruction-with-bytes listing returned by [`disassemble`].
#[derive(Clone, Debug, Serialize)]
pub struct DisasmListing {
    /// Revision identifier of the inspected image.
    pub revision_id: String,
    /// True when the inspected image carries a non-empty patch set.
    pub patched: bool,
    /// Target ISA name (`"x86"`, `"gba"`, `"mips"`).
    pub isa: String,
    /// Normalized hex target address.
    pub address: String,
    /// Architectural context ID used for decoding.
    pub context: u32,
    /// Boundary synchronization mode (`"function_start"`, `"fixed_width"`, or `"unanchored_raw"`).
    pub sync: &'static str,
    /// Optional x86-64 function start used to synchronize decoding.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub anchor: Option<String>,
    /// Optional warning explaining truncation, unanchored decoding, or unavailable bytes.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub warning: Option<String>,
    /// True when `max_bytes` clipped instructions before or after the target PC.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub truncated: bool,
    /// Count of unavailable bytes encountered while decoding the window.
    pub unavailable_bytes: usize,
    /// Ordered instructions inside the decoded window.
    pub instructions: Vec<DisasmInst>,
}

/// Resolve an ELF function or PE code export symbol into a [`PcSelector`].
pub fn resolve_disasm_symbol(image: &AdmittedImage, symbol: &str) -> Result<PcSelector> {
    let addr = match image.bytes() {
        ImageBytes::Elf(elf) => elf_symbol(elf, symbol)?,
        ImageBytes::Pe(pe) => pe_symbol(pe, symbol)?,
        ImageBytes::N64(_) | ImageBytes::Gba { .. } => {
            return Err(SdkError::invalid_argument(
                "--symbol requires an x86-64 ELF or PE image; for GBA or N64 use --address HEX[/ctxN]",
            ));
        }
    };
    Ok(PcSelector {
        pc: addr.pc,
        context: Some(addr.context.0),
    })
}

fn hex_lower(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn find_exec_slice(image: &AdmittedImage, addr: u64) -> Option<(u64, &[u8])> {
    match image.bytes() {
        ImageBytes::Elf(elf) => {
            let m = elf.mappings().into_iter().find(|m| {
                addr >= m.guest.pc && addr < m.guest.pc.saturating_add(m.len)
            })?;
            let seg_end = m.guest.pc.saturating_add(m.len);
            elf.executable_bytes().find_map(|(start, bytes)| {
                let b_end = start.saturating_add(bytes.len() as u64);
                if addr >= start && addr < b_end && m.guest.pc >= start && seg_end <= b_end {
                    let off = (m.guest.pc - start) as usize;
                    let len = m.len as usize;
                    bytes.get(off..off + len).map(|slice| (m.guest.pc, slice))
                } else {
                    None
                }
            })
        }
        ImageBytes::Pe(pe) => pe.executable_bytes().find(|&(start, bytes)| {
            addr >= start && addr < start.saturating_add(bytes.len() as u64)
        }),
        ImageBytes::Gba { rom, .. } => {
            let base = gba_image::ROM;
            let end = base.saturating_add(rom.len() as u64);
            (addr >= base && addr < end).then_some((base, rom.as_slice()))
        }
        ImageBytes::N64(n64) => {
            let range = n64.kernel_range();
            let base = n64.entry.pc;
            let start = ir_image::n64::BOOT_START;
            let len = (range.end.saturating_sub(range.start) as usize)
                .min(n64.normalized.len().saturating_sub(start));
            let end = base.saturating_add(len as u64);
            (addr >= base && addr < end).then_some((base, &n64.normalized[start..start + len]))
        }
    }
}

fn find_x86_function_start(
    image: &AdmittedImage,
    seg_start: u64,
    seg_end: u64,
    addr: u64,
) -> Option<u64> {
    let mut best: Option<u64> = None;
    for (sym_addr, (_name, size)) in image.symbols().functions() {
        if sym_addr.context.0 != 0 || *size == 0 {
            continue;
        }
        let s = sym_addr.pc;
        let e = s.saturating_add(*size);
        if s >= seg_start && e <= seg_end && addr >= s && addr < e {
            best = Some(best.map_or(s, |b| b.max(s)));
        }
    }
    for &(scope_pc, start, end) in image.executable().scopes() {
        if scope_pc.0 != 0 || end <= start {
            continue;
        }
        if start >= seg_start && end <= seg_end && addr >= start && addr < end {
            best = Some(best.map_or(start, |b| b.max(start)));
        }
    }
    if best.is_none()
        && let ImageBytes::Pe(pe) = image.bytes()
    {
        for export in &pe.exports {
            if let pe::ExportTarget::Address(s) = export.target
                && s == addr
                && s >= seg_start
                && s < seg_end
            {
                best = Some(s);
                break;
            }
        }
    }
    best
}

fn format_l0_ops(lifter: &dyn Lifter, window: Window<'_>) -> Vec<String> {
    let reg_name = |id: ir_core::ast::RegId| {
        lifter
            .register(id)
            .map_or_else(|| format!("r{}", id.0), |r| r.name.to_owned())
    };
    match lifter.lift(window) {
        Ok(unit) => {
            let mut ops = Vec::new();
            for bb in &unit.function.blocks {
                for inst in &bb.insts {
                    let line = if let Op::ReadReg(reg, width) = &inst.op {
                        if let Some(dst) = inst.results.first() {
                            format!(
                                "%{}:{} = read_reg {}:{}",
                                dst.id.0, dst.width, reg_name(*reg), width
                            )
                        } else {
                            format!("read_reg {}:{}", reg_name(*reg), width)
                        }
                    } else if let Op::WriteReg(reg, width) = &inst.op {
                        if let Some(val) = inst.args.first() {
                            format!("write_reg {}:{}, {val}", reg_name(*reg), width)
                        } else {
                            format!("write_reg {}:{}", reg_name(*reg), width)
                        }
                    } else {
                        inst.to_string()
                    };
                    ops.push(line);
                }
                ops.push(format!("term: {}", bb.term));
            }
            ops
        }
        Err(err) => vec![format!("lift_error: {err}")],
    }
}

/// Disassemble machine instructions and bytes around a guest PC.
pub fn disassemble(image: &AdmittedImage, req: &DisasmRequest) -> Result<DisasmListing> {
    if req.before > MAX_BEFORE {
        return Err(SdkError::invalid_argument(format!(
            "before must be in 0..={MAX_BEFORE} instructions; requested {}",
            req.before
        )));
    }
    if req.after > MAX_AFTER {
        return Err(SdkError::invalid_argument(format!(
            "after must be in 0..={MAX_AFTER} instructions; requested {}",
            req.after
        )));
    }
    if req.max_bytes == 0 || req.max_bytes > MAX_BYTES_CAP {
        return Err(SdkError::invalid_argument(format!(
            "max_bytes must be in 1..={MAX_BYTES_CAP}; requested {} bytes (--max-bytes on the CLI)",
            req.max_bytes
        )));
    }
    let isa = image.target().profile().isa();
    let default_ctx = u32::from(isa == Isa::Gba);
    let ctx = req.selector.context.unwrap_or(default_ctx);
    let addr = if matches!(image.bytes(), ImageBytes::N64(_)) {
        GuestDataAddr::resolve(image.abi(), req.selector.pc)
            .map_err(SdkError::target)?
            .get()
    } else {
        req.selector.pc
    };
    match isa {
        Isa::X86_64 if ctx != 0 => {
            return Err(SdkError::target(format!(
                "invalid x86-64 context {ctx} (expected 0)"
            )));
        }
        Isa::Gba | Isa::MipsO32 if ctx > 1 => {
            return Err(SdkError::target(format!(
                "invalid {isa} context {ctx} (expected 0 or 1)"
            )));
        }
        Isa::X86_64 | Isa::Gba | Isa::MipsO32 => {}
    }
    let (seg_start, seg_bytes) = find_exec_slice(image, addr).ok_or_else(|| {
        SdkError::target(format!(
            "address {addr:#x} is outside concrete mapped executable bytes (unavailable); check the loaded guest PC and image base"
        ))
    })?;
    let seg_end = seg_start.saturating_add(seg_bytes.len() as u64);
    let lifter: &dyn Lifter = match isa {
        Isa::X86_64 => &arch_x86::X86,
        Isa::Gba => &arch_gba::Gba,
        Isa::MipsO32 => &arch_mips::Vr4300,
    };

    let concrete_allowed = |pc: u64, len: usize| -> std::result::Result<(), &'static str> {
        match image.bytes() {
            ImageBytes::Pe(pe) => {
                if pe.overlaps_import_slot(pc, len) {
                    return Err("synthetic PE IAT slot");
                }
            }
            ImageBytes::Elf(elf) => {
                if elf.overlaps_unverified_bytes(pc, len) {
                    return Err("unverified ELF loader/relocation bytes");
                }
            }
            ImageBytes::Gba { .. } => {
                let end = pc.saturating_add(len as u64);
                let ok = image
                    .executable()
                    .ranges()
                    .iter()
                    .any(|r| r.context == ctx && pc >= r.start && end <= r.end);
                if !ok {
                    return Err("outside admitted GBA executable range for requested context");
                }
            }
            ImageBytes::N64(_) => {}
        }
        Ok(())
    };

    let (sync, anchor, mut warning, start_pcs): (
        &'static str,
        Option<String>,
        Option<String>,
        Vec<u64>,
    ) = match isa {
        Isa::X86_64 => {
            if let Some(fn_start) = find_x86_function_start(image, seg_start, seg_end, addr) {
                let fn_off = (fn_start - seg_start) as usize;
                let keep = req.before.saturating_add(1);
                let mut ring = VecDeque::with_capacity(keep);
                let mut hit_cap = false;
                let mut hit_hole: Option<u64> = None;
                let mut seen = 0usize;
                let mut prev_ip: Option<u64> = None;
                for ip in arch_x86::instruction_starts(&seg_bytes[fn_off..], fn_start) {
                    if let Some(p) = prev_ip
                        && ip > p
                        && concrete_allowed(p, (ip - p) as usize).is_err()
                    {
                        hit_hole = Some(p);
                        break;
                    }
                    if ip > addr {
                        break;
                    }
                    if ip == addr && concrete_allowed(ip, 1).is_err() {
                        hit_hole = Some(ip);
                        break;
                    }
                    seen += 1;
                    if seen > MAX_ANCHOR_SWEEP_INSTS {
                        hit_cap = true;
                        break;
                    }
                    if ring.len() == keep {
                        ring.pop_front();
                    }
                    ring.push_back(ip);
                    prev_ip = Some(ip);
                    if ip == addr {
                        break;
                    }
                }
                if hit_hole.is_none() && !hit_cap && ring.back().copied() == Some(addr) {
                    (
                        "function_start",
                        Some(format!("{fn_start:#x}")),
                        None,
                        ring.into_iter().collect(),
                    )
                } else if let Some(hole_pc) = hit_hole {
                    (
                        "unanchored_raw",
                        None,
                        Some(format!(
                            "anchor sweep from {fn_start:#x} hit unavailable/synthetic bytes at {hole_pc:#x}; decoding forward from requested address only"
                        )),
                        vec![addr],
                    )
                } else if hit_cap {
                    (
                        "unanchored_raw",
                        None,
                        Some(format!(
                            "anchor sweep from {fn_start:#x} exceeded {MAX_ANCHOR_SWEEP_INSTS} instructions; decoding forward from requested address only"
                        )),
                        vec![addr],
                    )
                } else {
                    (
                        "unanchored_raw",
                        None,
                        Some(format!(
                            "address {addr:#x} does not align with instruction boundaries swept from {fn_start:#x}; decoding forward from requested address only"
                        )),
                        vec![addr],
                    )
                }
            } else {
                (
                    "unanchored_raw",
                    None,
                    Some("no containing function start found; decoding forward from requested address only without guessing backward on variable-length x86-64".into()),
                    vec![addr],
                )
            }
        }
        Isa::Gba => {
            let unit = if ctx == 1 { 2u64 } else { 4u64 };
            if !addr.is_multiple_of(unit) {
                return Err(SdkError::target(format!(
                    "misaligned {isa} address {addr:#x} for context {ctx}; use a {unit}-byte-aligned instruction address without a Thumb pointer tag"
                )));
            }
            if ctx == 1 {
                let mut cur = addr;
                let mut pre = Vec::with_capacity(req.before);
                for _ in 0..req.before {
                    let Some(prev2) = cur.checked_sub(2) else {
                        break;
                    };
                    if prev2 < seg_start {
                        break;
                    }
                    let chosen = if let Some(prev4) = cur.checked_sub(4)
                        && prev4 >= seg_start
                        && concrete_allowed(prev4, 4).is_ok()
                        && lifter
                            .format_instruction(Window {
                                address: Address {
                                    context: ContextId(ctx),
                                    pc: prev4,
                                },
                                bytes: &seg_bytes[(prev4 - seg_start) as usize..],
                            })
                            .is_some_and(|(l, _)| l == 4)
                    {
                        prev4
                    } else {
                        prev2
                    };
                    if concrete_allowed(chosen, 2).is_err() {
                        break;
                    }
                    pre.push(chosen);
                    cur = chosen;
                }
                pre.reverse();
                pre.push(addr);
                ("fixed_width", None, None, pre)
            } else {
                let back = (req.before as u64).saturating_mul(unit);
                let mut cur = addr.saturating_sub(back).max(seg_start);
                let rem = cur % unit;
                if rem != 0 {
                    cur = cur.saturating_add(unit - rem);
                }
                let mut pcs = Vec::new();
                while cur <= addr {
                    pcs.push(cur);
                    cur = cur.saturating_add(unit);
                }
                ("fixed_width", None, None, pcs)
            }
        }
        Isa::MipsO32 => {
            let unit = 4u64;
            if !addr.is_multiple_of(unit) {
                return Err(SdkError::target(format!(
                    "misaligned MIPS address {addr:#x}; use a 4-byte-aligned boot instruction address"
                )));
            }
            let back = (req.before as u64).saturating_mul(unit);
            let mut cur = addr.saturating_sub(back).max(seg_start);
            let rem = cur % unit;
            if rem != 0 {
                cur = cur.saturating_add(unit - rem);
            }
            let mut pcs = Vec::new();
            while cur <= addr {
                pcs.push(cur);
                cur = cur.saturating_add(unit);
            }
            ("fixed_width", None, None, pcs)
        }
    };

    let mut instructions = Vec::new();
    let mut bytes_used = 0usize;
    let mut truncated = false;
    let mut unavailable_bytes = 0usize;
    let mut prev_mips_branch = false;

    let mut push_one = |pc: u64, limit_bytes: usize, prev_branch: &mut bool| -> Option<usize> {
        if pc < seg_start || pc >= seg_end {
            unavailable_bytes = unavailable_bytes.saturating_add(1);
            return None;
        }
        if let Err(reason) = concrete_allowed(pc, 1) {
            unavailable_bytes = unavailable_bytes.saturating_add(1);
            if warning.is_none() {
                warning = Some(format!("stopped decoding: {reason} at {pc:#x}"));
            }
            return None;
        }
        let off = (pc - seg_start) as usize;
        let slice = &seg_bytes[off..];
        let win = Window {
            address: Address {
                context: ContextId(ctx),
                pc,
            },
            bytes: slice,
        };
        let Some((len, text)) = lifter.format_instruction(win) else {
            unavailable_bytes = unavailable_bytes.saturating_add(slice.len().min(4));
            if warning.is_none() {
                warning = Some(format!(
                    "stopped decoding at unavailable/invalid instruction bytes at {pc:#x}"
                ));
            }
            return None;
        };
        if let Err(reason) = concrete_allowed(pc, len) {
            unavailable_bytes = unavailable_bytes.saturating_add(len);
            if warning.is_none() {
                warning = Some(format!(
                    "stopped decoding at {reason} overlapping {pc:#x}..{:#x}",
                    pc.saturating_add(len as u64)
                ));
            }
            return None;
        }
        if bytes_used.saturating_add(len) > limit_bytes {
            truncated = true;
            return None;
        }
        bytes_used += len;
        let is_delay_slot = isa == Isa::MipsO32 && *prev_branch;
        if isa == Isa::MipsO32 {
            *prev_branch = arch_mips::Vr4300::delay_slot(
                Address {
                    context: ContextId(ctx),
                    pc,
                },
                &slice[..len],
            )
            .is_some();
        }
        let l0_ops = req.include_l0.then(|| format_l0_ops(lifter, win));
        instructions.push(DisasmInst {
            pc: format!("{pc:#x}"),
            context: ctx,
            len,
            bytes_hex: hex_lower(&slice[..len]),
            text,
            target: pc == addr,
            delay_slot: is_delay_slot,
            l0_ops,
        });
        Some(len)
    };

    let target_len_reserve =
        if addr >= seg_start && addr < seg_end && concrete_allowed(addr, 1).is_ok() {
            let off = (addr - seg_start) as usize;
            let win = Window {
                address: Address {
                    context: ContextId(ctx),
                    pc: addr,
                },
                bytes: &seg_bytes[off..],
            };
            lifter.format_instruction(win).map_or(0, |(l, _)| l)
        } else {
            0
        };
    let mips_prev_is_branch = |pc: u64| -> bool {
        if isa != Isa::MipsO32 || pc < seg_start.saturating_add(4) {
            return false;
        }
        let prev_pc = pc - 4;
        let off = (prev_pc - seg_start) as usize;
        if off + 4 > seg_bytes.len() {
            return false;
        }
        arch_mips::Vr4300::delay_slot(
            Address {
                context: ContextId(ctx),
                pc: prev_pc,
            },
            &seg_bytes[off..off + 4],
        )
        .is_some()
    };
    let pre_budget = req.max_bytes.saturating_sub(target_len_reserve);
    let target_idx = start_pcs.iter().position(|&pc| pc == addr);
    let pre_pcs = target_idx.map_or(&start_pcs[..], |idx| &start_pcs[..idx]);
    let mut kept_pre: Vec<u64> = Vec::new();
    let mut kept_bytes = 0usize;
    let mut pre_truncated = false;
    let mut ordered_pre: Vec<u64> = Vec::new();
    let mut skip_until = 0u64;
    for &pc in pre_pcs {
        if isa == Isa::Gba && ctx == 1 && pc < skip_until {
            continue;
        }
        if pc < seg_start || pc >= seg_end || concrete_allowed(pc, 1).is_err() {
            break;
        }
        let off = (pc - seg_start) as usize;
        let win = Window {
            address: Address {
                context: ContextId(ctx),
                pc,
            },
            bytes: &seg_bytes[off..],
        };
        let Some((len, _)) = lifter.format_instruction(win) else {
            break;
        };
        if concrete_allowed(pc, len).is_err() {
            break;
        }
        ordered_pre.push(pc);
        skip_until = pc.saturating_add(len as u64);
    }
    for &pc in ordered_pre.iter().rev() {
        let off = (pc - seg_start) as usize;
        let win = Window {
            address: Address {
                context: ContextId(ctx),
                pc,
            },
            bytes: &seg_bytes[off..],
        };
        let len = lifter.format_instruction(win).map_or(0, |(l, _)| l);
        if kept_bytes.saturating_add(len) > pre_budget {
            pre_truncated = true;
            break;
        }
        kept_bytes = kept_bytes.saturating_add(len);
        kept_pre.push(pc);
    }
    kept_pre.reverse();
    if let Some(&first_pre) = kept_pre.first() {
        prev_mips_branch = mips_prev_is_branch(first_pre);
    }
    let mut last_pre_pc = 0u64;
    let mut pre_end = 0u64;
    let mut pre_ok = true;
    for &pc in &kept_pre {
        let Some(len) = push_one(pc, req.max_bytes, &mut prev_mips_branch) else {
            pre_ok = false;
            break;
        };
        last_pre_pc = pc;
        pre_end = pc.saturating_add(len as u64);
    }
    if !pre_ok || kept_pre.is_empty() || pre_end != addr {
        prev_mips_branch = mips_prev_is_branch(addr);
    }
    let mut next_pc = addr;
    let mut emitted_target = false;
    let direct_thumb_suffix_owner = if isa == Isa::Gba && ctx == 1 {
        addr.checked_sub(2).filter(|&prev2| {
            prev2 >= seg_start
                && concrete_allowed(prev2, 4).is_ok()
                && lifter
                    .format_instruction(Window {
                        address: Address {
                            context: ContextId(ctx),
                            pc: prev2,
                        },
                        bytes: &seg_bytes[(prev2 - seg_start) as usize..],
                    })
                    .is_some_and(|(l, _)| l == 4)
        })
    } else {
        None
    };
    let mut thumb_overlap_warning = None;
    if isa == Isa::Gba && ctx == 1 && (skip_until > addr || direct_thumb_suffix_owner.is_some()) {
        let owner = direct_thumb_suffix_owner.unwrap_or(last_pre_pc);
        thumb_overlap_warning = Some(format!(
            "requested address {addr:#x} falls inside the 4-byte Thumb instruction decoded at {owner:#x}; skipping overlapping decode"
        ));
        next_pc = if direct_thumb_suffix_owner.is_some() {
            owner.saturating_add(4)
        } else {
            skip_until
        };
        emitted_target = true;
    } else if target_idx.is_some()
        && let Some(last_len) = push_one(addr, req.max_bytes, &mut prev_mips_branch)
    {
        next_pc = addr.saturating_add(last_len as u64);
        emitted_target = true;
    }
    if emitted_target {
        for _ in 0..req.after {
            if next_pc >= seg_end {
                break;
            }
            let Some(last_len) = push_one(next_pc, req.max_bytes, &mut prev_mips_branch) else {
                break;
            };
            if last_len == 0 {
                break;
            }
            next_pc = next_pc.saturating_add(last_len as u64);
        }
    }

    Ok(DisasmListing {
        revision_id: image.revision_id().to_id_string(),
        patched: image.is_patched(),
        isa: isa.as_str().to_string(),
        address: format!("{addr:#x}"),
        context: ctx,
        sync,
        anchor,
        warning: thumb_overlap_warning.or(warning),
        truncated: truncated || pre_truncated,
        unavailable_bytes,
        instructions,
    })
}

/// Disassemble instructions around a typed [`FuncRef`] (preserving target and context).
pub fn disassemble_func<T: Target, K: CodeState>(
    func: FuncRef<'_, T, K>,
    before: usize,
    after: usize,
    max_bytes: usize,
    include_l0: bool,
) -> Result<DisasmListing> {
    let addr = func.address();
    disassemble(
        func.code().image(),
        &DisasmRequest {
            selector: PcSelector {
                pc: addr.pc,
                context: Some(addr.context.0),
            },
            before,
            after,
            max_bytes,
            include_l0,
        },
    )
}

/// Format a [`DisasmListing`] as human-readable text or pretty-printed JSON.
pub fn write_disasm_report(out: &mut impl Write, report: &DisasmListing, json: bool) -> Result<()> {
    if json {
        let text = serde_json::to_string_pretty(report).map_err(|e| SdkError::analysis(e.to_string()))?;
        return writeln!(out, "{text}").map_err(|e| SdkError::analysis(e.to_string()));
    }
    writeln!(
        out,
        "disasm {} {} (ctx {}, revision={}, patched={}, sync={}{})",
        report.isa,
        report.address,
        report.context,
        &report.revision_id[..report.revision_id.len().min(12)],
        report.patched,
        report.sync,
        report
            .anchor
            .as_deref()
            .map_or_else(String::new, |a| format!(", anchor={a}"))
    )
    .map_err(|e| SdkError::analysis(e.to_string()))?;
    if let Some(warn) = &report.warning {
        writeln!(out, "  warning: {warn}").map_err(|e| SdkError::analysis(e.to_string()))?;
    }
    for inst in &report.instructions {
        let marker = if inst.target { "=>" } else { "  " };
        let ds = if inst.delay_slot { " [delay-slot]" } else { "" };
        writeln!(
            out,
            "{marker} {:>10}  {:<16} {}{ds}",
            inst.pc, inst.bytes_hex, inst.text
        )
        .map_err(|e| SdkError::analysis(e.to_string()))?;
        if let Some(ops) = &inst.l0_ops {
            for op in ops {
                writeln!(out, "       | {op}").map_err(|e| SdkError::analysis(e.to_string()))?;
            }
        }
    }
    if report.truncated {
        writeln!(out, "  (truncated at max_bytes)").map_err(|e| SdkError::analysis(e.to_string()))?;
    }
    if report.unavailable_bytes > 0 {
        writeln!(
            out,
            "  (unavailable bytes encountered: {})",
            report.unavailable_bytes
        )
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Image search (text, bytes, and ABI-aware pointer candidates)
// ---------------------------------------------------------------------------

/// Text encoding selection for literal searches.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum EncodingChoice {
    /// Search UTF-8, UTF-16LE, and UTF-16BE in order.
    #[default]
    All,
    /// UTF-8 only.
    Utf8,
    /// Little-endian UTF-16 only.
    Utf16Le,
    /// Big-endian UTF-16 only.
    Utf16Be,
}

impl EncodingChoice {
    /// Parse `"all"`, `"utf8"`/`"utf-8"`, `"utf16le"`/`"utf-16le"`, or `"utf16be"`/`"utf-16be"`.
    pub fn parse(s: &str) -> Result<Self> {
        match s {
            "all" => Ok(Self::All),
            "utf8" | "utf-8" => Ok(Self::Utf8),
            "utf16le" | "utf-16le" => Ok(Self::Utf16Le),
            "utf16be" | "utf-16be" => Ok(Self::Utf16Be),
            other => Err(SdkError::invalid_argument(format!(
                "invalid --encoding {other:?}; expected all, utf8, utf16le or utf16be"
            ))),
        }
    }

    fn encodings(self) -> &'static [TextEncoding] {
        match self {
            Self::All => &[
                TextEncoding::Utf8,
                TextEncoding::Utf16Le,
                TextEncoding::Utf16Be,
            ],
            Self::Utf8 => &[TextEncoding::Utf8],
            Self::Utf16Le => &[TextEncoding::Utf16Le],
            Self::Utf16Be => &[TextEncoding::Utf16Be],
        }
    }
}

/// Span scope searched by image queries.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum ScopeChoice {
    /// Concrete runtime-immutable spans only.
    #[default]
    Readonly,
    /// All initial mapped bytes (writable sections and N64 boot RAM flagged `initial_only`).
    Initial,
}

impl ScopeChoice {
    /// Parse `"readonly"` or `"initial"`.
    pub fn parse(s: &str) -> Result<Self> {
        match s {
            "readonly" => Ok(Self::Readonly),
            "initial" => Ok(Self::Initial),
            other => Err(SdkError::invalid_argument(format!(
                "invalid --scope {other:?}; use readonly for immutable bytes or initial to include writable bytes"
            ))),
        }
    }

    /// Map to the corresponding [`ir_image::SpanScope`].
    pub fn span_scope(self) -> SpanScope {
        match self {
            Self::Readonly => SpanScope::ConcreteReadonly,
            Self::Initial => SpanScope::InitialMapped,
        }
    }

    /// Canonical label emitted in search reports.
    pub fn label(self) -> &'static str {
        match self {
            Self::Readonly => "concrete_readonly",
            Self::Initial => "initial_mapped",
        }
    }
}

/// Query mode for [`search_image`].
#[derive(Clone, Debug)]
pub enum SearchMode {
    /// Substring text search expanded toward NUL or span boundaries.
    Text {
        /// Non-NUL text substring to search for.
        pattern: String,
        /// Target encodings to test.
        encoding: EncodingChoice,
        /// Ignore ASCII letter case when true.
        ignore_case: bool,
    },
    /// Exact hexadecimal byte sequence search.
    Bytes {
        /// Hex byte string (optional `0x`, spaces, underscores).
        hex: String,
    },
    /// Aligned pointer-word search in target byte order.
    Pointer {
        /// Candidate target guest address.
        address: u64,
    },
}

/// Request parameters for [`search_image`] and [`search_bound`].
#[derive(Clone, Debug)]
pub struct SearchRequest {
    /// Pattern mode (text, raw bytes, or pointer word).
    pub mode: SearchMode,
    /// Span scope to scan.
    pub scope: ScopeChoice,
    /// When true, keep only literals with a material reference in the bound index.
    pub referenced_only: bool,
    /// Optional cap on emitted hits (`None` emits all scanned hits in text mode).
    pub limit: Option<usize>,
    /// Number of scanned hits skipped before applying `limit`.
    pub result_offset: usize,
}

/// Literal or raw-byte hit returned by image search.
#[derive(Clone, Debug, Serialize)]
pub struct LiteralHit {
    pub literal_start: u64,
    pub literal_end: u64,
    pub match_address: u64,
    pub match_offset: u64,
    pub byte_len: usize,
    pub encoding: &'static str,
    pub section: String,
    pub terminated: bool,
    pub truncated: bool,
    pub immutable: bool,
    pub initial_only: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub excluded_note: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub text: Option<String>,
    pub hex: String,
    pub reference_count: usize,
    #[serde(skip_serializing_if = "is_zero")]
    pub omitted_references: usize,
    pub reference_status: &'static str,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub references: Vec<ReferencePoint>,
    #[serde(skip_serializing_if = "is_zero")]
    pub possible_overlap_count: usize,
    #[serde(skip_serializing_if = "is_zero")]
    pub omitted_possible_overlaps: usize,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub possible_overlaps: Vec<ReferencePoint>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub overlap_check_incomplete: bool,
}

/// Aligned pointer-word candidate returned by image search.
#[derive(Clone, Debug, Serialize)]
pub struct PointerMatch {
    pub address: u64,
    pub target: u64,
    pub word_bits: u16,
    pub big_endian: bool,
    pub encoded_word: u64,
    pub section: String,
    pub immutable: bool,
    pub initial_only: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub excluded_note: Option<&'static str>,
    pub classification: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub candidate_context: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub table_base: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub slot_index: Option<u16>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub slot_candidates: Vec<ir_index::SlotCandidate>,
}

/// Complete owned search report returned by [`search_image`].
#[derive(Clone, Debug, Serialize)]
pub struct SearchReport {
    pub query: &'static str,
    pub mode: &'static str,
    pub scope: &'static str,
    pub scope_note: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub index_bound: Option<bool>,
    pub total_matches: usize,
    pub result_offset: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub limit: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub next_offset: Option<usize>,
    pub omitted_matches: usize,
    pub truncated_presentation: bool,
    pub scan_capped: bool,
    #[serde(skip_serializing_if = "is_zero")]
    pub truncated_reference_functions: usize,
    #[serde(skip_serializing_if = "is_zero")]
    pub call_args_truncated_functions: usize,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub literals: Vec<LiteralHit>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub pointers: Vec<PointerMatch>,
}

struct RawLitHit {
    span_idx: usize,
    lit_start: usize,
    lit_end: usize,
    match_pos: usize,
    enc: Option<TextEncoding>,
    terminated: bool,
    truncated: bool,
}

struct RawPtrHit {
    span_idx: usize,
    word_va: u64,
    encoded_word: u64,
    candidate_context: Option<&'static str>,
}

fn is_zero(v: &usize) -> bool {
    *v == 0
}

fn clean_section(name: &str) -> String {
    name.chars()
        .map(|ch| if printable(ch) { ch } else { '\u{fffd}' })
        .collect()
}

fn encode_pattern(pattern: &str, enc: TextEncoding) -> Vec<u8> {
    match enc {
        TextEncoding::Utf8 => pattern.as_bytes().to_vec(),
        TextEncoding::Utf16Le => pattern.encode_utf16().flat_map(u16::to_le_bytes).collect(),
        TextEncoding::Utf16Be => pattern.encode_utf16().flat_map(u16::to_be_bytes).collect(),
    }
}

fn decode_u16_at(bytes: &[u8], pos: usize, enc: TextEncoding) -> Option<u16> {
    let pair: [u8; 2] = bytes.get(pos..pos + 2)?.try_into().ok()?;
    match enc {
        TextEncoding::Utf16Le => Some(u16::from_le_bytes(pair)),
        TextEncoding::Utf16Be => Some(u16::from_be_bytes(pair)),
        TextEncoding::Utf8 => None,
    }
}

fn eq_pattern(hay: &[u8], needle: &[u8], enc: TextEncoding, ignore_case: bool) -> bool {
    if !ignore_case {
        return hay == needle;
    }
    match enc {
        TextEncoding::Utf8 => hay.eq_ignore_ascii_case(needle),
        TextEncoding::Utf16Le | TextEncoding::Utf16Be => {
            if hay.len() != needle.len() || !hay.len().is_multiple_of(2) {
                return false;
            }
            let decode = |w: [u8; 2]| match enc {
                TextEncoding::Utf16Le => u16::from_le_bytes(w),
                TextEncoding::Utf16Be => u16::from_be_bytes(w),
                TextEncoding::Utf8 => unreachable!(),
            };
            let fold = |cu: u16| {
                if cu < 0x80 {
                    u16::from((cu as u8).to_ascii_lowercase())
                } else {
                    cu
                }
            };
            hay.as_chunks::<2>()
                .0
                .iter()
                .copied()
                .zip(needle.as_chunks::<2>().0.iter().copied())
                .all(|(a, b)| fold(decode(a)) == fold(decode(b)))
        }
    }
}

fn first_byte_matches(b: u8, n0: u8, enc: TextEncoding, ignore_case: bool) -> bool {
    if !ignore_case {
        return b == n0;
    }
    match enc {
        TextEncoding::Utf8 => b.eq_ignore_ascii_case(&n0),
        TextEncoding::Utf16Le | TextEncoding::Utf16Be => b == n0 || b.eq_ignore_ascii_case(&n0),
    }
}

fn clamp_utf8_boundaries(
    bytes: &[u8],
    mut start: usize,
    mut end: usize,
    match_off: usize,
    match_end: usize,
) -> (usize, usize) {
    while start < match_off && bytes.get(start).is_some_and(|b| b & 0b1100_0000 == 0b1000_0000) {
        start += 1;
    }
    while end > match_end && bytes.get(end).is_some_and(|b| b & 0b1100_0000 == 0b1000_0000) {
        end -= 1;
    }
    (start, end)
}

fn clamp_utf16_boundaries(
    bytes: &[u8],
    enc: TextEncoding,
    mut start: usize,
    mut end: usize,
    match_off: usize,
    match_end: usize,
) -> (usize, usize) {
    if start < match_off
        && let Some(cu) = decode_u16_at(bytes, start, enc)
        && (0xdc00..=0xdfff).contains(&cu)
        && start + 2 <= match_off
    {
        start += 2;
    }
    if end > match_end
        && end >= 2
        && let Some(cu) = decode_u16_at(bytes, end - 2, enc)
        && (0xd800..=0xdbff).contains(&cu)
        && end - 2 >= match_end
    {
        end -= 2;
    }
    (start, end)
}

fn expand_text_bounds(
    span: &ImageSpan<'_>,
    match_off: usize,
    needle_len: usize,
    enc: TextEncoding,
) -> (usize, usize, bool, bool) {
    let unit = enc.unit_bytes();
    let match_end = match_off + needle_len;
    let is_nul = |pos: usize| {
        if unit == 1 {
            span.bytes.get(pos) == Some(&0)
        } else {
            span.bytes.get(pos..pos + 2) == Some(&[0, 0])
        }
    };
    let mut start = match_off;
    let mut back_budget = MAX_LITERAL_BYTES.saturating_sub(needle_len);
    while start >= unit && back_budget >= unit {
        let prev = start - unit;
        if is_nul(prev) {
            break;
        }
        start = prev;
        back_budget -= unit;
    }
    let mut end = match_end;
    let mut terminated = false;
    let max_end = span.bytes.len().min(start.saturating_add(MAX_LITERAL_BYTES));
    while end + unit <= max_end {
        if is_nul(end) {
            terminated = true;
            break;
        }
        end += unit;
    }
    if !terminated && end + unit <= span.bytes.len() && is_nul(end) {
        terminated = true;
    }
    let left_truncated = start >= unit && !is_nul(start - unit);
    let right_truncated = !terminated && end < span.bytes.len();
    if left_truncated || right_truncated {
        match enc {
            TextEncoding::Utf8 => {
                (start, end) = clamp_utf8_boundaries(span.bytes, start, end, match_off, match_end);
            }
            TextEncoding::Utf16Le | TextEncoding::Utf16Be => {
                (start, end) =
                    clamp_utf16_boundaries(span.bytes, enc, start, end, match_off, match_end);
            }
        }
    }
    (start, end, terminated, left_truncated || right_truncated)
}

fn scan_text(
    spans: &[ImageSpan<'_>],
    pattern: &str,
    choice: EncodingChoice,
    ignore_case: bool,
    referenced_only: bool,
    join: Option<&LiteralJoinIndex>,
) -> Result<(Vec<RawLitHit>, bool)> {
    if pattern.is_empty() {
        return Ok((Vec::new(), false));
    }
    if pattern.contains('\0') {
        return Err(SdkError::invalid_argument(
            "--text pattern cannot contain NUL characters; use --bytes instead",
        ));
    }
    let mut encoded = Vec::new();
    for &enc in choice.encodings() {
        let needle = encode_pattern(pattern, enc);
        if needle.len() > MAX_LITERAL_BYTES {
            return Err(SdkError::invalid_argument(format!(
                "encoded {} pattern is {} bytes, exceeding the {MAX_LITERAL_BYTES}-byte limit",
                enc.as_str(),
                needle.len()
            )));
        }
        if !needle.is_empty() {
            encoded.push((enc, needle));
        }
    }
    let mut seen = BTreeSet::<(u64, &'static str)>::new();
    let mut hits = Vec::<RawLitHit>::new();
    let mut scan_capped = false;
    for (enc, needle) in encoded {
        let n0 = needle[0];
        for (span_idx, span) in spans.iter().enumerate() {
            if span.bytes.len() < needle.len() {
                continue;
            }
            let last = span.bytes.len() - needle.len();
            let mut pos = 0usize;
            while pos <= last {
                if first_byte_matches(span.bytes[pos], n0, enc, ignore_case)
                    && eq_pattern(&span.bytes[pos..pos + needle.len()], &needle, enc, ignore_case)
                {
                    let (lit_start, lit_end, terminated, truncated) =
                        expand_text_bounds(span, pos, needle.len(), enc);
                    let start_va = span.start.saturating_add(lit_start as u64);
                    let end_va = span.start.saturating_add(lit_end as u64);
                    if referenced_only
                        && join.is_some_and(|dir| !dir.has_material_reference(start_va, end_va))
                    {
                        pos += 1;
                        continue;
                    }
                    let key = (start_va, enc.as_str());
                    if seen.insert(key) {
                        if hits.len() >= MAX_SCAN_MATCHES {
                            seen.remove(&key);
                            scan_capped = true;
                            break;
                        }
                        hits.push(RawLitHit {
                            span_idx,
                            lit_start,
                            lit_end,
                            match_pos: pos,
                            enc: Some(enc),
                            terminated,
                            truncated,
                        });
                    }
                }
                pos += 1;
            }
            if scan_capped {
                break;
            }
        }
        if scan_capped {
            break;
        }
    }
    hits.sort_by_key(|h| {
        (
            spans[h.span_idx].start.saturating_add(h.lit_start as u64),
            h.enc.map_or("bytes", TextEncoding::as_str),
        )
    });
    Ok((hits, scan_capped))
}

fn scan_bytes(
    spans: &[ImageSpan<'_>],
    needle: &[u8],
    referenced_only: bool,
    join: Option<&LiteralJoinIndex>,
) -> Result<(Vec<RawLitHit>, bool)> {
    if needle.len() > MAX_LITERAL_BYTES {
        return Err(SdkError::invalid_argument(format!(
            "byte pattern is {} bytes, exceeding the {MAX_LITERAL_BYTES}-byte limit",
            needle.len()
        )));
    }
    let mut hits = Vec::new();
    let mut scan_capped = false;
    for (span_idx, span) in spans.iter().enumerate() {
        if span.bytes.len() < needle.len() {
            continue;
        }
        for (pos, window) in span.bytes.windows(needle.len()).enumerate() {
            if window != needle {
                continue;
            }
            let start_va = span.start.saturating_add(pos as u64);
            let end_va = start_va.saturating_add(needle.len() as u64);
            if referenced_only
                && join.is_some_and(|dir| !dir.has_material_reference(start_va, end_va))
            {
                continue;
            }
            if hits.len() >= MAX_SCAN_MATCHES {
                scan_capped = true;
                break;
            }
            hits.push(RawLitHit {
                span_idx,
                lit_start: pos,
                lit_end: pos + needle.len(),
                match_pos: pos,
                enc: None,
                terminated: false,
                truncated: false,
            });
        }
        if scan_capped {
            break;
        }
    }
    Ok((hits, scan_capped))
}

fn materialize_literal(
    raw: RawLitHit,
    spans: &[ImageSpan<'_>],
    join: Option<&LiteralJoinIndex>,
    strided_budget: &mut usize,
) -> LiteralHit {
    let span = &spans[raw.span_idx];
    let slice = &span.bytes[raw.lit_start..raw.lit_end];
    let start_va = span.start.saturating_add(raw.lit_start as u64);
    let end_va = span.start.saturating_add(raw.lit_end as u64);
    let match_va = span.start.saturating_add(raw.match_pos as u64);
    let (encoding, text) = match raw.enc {
        Some(enc) => {
            let policy = DecodePolicy {
                min_chars: 0,
                max_bytes: slice.len(),
                terminator: TerminatorPolicy::BoundedPrefix,
                allow_whitespace_controls: true,
                reject_format_chars: true,
            };
            let decoded = bytes::decode_text(slice, enc, policy)
                .filter(|d| !d.invalid_encoding && !d.control_char)
                .map(|d| d.text);
            (enc.as_str(), decoded)
        }
        None => ("bytes", None),
    };
    let (
        references,
        reference_count,
        omitted_references,
        possible_overlaps,
        possible_overlap_count,
        omitted_possible_overlaps,
        overlap_check_incomplete,
        reference_status,
    ) = match join {
        None => (
            Vec::new(),
            0,
            0,
            Vec::new(),
            0,
            0,
            false,
            "no index bound",
        ),
        Some(dir) => {
            let (refs, total_refs) =
                dir.material_references(start_va, end_va, MAX_WITNESSES_PER_HIT);
            let omitted_refs = total_refs.saturating_sub(refs.len());
            let (overlaps, total_overlaps, incomplete) =
                dir.overlapping_strided(start_va, end_va, MAX_WITNESSES_PER_HIT, strided_budget);
            let omitted_overlaps = total_overlaps.saturating_sub(overlaps.len());
            let status = if total_refs > 0 {
                "recorded references"
            } else if total_overlaps > 0 {
                "no recorded references (possible strided overlaps only)"
            } else if incomplete {
                "overlap check incomplete"
            } else {
                "no recorded references"
            };
            (
                refs,
                total_refs,
                omitted_refs,
                overlaps,
                total_overlaps,
                omitted_overlaps,
                incomplete,
                status,
            )
        }
    };
    LiteralHit {
        literal_start: start_va,
        literal_end: end_va,
        match_address: match_va,
        match_offset: (raw.match_pos - raw.lit_start) as u64,
        byte_len: raw.lit_end - raw.lit_start,
        encoding,
        section: clean_section(span.name),
        terminated: raw.terminated,
        truncated: raw.truncated,
        immutable: span.immutable,
        initial_only: span.initial_only,
        excluded_note: span.excluded_note,
        text,
        hex: bytes::encode_hex(&slice[..slice.len().min(64)]),
        reference_count,
        omitted_references,
        reference_status,
        references,
        possible_overlap_count,
        omitted_possible_overlaps,
        possible_overlaps,
        overlap_check_incomplete,
    }
}

fn canonical_pointer_target(image: &AdmittedImage, target: u64) -> Option<u64> {
    match image.abi().name {
        "o32" => {
            let lo = target as u32;
            let extended = i64::from(lo as i32) as u64;
            (target == u64::from(lo) || target == extended).then_some(extended)
        }
        "aapcs" => (target <= u64::from(u32::MAX)).then_some(target),
        _ => Some(target),
    }
}

struct PointerPatterns {
    word_bits: u16,
    big_endian: bool,
    canonical: Option<u64>,
    words: Vec<(u64, Option<&'static str>)>,
}

fn pointer_patterns(image: &AdmittedImage, target: u64) -> PointerPatterns {
    let abi = image.abi();
    let (word_bits, big_endian) = pointer_word_format(abi);
    let Some(canonical) = canonical_pointer_target(image, target) else {
        return PointerPatterns {
            word_bits,
            big_endian,
            canonical: None,
            words: Vec::new(),
        };
    };
    let mut words = Vec::new();
    match abi.name {
        "o32" => {
            words.push((u64::from(canonical as u32), None));
        }
        "aapcs" => {
            let raw = canonical & !1;
            words.push((raw, Some("arm_or_even_word")));
            if raw | 1 != raw {
                words.push((raw | 1, Some("thumb_interwork_bit0")));
            }
        }
        _ => {
            words.push((canonical, None));
        }
    }
    PointerPatterns {
        word_bits,
        big_endian,
        canonical: Some(canonical),
        words,
    }
}

fn decode_word_pc(abi_name: &str, encoded_word: u64) -> Pc {
    match abi_name {
        "o32" => Pc(0, i64::from(encoded_word as u32 as i32) as u64),
        "aapcs" => {
            if encoded_word & 1 != 0 {
                Pc(1, encoded_word & !1)
            } else {
                Pc(0, encoded_word & !1)
            }
        }
        _ => Pc(0, encoded_word),
    }
}

fn scan_pointers_raw(
    image: &AdmittedImage,
    spans: &[ImageSpan<'_>],
    target: u64,
    exact_aapcs_pc: Option<Pc>,
) -> (u16, bool, Option<u64>, Vec<RawPtrHit>, bool) {
    let abi_name = image.abi().name;
    let PointerPatterns {
        word_bits,
        big_endian,
        canonical,
        words: wanted,
    } = pointer_patterns(image, target);
    let step = (word_bits / 8) as usize;
    if step == 0 || wanted.is_empty() {
        return (word_bits, big_endian, canonical, Vec::new(), false);
    }
    let mut out = Vec::new();
    let mut scan_capped = false;
    for (span_idx, span) in spans.iter().enumerate() {
        let align_pad = (step - (span.start as usize % step)) % step;
        let mut pos = align_pad;
        while pos + step <= span.bytes.len() {
            let raw = &span.bytes[pos..pos + step];
            let word = match (step, big_endian) {
                (4, false) => {
                    let Ok(arr) = <[u8; 4]>::try_from(raw) else { break };
                    u64::from(u32::from_le_bytes(arr))
                }
                (4, true) => {
                    let Ok(arr) = <[u8; 4]>::try_from(raw) else { break };
                    u64::from(u32::from_be_bytes(arr))
                }
                (8, false) => {
                    let Ok(arr) = <[u8; 8]>::try_from(raw) else { break };
                    u64::from_le_bytes(arr)
                }
                (8, true) => {
                    let Ok(arr) = <[u8; 8]>::try_from(raw) else { break };
                    u64::from_be_bytes(arr)
                }
                _ => break,
            };
            if let Some(&(_, candidate_context)) = wanted.iter().find(|&&(w, _)| w == word) {
                if let Some(expected) = exact_aapcs_pc
                    && abi_name == "aapcs"
                    && decode_word_pc(abi_name, word) != expected
                {
                    pos += step;
                    continue;
                }
                if out.len() >= MAX_SCAN_MATCHES {
                    scan_capped = true;
                    break;
                }
                let word_va = span.start.saturating_add(pos as u64);
                out.push(RawPtrHit {
                    span_idx,
                    word_va,
                    encoded_word: word,
                    candidate_context,
                });
            }
            pos += step;
        }
        if scan_capped {
            break;
        }
    }
    (word_bits, big_endian, canonical, out, scan_capped)
}

fn materialize_pointer(
    raw: RawPtrHit,
    spans: &[ImageSpan<'_>],
    image: &AdmittedImage,
    word_bits: u16,
    big_endian: bool,
    canonical_target: u64,
    join: Option<&LiteralJoinIndex>,
) -> PointerMatch {
    let span = &spans[raw.span_idx];
    let abi_name = image.abi().name;
    let decoded_pc = decode_word_pc(abi_name, raw.encoded_word);
    let (classification, table_base, slot_index) = match join {
        None => ("image_word_candidate", None, None),
        Some(dir) => {
            if let Some(entries) = dir.table_words.get(&raw.word_va)
                && let Some(&(tbl, idx, _)) = entries.iter().find(|&&(_, _, pc)| pc == decoded_pc)
            {
                ("retained_dispatch_word", Some(tbl), Some(idx))
            } else if dir.function_entries.contains(&decoded_pc) {
                ("image_word_matching_code_pointer", None, None)
            } else {
                ("unclassified_numeric_match", None, None)
            }
        }
    };
    PointerMatch {
        address: raw.word_va,
        target: canonical_target,
        word_bits,
        big_endian,
        encoded_word: raw.encoded_word,
        section: clean_section(span.name),
        immutable: span.immutable,
        initial_only: span.initial_only,
        excluded_note: span.excluded_note,
        classification,
        candidate_context: raw.candidate_context,
        table_base,
        slot_index,
        slot_candidates: Vec::new(),
    }
}

/// Build an [`ir_index::ImageWordProbe`] backed solely by concrete runtime-immutable spans.
pub fn with_image_word_probe<R>(
    image: &AdmittedImage,
    f: impl FnOnce(&ir_index::ImageWordProbe<'_>) -> R,
) -> R {
    let (word_bits, big_endian) = pointer_word_format(image.abi());
    let step = (word_bits / 8) as usize;
    let readonly = image.mapped_spans(SpanScope::ConcreteReadonly);
    let profile = image.target().profile();
    let exec_spans: Vec<(u64, u64)> = image
        .mapped_spans(SpanScope::InitialMapped)
        .into_iter()
        .filter(|s| s.executable)
        .map(|s| (s.start, s.end))
        .collect();
    let read_word = |addr: u64| -> Option<(u64, bool)> {
        if step == 0 || !addr.is_multiple_of(step as u64) {
            return None;
        }
        let span = readonly
            .iter()
            .find(|s| addr >= s.start && addr.checked_add(step as u64).is_some_and(|e| e <= s.end))?;
        let off = (addr - span.start) as usize;
        let raw = &span.bytes[off..off + step];
        let word = match (step, big_endian) {
            (4, false) => u64::from(u32::from_le_bytes(<[u8; 4]>::try_from(raw).ok()?)),
            (4, true) => u64::from(u32::from_be_bytes(<[u8; 4]>::try_from(raw).ok()?)),
            (8, false) => u64::from_le_bytes(<[u8; 8]>::try_from(raw).ok()?),
            (8, true) => u64::from_be_bytes(<[u8; 8]>::try_from(raw).ok()?),
            _ => return None,
        };
        Some((word, span.immutable))
    };
    let is_code_addr = |encoded_word: u64| -> bool {
        let Ok((ctx, pc)) = profile.decode_code_pointer(encoded_word) else {
            return false;
        };
        let in_exec = || exec_spans.iter().any(|&(start, end)| pc >= start && pc < end);
        match image.bytes() {
            ImageBytes::Pe(pe) => pe.code_end(pc).is_some() && in_exec(),
            ImageBytes::Elf(elf) => elf.code_end(pc).is_some() && in_exec(),
            ImageBytes::Gba { .. } => image
                .executable()
                .ranges()
                .iter()
                .any(|r| r.context == ctx.0 && pc >= r.start && pc < r.end),
            ImageBytes::N64(_) => in_exec(),
        }
    };
    let probe = ir_index::ImageWordProbe {
        word_bytes: step as u64,
        read_word: &read_word,
        is_code_addr: &is_code_addr,
    };
    f(&probe)
}

/// Separate raw image pointer candidates for `--xrefs` when a matching image is bound.
pub fn pointer_matches_for_xref(
    image: &AdmittedImage,
    join: Option<&LiteralJoinIndex>,
    target_addr: u64,
    target_pc: Option<Pc>,
    limit: usize,
) -> (Vec<PointerMatch>, usize, bool, &'static str) {
    let readonly = image.mapped_spans(SpanScope::ConcreteReadonly);
    let (spans, scope_label) = if readonly.is_empty() {
        (image.mapped_spans(SpanScope::InitialMapped), "initial_mapped")
    } else {
        (readonly, "concrete_readonly")
    };
    if canonical_pointer_target(image, target_addr) != Some(target_addr) {
        return (Vec::new(), 0, false, scope_label);
    }
    let (word_bits, big_endian, canonical, mut raws, scan_capped) =
        scan_pointers_raw(image, &spans, target_addr, target_pc);
    let total = raws.len();
    let cap = limit.min(50);
    raws.truncate(cap);
    let omitted = total.saturating_sub(raws.len());
    let matches = match canonical {
        Some(canon) => raws
            .into_iter()
            .map(|r| materialize_pointer(r, &spans, image, word_bits, big_endian, canon, join))
            .collect(),
        None => Vec::new(),
    };
    (matches, omitted, scan_capped, scope_label)
}

/// Append a separated `image_pointer_matches` lane to a single `--xrefs` result.
#[allow(clippy::too_many_arguments)]
pub fn append_xref_pointers(
    image: &AdmittedImage,
    join: Option<&LiteralJoinIndex>,
    target_addr: u64,
    target_pc: Option<Pc>,
    raw_output: Vec<u8>,
    json: bool,
    limit: usize,
    mut out: &mut (impl Write + ?Sized),
) -> Result<()> {
    let (matches, omitted, scan_capped, scope) =
        pointer_matches_for_xref(image, join, target_addr, target_pc, limit);
    if json {
        let mut doc: serde_json::Value = serde_json::from_slice(&raw_output)
            .map_err(|e| SdkError::analysis(format!("failed to parse xrefs JSON for pointer enrichment: {e}")))?;
        if !matches.is_empty() || omitted != 0 || scan_capped {
            doc["image_pointer_scope"] = serde_json::json!(scope);
            doc["image_pointer_matches"] =
                serde_json::to_value(&matches).map_err(|e| SdkError::analysis(e.to_string()))?;
            if omitted != 0 {
                doc["omitted_image_pointer_matches"] = serde_json::json!(omitted);
            }
            if scan_capped {
                doc["image_pointer_scan_capped"] = serde_json::json!(true);
            }
        }
        write_address_json(&mut out, &doc).map_err(|e| SdkError::analysis(e.to_string()))?;
        return writeln!(out).map_err(|e| SdkError::analysis(e.to_string()));
    }
    out.write_all(&raw_output)
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    if !matches.is_empty() || omitted != 0 || scan_capped {
        writeln!(
            out,
            "Raw image pointer candidates (scope={scope}; NOT added to call graph; not proof of dispatch):"
        )
        .map_err(|e| SdkError::analysis(e.to_string()))?;
        for p in &matches {
            write!(
                out,
                "  {:#x} (word={:#x}, {}b {}, section={:?}, class={}",
                p.address,
                p.encoded_word,
                p.word_bits,
                if p.big_endian { "be" } else { "le" },
                p.section,
                p.classification
            )
            .map_err(|e| SdkError::analysis(e.to_string()))?;
            if p.initial_only {
                write!(out, ", initial-only").map_err(|e| SdkError::analysis(e.to_string()))?;
            }
            if let Some(ctx) = p.candidate_context {
                write!(out, ", ctx={ctx}").map_err(|e| SdkError::analysis(e.to_string()))?;
            }
            if let Some(tbl) = p.table_base {
                write!(out, ", table={tbl:#x}").map_err(|e| SdkError::analysis(e.to_string()))?;
                if let Some(idx) = p.slot_index {
                    write!(out, " slot[{idx}]").map_err(|e| SdkError::analysis(e.to_string()))?;
                }
            }
            writeln!(out, ")").map_err(|e| SdkError::analysis(e.to_string()))?;
        }
        if omitted != 0 || scan_capped {
            if scan_capped {
                writeln!(
                    out,
                    "  ... plus at least {omitted} raw image pointer candidate(s) (scan capped at {MAX_SCAN_MATCHES}; use `search-image --pointer {target_addr:#x}`)"
                )
                .map_err(|e| SdkError::analysis(e.to_string()))?;
            } else {
                writeln!(
                    out,
                    "  ... plus {omitted} raw image pointer candidate(s) (use `search-image --pointer {target_addr:#x}`)"
                )
                .map_err(|e| SdkError::analysis(e.to_string()))?;
            }
        }
    }
    Ok(())
}

/// Run a structured image search with an optional bound index session.
pub fn search_image_report(
    image: &AdmittedImage,
    mut index: Option<&mut WorkspaceSession>,
    req: SearchRequest,
    json_default_limit: bool,
) -> Result<SearchReport> {
    if req.referenced_only && matches!(req.mode, SearchMode::Pointer { .. }) {
        return Err(SdkError::invalid_argument(
            "--referenced is only supported with --text or --bytes",
        ));
    }
    if req.referenced_only && index.is_none() {
        return Err(SdkError::invalid_argument(
            "--referenced requires a matching index; supply --index FILE or omit --referenced to show all hits",
        ));
    }
    let spans = image.mapped_spans(req.scope.span_scope());
    let join = match index.as_mut() {
        Some(session) => Some(session.literal_join_index().map_err(SdkError::analysis)?),
        None => None,
    };
    let limit = if json_default_limit {
        Some(req.limit.unwrap_or(DEFAULT_SEARCH_LIMIT))
    } else {
        req.limit
    };
    let mut strided_budget = MAX_STRIDED_POINT_CHECKS;
    let (
        mode_name,
        total_matches,
        omitted_matches,
        next_offset,
        scan_capped,
        truncated_presentation,
        literals,
        pointers,
    ) = match &req.mode {
        SearchMode::Text {
            pattern,
            encoding,
            ignore_case,
        } => {
            let (mut raws, capped) = scan_text(
                &spans,
                pattern,
                *encoding,
                *ignore_case,
                req.referenced_only,
                join.as_ref(),
            )?;
            let total = raws.len();
            if req.result_offset >= total {
                raws.clear();
            } else {
                raws = raws.split_off(req.result_offset);
                if let Some(cap) = limit {
                    raws.truncate(cap);
                }
            }
            let shown = raws.len();
            let end = req.result_offset.saturating_add(shown);
            let next = (limit != Some(0) && end < total).then_some(end);
            let lits: Vec<LiteralHit> = raws
                .into_iter()
                .map(|r| materialize_literal(r, &spans, join.as_ref(), &mut strided_budget))
                .collect();
            let nested_trunc = lits.iter().any(|h| {
                h.omitted_references != 0
                    || h.omitted_possible_overlaps != 0
                    || h.overlap_check_incomplete
            });
            (
                "text",
                total,
                total.saturating_sub(shown),
                next,
                capped,
                end < total || capped || nested_trunc,
                lits,
                Vec::new(),
            )
        }
        SearchMode::Bytes { hex } => {
            let needle = bytes::decode_hex_bytes(hex).map_err(SdkError::invalid_argument)?;
            let (mut raws, capped) =
                scan_bytes(&spans, &needle, req.referenced_only, join.as_ref())?;
            let total = raws.len();
            if req.result_offset >= total {
                raws.clear();
            } else {
                raws = raws.split_off(req.result_offset);
                if let Some(cap) = limit {
                    raws.truncate(cap);
                }
            }
            let shown = raws.len();
            let end = req.result_offset.saturating_add(shown);
            let next = (limit != Some(0) && end < total).then_some(end);
            let lits: Vec<LiteralHit> = raws
                .into_iter()
                .map(|r| materialize_literal(r, &spans, join.as_ref(), &mut strided_budget))
                .collect();
            let nested_trunc = lits.iter().any(|h| {
                h.omitted_references != 0
                    || h.omitted_possible_overlaps != 0
                    || h.overlap_check_incomplete
            });
            (
                "bytes",
                total,
                total.saturating_sub(shown),
                next,
                capped,
                end < total || capped || nested_trunc,
                lits,
                Vec::new(),
            )
        }
        SearchMode::Pointer { address } => {
            let (word_bits, big_endian, canonical, mut raws, capped) =
                scan_pointers_raw(image, &spans, *address, None);
            let total = raws.len();
            if req.result_offset >= total {
                raws.clear();
            } else {
                raws = raws.split_off(req.result_offset);
                if let Some(cap) = limit {
                    raws.truncate(cap);
                }
            }
            let shown = raws.len();
            let end = req.result_offset.saturating_add(shown);
            let next = (limit != Some(0) && end < total).then_some(end);
            let mut ptrs = match canonical {
                Some(canon) => raws
                    .into_iter()
                    .map(|r| {
                        materialize_pointer(
                            r,
                            &spans,
                            image,
                            word_bits,
                            big_endian,
                            canon,
                            join.as_ref(),
                        )
                    })
                    .collect(),
                None => Vec::new(),
            };
            if let Some(session) = index.as_mut() {
                let addrs: Vec<u64> = ptrs.iter().map(|p| p.address).collect();
                let batches = with_image_word_probe(image, |probe| {
                    session.reverse_slot_candidates_batch(&addrs, Some(probe))
                })
                .map_err(SdkError::analysis)?;
                for (p, cands) in ptrs.iter_mut().zip(batches) {
                    p.slot_candidates = cands;
                }
            }
            (
                "pointer",
                total,
                total.saturating_sub(shown),
                next,
                capped,
                end < total || capped,
                Vec::new(),
                ptrs,
            )
        }
    };
    let scope_note = match req.scope {
        ScopeChoice::Readonly if spans.is_empty() => {
            "No concrete runtime-immutable spans available (e.g., N64 boot RAM is mutable); retry with --scope initial (results labeled initial-only)."
        }
        ScopeChoice::Readonly => {
            "Concrete runtime-immutable spans only (excludes writable sections and synthetic loader slots). Missing hits do not prove absence; \"no recorded references\" does not mean \"definitely unreferenced\"."
        }
        ScopeChoice::Initial => {
            "Initial mapped image bytes (mutable sections and N64 boot payload labeled initial_only=true; excludes synthetic loader slots). Raw hits are presentation-only and do not prove runtime immutability or dispatch."
        }
    };
    Ok(SearchReport {
        query: "search-image",
        mode: mode_name,
        scope: req.scope.label(),
        scope_note,
        index_bound: Some(join.is_some()),
        total_matches,
        result_offset: req.result_offset,
        limit,
        next_offset,
        omitted_matches,
        truncated_presentation,
        scan_capped,
        truncated_reference_functions: join.as_ref().map_or(0, |j| j.truncated_functions),
        call_args_truncated_functions: join.as_ref().map_or(0, |j| j.call_args_truncated_functions),
        literals,
        pointers,
    })
}

/// Write a [`SearchReport`] as text or single-line JSON matching CLI formatting.
pub fn write_search_report(
    report: &SearchReport,
    json: bool,
    mut out: &mut (impl Write + ?Sized),
) -> Result<()> {
    if json {
        write_address_json(&mut out, report).map_err(|e| SdkError::analysis(e.to_string()))?;
        return writeln!(out).map_err(|e| SdkError::analysis(e.to_string()));
    }
    if report.scan_capped {
        writeln!(
            out,
            "Image search ({}, scope={}): at least {} match(es) (scan capped at {MAX_SCAN_MATCHES})",
            report.mode, report.scope, report.total_matches
        )
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    } else {
        writeln!(
            out,
            "Image search ({}, scope={}): {} match(es)",
            report.mode, report.scope, report.total_matches
        )
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    }
    writeln!(out, "  Note: {}", report.scope_note).map_err(|e| SdkError::analysis(e.to_string()))?;
    let format_ref = |r: &ReferencePoint| -> String {
        let mut line = format!(
            "{}@{} {}",
            bytes::escape_safe_text(&r.owner_name),
            r.owner,
            r.kind
        );
        if let Some(geo) = r.geometry {
            line.push_str(&format!(" [{geo}"));
            if let Some(s) = r.stride {
                line.push_str(&format!(" stride={s}"));
            }
            if let Some((lo, hi)) = r.bounds {
                line.push_str(&format!(" index={lo}..={hi}"));
            }
            line.push(']');
        }
        if r.places != 0 {
            line.push_str(&format!(" [may-touch: one of {}]", r.places));
        }
        if r.guarded {
            line.push_str(" [guarded-effects]");
        }
        line.push_str(&format!(
            " at {} ({:#x})",
            r.source.map_or_else(|| "no_pc".to_owned(), |pc| pc.to_string()),
            r.address
        ));
        line
    };
    for lit in &report.literals {
        let mut flags = Vec::new();
        if lit.initial_only {
            flags.push("initial-only");
        }
        if lit.terminated {
            flags.push("nul-terminated");
        }
        if lit.truncated {
            flags.push("truncated");
        }
        if lit.text.is_none() && lit.encoding != "bytes" {
            flags.push("non-printable/invalid");
        }
        write!(
            out,
            "  {:#x}..{:#x} ({}, {}B, section={:?}",
            lit.literal_start, lit.literal_end, lit.encoding, lit.byte_len, lit.section
        )
        .map_err(|e| SdkError::analysis(e.to_string()))?;
        if !flags.is_empty() {
            write!(out, ", {}", flags.join(", ")).map_err(|e| SdkError::analysis(e.to_string()))?;
        }
        writeln!(out, ")").map_err(|e| SdkError::analysis(e.to_string()))?;
        if lit.match_offset != 0 {
            writeln!(
                out,
                "    match at {:#x} (+{:#x} inside literal)",
                lit.match_address, lit.match_offset
            )
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        }
        if let Some(text) = &lit.text {
            writeln!(out, "    text: {text:?}").map_err(|e| SdkError::analysis(e.to_string()))?;
        } else {
            writeln!(out, "    hex: {}", lit.hex).map_err(|e| SdkError::analysis(e.to_string()))?;
        }
        if report.index_bound == Some(true) {
            writeln!(
                out,
                "    references: {} ({})",
                lit.reference_count, lit.reference_status
            )
            .map_err(|e| SdkError::analysis(e.to_string()))?;
            for r in &lit.references {
                writeln!(out, "      {}", format_ref(r))
                    .map_err(|e| SdkError::analysis(e.to_string()))?;
            }
            if lit.omitted_references != 0 {
                writeln!(
                    out,
                    "      ... plus {} more recorded reference(s)",
                    lit.omitted_references
                )
                .map_err(|e| SdkError::analysis(e.to_string()))?;
            }
            if lit.possible_overlap_count != 0 {
                writeln!(
                    out,
                    "    possible strided overlaps (NOT counted as recorded references): {}",
                    lit.possible_overlap_count
                )
                .map_err(|e| SdkError::analysis(e.to_string()))?;
                for r in &lit.possible_overlaps {
                    writeln!(out, "      {}", format_ref(r))
                        .map_err(|e| SdkError::analysis(e.to_string()))?;
                }
                if lit.omitted_possible_overlaps != 0 {
                    writeln!(
                        out,
                        "      ... plus {} more possible strided overlap(s)",
                        lit.omitted_possible_overlaps
                    )
                    .map_err(|e| SdkError::analysis(e.to_string()))?;
                }
            }
            if lit.overlap_check_incomplete {
                writeln!(out, "    note: strided overlap check incomplete for this span")
                    .map_err(|e| SdkError::analysis(e.to_string()))?;
            }
        }
    }
    for p in &report.pointers {
        write!(
            out,
            "  {:#x} -> {:#x} (word={:#x}, {}b {}, section={:?}, class={}",
            p.address,
            p.target,
            p.encoded_word,
            p.word_bits,
            if p.big_endian { "be" } else { "le" },
            p.section,
            p.classification
        )
        .map_err(|e| SdkError::analysis(e.to_string()))?;
        if p.initial_only {
            write!(out, ", initial-only").map_err(|e| SdkError::analysis(e.to_string()))?;
        }
        if let Some(ctx) = p.candidate_context {
            write!(out, ", ctx={ctx}").map_err(|e| SdkError::analysis(e.to_string()))?;
        }
        if let Some(tbl) = p.table_base {
            write!(out, ", table={tbl:#x}").map_err(|e| SdkError::analysis(e.to_string()))?;
            if let Some(idx) = p.slot_index {
                write!(out, " slot[{idx}]").map_err(|e| SdkError::analysis(e.to_string()))?;
            }
        }
        writeln!(out, ")").map_err(|e| SdkError::analysis(e.to_string()))?;
        for cand in &p.slot_candidates {
            writeln!(out, "    [tier {}] {}", cand.tier, cand.label)
                .map_err(|e| SdkError::analysis(e.to_string()))?;
        }
    }
    if report.omitted_matches != 0 {
        writeln!(
            out,
            "  ... {} match(es) omitted within scanned window (adjust --limit / --result-offset)",
            report.omitted_matches
        )
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    }
    if report.scan_capped {
        writeln!(
            out,
            "  ... scan stopped at {MAX_SCAN_MATCHES} matches; later candidates were not scanned (narrow pattern or scope)"
        )
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    }
    if report.truncated_reference_functions != 0 || report.call_args_truncated_functions != 0 {
        writeln!(
            out,
            "  Incomplete reference evidence: {} data-ref truncated, {} call-args truncated function(s).",
            report.truncated_reference_functions, report.call_args_truncated_functions
        )
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    }
    Ok(())
}

/// Run an image search and render text or JSON directly to `out`.
pub fn search_bound(
    image: &AdmittedImage,
    index: Option<&mut WorkspaceSession>,
    req: SearchRequest,
    json: bool,
    out: &mut (impl Write + ?Sized),
) -> Result<()> {
    let report = search_image_report(image, index, req, json)?;
    write_search_report(&report, json, out)
}

/// Search raw byte sequences inside a [`Code<T, K>`] without an index.
pub fn search_bytes<T: Target, K: CodeState>(
    code: &Code<T, K>,
    pattern: &[u8],
    scope: ScopeChoice,
) -> Result<SearchReport> {
    search_image_report(
        code.image(),
        None,
        SearchRequest {
            mode: SearchMode::Bytes {
                hex: bytes::encode_hex(pattern),
            },
            scope,
            referenced_only: false,
            limit: None,
            result_offset: 0,
        },
        false,
    )
}

/// Search text literals inside a [`Code<T, K>`] without an index.
pub fn search_text<T: Target, K: CodeState>(
    code: &Code<T, K>,
    pattern: &str,
    encoding: EncodingChoice,
    ignore_case: bool,
    scope: ScopeChoice,
) -> Result<SearchReport> {
    search_image_report(
        code.image(),
        None,
        SearchRequest {
            mode: SearchMode::Text {
                pattern: pattern.to_owned(),
                encoding,
                ignore_case,
            },
            scope,
            referenced_only: false,
            limit: None,
            result_offset: 0,
        },
        false,
    )
}

// ---------------------------------------------------------------------------
// Discipline-preserving function lifting: IR, CFG, pseudo-C, slice, specialize
// ---------------------------------------------------------------------------

/// Discovered single-function snapshot retaining its exact [`LiftDiscipline`].
pub struct LiftedFunction {
    /// Entry address (including architectural context).
    pub entry: Address,
    /// Display name for the lifted function.
    pub name: String,
    /// Lifting discipline enforced during discovery.
    pub discipline: LiftDiscipline,
    /// Underlying discovery result containing the lifted function and provenance.
    pub discovery: Discovery,
    /// Read-only spans used during lifting (copied for self-contained rendering).
    readonly: Vec<(u64, Vec<u8>)>,
    /// Target ISA and ABI identity tuple.
    pub target: (&'static str, &'static str),
    /// Machine target descriptor for register naming and formatting.
    pub machine: arch_common::MachineTarget,
    /// Read-only contract label matching `discipline`.
    pub readonly_contract: ReadonlyContract,
    /// Image digest string.
    pub digest: String,
}

/// Owned textual and structural IR listing for a lifted function.
#[derive(Clone, Debug, Serialize)]
pub struct IrListing {
    /// Function display name.
    pub name: String,
    /// Hex-formatted entry PC with architectural context.
    pub entry: String,
    /// Lifting discipline name.
    pub discipline: String,
    /// Canonical `ir-core` textual representation.
    pub text: String,
    /// Basic-block count.
    pub block_count: usize,
    /// Total L1 instruction count across all basic blocks.
    pub inst_count: usize,
}

/// Summary of one basic block inside a [`CfgSummary`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct CfgBlockSummary {
    /// Numeric basic-block ID.
    pub id: u32,
    /// Instruction count in this block.
    pub inst_count: usize,
    /// Formatted terminator string.
    pub terminator: String,
    /// Outgoing successor block IDs.
    pub successors: Vec<u32>,
}

/// Owned control-flow-graph summary extracted from a [`LiftedFunction`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct CfgSummary {
    /// Function display name.
    pub name: String,
    /// Entry basic block ID.
    pub entry_block: u32,
    /// Total number of basic blocks.
    pub block_count: usize,
    /// Total number of control-flow edges between blocks.
    pub edge_count: usize,
    /// Per-block summary records.
    pub blocks: Vec<CfgBlockSummary>,
}

/// Rendered pseudo-C listing derived from a [`LiftedFunction`].
#[derive(Clone, Debug, Serialize)]
pub struct PseudoListing {
    /// Function display name.
    pub name: String,
    /// Hex-formatted entry PC with context.
    pub entry: String,
    /// True when strict L1 control-flow preservation was requested.
    pub strict: bool,
    /// Rendered pseudo-C text.
    pub text: String,
}

/// Direction for [`slice_function`].
#[derive(Clone, Copy, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum SliceDirection {
    /// Trace backward from seed sites to possible causes.
    Backward,
    /// Trace forward from seed sites to possible effects.
    Forward,
}

/// Owned directional may-dependence slice report.
#[derive(Clone, Debug, Serialize)]
pub struct SliceReport {
    /// Function display name.
    pub name: String,
    /// Slice direction (`Backward` or `Forward`).
    pub direction: SliceDirection,
    /// Formatted seed descriptor.
    pub seed: String,
    /// Number of IR sites reached by the slice.
    pub site_count: usize,
    /// Sorted basic block IDs touched by the slice.
    pub blocks: Vec<u32>,
    /// Sorted formatted IR site labels (`"bbN:I"` or `"bbN:term"`).
    pub sites: Vec<String>,
    /// True when memory reads may observe entry memory.
    pub entry_memory: bool,
    /// True when opaque effects may depend on external state at entry.
    pub entry_host_state: bool,
}

/// Owned result of bounded constant specialization on a [`LiftedFunction`].
#[derive(Clone, Debug, Serialize)]
pub struct SpecializeReport {
    /// Function display name.
    pub name: String,
    /// Residual block count after specialization.
    pub remaining_blocks: usize,
    /// Number of blocks removed by specialization.
    pub removed_blocks: usize,
    /// Formatted residual IR text.
    pub residual_ir: String,
}

/// Lift one [`FuncRef`] while strictly preserving its [`LiftDiscipline`].
pub fn lift_function<T: Target, K: CodeState>(
    func: FuncRef<'_, T, K>,
    discipline: LiftDiscipline,
    limits: Limits,
) -> Result<LiftedFunction> {
    let image = func.code().image();
    let entry = func.address();
    let name = func
        .symbol_name()
        .map_or_else(|| format!("sub_{:#x}", entry.pc), str::to_owned);

    if discipline == LiftDiscipline::MatchedCartridge {
        match image.bytes() {
            ImageBytes::Gba {
                symbols: Some(_), ..
            } => {}
            ImageBytes::Gba { symbols: None, .. }
            | ImageBytes::Elf(_)
            | ImageBytes::Pe(_)
            | ImageBytes::N64(_) => {
                return Err(SdkError::invalid_argument(
                    "LiftDiscipline::MatchedCartridge requires a GBA image admitted with matched ELF symbols",
                ));
            }
        }
    }

    if matches!(image.bytes(), ImageBytes::N64(_))
        && entry.context == arch_common::registers::mips::MIPS_FR1
    {
        return Err(SdkError::target(
            "N64 FR1 (context 1) lifting/indexing is not yet supported",
        ));
    }

    let static_view = image.static_dispatch();
    let numeric_view = image.numeric();
    let (ro_slices, readonly_contract) = match discipline {
        LiftDiscipline::Numeric => {
            let relro = matches!(
                image.bytes(),
                ImageBytes::Elf(elf) if elf.eval_relro.is_some()
            );
            (
                numeric_view.spans(),
                ReadonlyContract::Eval {
                    relro,
                    initial_data: false,
                },
            )
        }
        LiftDiscipline::StaticDispatch | LiftDiscipline::MatchedCartridge => (
            static_view.spans(),
            ReadonlyContract::LoadBound,
        ),
        LiftDiscipline::ProofLossless | LiftDiscipline::LeanCanonical => {
            let relro = matches!(
                image.bytes(),
                ImageBytes::Elf(elf) if elf.eval_relro.is_some()
            );
            (
                numeric_view.spans(),
                ReadonlyContract::Eval {
                    relro,
                    initial_data: false,
                },
            )
        }
    };

    let use_mxcsr = false;
    let use_aligned = false;
    let starts = |at: Address| match image.bytes() {
        ImageBytes::Elf(elf) => elf_start(elf, at),
        ImageBytes::Pe(pe) => pe.roots.contains(&at),
        ImageBytes::Gba { .. } | ImageBytes::N64(_) => {
            image.symbols().functions().contains_key(&at)
        }
    };
    let single_limit = Limits {
        max_functions: limits.max_functions.max(1),
        ..limits
    };
    let discovery = discover::discover_scoped(
        &[entry],
        image.abi(),
        ro_slices,
        single_limit,
        |root, at| match image.bytes() {
            ImageBytes::Elf(elf) => {
                // Proof and Lean-canonical disciplines retain canonicality guards (including RET).
                let lifter = match discipline {
                    LiftDiscipline::ProofLossless | LiftDiscipline::LeanCanonical => {
                        ir_image::elf::proof_lifter(use_mxcsr)
                    }
                    LiftDiscipline::Numeric
                    | LiftDiscipline::StaticDispatch
                    | LiftDiscipline::MatchedCartridge => {
                        ir_image::elf::analysis_lifter(use_mxcsr)
                    }
                };
                admitted_elf_decode(elf, root, at, &lifter)
            }
            ImageBytes::Pe(pe) => {
                let lifter = match discipline {
                    LiftDiscipline::ProofLossless | LiftDiscipline::LeanCanonical => {
                        ir_image::elf::proof_lifter(use_mxcsr)
                    }
                    LiftDiscipline::Numeric
                    | LiftDiscipline::StaticDispatch
                    | LiftDiscipline::MatchedCartridge => {
                        ir_image::elf::analysis_lifter(use_mxcsr)
                    }
                };
                pe.decode_admitted(root, at, &lifter)
            }
            ImageBytes::Gba { .. } => {
                let pc = image
                    .target()
                    .pc(at.context, at.pc)
                    .map_err(|e| e.to_string())?;
                image.decode(pc).map_err(|e| e.to_string())
            }
            ImageBytes::N64(n64) => {
                if at.context == arch_common::registers::mips::MIPS_FR1 {
                    return Err("N64 FR1 (context 1) lifting/indexing is not yet supported".into());
                }
                let span = n64.kernel_range();
                if at.context != arch_common::registers::mips::MIPS
                    || !at.pc.is_multiple_of(4)
                    || !span.contains(&at.pc)
                {
                    return Ok(None);
                }
                n64.decode_with_contract(at, Some(span.end), use_aligned)
            }
        },
        None,
        discover::Tails {
            starts: &starts,
            contract: FrameContract::AbiPrivateLocals,
            ..discover::Tails::REFUSED
        },
    )
    .map_err(SdkError::analysis)?;

    if discovery.function(&entry).is_none() {
        return Err(SdkError::analysis(format!(
            "failed to lift function {name} at {:#x}/ctx{}",
            entry.pc, entry.context.0
        )));
    }

    let readonly = ro_slices
        .iter()
        .map(|&(start, bytes)| (start, bytes.to_vec()))
        .collect();

    Ok(LiftedFunction {
        entry,
        name,
        discipline,
        discovery,
        readonly,
        target: image.target().identity(),
        machine: image.target(),
        readonly_contract,
        digest: image.digest().to_owned(),
    })
}

impl LiftedFunction {
    /// Borrow the discovered L1 [`Function`].
    pub fn function(&self) -> Result<&Function> {
        self.discovery
            .function(&self.entry)
            .ok_or_else(|| SdkError::analysis("lifted function body missing"))
    }

    /// Borrow the provenance map for the lifted function.
    pub fn provenance(&self) -> Result<&Provenance> {
        self.discovery
            .source(&self.entry)
            .ok_or_else(|| SdkError::analysis("lifted function provenance missing"))
    }

    /// Build a structured [`IrListing`] for this function.
    pub fn ir_listing(&self) -> Result<IrListing> {
        let f = self.function()?;
        let inst_count = f.blocks.iter().map(|b| b.insts.len()).sum();
        Ok(IrListing {
            name: self.name.clone(),
            entry: format!("{:#x}/ctx{}", self.entry.pc, self.entry.context.0),
            discipline: format!("{:?}", self.discipline),
            text: f.to_string(),
            block_count: f.blocks.len(),
            inst_count,
        })
    }

    /// Build an owned [`CfgSummary`] for this function.
    pub fn cfg_summary(&self) -> Result<CfgSummary> {
        let f = self.function()?;
        let mut blocks = Vec::with_capacity(f.blocks.len());
        let mut edge_count = 0usize;
        for (idx, bb) in f.blocks.iter().enumerate() {
            let successors: Vec<u32> = bb
                .term
                .edges()
                .map(|edge| edge.block.0)
                .collect();
            edge_count += successors.len();
            blocks.push(CfgBlockSummary {
                id: idx as u32,
                inst_count: bb.insts.len(),
                terminator: bb.term.to_string(),
                successors,
            });
        }
        Ok(CfgSummary {
            name: self.name.clone(),
            entry_block: 0,
            block_count: blocks.len(),
            edge_count,
            blocks,
        })
    }

    /// Render pseudo-C for this function via `ir-report`.
    pub fn pseudo_listing(&self, strict: bool) -> Result<PseudoListing> {
        let f = self.function()?;
        let ro_refs: Vec<(u64, &[u8])> = self
            .readonly
            .iter()
            .map(|(start, bytes)| (*start, bytes.as_slice()))
            .collect();
        let functions = BTreeMap::from([(self.entry, f.clone())]);
        let provenance = match self.provenance() {
            Ok(p) => BTreeMap::from([(self.entry, p.clone())]),
            Err(_) => BTreeMap::new(),
        };
        let analysis =
            ir_analysis::analyze(&functions, self.machine.abi()).map_err(SdkError::analysis)?;
        let names = BTreeMap::from([(self.entry, self.name.clone())]);
        let reg_names = |id: ir_core::ast::RegId| self.machine.bank().name(id);
        let input = DossierInput {
            module: &self.name,
            isa: self.target.0,
            abi_name: self.target.1,
            abi: self.machine.abi(),
            image: DossierImage {
                origin: "ir-sdk",
                digest: Some(&self.digest),
                mappings: &[],
                readonly: &ro_refs,
                readonly_contract: self.readonly_contract,
                placement: ir_index::ImagePlacement::Unmapped,
            },
            discovery: &self.discovery,
            view: IrView::Canonical,
            functions: &functions,
            provenance: &provenance,
            analysis: &analysis,
            memory: MemoryContract::Normal,
            frame: FrameContract::AbiPrivateLocals,
            limits: Limits::default(),
            supplements: ir_report::dossier::Supplements {
                names: Some(&names),
                reg_names: Some(&reg_names),
                ..ir_report::dossier::Supplements::default()
            },
        };
        let opts = PseudoOptions {
            strict,
            ..PseudoOptions::default()
        };
        let text = render_pseudo_to_string(&input, &opts, None)
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        Ok(PseudoListing {
            name: self.name.clone(),
            entry: format!("{:#x}/ctx{}", self.entry.pc, self.entry.context.0),
            strict,
            text,
        })
    }

    /// Compute a directional may-dependence slice for this function.
    ///
    /// Supported `seed_spec` forms: `"return"`, `"reg:NAME"`, `"site:bbN:M"`,
    /// `"site:bbN:term"`, and `"val:%N"`.
    pub fn slice(&self, direction: SliceDirection, seed_spec: &str) -> Result<SliceReport> {
        let f = self.function()?;
        let graph =
            SliceGraph::with_policy(f, MemoryPolicy::Generic).map_err(SdkError::analysis)?;
        let seeds = parse_slice_seeds(f, self.machine, seed_spec)?;
        let slice: Slice = match direction {
            SliceDirection::Backward => graph.backward_all(seeds).map_err(SdkError::analysis)?,
            SliceDirection::Forward => graph.forward_all(seeds).map_err(SdkError::analysis)?,
        };
        let sites = slice
            .sites
            .iter()
            .map(|site| match site {
                Site::Inst(bb, i) => format!("bb{}:{i}", bb.0),
                Site::Term(bb) => format!("bb{}:term", bb.0),
            })
            .collect();
        let blocks = slice.blocks.iter().map(|b| b.0).collect();
        Ok(SliceReport {
            name: self.name.clone(),
            direction,
            seed: seed_spec.to_owned(),
            site_count: slice.sites.len(),
            blocks,
            sites,
            entry_memory: slice.entry_memory,
            entry_host_state: slice.entry_host_state,
        })
    }

    /// Run bounded constant specialization on this function under its concrete numeric read-only view.
    ///
    /// Rejects [`LiftDiscipline::StaticDispatch`] and [`LiftDiscipline::MatchedCartridge`]
    /// so static-dispatch bytes are never folded as concrete numeric inputs.
    pub fn specialize(&self, bindings: &[(String, String)]) -> Result<SpecializeReport> {
        if matches!(
            self.discipline,
            LiftDiscipline::StaticDispatch | LiftDiscipline::MatchedCartridge
        ) {
            return Err(SdkError::invalid_argument(
                "cannot specialize under LiftDiscipline::StaticDispatch or MatchedCartridge; lift with LiftDiscipline::Numeric",
            ));
        }
        let f = self.function()?;
        let source = self.provenance()?;
        let mut parsed = BTreeMap::new();
        for (reg_name, raw) in bindings {
            let desc = find_register(self.machine, reg_name)?;
            let bits = ir_core::ast::Bits::parse(desc.width, raw)
                .map_err(|e| SdkError::invalid_argument(format!("specialize {reg_name}: {e}")))?;
            parsed.insert(desc.id, bits);
        }
        let ro_refs: Vec<(u64, &[u8])> = self
            .readonly
            .iter()
            .map(|(start, bytes)| (*start, bytes.as_slice()))
            .collect();
        let readonly = ReadOnlyImage::new(&ro_refs).map_err(SdkError::analysis)?;
        let observation =
            ir_passes::ObservationContract::canonical(MemoryContract::Normal, HostBus::GenericBus);
        let residual = ir_passes::specialize(
            ir_passes::SpecializationInput {
                function: f,
                source,
                bindings: &parsed,
                image: &readonly,
                budget: Budget::default(),
                calls: None,
            },
            &observation,
        )
        .map_err(SdkError::analysis)?;
        let removed_blocks = f.blocks.len().saturating_sub(residual.blocks.len());
        Ok(SpecializeReport {
            name: self.name.clone(),
            remaining_blocks: residual.blocks.len(),
            removed_blocks,
            residual_ir: residual.function.to_string(),
        })
    }
}

fn find_register(machine: arch_common::MachineTarget, name: &str) -> Result<arch_common::RegDesc> {
    let bank = machine.bank();
    for raw in 0..=u16::MAX {
        let id = ir_core::ast::RegId(raw);
        if let Some(desc) = bank.register(id)
            && desc.name.eq_ignore_ascii_case(name)
        {
            return Ok(desc);
        }
    }
    Err(SdkError::invalid_argument(format!(
        "unknown architectural register {name:?}"
    )))
}

fn parse_slice_seeds<'a>(
    function: &Function,
    machine: arch_common::MachineTarget,
    spec: &'a str,
) -> Result<Vec<Seed<'a>>> {
    if spec == "return" {
        let returns: Vec<Seed<'a>> = function
            .blocks
            .iter()
            .enumerate()
            .filter_map(|(idx, bb)| {
                matches!(bb.term, ir_core::ast::Term::Return(_))
                    .then_some(Seed::Site(Site::Term(BlockId(idx as u32))))
            })
            .collect();
        return Ok(returns);
    }
    if let Some((kind, value)) = spec.split_once(':') {
        match kind {
            "reg" => {
                let desc = find_register(machine, value)?;
                return Ok(vec![Seed::EntryRegister(desc.id)]);
            }
            "val" => {
                let id_str = value.strip_prefix('%').ok_or_else(|| {
                    SdkError::invalid_argument(format!("invalid val seed {spec:?}"))
                })?;
                let id: u32 = id_str.parse().map_err(|_| {
                    SdkError::invalid_argument(format!("invalid val seed {spec:?}"))
                })?;
                return Ok(vec![Seed::Value(ValueId(id))]);
            }
            "site" => {
                let (blk, point) = value
                    .strip_prefix("bb")
                    .and_then(|s| s.split_once(':'))
                    .ok_or_else(|| {
                        SdkError::invalid_argument(format!("invalid site seed {spec:?}"))
                    })?;
                let blk_id: u32 = blk.parse().map_err(|_| {
                    SdkError::invalid_argument(format!("invalid site seed {spec:?}"))
                })?;
                let site = if point == "term" {
                    Site::Term(BlockId(blk_id))
                } else {
                    let idx: usize = point.parse().map_err(|_| {
                        SdkError::invalid_argument(format!("invalid site seed {spec:?}"))
                    })?;
                    Site::Inst(BlockId(blk_id), idx)
                };
                return Ok(vec![Seed::Site(site)]);
            }
            _ => {}
        }
    }
    Err(SdkError::invalid_argument(format!(
        "invalid slice seed {spec:?}; expected return, reg:NAME, val:%N, site:bbN:M, or site:bbN:term"
    )))
}

// Re-export specialize types needed by callers without exposing internal helper paths.
pub use specialize::Budget as SpecializeBudget;
