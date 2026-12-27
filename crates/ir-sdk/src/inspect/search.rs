//! Text, byte-pattern, and ABI-aware pointer-candidate scanning across images.

use std::{collections::BTreeSet, io::Write};

use ir_analysis::Pc;
use ir_eval::bytes::{self, DecodePolicy, TerminatorPolicy, TextEncoding};
use ir_image::{AdmittedImage, ImageBytes, ImageSpan, SpanScope};
use ir_index::{
    LiteralJoinIndex, ReferencePoint, WorkspaceSession,
    display::write_address_json,
    pointer_word_format,
};
use serde::{Deserialize, Serialize};

use super::bytes::printable;
use crate::{
    error::{Result, SdkError},
    options::{CaseSensitivity, ReportFormat},
    program::{Code, CodeState},
    target::Target,
};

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

/// Query mode for [`search_image_report`].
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

/// Request parameters for [`search_image_report`] and [`search_bound`].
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

/// Complete owned search report returned by [`search_image_report`].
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

/// Run a structured image search with an optional bound index session.
///
/// When `index` is supplied, validates image identity and placement against the
/// index semantic contract before joining references or slot candidates.
pub fn search_image_report(
    image: &AdmittedImage,
    mut index: Option<&mut WorkspaceSession>,
    req: SearchRequest,
    format: ReportFormat,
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
    if let Some(session) = index.as_deref() {
        ir_workbench::workspace::Identity::image(image)
            .check_index(&session.header().semantic_contract)
            .map_err(SdkError::analysis)?;
    }
    let spans = image.mapped_spans(req.scope.span_scope());
    let join = match index.as_mut() {
        Some(session) => Some(session.literal_join_index().map_err(SdkError::analysis)?),
        None => None,
    };
    let limit = match format {
        ReportFormat::Json => Some(req.limit.unwrap_or(DEFAULT_SEARCH_LIMIT)),
        ReportFormat::Text => req.limit,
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
    format: ReportFormat,
    mut out: &mut (impl Write + ?Sized),
) -> Result<()> {
    if format == ReportFormat::Json {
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
    format: ReportFormat,
    out: &mut (impl Write + ?Sized),
) -> Result<()> {
    let report = search_image_report(image, index, req, format)?;
    write_search_report(&report, format, out)
}

/// Fluent text search builder returned by [`Code::search_text`].
///
/// Wraps [`SearchRequest`] without duplicating configuration fields.
pub struct TextSearch<'a, T: Target, K: CodeState> {
    code: &'a Code<T, K>,
    req: SearchRequest,
}

impl<'a, T: Target, K: CodeState> TextSearch<'a, T, K> {
    pub(crate) fn new(code: &'a Code<T, K>, pattern: impl Into<String>) -> Self {
        Self {
            code,
            req: SearchRequest {
                mode: SearchMode::Text {
                    pattern: pattern.into(),
                    encoding: EncodingChoice::default(),
                    ignore_case: false,
                },
                scope: ScopeChoice::default(),
                referenced_only: false,
                limit: None,
                result_offset: 0,
            },
        }
    }

    /// Select the text encoding(s) to scan.
    pub fn encoding(mut self, encoding: EncodingChoice) -> Self {
        if let SearchMode::Text { encoding: slot, .. } = &mut self.req.mode {
            *slot = encoding;
        }
        self
    }

    /// Select exact or ASCII case-insensitive matching.
    pub fn case(mut self, sensitivity: CaseSensitivity) -> Self {
        if let SearchMode::Text { ignore_case, .. } = &mut self.req.mode {
            *ignore_case = sensitivity == CaseSensitivity::AsciiInsensitive;
        }
        self
    }

    /// Select whether to scan readonly spans or all initial mapped bytes.
    pub fn scope(mut self, scope: ScopeChoice) -> Self {
        self.req.scope = scope;
        self
    }

    /// Cap the number of returned literal hits.
    pub fn limit(mut self, limit: usize) -> Self {
        self.req.limit = Some(limit);
        self
    }

    /// Execute the text search against the owning image without an index.
    pub fn run(self) -> Result<SearchReport> {
        search_image_report(self.code.image(), None, self.req, ReportFormat::Text)
    }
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
        ReportFormat::Text,
    )
}
