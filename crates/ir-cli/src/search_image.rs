//! Image-backed literal, raw-byte, and ABI-aware pointer search with optional
//! single-pass interval/point correlation against an admitted index.
//!
//! Uses `AdmittedImage::mapped_spans` only (never `StaticDispatchView` or
//! `mapping().file_mappings()`). Raw matches are presentation-only candidates
//! and never upgrade call-graph or proof authority.
use std::{
    collections::BTreeSet,
    io::Write,
};

use ir_analysis::Pc;
use ir_eval::bytes::{
    self, DecodePolicy, TerminatorPolicy, TextEncoding,
};
use ir_image::{ImageSpan, SpanScope};
use ir_index::{
    LiteralJoinIndex, ReferencePoint, WorkspaceSession,
    display::write_address_json,
    pointer_word_format,
};
use serde::{Deserialize, Serialize};

use crate::image_bytes::{Image, Options as ImageOptions};

pub(crate) const DEFAULT_LIMIT: usize = 50;
pub(crate) const MAX_LITERAL_BYTES: usize = 512;
pub(crate) const MAX_SCAN_MATCHES: usize = 4096;
pub(crate) const MAX_WITNESSES_PER_HIT: usize = 5;
pub(crate) const MAX_STRIDED_POINT_CHECKS: usize = 1_000_000;

pub(crate) const USAGE: &str = "\
Find text, exact byte sequences or stored pointer values in a mapped guest image.
Usage: custom-ir search-image IMAGE (--text PATTERN | --bytes HEX | --pointer HEX)
       [--encoding all|utf8|utf16le|utf16be] [--ignore-case] [--scope readonly|initial]
       [--index FILE [--referenced]] [--limit N] [--result-offset N]
       [--base HEX] [--patch FILE] [--format text|json]
Example: custom-ir search-image --elf crates/ir-cli/tests/fixtures/link/host.elf --text libfill.so

Choose one IMAGE
  --elf PATH | --pe PATH   Load an x86-64 ELF64 or PE32+ image.
  --base HEX               Set a 4 KiB-aligned load address for position-independent ELF
                           (default 0x555555554000) or PE (default preferred base).
                           Moving PE requires DIR64 relocations.
  --real [PATH]            GBA ROM at 0x08000000 or a matched cartridge ELF/ROM directory.
                           Omit PATH for the configured checkout or use --real --checkout DIR.
  --n64 PATH               Search the normalized boot payload. Use --scope initial.

Choose one search
  --text PATTERN           Find substrings. Expand toward NUL or span boundaries, up to 512
                           bytes. Report one hit per literal start and encoding.
  --encoding NAME          Text only. Default all tries utf8, utf16le and utf16be, in order.
                           Aliases: utf-8, utf-16le, utf-16be. Each encoding must fit 512 bytes.
  --ignore-case            Ignore ASCII letter case in text. Default: exact case.
  --bytes HEX              Exact bytes, up to 512. Use pairs of hex digits, e.g. '00 ff 42'.
                           A leading 0x, spaces and underscores are optional.
  --pointer HEX            Find aligned pointer words in target byte order (8 bytes on x86-64,
                           4 on GBA or N64). GBA checks both values of the Thumb tag bit.
                           Candidates do not prove dispatch or add call graph edges.

Scope, evidence and output
  --scope readonly|initial Default readonly searches only runtime-immutable bytes. Use initial
                           to include writable image bytes and N64 boot RAM. Neither scope
                           includes synthetic import slots or reads live memory.
  --index FILE             Use a matching index to show recorded references or classify
                           pointer hits. At most 5 reference and 5 possible overlap examples
                           per literal. No recorded references does not prove absence.
  --referenced             With --index and --text or --bytes, require a recorded reference.
                           Possible strided overlaps alone do not count.
  --patch FILE             Apply a matching patch_set v1 JSON in memory. Patched results
                           omit index evidence and cannot use --referenced.
  --format text|json       Print text (default) or one JSON object.
  --limit N                Maximum hits to show (text: all scanned hits; JSON: 50 by default).
                           Use 0 for counts only. Scans keep at most 4096 hits; if capped,
                           the total is a lower bound and later hits cannot be paged in.
  --result-offset N        Skip N scanned hits before applying --limit (default 0).
  -h, --help               Show this help.";

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub(crate) enum EncodingChoice {
    #[default]
    All,
    Utf8,
    Utf16Le,
    Utf16Be,
}

impl EncodingChoice {
    pub(crate) fn parse(s: &str) -> Result<Self, String> {
        match s {
            "all" => Ok(Self::All),
            "utf8" | "utf-8" => Ok(Self::Utf8),
            "utf16le" | "utf-16le" => Ok(Self::Utf16Le),
            "utf16be" | "utf-16be" => Ok(Self::Utf16Be),
            other => Err(format!("invalid --encoding {other:?}; expected all, utf8, utf16le or utf16be")),
        }
    }

    fn encodings(self) -> &'static [TextEncoding] {
        match self {
            Self::All => &[TextEncoding::Utf8, TextEncoding::Utf16Le, TextEncoding::Utf16Be],
            Self::Utf8 => &[TextEncoding::Utf8],
            Self::Utf16Le => &[TextEncoding::Utf16Le],
            Self::Utf16Be => &[TextEncoding::Utf16Be],
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub(crate) enum ScopeChoice {
    #[default]
    Readonly,
    Initial,
}

impl ScopeChoice {
    pub(crate) fn parse(s: &str) -> Result<Self, String> {
        match s {
            "readonly" => Ok(Self::Readonly),
            "initial" => Ok(Self::Initial),
            other => Err(format!("invalid --scope {other:?}; use readonly for immutable bytes or initial to include writable bytes")),
        }
    }

    pub(crate) fn span_scope(self) -> SpanScope {
        match self {
            Self::Readonly => SpanScope::ConcreteReadonly,
            Self::Initial => SpanScope::InitialMapped,
        }
    }

    pub(crate) fn label(self) -> &'static str {
        match self {
            Self::Readonly => "concrete_readonly",
            Self::Initial => "initial_mapped",
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) enum SearchMode {
    Text { pattern: String, encoding: EncodingChoice, ignore_case: bool },
    Bytes { hex: String },
    Pointer { address: u64 },
}

#[derive(Clone, Debug)]
pub(crate) struct SearchRequest {
    pub(crate) mode: SearchMode,
    pub(crate) scope: ScopeChoice,
    pub(crate) referenced_only: bool,
    pub(crate) limit: Option<usize>,
    pub(crate) result_offset: usize,
}

#[derive(Clone, Debug, Serialize)]
pub(crate) struct LiteralHit {
    pub(crate) literal_start: u64,
    pub(crate) literal_end: u64,
    pub(crate) match_address: u64,
    pub(crate) match_offset: u64,
    pub(crate) byte_len: usize,
    pub(crate) encoding: &'static str,
    pub(crate) section: String,
    pub(crate) terminated: bool,
    pub(crate) truncated: bool,
    pub(crate) immutable: bool,
    pub(crate) initial_only: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) excluded_note: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) text: Option<String>,
    pub(crate) hex: String,
    pub(crate) reference_count: usize,
    #[serde(skip_serializing_if = "is_zero")]
    pub(crate) omitted_references: usize,
    pub(crate) reference_status: &'static str,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub(crate) references: Vec<ReferencePoint>,
    #[serde(skip_serializing_if = "is_zero")]
    pub(crate) possible_overlap_count: usize,
    #[serde(skip_serializing_if = "is_zero")]
    pub(crate) omitted_possible_overlaps: usize,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub(crate) possible_overlaps: Vec<ReferencePoint>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub(crate) overlap_check_incomplete: bool,
}

#[derive(Clone, Debug, Serialize)]
pub(crate) struct PointerMatch {
    pub(crate) address: u64,
    pub(crate) target: u64,
    pub(crate) word_bits: u16,
    pub(crate) big_endian: bool,
    pub(crate) encoded_word: u64,
    pub(crate) section: String,
    pub(crate) immutable: bool,
    pub(crate) initial_only: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) excluded_note: Option<&'static str>,
    pub(crate) classification: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) candidate_context: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) table_base: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) slot_index: Option<u16>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub(crate) slot_candidates: Vec<ir_index::SlotCandidate>,
}

#[derive(Serialize)]
struct SearchReport {
    query: &'static str,
    mode: &'static str,
    scope: &'static str,
    scope_note: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    index_bound: Option<bool>,
    total_matches: usize,
    result_offset: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    limit: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    next_offset: Option<usize>,
    omitted_matches: usize,
    truncated_presentation: bool,
    scan_capped: bool,
    #[serde(skip_serializing_if = "is_zero")]
    truncated_reference_functions: usize,
    #[serde(skip_serializing_if = "is_zero")]
    call_args_truncated_functions: usize,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    literals: Vec<LiteralHit>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pointers: Vec<PointerMatch>,
}

/// Lightweight match coordinate retained during scanning before pagination.
struct RawLitHit {
    span_idx: usize,
    lit_start: usize,
    lit_end: usize,
    match_pos: usize,
    enc: Option<TextEncoding>,
    terminated: bool,
    truncated: bool,
}

/// Lightweight pointer candidate coordinate retained during scanning before pagination.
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
        .map(|ch| if bytes::is_safe_printable(ch) { ch } else { '\u{fffd}' })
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
    Some(match enc {
        TextEncoding::Utf16Le => u16::from_le_bytes(pair),
        TextEncoding::Utf16Be => u16::from_be_bytes(pair),
        TextEncoding::Utf8 => unreachable!(),
    })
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
            let fold = |cu: u16| if cu < 0x80 { u16::from((cu as u8).to_ascii_lowercase()) } else { cu };
            hay.as_chunks::<2>().0.iter().copied()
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

fn clamp_utf8_boundaries(bytes: &[u8], mut start: usize, mut end: usize, match_off: usize, match_end: usize) -> (usize, usize) {
    while start < match_off && (bytes.get(start).is_some_and(|b| b & 0b1100_0000 == 0b1000_0000)) {
        start += 1;
    }
    while end > match_end && (bytes.get(end).is_some_and(|b| b & 0b1100_0000 == 0b1000_0000)) {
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

/// Compute expanded NUL-bounded coordinates strictly capped at `MAX_LITERAL_BYTES`.
/// Never drops the matched needle (`needle_len <= MAX_LITERAL_BYTES` enforced by caller).
fn expand_text_bounds(span: &ImageSpan<'_>, match_off: usize, needle_len: usize, enc: TextEncoding) -> (usize, usize, bool, bool) {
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
                (start, end) = clamp_utf16_boundaries(span.bytes, enc, start, end, match_off, match_end);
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
) -> Result<(Vec<RawLitHit>, bool), String> {
    if pattern.is_empty() {
        return Ok((Vec::new(), false));
    }
    if pattern.contains('\0') {
        return Err("--text pattern cannot contain NUL characters; use --bytes instead".into());
    }
    let mut encoded = Vec::new();
    for &enc in choice.encodings() {
        let needle = encode_pattern(pattern, enc);
        if needle.len() > MAX_LITERAL_BYTES {
            return Err(format!(
                "encoded {} pattern is {} bytes, exceeding the {MAX_LITERAL_BYTES}-byte limit",
                enc.as_str(),
                needle.len()
            ));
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
            if span.bytes.len() < needle.len() { continue; }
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
                    if referenced_only && join.is_some_and(|dir| !dir.has_material_reference(start_va, end_va)) {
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
                // Step by 1 byte so unaligned UTF-16 literals and spans starting at odd VAs are found.
                pos += 1;
            }
            if scan_capped { break; }
        }
        if scan_capped { break; }
    }
    hits.sort_by_key(|h| (spans[h.span_idx].start.saturating_add(h.lit_start as u64), h.enc.map_or("bytes", TextEncoding::as_str)));
    Ok((hits, scan_capped))
}

fn scan_bytes(
    spans: &[ImageSpan<'_>],
    needle: &[u8],
    referenced_only: bool,
    join: Option<&LiteralJoinIndex>,
) -> Result<(Vec<RawLitHit>, bool), String> {
    if needle.len() > MAX_LITERAL_BYTES {
        return Err(format!(
            "byte pattern is {} bytes, exceeding the {MAX_LITERAL_BYTES}-byte limit",
            needle.len()
        ));
    }
    let mut hits = Vec::new();
    let mut scan_capped = false;
    for (span_idx, span) in spans.iter().enumerate() {
        if span.bytes.len() < needle.len() { continue; }
        for (pos, window) in span.bytes.windows(needle.len()).enumerate() {
            if window != needle { continue; }
            let start_va = span.start.saturating_add(pos as u64);
            let end_va = start_va.saturating_add(needle.len() as u64);
            if referenced_only && join.is_some_and(|dir| !dir.has_material_reference(start_va, end_va)) {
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
        if scan_capped { break; }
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
    let (references, reference_count, omitted_references, possible_overlaps, possible_overlap_count, omitted_possible_overlaps, overlap_check_incomplete, reference_status) = match join {
        None => (Vec::new(), 0, 0, Vec::new(), 0, 0, false, "no index bound"),
        Some(dir) => {
            let (refs, total_refs) = dir.material_references(start_va, end_va, MAX_WITNESSES_PER_HIT);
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
            (refs, total_refs, omitted_refs, overlaps, total_overlaps, omitted_overlaps, incomplete, status)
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

fn canonical_pointer_target(image: &Image, target: u64) -> Option<u64> {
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

fn pointer_patterns(image: &Image, target: u64) -> PointerPatterns {
    let abi = image.abi();
    let (word_bits, big_endian) = pointer_word_format(abi);
    let Some(canonical) = canonical_pointer_target(image, target) else {
        return PointerPatterns { word_bits, big_endian, canonical: None, words: Vec::new() };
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
    PointerPatterns { word_bits, big_endian, canonical: Some(canonical), words }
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
    image: &Image,
    spans: &[ImageSpan<'_>],
    target: u64,
    exact_aapcs_pc: Option<Pc>,
) -> (u16, bool, Option<u64>, Vec<RawPtrHit>, bool) {
    let abi_name = image.abi().name;
    let PointerPatterns { word_bits, big_endian, canonical, words: wanted } = pointer_patterns(image, target);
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
                (4, false) => u64::from(u32::from_le_bytes(raw.try_into().expect("4 bytes"))),
                (4, true) => u64::from(u32::from_be_bytes(raw.try_into().expect("4 bytes"))),
                (8, false) => u64::from_le_bytes(raw.try_into().expect("8 bytes")),
                (8, true) => u64::from_be_bytes(raw.try_into().expect("8 bytes")),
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
        if scan_capped { break; }
    }
    (word_bits, big_endian, canonical, out, scan_capped)
}

fn materialize_pointer(
    raw: RawPtrHit,
    spans: &[ImageSpan<'_>],
    image: &Image,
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

/// Build an `ImageWordProbe` over concrete runtime-immutable mapped spans only.
/// Executable code membership covers `InitialMapped` spans flagged `executable`
/// (with ABI pointer-word decoding for O32 sign extension and ARM/Thumb bit 0).
pub(crate) fn with_image_word_probe<R>(
    image: &Image,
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
        let span = readonly.iter().find(|s| addr >= s.start && addr.checked_add(step as u64).is_some_and(|e| e <= s.end))?;
        let off = (addr - span.start) as usize;
        let raw = &span.bytes[off..off + step];
        let word = match (step, big_endian) {
            (4, false) => u64::from(u32::from_le_bytes(raw.try_into().expect("4 bytes"))),
            (4, true) => u64::from(u32::from_be_bytes(raw.try_into().expect("4 bytes"))),
            (8, false) => u64::from_le_bytes(raw.try_into().expect("8 bytes")),
            (8, true) => u64::from_be_bytes(raw.try_into().expect("8 bytes")),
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
            ir_image::ImageBytes::Pe(pe) => pe.code_end(pc).is_some() && in_exec(),
            ir_image::ImageBytes::Elf(elf) => elf.code_end(pc).is_some() && in_exec(),
            ir_image::ImageBytes::Gba { .. } => image
                .executable()
                .ranges()
                .iter()
                .any(|r| r.context == ctx.0 && pc >= r.start && pc < r.end),
            ir_image::ImageBytes::N64(_) => in_exec(),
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
/// Requires exact canonical `target_addr` (never reinterprets raw archive coordinates) and
/// preserves resolved `target_pc` context on multi-context targets (e.g., ARM vs Thumb).
/// Never merged into call edges, retained memberships, or corroborated placements.
/// Returns `(matches, omitted_within_scan, scan_capped, scope_label)`.
pub(crate) fn pointer_matches_for_xref(
    image: &Image,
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
    // Refuse to reinterpret an explicitly non-canonical archive coordinate (e.g. raw O32 0x80004208).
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

/// Append a clearly separated `image_pointer_matches` lane to a single `--xrefs` result
/// when a matching image is bound. Uses the structurally resolved `(target_addr, target_pc)`.
/// Shared by CLI and MCP for byte-identical parity.
#[allow(clippy::too_many_arguments)]
pub(crate) fn append_xref_pointers(
    image: &Image,
    join: Option<&LiteralJoinIndex>,
    target_addr: u64,
    target_pc: Option<Pc>,
    raw_output: Vec<u8>,
    json: bool,
    limit: usize,
    mut out: &mut (impl Write + ?Sized),
) -> Result<(), String> {
    let (matches, omitted, scan_capped, scope) =
        pointer_matches_for_xref(image, join, target_addr, target_pc, limit);
    if json {
        let mut doc: serde_json::Value = serde_json::from_slice(&raw_output)
            .map_err(|e| format!("failed to parse xrefs JSON for pointer enrichment: {e}"))?;
        if !matches.is_empty() || omitted != 0 || scan_capped {
            doc["image_pointer_scope"] = serde_json::json!(scope);
            doc["image_pointer_matches"] = serde_json::to_value(&matches).map_err(|e| e.to_string())?;
            if omitted != 0 {
                doc["omitted_image_pointer_matches"] = serde_json::json!(omitted);
            }
            if scan_capped {
                doc["image_pointer_scan_capped"] = serde_json::json!(true);
            }
        }
        write_address_json(&mut out, &doc).map_err(|e| e.to_string())?;
        return writeln!(out).map_err(|e| e.to_string());
    }
    out.write_all(&raw_output).map_err(|e| e.to_string())?;
    if !matches.is_empty() || omitted != 0 || scan_capped {
        writeln!(out, "Raw image pointer candidates (scope={scope}; NOT added to call graph; not proof of dispatch):")
            .map_err(|e| e.to_string())?;
        for p in &matches {
            write!(out, "  {:#x} (word={:#x}, {}b {}, section={:?}, class={}",
                p.address, p.encoded_word, p.word_bits,
                if p.big_endian { "be" } else { "le" }, p.section, p.classification)
                .map_err(|e| e.to_string())?;
            if p.initial_only { write!(out, ", initial-only").map_err(|e| e.to_string())?; }
            if let Some(ctx) = p.candidate_context { write!(out, ", ctx={ctx}").map_err(|e| e.to_string())?; }
            if let Some(tbl) = p.table_base {
                write!(out, ", table={tbl:#x}").map_err(|e| e.to_string())?;
                if let Some(idx) = p.slot_index { write!(out, " slot[{idx}]").map_err(|e| e.to_string())?; }
            }
            writeln!(out, ")").map_err(|e| e.to_string())?;
        }
        if omitted != 0 || scan_capped {
            if scan_capped {
                writeln!(
                    out,
                    "  ... plus at least {omitted} raw image pointer candidate(s) (scan capped at {MAX_SCAN_MATCHES}; use `search-image --pointer {target_addr:#x}`)"
                )
                .map_err(|e| e.to_string())?;
            } else {
                writeln!(out, "  ... plus {omitted} raw image pointer candidate(s) (use `search-image --pointer {target_addr:#x}`)")
                    .map_err(|e| e.to_string())?;
            }
        }
    }
    Ok(())
}

pub(crate) fn search_bound(
    image: &Image,
    mut index: Option<&mut WorkspaceSession>,
    req: SearchRequest,
    json: bool,
    mut out: &mut (impl Write + ?Sized),
) -> Result<(), String> {
    if req.referenced_only && matches!(req.mode, SearchMode::Pointer { .. }) {
        return Err("--referenced is only supported with --text or --bytes".into());
    }
    if req.referenced_only && index.is_none() {
        return Err("--referenced requires a matching index; supply --index FILE or omit --referenced to show all hits".into());
    }
    let spans = image.mapped_spans(req.scope.span_scope());
    let join = match index.as_mut() {
        Some(session) => Some(session.literal_join_index()?),
        None => None,
    };
    let limit = if json { Some(req.limit.unwrap_or(DEFAULT_LIMIT)) } else { req.limit };
    let mut strided_budget = MAX_STRIDED_POINT_CHECKS;
    let (mode_name, total_matches, omitted_matches, next_offset, scan_capped, truncated_presentation, literals, pointers) = match &req.mode {
        SearchMode::Text { pattern, encoding, ignore_case } => {
            let (mut raws, capped) = scan_text(&spans, pattern, *encoding, *ignore_case, req.referenced_only, join.as_ref())?;
            let total = raws.len();
            if req.result_offset >= total {
                raws.clear();
            } else {
                raws = raws.split_off(req.result_offset);
                if let Some(cap) = limit { raws.truncate(cap); }
            }
            let shown = raws.len();
            let end = req.result_offset.saturating_add(shown);
            let next = (limit != Some(0) && end < total).then_some(end);
            let lits: Vec<LiteralHit> = raws
                .into_iter()
                .map(|r| materialize_literal(r, &spans, join.as_ref(), &mut strided_budget))
                .collect();
            let nested_trunc = lits.iter().any(|h| h.omitted_references != 0 || h.omitted_possible_overlaps != 0 || h.overlap_check_incomplete);
            ("text", total, total.saturating_sub(shown), next, capped, end < total || capped || nested_trunc, lits, Vec::new())
        }
        SearchMode::Bytes { hex } => {
            let needle = bytes::decode_hex_bytes(hex)?;
            let (mut raws, capped) = scan_bytes(&spans, &needle, req.referenced_only, join.as_ref())?;
            let total = raws.len();
            if req.result_offset >= total {
                raws.clear();
            } else {
                raws = raws.split_off(req.result_offset);
                if let Some(cap) = limit { raws.truncate(cap); }
            }
            let shown = raws.len();
            let end = req.result_offset.saturating_add(shown);
            let next = (limit != Some(0) && end < total).then_some(end);
            let lits: Vec<LiteralHit> = raws
                .into_iter()
                .map(|r| materialize_literal(r, &spans, join.as_ref(), &mut strided_budget))
                .collect();
            let nested_trunc = lits.iter().any(|h| h.omitted_references != 0 || h.omitted_possible_overlaps != 0 || h.overlap_check_incomplete);
            ("bytes", total, total.saturating_sub(shown), next, capped, end < total || capped || nested_trunc, lits, Vec::new())
        }
        SearchMode::Pointer { address } => {
            let (word_bits, big_endian, canonical, mut raws, capped) =
                scan_pointers_raw(image, &spans, *address, None);
            let total = raws.len();
            if req.result_offset >= total {
                raws.clear();
            } else {
                raws = raws.split_off(req.result_offset);
                if let Some(cap) = limit { raws.truncate(cap); }
            }
            let shown = raws.len();
            let end = req.result_offset.saturating_add(shown);
            let next = (limit != Some(0) && end < total).then_some(end);
            let mut ptrs = match canonical {
                Some(canon) => raws
                    .into_iter()
                    .map(|r| materialize_pointer(r, &spans, image, word_bits, big_endian, canon, join.as_ref()))
                    .collect(),
                None => Vec::new(),
            };
            if let Some(session) = index.as_mut() {
                let addrs: Vec<u64> = ptrs.iter().map(|p| p.address).collect();
                let batches = with_image_word_probe(image, |probe| {
                    session.reverse_slot_candidates_batch(&addrs, Some(probe))
                })?;
                for (p, cands) in ptrs.iter_mut().zip(batches) {
                    p.slot_candidates = cands;
                }
            }
            ("pointer", total, total.saturating_sub(shown), next, capped, end < total || capped, Vec::new(), ptrs)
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
    let report = SearchReport {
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
    };
    if json {
        write_address_json(&mut out, &report).map_err(|e| e.to_string())?;
        return writeln!(out).map_err(|e| e.to_string());
    }
    if scan_capped {
        writeln!(out, "Image search ({mode_name}, scope={}): at least {total_matches} match(es) (scan capped at {MAX_SCAN_MATCHES})", report.scope)
            .map_err(|e| e.to_string())?;
    } else {
        writeln!(out, "Image search ({mode_name}, scope={}): {total_matches} match(es)", report.scope)
            .map_err(|e| e.to_string())?;
    }
    writeln!(out, "  Note: {scope_note}").map_err(|e| e.to_string())?;
    let format_ref = |r: &ReferencePoint| -> String {
        let mut line = format!(
            "{}@{} {}",
            bytes::escape_safe_text(&r.owner_name),
            r.owner,
            r.kind
        );
        if let Some(geo) = r.geometry {
            line.push_str(&format!(" [{geo}"));
            if let Some(s) = r.stride { line.push_str(&format!(" stride={s}")); }
            if let Some((lo, hi)) = r.bounds { line.push_str(&format!(" index={lo}..={hi}")); }
            line.push(']');
        }
        if r.places != 0 { line.push_str(&format!(" [may-touch: one of {}]", r.places)); }
        if r.guarded { line.push_str(" [guarded-effects]"); }
        line.push_str(&format!(
            " at {} ({:#x})",
            r.source.map_or_else(|| "no_pc".to_owned(), |pc| pc.to_string()),
            r.address
        ));
        line
    };
    for lit in &report.literals {
        let mut flags = Vec::new();
        if lit.initial_only { flags.push("initial-only"); }
        if lit.terminated { flags.push("nul-terminated"); }
        if lit.truncated { flags.push("truncated"); }
        if lit.text.is_none() && lit.encoding != "bytes" { flags.push("non-printable/invalid"); }
        write!(out, "  {:#x}..{:#x} ({}, {}B, section={:?}", lit.literal_start, lit.literal_end, lit.encoding, lit.byte_len, lit.section)
            .map_err(|e| e.to_string())?;
        if !flags.is_empty() {
            write!(out, ", {}", flags.join(", ")).map_err(|e| e.to_string())?;
        }
        writeln!(out, ")").map_err(|e| e.to_string())?;
        if lit.match_offset != 0 {
            writeln!(out, "    match at {:#x} (+{:#x} inside literal)", lit.match_address, lit.match_offset)
                .map_err(|e| e.to_string())?;
        }
        if let Some(text) = &lit.text {
            writeln!(out, "    text: {text:?}").map_err(|e| e.to_string())?;
        } else {
            writeln!(out, "    hex: {}", lit.hex).map_err(|e| e.to_string())?;
        }
        if join.is_some() {
            writeln!(out, "    references: {} ({})", lit.reference_count, lit.reference_status)
                .map_err(|e| e.to_string())?;
            for r in &lit.references {
                writeln!(out, "      {}", format_ref(r)).map_err(|e| e.to_string())?;
            }
            if lit.omitted_references != 0 {
                writeln!(out, "      ... plus {} more recorded reference(s)", lit.omitted_references)
                    .map_err(|e| e.to_string())?;
            }
            if lit.possible_overlap_count != 0 {
                writeln!(out, "    possible strided overlaps (NOT counted as recorded references): {}", lit.possible_overlap_count)
                    .map_err(|e| e.to_string())?;
                for r in &lit.possible_overlaps {
                    writeln!(out, "      {}", format_ref(r)).map_err(|e| e.to_string())?;
                }
                if lit.omitted_possible_overlaps != 0 {
                    writeln!(out, "      ... plus {} more possible strided overlap(s)", lit.omitted_possible_overlaps)
                        .map_err(|e| e.to_string())?;
                }
            }
            if lit.overlap_check_incomplete {
                writeln!(out, "    note: strided overlap check incomplete for this span")
                    .map_err(|e| e.to_string())?;
            }
        }
    }
    for p in &report.pointers {
        write!(out, "  {:#x} -> {:#x} (word={:#x}, {}b {}, section={:?}, class={}",
            p.address, p.target, p.encoded_word, p.word_bits,
            if p.big_endian { "be" } else { "le" }, p.section, p.classification)
            .map_err(|e| e.to_string())?;
        if p.initial_only { write!(out, ", initial-only").map_err(|e| e.to_string())?; }
        if let Some(ctx) = p.candidate_context { write!(out, ", ctx={ctx}").map_err(|e| e.to_string())?; }
        if let Some(tbl) = p.table_base {
            write!(out, ", table={tbl:#x}").map_err(|e| e.to_string())?;
            if let Some(idx) = p.slot_index { write!(out, " slot[{idx}]").map_err(|e| e.to_string())?; }
        }
        writeln!(out, ")").map_err(|e| e.to_string())?;
        for cand in &p.slot_candidates {
            writeln!(out, "    [tier {}] {}", cand.tier, cand.label).map_err(|e| e.to_string())?;
        }
    }
    if omitted_matches != 0 {
        writeln!(out, "  ... {omitted_matches} match(es) omitted within scanned window (adjust --limit / --result-offset)")
            .map_err(|e| e.to_string())?;
    }
    if scan_capped {
        writeln!(out, "  ... scan stopped at {MAX_SCAN_MATCHES} matches; later candidates were not scanned (narrow pattern or scope)")
            .map_err(|e| e.to_string())?;
    }
    if report.truncated_reference_functions != 0 || report.call_args_truncated_functions != 0 {
        writeln!(out, "  Incomplete reference evidence: {} data-ref truncated, {} call-args truncated function(s).",
            report.truncated_reference_functions, report.call_args_truncated_functions)
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}

pub(crate) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let mut args = args.into_iter().peekable();
    let mut image_opts = ImageOptions::default();
    let mut index_path: Option<String> = None;
    let mut patch_path: Option<std::path::PathBuf> = None;
    let mut text: Option<String> = None;
    let mut hex: Option<String> = None;
    let mut pointer: Option<String> = None;
    let mut encoding: Option<EncodingChoice> = None;
    let mut ignore_case = false;
    let mut scope: Option<ScopeChoice> = None;
    let mut referenced_only = false;
    let mut limit: Option<usize> = None;
    let mut result_offset: Option<usize> = None;
    let mut json: Option<bool> = None;
    while let Some(arg) = args.next() {
        if image_opts.take(&arg, &mut args)? { continue; }
        match arg.as_str() {
            "--index" => {
                let v = args.next().ok_or("--index requires a path")?;
                if index_path.replace(v).is_some() { return Err("repeated --index".into()); }
            }
            "--patch" => {
                let v = args.next().ok_or("--patch requires a path")?;
                if patch_path.replace(std::path::PathBuf::from(v)).is_some() { return Err("repeated --patch".into()); }
            }
            "--text" => {
                let v = args.next().ok_or("--text requires a pattern")?;
                if text.replace(v).is_some() { return Err("repeated --text".into()); }
            }
            "--bytes" => {
                let v = args.next().ok_or("--bytes requires a hex byte pattern")?;
                if hex.replace(v).is_some() { return Err("repeated --bytes".into()); }
            }
            "--pointer" => {
                let v = args.next().ok_or("--pointer requires a hex address")?;
                if pointer.replace(v).is_some() { return Err("repeated --pointer".into()); }
            }
            "--encoding" => {
                let v = args.next().ok_or("--encoding requires all, utf8, utf16le, or utf16be")?;
                if encoding.replace(EncodingChoice::parse(&v)?).is_some() { return Err("repeated --encoding".into()); }
            }
            "--ignore-case" => {
                if std::mem::replace(&mut ignore_case, true) { return Err("repeated --ignore-case".into()); }
            }
            "--scope" => {
                let v = args.next().ok_or("--scope requires readonly or initial")?;
                if scope.replace(ScopeChoice::parse(&v)?).is_some() { return Err("repeated --scope".into()); }
            }
            "--referenced" => {
                if std::mem::replace(&mut referenced_only, true) { return Err("repeated --referenced".into()); }
            }
            "--limit" => {
                let v = args.next().ok_or("--limit requires a decimal count")?;
                let parsed = v.parse::<usize>().map_err(|_| "--limit expects a nonnegative decimal count")?;
                if limit.replace(parsed).is_some() { return Err("repeated --limit".into()); }
            }
            "--result-offset" => {
                let v = args.next().ok_or("--result-offset requires a decimal offset")?;
                let parsed = v.parse::<usize>().map_err(|_| "--result-offset expects a nonnegative decimal offset")?;
                if result_offset.replace(parsed).is_some() { return Err("repeated --result-offset".into()); }
            }
            "--format" => {
                let parsed = match args.next().as_deref() {
                    Some("json") => true,
                    Some("text") => false,
                    _ => return Err("--format requires text or json".into()),
                };
                if json.replace(parsed).is_some() { return Err("repeated --format".into()); }
            }
            other => return Err(format!("unknown option {other}")),
        }
    }
    let base_image = image_opts.load()?.ok_or("search-image requires --pe, --elf, --n64, or --real")?;
    let (image, patch_meta) = match patch_path.as_deref() {
        Some(path) => {
            let (patched, meta) = crate::patch::apply_to_image(base_image, path)?;
            (patched, Some(meta))
        }
        None => (base_image, None),
    };
    let mode = match (text, hex, pointer) {
        (Some(pattern), None, None) => SearchMode::Text {
            pattern,
            encoding: encoding.unwrap_or_default(),
            ignore_case,
        },
        (None, Some(hex), None) => {
            if encoding.is_some() || ignore_case {
                return Err("--encoding and --ignore-case require --text".into());
            }
            SearchMode::Bytes { hex }
        }
        (None, None, Some(addr)) => {
            if encoding.is_some() || ignore_case {
                return Err("--encoding and --ignore-case require --text".into());
            }
            if referenced_only {
                return Err("--referenced is only supported with --text or --bytes".into());
            }
            let parsed = crate::image_bytes::parse_address(&addr)
                .ok_or_else(|| format!("invalid pointer address {addr:?}; --pointer expects a hexadecimal guest address, not a file offset or context selector"))?;
            SearchMode::Pointer { address: parsed }
        }
        (None, None, None) => return Err("search-image requires one of --text PATTERN, --bytes HEX or --pointer HEX".into()),
        _ => return Err("--text, --bytes, and --pointer are mutually exclusive".into()),
    };
    let mut session = if let Some(meta) = patch_meta.as_ref().filter(|m| m.is_patched()) {
        if referenced_only {
            return Err(meta.unavailable_note("base"));
        }
        None
    } else if let Some(path) = index_path.as_deref() {
        let s = WorkspaceSession::open(path)?;
        ir_workbench::workspace::Identity::image(&image).check_index(&s.header().semantic_contract)?;
        Some(s)
    } else {
        None
    };
    let req = SearchRequest {
        mode,
        scope: scope.unwrap_or_default(),
        referenced_only,
        limit,
        result_offset: result_offset.unwrap_or(0),
    };
    let as_json = json.unwrap_or(false);
    let mut buf = Vec::new();
    search_bound(&image, session.as_mut(), req, as_json, &mut buf)?;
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
