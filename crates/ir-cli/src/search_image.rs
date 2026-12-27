//! Image-backed literal, raw-byte, and ABI-aware pointer search CLI wrapper.
//!
//! Core scanning, pointer classification, and correlation live in [`ir_sdk::inspect`].
use std::io::Write;

use ir_analysis::Pc;
use ir_index::{LiteralJoinIndex, WorkspaceSession};

use crate::image_bytes::{Image, Options as ImageOptions};

pub(crate) use ir_sdk::inspect::{
    EncodingChoice, ScopeChoice, SearchMode, SearchRequest,
};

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

pub(crate) fn with_image_word_probe<R>(
    image: &Image,
    f: impl FnOnce(&ir_index::ImageWordProbe<'_>) -> R,
) -> R {
    ir_sdk::inspect::with_image_word_probe(image, f)
}

/// Append a clearly separated `image_pointer_matches` lane to a single `--xrefs` result
/// when a matching image is bound. Rendered-JSON reparsing stays in `ir-cli`, not `ir-sdk`.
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
        ir_sdk::inspect::pointer_matches_for_xref(image, join, target_addr, target_pc, limit);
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
        ir_index::display::write_address_json(&mut out, &doc).map_err(|e| e.to_string())?;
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
                    "  ... plus at least {omitted} raw image pointer candidate(s) (scan capped at {}; use `search-image --pointer {target_addr:#x}`)",
                    ir_sdk::inspect::MAX_SCAN_MATCHES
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
    index: Option<&mut WorkspaceSession>,
    req: SearchRequest,
    json: bool,
    out: &mut (impl Write + ?Sized),
) -> Result<(), String> {
    let format = if json {
        ir_sdk::ReportFormat::Json
    } else {
        ir_sdk::ReportFormat::Text
    };
    ir_sdk::inspect::search_bound(image, index, req, format, out).map_err(|e| e.to_string())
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
                if encoding.replace(EncodingChoice::parse(&v).map_err(|e| e.to_string())?).is_some() {
                    return Err("repeated --encoding".into());
                }
            }
            "--ignore-case" => {
                if std::mem::replace(&mut ignore_case, true) { return Err("repeated --ignore-case".into()); }
            }
            "--scope" => {
                let v = args.next().ok_or("--scope requires readonly or initial")?;
                if scope.replace(ScopeChoice::parse(&v).map_err(|e| e.to_string())?).is_some() {
                    return Err("repeated --scope".into());
                }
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
