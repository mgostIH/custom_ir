use std::io::{BufRead, Write};

use ir_index::{WorkspaceSession, driver::IndexOptions};
use ir_workbench::workspace::{Capabilities, Capability, Identity, OpenOptions, Package, WorkspaceGeneration};

use crate::inspect::indexed_hardware;
use crate::image_bytes::{Image, Options as ImageOptions};

use crate::overlay::Options as OverlayOptions;

pub(crate) fn run(args: Vec<String>, mut input: impl BufRead, out: &mut impl Write) -> Result<(), String> {
    let mut args = args.into_iter().peekable();
    let source = if args.peek().is_some_and(|s| s == "--index") {
        let _ = args.next();
        args.next().filter(|path| !path.is_empty() && !path.starts_with("--"))
            .ok_or("--index requires an index path")?
    } else {
        args.next().filter(|path| !path.starts_with('-'))
            .ok_or("usage: custom-ir query INDEX QUERY... (see custom-ir help query)")?
    };
    let (mut cache, mut output, mut batch) = (None, None, false);
    let (mut keep_going, mut batch_format) = (false, None);
    let mut unmodeled = false;
    let mut image = ImageOptions::default();
    let mut overlay = OverlayOptions::default();
    let mut project = None;
    let mut trace_path = None;
    let mut trace_base = None;
    let mut snapshot = None;
    let mut local_displacements = false;
    let mut local_functions = Vec::new();
    let mut flags = Vec::new();
    while let Some(arg) = args.next() {
        if image.take(&arg, &mut args)? { continue; }
        if overlay.take(&arg, &mut args)? { continue; }
        match arg.as_str() {
            "--unmodeled" => {
                if std::mem::replace(&mut unmodeled, true) { return Err("repeated --unmodeled".into()); }
            }
            "--include-local-displacements" => {
                if std::mem::replace(&mut local_displacements, true) {
                    return Err("repeated --include-local-displacements".into());
                }
            }
            "--literals" => {
                // Consume the literal pattern verbatim before matching workspace flags (e.g. --literals "--batch").
                flags.push(arg);
                if let Some(pat) = args.next() {
                    flags.push(pat);
                }
            }
            "--trace" | "--trace-base" | "--snapshot" => {
                let slot = match arg.as_str() { "--trace" => &mut trace_path, "--snapshot" => &mut snapshot, _ => &mut trace_base };
                if slot.replace(crate::overlay::argument(&arg, &mut args)?).is_some() {
                    return Err(format!("repeated {arg}"));
                }
            }
            "--batch" => {
                if std::mem::replace(&mut batch, true) { return Err("repeated --batch".into()); }
            }
            "--keep-going" => {
                if std::mem::replace(&mut keep_going, true) { return Err("repeated --keep-going".into()); }
            }
            "--batch-format" => {
                let jsonl = match args.next().as_deref() {
                    Some("text") => false,
                    Some("jsonl") => true,
                    _ => return Err("--batch-format requires text or jsonl".into()),
                };
                if batch_format.replace(jsonl).is_some() { return Err("repeated --batch-format".into()); }
            }
            "--project" => {
                if project.replace(crate::overlay::argument(&arg, &mut args)?).is_some() {
                    return Err("repeated --project".into());
                }
            }
            "--cache" | "--cached-query" | "--write-query-cache" => {
                let slot = if arg == "--write-query-cache" { &mut output } else { &mut cache };
                let path = args.next().filter(|value| !value.starts_with("--"))
                    .ok_or_else(|| format!("{arg} requires a path"))?;
                if slot.replace(path).is_some() { return Err(format!("repeated {arg}")); }
            }
            _ => flags.push(arg),
        }
    }
    if unmodeled {
        if batch || keep_going || batch_format.is_some() || local_displacements || image.is_set()
            || output.is_some() || trace_path.is_some() || trace_base.is_some()
            || snapshot.is_some() || project.is_some() || overlay.path.is_some() || overlay.allow_mismatch
        {
            return Err("--unmodeled lists local instruction gaps only; use it alone with optional --format text|json and --cache FILE".into());
        }
        let mut json = false;
        let mut it = flags.into_iter();
        while let Some(flag) = it.next() {
            match flag.as_str() {
                "--format" => match it.next().as_deref() {
                    Some("json") => json = true,
                    Some("text") => json = false,
                    _ => return Err("--format expects text or json".into()),
                },
                other => return Err(format!("unexpected option {other:?} with --unmodeled")),
            }
        }
        let mut session = open(&source, cache.as_deref())?;
        let index = session.report_snapshot()?;
        let mut rows: Vec<_> = index
            .functions
            .iter()
            .filter(|f| f.local().unmodeled_here)
            .collect();
        rows.sort_unstable_by_key(|f| (f.entry.1, f.entry.0));
        if json {
            let items: Vec<_> = rows
                .iter()
                .map(|f| {
                    serde_json::json!({
                        "entry": f.entry.to_string(),
                        "name": f.name,
                        "unmodeled_here": true,
                        "blocks": f.blocks,
                        "ops": f.ops,
                    })
                })
                .collect();
            let doc = serde_json::json!({"count": items.len(), "functions": items});
            serde_json::to_writer(&mut *out, &doc).map_err(|e| e.to_string())?;
            return writeln!(out).map_err(|e| e.to_string());
        }
        writeln!(out, "Functions with unmodeled instructions ({}):", rows.len()).map_err(|e| e.to_string())?;
        for f in rows {
            writeln!(out, "  {} {} (blocks={}, ops={})", f.entry, f.name, f.blocks, f.ops).map_err(|e| e.to_string())?;
        }
        return Ok(());
    }
    if local_displacements {
        if batch {
            return Err("--include-local-displacements cannot be combined with --batch".into());
        }
        if !image.is_set() {
            return Err("--include-local-displacements requires a matching executable: --pe FILE or --elf FILE".into());
        }
        if !flags.iter().any(|f| f == "--field-search") {
            return Err("--include-local-displacements requires --field-search".into());
        }
        let mut stripped = Vec::with_capacity(flags.len());
        let mut iter = flags.into_iter();
        while let Some(f) = iter.next() {
            if f == "--function" {
                let target = iter.next().ok_or("--function requires a target")?;
                local_functions.push(target);
            } else {
                stripped.push(f);
            }
        }
        if local_functions.is_empty() || local_functions.len() > 8 {
            return Err("--include-local-displacements requires 1 to 8 functions; repeat --function TARGET for each one".into());
        }
        flags = stripped;
    }
    let has_literal_flags = |list: &[String]| {
        list.iter().any(|f| matches!(f.as_str(), "--literals" | "--encoding" | "--scope" | "--ignore-case" | "--referenced"))
    };
    let literals_mode = if has_literal_flags(&flags) {
        if batch || !image.is_set() {
            return Err("--literals requires a matching image (--pe FILE, --elf FILE, --real [PATH] or --n64 ROM). With --batch, put the image on the command line and --literals PATTERN on stdin".into());
        }
        if overlay.path.is_some() || overlay.allow_mismatch || project.is_some()
            || trace_path.is_some() || trace_base.is_some() || snapshot.is_some()
            || output.is_some() || keep_going || batch_format.is_some()
        {
            return Err("--literals cannot be combined with --overlay, --allow-sha1-mismatch, --project, --trace, --trace-base, --snapshot, --write-query-cache, --keep-going, or --batch-format".into());
        }
        let parsed = parse_literals_flags(flags)?;
        flags = Vec::new();
        Some(parsed)
    } else {
        None
    };
    let trace_base = crate::trace_audit::trace_base(trace_base.as_deref(), trace_path.is_some())?;
    if snapshot.is_some() && (trace_path.is_none() || !batch && !flags.iter().any(|f| f == "--layout")) {
        return Err("--snapshot requires --trace and --layout".into());
    }
    if !batch && (keep_going || batch_format.is_some()) {
        return Err("--keep-going and --batch-format require --batch".into());
    }
    if let Some(output) = output {
        if batch || cache.is_some() || !flags.is_empty() || image.is_set() || trace_path.is_some()
            || overlay.path.is_some() || overlay.allow_mismatch || project.is_some() {
            return Err("--write-query-cache creates a cache only; run custom-ir query INDEX --write-query-cache OUTPUT with a new output path and no other options".into());
        }
        return WorkspaceSession::write_query_cache(source, output);
    }
    enum ParsedLine {
        Query(Box<IndexOptions>, bool),
        Literals(crate::search_image::SearchRequest, bool),
    }
    let parse = |mut flags: Vec<String>| -> Result<ParsedLine, String> {
        if has_literal_flags(&flags) {
            let (req, json) = parse_literals_flags(flags)?;
            return Ok(ParsedLine::Literals(req, json));
        }
        let wants_image = local_displacements || flags.iter().any(|flag| {
            matches!(flag.as_str(), "--global-struct" | "--who-touches" | "--xrefs" | "--refs-from" | "--indirect-tables")
        });
        if let Some(project) = &project { flags.extend(["--project".into(), project.clone()]); }
        let options = IndexOptions::peel_query(&source, flags)?;
        Ok(ParsedLine::Query(Box::new(options), wants_image))
    };
    let single = if let Some((req, json)) = literals_mode {
        let loaded = image.load()?.ok_or("--literals requires a guest image")?;
        let mut session = open(&source, cache.as_deref())?;
        Identity::image(&loaded).check_index(&session.header().semantic_contract)?;
        return crate::search_image::search_bound(&loaded, Some(&mut session), req, json, out);
    } else if batch {
        if !flags.is_empty() { return Err("--batch takes query flags on stdin, not on the command line; use one JSON array per line, e.g. [\"--stats\"]".into()); }
        None
    } else {
        Some(parse(flags)?)
    };
    if image.is_set() && let Some(ParsedLine::Query(_, wants_image)) = &single && !wants_image {
        return Err("guest image flags require --global-struct, --who-touches, --xrefs, --refs-from, --indirect-tables, --field-search --include-local-displacements, or --literals".into());
    }
    let image = image.load()?;
    let index = open(&source, cache.as_deref())?;
    let dir = project.as_deref().map(std::path::Path::new);
    let options = query_options(index, dir);
    WorkspaceGeneration::open(image, None, options, |generation, sessions| {
        let mut session = sessions.index.expect("query archive");
        let identity = Identity::index(session.header());
        let mut trace = trace_path.as_deref().map(|path| identity.trace(path.as_ref(), trace_base)).transpose()?;
        if let (Some(trace), Some(path)) = (&mut trace, snapshot) { trace.attach_snapshots(std::path::Path::new(&path))?; }
        let sidecar = overlay.load(dir, Some(identity))?;
        let mut run = |parsed: ParsedLine, mut out: &mut dyn Write| match parsed {
            ParsedLine::Literals(req, json) => {
                let img = generation.image().ok_or("--literals requires a matching image on the --batch command line: --pe FILE, --elf FILE, --real [PATH] or --n64 ROM")?;
                session.with_session(|ws| crate::search_image::search_bound(img, Some(ws), req, json, out))
            }
            ParsedLine::Query(options, layout) => {
                if local_displacements {
                    if options.query_count() != 1 {
                        return Err("--include-local-displacements requires exactly one --field-search query".into());
                    }
                    let img = generation.image().ok_or("--include-local-displacements requires a guest image")?;
                    let json = options.is_json();
                    let raw_off = options.field_search_arg().ok_or("missing --field-search offset")?.to_owned();
                    let (offset, width, reads_only, writes_only) = options.field_search_filters(&raw_off)?;
                    let mut buf = Vec::new();
                    session_query(*options, &mut session, None, sidecar.as_ref(), trace.as_ref(), generation.project(), &mut buf)?;
                    let entries: Vec<_> = local_functions.iter()
                        .map(|t| session.with_session(|ws| ws.select_entry(t, sidecar.as_ref())))
                        .collect::<Result<_, _>>()?;
                    let assume_mxcsr = session.header().semantic_contract.assumptions.assume_default_mxcsr
                        == ir_index::MxcsrAssumption::DefaultControlsAtOpSites;
                    let (hits, truncated) = crate::inspect::executable::scan_local_displacements(
                        img,
                        crate::inspect::executable::LocalDispQuery {
                            entries: &entries, offset, width, reads_only, writes_only, assume_mxcsr, project: generation.project(),
                        },
                    )?;
                    if json {
                        let mut doc: serde_json::Value = serde_json::from_slice(&buf)
                            .map_err(|e| format!("failed to parse field-search JSON: {e}"))?;
                        doc["local_displacements"] = serde_json::to_value(&hits).map_err(|e| e.to_string())?;
                        doc["local_displacements_note"] = serde_json::json!("Opt-in live-body displacement scan on selected function(s); parameter origin unknown.");
                        if truncated {
                            doc["local_displacements_truncated"] = serde_json::json!(true);
                        }
                        ir_index::display::write_address_json(&mut out, &doc).map_err(|e| e.to_string())?;
                        writeln!(out).map_err(|e| e.to_string())
                    } else {
                        out.write_all(&buf).map_err(|e| e.to_string())?;
                        writeln!(out, "Local displacement candidates (live-body inspection; parameter origin unknown):")
                            .map_err(|e| e.to_string())?;
                        if hits.is_empty() {
                            writeln!(out, "  (none)").map_err(|e| e.to_string())?;
                        }
                        for h in &hits {
                            let src = h.source.map_or_else(|| "no_pc".to_owned(), |pc| pc.to_string());
                            let rw = if h.write { "write" } else { "read" };
                            writeln!(out, "  {} @ {} (%{}->{}, {}b {rw}) {}",
                                h.function, src, h.base_value, ir_index::display::Offset(i128::from(h.offset)), h.width, h.label)
                                .map_err(|e| e.to_string())?;
                        }
                        if truncated {
                            writeln!(out, "  … truncated at {} hits per function", crate::inspect::executable::MAX_LOCAL_DISP_HITS)
                                .map_err(|e| e.to_string())?;
                        }
                        Ok(())
                    }
                } else {
                    session_query(*options, &mut session, generation.image().filter(|_| layout), sidecar.as_ref(), trace.as_ref(), generation.project(), out)
                }
            }
        };
        if let Some(options) = single { return run(options, out); }
        let jsonl = batch_format == Some(true);
        let mut buffer = Vec::new();
        let mut line = Vec::new();
        for number in 1.. {
            line.clear();
            if input.read_until(b'\n', &mut line).map_err(|e| format!("stdin line {number}: {e}"))? == 0 { break; }
            if !jsonl && std::str::from_utf8(&line).is_ok_and(|line| line.trim().is_empty()) { continue; }
            let parse_line = || parse(serde_json::from_slice::<Vec<String>>(&line).map_err(|e| e.to_string())?);
            if !keep_going && !jsonl {
                parse_line().and_then(|options| run(options, out))
                    .map_err(|e| format!("stdin line {number}: {e}"))?;
                out.flush().map_err(|e| e.to_string())?;
                continue;
            }
            buffer.clear();
            let result = parse_line().and_then(|options| run(options, &mut buffer))
                .map_err(|e| format!("stdin line {number}: {e}"));
            if jsonl {
                let row = match result {
                    Ok(()) => serde_json::json!({"ok": true, "output": String::from_utf8_lossy(&buffer)}),
                    Err(error) => serde_json::json!({"ok": false, "error": error}),
                };
                serde_json::to_writer(&mut *out, &row).map_err(|e| e.to_string())?;
                writeln!(out).map_err(|e| e.to_string())?;
            } else {
                match result {
                    Ok(()) => out.write_all(&buffer).map_err(|e| e.to_string())?,
                    Err(error) => writeln!(out, "error: {error}").map_err(|e| e.to_string())?,
                }
            }
            out.flush().map_err(|e| e.to_string())?;
        }
        Ok(())
    }).map_err(|e| e.to_string())?
}

fn parse_literals_flags(flags: Vec<String>) -> Result<(crate::search_image::SearchRequest, bool), String> {
    let mut pattern: Option<String> = None;
    let mut encoding: Option<crate::search_image::EncodingChoice> = None;
    let mut scope: Option<crate::search_image::ScopeChoice> = None;
    let mut ignore_case = false;
    let mut referenced_only = false;
    let mut limit: Option<usize> = None;
    let mut offset: Option<usize> = None;
    let mut json: Option<bool> = None;
    let mut iter = flags.into_iter();
    while let Some(f) = iter.next() {
        match f.as_str() {
            "--literals" => {
                let pat = iter.next().ok_or("--literals requires a pattern")?;
                if pattern.replace(pat).is_some() { return Err("repeated --literals".into()); }
            }
            "--encoding" => {
                let v = iter.next().ok_or("--encoding requires all, utf8, utf16le, or utf16be")?;
                if encoding.replace(crate::search_image::EncodingChoice::parse(&v)?).is_some() {
                    return Err("repeated --encoding".into());
                }
            }
            "--scope" => {
                let v = iter.next().ok_or("--scope requires readonly or initial")?;
                if scope.replace(crate::search_image::ScopeChoice::parse(&v)?).is_some() {
                    return Err("repeated --scope".into());
                }
            }
            "--ignore-case" => {
                if std::mem::replace(&mut ignore_case, true) { return Err("repeated --ignore-case".into()); }
            }
            "--referenced" => {
                if std::mem::replace(&mut referenced_only, true) { return Err("repeated --referenced".into()); }
            }
            "--format" => {
                let parsed = match iter.next().as_deref() {
                    Some("json") => true,
                    Some("text") => false,
                    _ => return Err("--format requires text or json".into()),
                };
                if json.replace(parsed).is_some() { return Err("repeated --format".into()); }
            }
            "--limit" => {
                let v = iter.next().ok_or("--limit requires a decimal count")?;
                let parsed = v.parse::<usize>().map_err(|_| "--limit expects a nonnegative decimal count")?;
                if limit.replace(parsed).is_some() { return Err("repeated --limit".into()); }
            }
            "--result-offset" => {
                let v = iter.next().ok_or("--result-offset requires a decimal offset")?;
                let parsed = v.parse::<usize>().map_err(|_| "--result-offset expects a nonnegative decimal offset")?;
                if offset.replace(parsed).is_some() { return Err("repeated --result-offset".into()); }
            }
            other if matches!(other, "--pe" | "--elf" | "--real" | "--n64") => {
                return Err(format!("move {other} and its path to the --batch command line; keep --literals PATTERN on stdin"));
            }
            other => return Err(format!("unsupported option {other} with --literals")),
        }
    }
    let Some(pattern) = pattern else {
        return Err("--encoding, --scope, --ignore-case, and --referenced require --literals".into());
    };
    Ok((
        crate::search_image::SearchRequest {
            mode: crate::search_image::SearchMode::Text {
                pattern,
                encoding: encoding.unwrap_or_default(),
                ignore_case,
            },
            scope: scope.unwrap_or_default(),
            referenced_only,
            limit,
            result_offset: offset.unwrap_or(0),
        },
        json.unwrap_or(false),
    ))
}

fn query_options(index: WorkspaceSession, dir: Option<&std::path::Path>) -> OpenOptions<'_> {
    OpenOptions { capabilities: Capabilities::default().with(Capability::QueryOnly),
        index: Some(index), input: dir.map(Package::Project), ..Default::default() }
}

pub(super) fn inspect_index(options: &IndexOptions, overlay: &OverlayOptions, trace: Option<&str>, out: &mut impl Write) -> Result<(), String> {
    let index = WorkspaceSession::open(options.query_index.as_ref().expect("query index"))?;
    let dir = options.project.as_deref();
    WorkspaceGeneration::<ir_image::AdmittedImage>::open(None, None, query_options(index, dir), |generation, sessions| {
        let mut session = sessions.index.expect("query archive");
        let identity = Identity::index(session.header());
        let sidecar = overlay.load(dir, Some(identity))?;
        let trace = trace.map(|path| identity.trace(path.as_ref(), None)).transpose()?;
        let hardware = indexed_hardware(&session.header().semantic_contract.isa);
        session.run_bound_query(options, out, hardware, None, sidecar.as_ref(), trace.as_ref(), generation.project())
    }).map_err(|e| e.to_string())?
}

pub(super) fn open(source: &str, cache: Option<&str>) -> Result<WorkspaceSession, String> {
    match cache {
        Some(cache) => WorkspaceSession::open_with_cache(source, cache),
        None => WorkspaceSession::open(source),
    }
}

fn session_query(options: IndexOptions, session: &mut ir_workbench::workspace::PinnedIndex<'_>, image: Option<&Image>,
    overlay: Option<&ir_index::overlay::Overlay>, trace: Option<&ir_index::trace::Trace>,
    project: Option<&ir_analysis::project::Project>, mut out: &mut dyn Write,
) -> Result<(), String> {
    let hardware = indexed_hardware(&session.header().semantic_contract.isa);
    // The query already chose an archive identity, not an analyst literal.
    // Never illustrate a raw native address with bytes from another address.
    let preview = |at, len| image?.exact_preview(at, len);
    // A batch line can select its own project only without a startup project.
    let local = options.project.as_deref().filter(|_| project.is_none())
        .map(|dir| Identity::index(session.header()).load_query_project(dir)).transpose()?;
    let active_project = project.or(local.as_ref());
    if let Some(img) = image {
        let mut enrich = |join: &ir_index::LiteralJoinIndex, target_addr: u64, target_pc: Option<ir_analysis::Pc>, buf: Vec<u8>, json: bool, cap: usize, sink: &mut dyn Write| {
            crate::search_image::append_xref_pointers(img, Some(join), target_addr, target_pc, buf, json, cap, sink)
        };
        return crate::search_image::with_image_word_probe(img, |probe| {
            session.run_bound_query_with_xrefs(
                &options, &mut out, hardware,
                Some(&preview as &ir_index::display::ImageReader<'_>),
                overlay, trace, active_project, Some(&mut enrich), Some(probe),
            )
        });
    }
    session.run_bound_query(&options, &mut out, hardware, None, overlay, trace, active_project)
}

#[cfg(test)]
mod tests;
