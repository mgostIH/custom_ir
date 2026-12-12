use std::io::{BufRead, Write};

use ir_index::{WorkspaceSession, driver::IndexOptions};

use crate::inspect::indexed_hardware;
use crate::image_bytes::{Image, Options as ImageOptions};

use crate::overlay::Options as OverlayOptions;

pub(crate) fn run(args: Vec<String>, mut input: impl BufRead, out: &mut impl Write) -> Result<(), String> {
    let mut args = args.into_iter();
    let source = args.next().filter(|path| !path.starts_with('-'))
        .ok_or("usage: custom-ir query INDEX QUERY... (see custom-ir help query)")?;
    let (mut cache, mut output, mut batch) = (None, None, false);
    let (mut keep_going, mut batch_format) = (false, None);
    let mut image = ImageOptions::default();
    let mut overlay = OverlayOptions::default();
    let mut project = None;
    let mut trace_path = None;
    let mut flags = Vec::new();
    while let Some(arg) = args.next() {
        if image.take(&arg, &mut args)? { continue; }
        if overlay.take(&arg, &mut args)? { continue; }
        match arg.as_str() {
            "--trace" => {
                if trace_path.replace(crate::overlay::argument(&arg, &mut args)?).is_some() {
                    return Err("repeated --trace".into());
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
            "--cache" | "--write-query-cache" => {
                let slot = if arg == "--cache" { &mut cache } else { &mut output };
                let path = args.next().filter(|value| !value.starts_with("--"))
                    .ok_or_else(|| format!("{arg} requires a path"))?;
                if slot.replace(path).is_some() { return Err(format!("repeated {arg}")); }
            }
            _ => flags.push(arg),
        }
    }
    if !batch && (keep_going || batch_format.is_some()) {
        return Err("--keep-going and --batch-format require --batch".into());
    }
    if let Some(output) = output {
        if batch || cache.is_some() || !flags.is_empty() || image.is_set()
            || overlay.path.is_some() || overlay.allow_mismatch || project.is_some() {
            return Err("--write-query-cache cannot be combined with queries, --cache, or --batch".into());
        }
        return WorkspaceSession::write_query_cache(source, output);
    }
    if image.is_set() && !batch && !flags.iter().any(|flag| flag == "--global-struct") {
        return Err("guest image flags require --global-struct".into());
    }
    let image = image.load()?;
    let mut session = open(&source, cache.as_deref())?;
    if let Some(image) = &image { image.check_index(session.header())?; }
    let trace = trace_path.as_deref().map(|path| crate::trace_audit::load_indexed(path, session.header())).transpose()?;
    let sidecar = overlay.load(project.as_deref().map(std::path::Path::new), Some(&session.header().semantic_contract.sha1))?;
    if let Some(overlay) = &sidecar {
        overlay.check_base(image.as_ref().map(Image::load_base).or_else(|| crate::overlay::index_base(session.header())))?;
    }
    let run = |mut flags: Vec<String>, session: &mut WorkspaceSession, out: &mut dyn Write| {
        if let Some(project) = &project { flags.extend(["--project".into(), project.clone()]); }
        session_query(&source, flags, session, image.as_ref(), sidecar.as_ref(), trace.as_ref(), out)
    };
    if batch {
        if !flags.is_empty() { return Err("--batch takes query flags on stdin, not on the command line".into()); }
        let jsonl = batch_format == Some(true);
        let mut buffer = Vec::new();
        let mut line = Vec::new();
        for number in 1.. {
            line.clear();
            if input.read_until(b'\n', &mut line).map_err(|e| format!("stdin line {number}: {e}"))? == 0 { break; }
            if !jsonl && std::str::from_utf8(&line).is_ok_and(|line| line.trim().is_empty()) { continue; }
            let parse = || serde_json::from_slice::<Vec<String>>(&line).map_err(|e| e.to_string());
            if !keep_going && !jsonl {
                parse().and_then(|flags| run(flags, &mut session, out))
                    .map_err(|e| format!("stdin line {number}: {e}"))?;
                out.flush().map_err(|e| e.to_string())?;
                continue;
            }
            buffer.clear();
            let result = parse().and_then(|flags| run(flags, &mut session, &mut buffer))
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
        return Ok(());
    }
    run(flags, &mut session, out)
}

fn open(source: &str, cache: Option<&str>) -> Result<WorkspaceSession, String> {
    match cache {
        Some(cache) => WorkspaceSession::open_with_cache(source, cache),
        None => WorkspaceSession::open(source),
    }
}

fn query_args(source: &str, flags: Vec<String>) -> impl Iterator<Item = String> + use<> {
    ["--query-index".into(), source.into()].into_iter().chain(flags)
}

fn session_query(source: &str, flags: Vec<String>, session: &mut WorkspaceSession, image: Option<&Image>,
    overlay: Option<&ir_index::overlay::Overlay>, trace: Option<&ir_index::trace::Trace>, mut out: &mut dyn Write,
) -> Result<(), String> {
    let image = image.filter(|_| flags.iter().any(|flag| flag == "--global-struct"));
    let (options, _) = IndexOptions::peel(query_args(source, flags))?;
    let hardware = indexed_hardware(&session.header().semantic_contract.isa);
    let preview = |at, len| image.and_then(|image| image.preview_at(at, len));
    options.run_session_query_with_trace(session, &mut out, hardware,
        image.map(|_| &preview as &ir_index::display::ImageReader<'_>), overlay, trace)
}

#[cfg(test)]
mod tests;
