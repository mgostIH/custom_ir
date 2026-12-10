use std::io::{BufRead, Write};

use ir_index::{WorkspaceSession, driver::IndexOptions};

use crate::inspect::{self, indexed_hardware};
use crate::image_bytes::{Image, Options as ImageOptions};

pub(crate) fn run(args: Vec<String>, mut input: impl BufRead, out: &mut impl Write) -> Result<(), String> {
    let mut args = args.into_iter();
    let source = args.next().filter(|path| !path.starts_with('-'))
        .ok_or("usage: custom-ir query INDEX QUERY... (see custom-ir help query)")?;
    let (mut cache, mut output, mut batch) = (None, None, false);
    let (mut keep_going, mut batch_format) = (false, None);
    let mut image = ImageOptions::default();
    let mut flags = Vec::new();
    while let Some(arg) = args.next() {
        if image.take(&arg, &mut args)? { continue; }
        match arg.as_str() {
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
        if batch || cache.is_some() || !flags.is_empty() || image.is_set() {
            return Err("--write-query-cache cannot be combined with queries, --cache, or --batch".into());
        }
        return WorkspaceSession::write_query_cache(source, output);
    }
    if image.is_set() && !batch && !flags.iter().any(|flag| flag == "--global-struct") {
        return Err("guest image flags require --global-struct".into());
    }
    let image = image.load()?;
    if batch {
        if !flags.is_empty() { return Err("--batch takes query flags on stdin, not on the command line".into()); }
        let mut session = open(&source, cache.as_deref())?;
        if let Some(image) = &image { image.check_index(session.header())?; }
        let jsonl = batch_format == Some(true);
        let mut buffer = Vec::new();
        let mut line = Vec::new();
        for number in 1.. {
            line.clear();
            if input.read_until(b'\n', &mut line).map_err(|e| format!("stdin line {number}: {e}"))? == 0 { break; }
            if !jsonl && std::str::from_utf8(&line).is_ok_and(|line| line.trim().is_empty()) { continue; }
            let parse = || serde_json::from_slice::<Vec<String>>(&line).map_err(|e| e.to_string());
            if !keep_going && !jsonl {
                parse().and_then(|flags| session_query(&source, flags, &mut session, image.as_ref(), out))
                    .map_err(|e| format!("stdin line {number}: {e}"))?;
                out.flush().map_err(|e| e.to_string())?;
                continue;
            }
            buffer.clear();
            let result = parse().and_then(|flags| session_query(&source, flags, &mut session, image.as_ref(), &mut buffer))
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
    if cache.is_some() || image.is_some() {
        let mut session = open(&source, cache.as_deref())?;
        if let Some(image) = &image { image.check_index(session.header())?; }
        session_query(&source, flags, &mut session, image.as_ref(), out)
    } else {
        inspect::run_to(query_args(&source, flags), out)
    }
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

fn session_query(source: &str, flags: Vec<String>, session: &mut WorkspaceSession, image: Option<&Image>, out: &mut impl Write) -> Result<(), String> {
    let image = image.filter(|_| flags.iter().any(|flag| flag == "--global-struct"));
    let (options, _) = IndexOptions::peel(query_args(source, flags))?;
    let hardware = indexed_hardware(&session.header().isa);
    if let Some(image) = image {
        options.run_session_query_with_image(session, out, hardware, Some(&|at, len| image.preview_at(at, len)))
    } else {
        options.run_session_query(session, out, hardware)
    }
}

#[cfg(test)]
mod tests;
