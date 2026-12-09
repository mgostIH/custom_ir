use std::io::{BufRead, Write};

use ir_index::{WorkspaceSession, driver::IndexOptions};

use crate::inspect::{self, indexed_hardware};

pub(crate) fn run(args: Vec<String>, mut input: impl BufRead, out: &mut impl Write) -> Result<(), String> {
    let mut args = args.into_iter();
    let source = args.next().filter(|path| !path.starts_with('-'))
        .ok_or("usage: custom-ir query INDEX QUERY... (see custom-ir help query)")?;
    let (mut cache, mut output, mut batch) = (None, None, false);
    let mut flags = Vec::new();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--batch" => {
                if std::mem::replace(&mut batch, true) { return Err("repeated --batch".into()); }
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
    if let Some(output) = output {
        if batch || cache.is_some() || !flags.is_empty() {
            return Err("--write-query-cache cannot be combined with queries, --cache, or --batch".into());
        }
        return WorkspaceSession::write_query_cache(source, output);
    }
    if batch {
        if !flags.is_empty() { return Err("--batch takes query flags on stdin, not on the command line".into()); }
        let mut session = open(&source, cache.as_deref())?;
        let mut line = String::new();
        for number in 1.. {
            line.clear();
            if input.read_line(&mut line).map_err(|e| format!("stdin line {number}: {e}"))? == 0 { break; }
            if line.trim().is_empty() { continue; }
            let result = serde_json::from_str::<Vec<String>>(&line).map_err(|e| e.to_string())
                .and_then(|flags| session_query(&source, flags, &mut session, out));
            result.map_err(|e| format!("stdin line {number}: {e}"))?;
            out.flush().map_err(|e| e.to_string())?;
        }
        return Ok(());
    }
    if let Some(cache) = cache {
        let mut session = open(&source, Some(&cache))?;
        session_query(&source, flags, &mut session, out)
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

fn session_query(source: &str, flags: Vec<String>, session: &mut WorkspaceSession, out: &mut impl Write) -> Result<(), String> {
    let (options, _) = IndexOptions::peel(query_args(source, flags))?;
    options.run_session_query(session, out, indexed_hardware(&session.header().isa))
}

#[cfg(test)]
mod tests;
