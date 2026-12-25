use std::{ffi::OsString, fs::File, io::{BufReader, Write}, path::Path};

use ir_index::{Index, scorecard::Scorecard};

pub(super) const USAGE: &str = "\
Usage: custom-ir scorecard INDEX [--per-function] [--output PATH]

Count calls, indirect sites, unknown effects, type information and failures
in an existing index. No guest image is needed.
Example: custom-ir scorecard app.index --per-function --output metrics.json

By default, write deterministic JSON with scorecard_version, index metadata
and totals to stdout. Counts describe recorded evidence: missing inventories
contribute no sites, and the same function can have several unknown effects.

  --per-function  Add each function's entry [context, pc], name and metrics,
                  sorted by address then context.
  --output PATH   Write the JSON to a file instead of stdout. Create or atomically
                  replace PATH; it must not refer to the input index.";

pub(super) fn run(args: &[OsString], out: impl Write) -> Result<(), String> {
    let (path, rest) = args.split_first().filter(|(path, _)| !path.as_encoded_bytes().starts_with(b"-"))
        .ok_or(USAGE)?;
    let (mut per_function, mut output) = (false, None);
    let mut args = rest.iter();
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--per-function") if !per_function => per_function = true,
            Some("--output") if output.is_none() => output = Some(args.next()
                .filter(|value| !value.as_encoded_bytes().starts_with(b"-"))
                .ok_or("--output requires a path; omit --output to write JSON to stdout")?),
            _ => return Err(format!("unexpected or repeated scorecard argument {arg:?}; try custom-ir help scorecard")),
        }
    }
    let path = Path::new(path);
    let pinned_output = output
        .map(|output| {
            let output = Path::new(output);
            ir_core::io::prepare_outputs(
                &[("--output", output, ir_core::io::WritePolicy::Replace)],
                &[("input index", path)],
            )
            .map(|mut v| v.pop().expect("one output"))
        })
        .transpose()?;
    let input = File::open(path).map_err(|error| format!("open index {}: {error}", path.display()))?;
    let index = Index::read(BufReader::new(&input)).map_err(|error| format!("read index {}: {error}", path.display()))?;
    let report = Scorecard::from_index(&index, per_function);
    if let Some(pinned) = pinned_output {
        pinned
            .write_atomic_with(|writer| emit(&report, writer))
            .map_err(|err| format!("write scorecard {err}"))
    } else {
        emit(&report, out).map_err(|error| format!("write scorecard to stdout: {error}"))
    }
}

pub(super) fn emit(report: &Scorecard<'_>, mut out: impl Write) -> serde_json::Result<()> {
    serde_json::to_writer(&mut out, report)?;
    writeln!(out).and_then(|()| out.flush()).map_err(serde_json::Error::io)
}
