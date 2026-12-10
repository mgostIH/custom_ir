use std::{ffi::OsString, fs::{File, OpenOptions}, io::{BufReader, BufWriter, Write}, path::Path};

use ir_index::{Index, scorecard::Scorecard};

pub(super) const USAGE: &str = "\
Usage: custom-ir scorecard INDEX [--per-function] [--output PATH]

Extract a deterministic JSON scorecard from a supported index, without lifting.
The report has scorecard_version, index metadata, and totals. --per-function
adds functions (entry [context, pc], name, metrics) in address then context order.
By default JSON is written to standard output; --output PATH writes it to a file.";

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
                .ok_or("--output requires a path")?),
            _ => return Err(USAGE.into()),
        }
    }
    let path = Path::new(path);
    let input = File::open(path).map_err(|error| format!("open index {}: {error}", path.display()))?;
    let index = Index::read(BufReader::new(&input)).map_err(|error| format!("read index {}: {error}", path.display()))?;
    let report = Scorecard::from_index(&index, per_function);
    if let Some(output) = output {
        let output = Path::new(output);
        let error = |err| format!("write scorecard {}: {err}", output.display());
        #[cfg(unix)]
        let file = OpenOptions::new().write(true).create(true).truncate(false).open(output).map_err(error)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            let input = input.metadata().map_err(error)?;
            let output = file.metadata().map_err(error)?;
            if (input.dev(), input.ino()) == (output.dev(), output.ino()) {
                return Err("scorecard --output aliases input index".into());
            }
        }
        // Without stable file identity support, never open an existing output:
        // canonical paths alone cannot distinguish hardlinks.
        #[cfg(not(unix))]
        let file = OpenOptions::new().write(true).create_new(true).open(output).map_err(error)?;
        file.set_len(0).map_err(error)?;
        emit(&report, BufWriter::new(file)).map_err(|err| format!("write scorecard {}: {err}", output.display()))
    } else {
        emit(&report, out).map_err(|error| error.to_string())
    }
}

pub(super) fn emit(report: &Scorecard<'_>, mut out: impl Write) -> serde_json::Result<()> {
    serde_json::to_writer(&mut out, report)?;
    writeln!(out).and_then(|()| out.flush()).map_err(serde_json::Error::io)
}
