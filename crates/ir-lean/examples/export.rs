//! `cargo run --quiet -p ir-lean --example export < function.ir` exports AST data.
//! `cargo run --quiet -p ir-lean --example export -- --rules` exports rewrite obligations.
//! `--proofs` includes the proofs and registry-wide certificate.
//! `--certificate` reads IR and exports its actual `ValueAnalysis` certificate.

use std::io::{self, Read, Write};
use std::process::ExitCode;

fn run() -> Result<(), String> {
    let mut args = std::env::args_os().skip(1);
    let lean = match (args.next(), args.next()) {
        (mode, None) if mode.as_ref().is_none_or(|s| s == "--certificate") => {
            let mut source = String::new();
            io::stdin()
                .read_to_string(&mut source)
                .map_err(|error| error.to_string())?;
            let function = ir_core::text::parse(&source)?;
            if mode.is_some() {
                ir_lean::certify::export(&function, &ir_analysis::value::analyze(&function)?)?
            } else {
                ir_lean::export(&function)?
            }
        }
        (Some(mode), None) if mode == "--rules" => ir_lean::rules::obligations()?,
        (Some(mode), None) if mode == "--proofs" => ir_lean::rules::proved_registry()?,
        _ => {
            return Err(
                "usage: export [--certificate|--rules|--proofs] (default and --certificate read IR on stdin)"
                    .into(),
            );
        }
    };
    io::stdout()
        .lock()
        .write_all(lean.as_bytes())
        .map_err(|error| error.to_string())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
