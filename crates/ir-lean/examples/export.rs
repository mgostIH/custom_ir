//! `cargo run --quiet -p ir-lean --example export < function.ir` exports AST data.
//! `cargo run --quiet -p ir-lean --example export -- --rules` exports rewrite obligations.

use std::io::{self, Read, Write};
use std::process::ExitCode;

fn run() -> Result<(), String> {
    let mut args = std::env::args_os().skip(1);
    let lean = match (args.next(), args.next()) {
        (None, None) => {
            let mut source = String::new();
            io::stdin()
                .read_to_string(&mut source)
                .map_err(|error| error.to_string())?;
            ir_lean::export(&ir_core::text::parse(&source)?)?
        }
        (Some(mode), None) if mode == "--rules" => ir_lean::rules::obligations()?,
        _ => {
            return Err(
                "usage: export [--rules] (without options, reads mnemonic IR from stdin)".into(),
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
