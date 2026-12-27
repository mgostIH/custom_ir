//! Installed launcher. Domain work and admission live in ir-sdk and its owners.
mod launch_index;
mod launch_inspect;
mod self_test;

use ir_sdk::emit::{CURRENT_SCHEMA_VERSION, IRPB_VERSION, QIDX_VERSION};
use std::{
    env,
    ffi::{OsStr, OsString},
    process::ExitCode,
};

const USAGE: &str = "Usage: custom-ir <COMMAND> [ARGS]

Commands:
  index         Build or query an image index
  trace-audit   Check a trace against its image index
  pseudo        Render pseudocode
  inspect       Inspect an image
  self-test     Check installed proof and runtime capabilities
  help [CMD]    Show command help
  -V, --version Show format versions
";
fn help(command: Option<&OsStr>) -> ExitCode {
    let text = match command {
        None => USAGE,
        Some(cmd) => match cmd.to_str() {
            Some("index") => launch_index::help_index(),
            Some("trace-audit") => launch_index::help_trace_audit(),
            Some("pseudo") => launch_inspect::help_pseudo(),
            Some("inspect") => launch_inspect::help_inspect(),
            Some("self-test") => self_test::HELP,
            Some("help") => USAGE,
            _ => return unknown(cmd),
        },
    };
    println!("{}", text.trim_end());
    ExitCode::SUCCESS
}
fn unknown(cmd: &OsStr) -> ExitCode {
    eprintln!("custom-ir: unknown command {cmd:?}; see custom-ir --help");
    ExitCode::from(2)
}
fn main() -> ExitCode {
    let args: Vec<OsString> = env::args_os().skip(1).collect();
    let Some((cmd, tail)) = args.split_first() else {
        return help(None);
    };
    match cmd.to_str() {
        Some("help") if tail.len() <= 1 => help(tail.first().map(OsString::as_os_str)),
        Some("--help" | "-h") if tail.is_empty() => help(None),
        Some("--version" | "-V") if tail.is_empty() => {
            println!(
                "custom-ir {} (IRPB v{IRPB_VERSION}, schema V{CURRENT_SCHEMA_VERSION}, qidx v{QIDX_VERSION})",
                env!("CARGO_PKG_VERSION")
            );
            ExitCode::SUCCESS
        }
        _ if matches!(tail, [opt] if opt=="--help" || opt=="-h") => help(Some(cmd)),
        Some("index") => launch_index::run_index(tail),
        Some("trace-audit") => launch_index::run_trace_audit(tail),
        Some("pseudo") => launch_inspect::run_pseudo(tail),
        Some("inspect") => launch_inspect::run_inspect(tail),
        Some("self-test") => self_test::run(tail),
        _ => unknown(cmd),
    }
}
