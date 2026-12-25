//! The `custom-ir` command line. Each subcommand keeps its target adapter
//! (GBA [`inspect`], N64 [`n64`], contract [`verify`]); they share the
//! BrokenPipe-safe [`output::CliOutput`], [`format::Format`] and the index driver
//! in `ir_index::driver`. Real GBA runs resolve their images with [`gba_image::checkout`].
use std::{
    borrow::Cow,
    ffi::OsString,
    io::{self, Write},
    process::ExitCode,
};

mod audit;
mod challenge;
pub mod check;
mod compare;
mod diff;
mod disasm;
mod emit;
mod eval;
mod eval_lift;
mod export_lean;
use ir_workbench::eval_status;
pub mod format;
mod guest;
mod image_bytes;
pub mod inspect;
mod learn;
mod mcp;
pub mod n64;
mod overlay;
mod opt;
pub mod output;
mod patch;
mod proof;
pub use proof::{resolve_elf_frames, resolve_pe_frames};
mod query;
mod runtime;
mod scorecard;
mod search_image;
mod standalone;
pub mod target;
mod trace_audit;
mod trace_diff;
mod trace_import;
pub mod verify;
mod why;
mod workspace;

/// Shared bounded register lookup across CLI/MCP parsers.
pub(crate) fn find_lifter_register(
    lifter: &dyn arch_common::Lifter,
    name: &str,
    fold_case_and_dollar: bool,
) -> Option<arch_common::RegDesc> {
    let needle = if fold_case_and_dollar { name.trim_start_matches('$') } else { name };
    (0..=u16::MAX)
        .filter_map(|id| lifter.register(ir_core::ast::RegId(id)))
        .find(|reg| {
            if fold_case_and_dollar {
                reg.name.trim_start_matches('$').eq_ignore_ascii_case(needle)
            } else {
                reg.name == needle
            }
        })
}

use output::CliOutput;

pub const USAGE: &str = "\
Usage: custom-ir <COMMAND> [OPTIONS]

Commands:
  inspect  Inspect or index a guest image or fixture
  elf      Inspect or index a Linux x86-64 ELF64 executable: custom-ir elf PATH [inspect options]
           (the same as custom-ir inspect --elf PATH ...)
  pe       Inspect or index a Windows x86-64 PE32+ EXE or DLL: custom-ir pe PATH [inspect options]
           (the same as custom-ir inspect --pe PATH ...)
  query    Query an index without lifting: custom-ir query INDEX --who-touches SELECTOR ...
           (the same as custom-ir inspect --query-index INDEX ...)
  audit    Check indexed caller consistency or prove dead conditional edges
  read-bytes  Read a bounded byte preview from a supplied guest image
  disasm      Disassemble concrete mapped executable bytes around an address
  export-lean Export verified Lean 4 source for one or two lifted guest functions
  search-image  Search immutable or initial mapped bytes for text, hex bytes, or ABI pointers
  eval     Evaluate guest functions, recorded call sites, or standalone IR in a bounded sandbox
  opt      Verify and optionally optimize a standalone L1 IR function
  trace-audit  Compare runtime witnesses with recorded static indirect sites
  trace-diff   Isolate runtime witnesses across captures of the same image
  trace        Import external JSONL observations into image-bound ir-trace v2
  runtime      Plan probes from an index or observe and replay Linux x86-64, GBA/mGBA, or GDB RSP targets
  diff     Compare two whole-image index snapshots without lifting
  scorecard  Extract deterministic evaluation metrics from an index
  mcp      Serve index and inspection tools over stdio JSON-RPC (read-only by default)
  overlay  Initialize or import image-bound presentation metadata
  patch    Create, verify, inspect, or export ImageRevision patch sets (patch_set v1)
  workspace  Inspect refresh plans and manage explicitly accepted typed premises
  verify   Prove or test an explicit interface between a lifted guest and an IR spec
  check    Decide reachability, bounds and assertions at block terminators of one function
  compare  Compare a shared property or relational behavior of two functions
  challenge  Check a witnessed claim at its machine instruction phase
  why       Explain guarded returns, retained calls and SMT proofs
  proof     Workbench for typed lemmas, transient ByteFrame crossings, proposals and compare
  n64      Inspect the big-endian N64 boot payload (VR4300, O32): custom-ir n64 PATH [options]
  learn    Recover a helper-aware finite state machine under a declared input contract
  help     Print this help, or the options of one command: custom-ir help COMMAND

Use --real DIR or --real --checkout DIR for a matched cartridge ELF and ROM.
With --real alone the directory comes from $POKEEMERALD_DIR. For inspect
--hardware use --checkout DIR. Missing images are an error.";

/// Usage of `custom-ir query`, followed by the shared query flags.
pub const QUERY_USAGE: &str = "\
Usage: custom-ir query INDEX QUERY... [WITNESS FILTERS] [--cache FILE]
       custom-ir query INDEX --stats [--top-globals N] [--format text|json]
       custom-ir query INDEX --list-functions [--format text|json] [--overlay PATH]
       custom-ir query INDEX --open-breakdown [--by-loss] [--limit N|--all-witnesses] [--format text|json] [--cache FILE]
       custom-ir query INDEX [--cache FILE] --batch [--keep-going] [--batch-format text|jsonl]
       custom-ir query INDEX --write-query-cache OUTPUT
       custom-ir query INDEX --global-struct|--who-touches|--xrefs SELECTOR (--pe|--elf|--real|--n64) PATH [--base HEX]
       custom-ir query INDEX --refs-from FUNC --preview (--pe|--elf|--real|--n64) PATH [--base HEX]
       custom-ir query INDEX (--pe|--elf|--real|--n64) PATH --literals PATTERN [--encoding all|utf8|utf16le|utf16be] [--ignore-case] [--scope readonly|initial] [--referenced] [--limit N] [--result-offset N] [--format text|json]
       custom-ir query INDEX (--pe|--elf|--real|--n64) PATH --batch [--keep-going] [--batch-format text|jsonl]  (stdin lines may pass --literals ...)
       custom-ir query INDEX QUERY... [--overlay PATH] [--project DIR] [--allow-sha1-mismatch]
       custom-ir query INDEX --indirect-sites [SELECTOR] [--trace FILE]
       custom-ir query INDEX --layout SELECTOR [--trace FILE [--trace-base HEX] [--snapshot FILE]]

Query an existing snapshot without lifting. --cache (also --cached-query) reads
an explicit, source-checked query cache. --write-query-cache creates a new file without
replacing any existing path. --batch reads one JSON array of flags per line,
runs them in one session, and concatenates the normal query output. In text
mode --keep-going prints line errors and continues. JSONL always continues and
emits one object per input line: either {\"ok\":true,\"output\":\"...\"} or
{\"ok\":false,\"error\":\"...\"}.
Example: printf '%s\\n' '[\"--function\", \"0x1234\", \"--format\", \"json\"]' | custom-ir query INDEX --batch --batch-format jsonl
An explicit --overlay wins over a project's overlay.json; image SHA-1 must
match unless --allow-sha1-mismatch is set.

Queries and filters:";

/// Return true iff a subcommand parser rejected `--help` or `-h` itself as an
/// unrecognized option (meaning every preceding flag was valid and `--help` was
/// neither a flag value nor positioned after `--`).
pub(crate) fn is_help_option_error(error: &str) -> bool {
    let first = error.lines().next().unwrap_or("");
    // Strip trailing "; try ..." advice so `"unknown option \"--bogus\"; try --help"`
    // is NEVER mistaken for a help request.
    let head = first.split(';').next().unwrap_or(first).trim();
    matches!(
        head,
        "unknown option --help"
            | "unknown option -h"
            | "unknown option \"--help\""
            | "unknown option \"-h\""
            | "unknown audit option --help"
            | "unknown audit option -h"
            | "unknown why option --help"
            | "unknown why option -h"
            | "unknown or repeated trace-audit option --help"
            | "unknown or repeated trace-audit option -h"
            | "unknown or repeated trace-diff option --help"
            | "unknown or repeated trace-diff option -h"
            | "unexpected challenge argument \"--help\""
            | "unexpected challenge argument \"-h\""
    ) || (head.starts_with("unknown overlay command or option ")
        && (head.ends_with(" --help") || head.ends_with(" -h")))
        || (head.starts_with("unknown workspace ")
            && (head.ends_with(" argument \"--help\"") || head.ends_with(" argument \"-h\"")))
}

fn version() -> ExitCode {
    let text = format!(
        "custom-ir {} (IRPB v{}, schema V{}, qidx v{})\n",
        env!("CARGO_PKG_VERSION"),
        ir_protocol::transport::protocol::VERSION,
        ir_index::CURRENT_SCHEMA_VERSION,
        ir_index::QIDX_VERSION,
    );
    finish("version", stdout(|out| out.write_all(text.as_bytes()).map_err(|e| e.to_string())))
}

/// Run the CLI on `args` (without the program name). Exit status: 0 on success;
/// 1 on an error or (for `opt`/`verify`/`check`) a counterexample; 2 on a `verify`/`check`
/// error, and for `check` an unknown query.
pub fn run(args: impl IntoIterator<Item = OsString>) -> ExitCode {
    let mut args = args.into_iter();
    let command = args.next();
    let rest: Vec<OsString> = args.collect();
    let first_is_help = rest.first().is_some_and(|arg| arg == "--help" || arg == "-h");
    match command.as_ref().map(|c| (c.to_str(), c)) {
        None | Some((Some("help" | "--help" | "-h"), _)) => help(rest.first()),
        Some((Some("--version" | "-V"), _)) => version(),
        Some((Some("inspect"), _)) => finish("inspect", strings(rest).and_then(|args| stdout(|out| inspect::run_to(args.into_iter(), out)))),
        Some((Some("elf" | "pe"), _)) if rest.is_empty() || first_is_help => help(command.as_ref()),
        Some((Some(command @ ("elf" | "pe")), _)) => finish_code(command, 2, strings(rest).and_then(|args| {
            stdout(|out| inspect::run_to(std::iter::once(format!("--{command}")).chain(args), out))
        })),
        Some((Some("query"), _)) if first_is_help => {
            help(Some(&OsString::from("query")))
        }
        Some((Some("query"), _)) => {
            finish("query", strings(rest).and_then(|args| stdout(|out| query::run(args, io::stdin().lock(), out))))
        }
        Some((Some("audit"), _)) if rest.is_empty() || first_is_help => help(command.as_ref()),
        Some((Some("audit"), _)) => finish("audit", strings(rest).and_then(|args| stdout(|out| audit::run(args, out)))),
        Some((Some("read-bytes"), _)) if rest.is_empty() || first_is_help => help(command.as_ref()),
        Some((Some("read-bytes"), _)) => finish("read-bytes", strings(rest).and_then(|args| stdout(|out| image_bytes::run(args, out)))),
        Some((Some("disasm"), _)) if rest.is_empty() || first_is_help => help(command.as_ref()),
        Some((Some("disasm"), _)) => finish("disasm", strings(rest).and_then(|args| stdout(|out| disasm::run(args, out)))),
        Some((Some("export-lean"), _)) if rest.is_empty() || first_is_help => help(command.as_ref()),
        Some((Some("export-lean"), _)) => finish("export-lean", strings(rest).and_then(|args| stdout(|out| export_lean::run(args, out)))),
        Some((Some("search-image"), _)) if rest.is_empty() || first_is_help => help(command.as_ref()),
        Some((Some("search-image"), _)) => finish("search-image", strings(rest).and_then(|args| stdout(|out| search_image::run(args, out)))),
        Some((Some("eval"), _)) if rest.is_empty() || first_is_help => help(command.as_ref()),
        Some((Some("eval"), _)) => finish("eval", strings(rest).and_then(|args| stdout(|out| eval::run(args, out)))),
        Some((Some("opt"), _)) if rest.is_empty() || first_is_help => help(command.as_ref()),
        Some((Some("opt"), _)) => {
            let result = strings(rest).and_then(|args|
                CliOutput::run_to_verdict(io::stdout().lock(), |out| opt::run(args, out)));
            finish("opt", result.and_then(opt::Outcome::into_result))
        }
        Some((Some("trace-diff"), _)) if rest.is_empty() || first_is_help => help(command.as_ref()),
        Some((Some("trace-diff"), _)) => finish("trace-diff", strings(rest).and_then(|args| stdout(|out| trace_diff::run(args, out)))),
        Some((Some("trace"), _)) if rest.is_empty() || first_is_help => help(command.as_ref()),
        Some((Some("trace"), _)) => finish("trace", strings(rest).and_then(|args| stdout(|out| trace_import::run(args, out)))),
        Some((Some("runtime"), _)) if rest.is_empty() || first_is_help => help(command.as_ref()),
        Some((Some("runtime"), _)) => match strings(rest).and_then(|args| {
            CliOutput::run_to_verdict(io::stdout().lock(), |out| runtime::run(args, out))
        }) {
            Ok(code) => code,
            Err(error) if is_help_option_error(&error) => help(command.as_ref()),
            Err(error) => {
                eprintln!("custom-ir runtime: {error}");
                ExitCode::from(2)
            }
        },
        Some((Some("trace-audit"), _)) if rest.is_empty() || first_is_help => help(command.as_ref()),
        Some((Some("trace-audit"), _)) => match strings(rest).and_then(|args|
            CliOutput::run_to_verdict(io::stdout().lock(), |out| trace_audit::run(args, out))) {
            Ok(true) => ExitCode::SUCCESS,
            Ok(false) => ExitCode::FAILURE,
            Err(error) => finish("trace-audit", Err(error)),
        },
        Some((Some("diff"), _)) if first_is_help => {
            help(Some(&OsString::from("diff")))
        }
        Some((Some("diff"), _)) => finish("diff", stdout(|out| diff::run(&rest, out))),
        Some((Some("scorecard"), _)) if first_is_help => help(command.as_ref()),
        Some((Some("scorecard"), _)) => finish("scorecard", stdout(|out| scorecard::run(&rest, out))),
        Some((Some("mcp"), _)) if first_is_help => help(command.as_ref()),
        Some((Some("mcp"), _)) => {
            finish("mcp", strings(rest).and_then(|args| stdout(|out| mcp::run(args, io::stdin().lock(), out))))
        }
        Some((Some("overlay"), _)) => finish("overlay", strings(rest).and_then(|args| stdout(|out| overlay::run(args, out)))),
        Some((Some("patch"), _)) => finish("patch", strings(rest).and_then(|args| stdout(|out| patch::run(args, out)))),
        Some((Some("workspace"), _)) => finish("workspace", strings(rest).and_then(|args| stdout(|out| workspace::run(args, out)))),
        Some((Some("n64"), _)) => finish_code("n64", 2, stdout(|out| {
            n64::run(rest, out, &mut io::stderr().lock()).map_err(|error| error.to_string())
        })),
        Some((Some("verify"), _)) => {
            let args = match verdict_args(&rest, verify::write_error) {
                Ok(args) => args,
                Err(error) => return verify_failed(&error),
            };
            // The exit status is the verdict: a reader that closes stdout early
            // must not turn a counterexample or an error into success.
            match CliOutput::run_to_verdict(io::stdout().lock(), |out| verify::run_to(&args, out)) {
                Err(error) if is_help_option_error(&error) => help(command.as_ref()),
                Err(error) => verify_failed(&error),
                Ok(verify::Outcome::Success) => ExitCode::SUCCESS,
                Ok(verify::Outcome::Counterexample) => ExitCode::from(1),
                Ok(verify::Outcome::NotProved) => ExitCode::from(2),
            }
        }
        Some((Some("compare"), _)) if rest.is_empty() || first_is_help => help(command.as_ref()),
        Some((Some("compare"), _)) => match strings(rest).and_then(|args|
            CliOutput::run_to_verdict(io::stdout().lock(), |out| compare::cli(args, out))) {
            Ok(code) => ExitCode::from(code),
            Err(error) if is_help_option_error(&error) => help(command.as_ref()),
            Err(error) => {
                eprintln!("custom-ir compare: {error}");
                ExitCode::from(2)
            }
        },
        Some((Some("proof"), _)) => match strings(rest).and_then(|args|
            CliOutput::run_to_verdict(io::stdout().lock(), |out| proof::run_to(&args, out))) {
            Ok(code) => ExitCode::from(code),
            Err(error) if is_help_option_error(&error) => help(command.as_ref()),
            Err(error) => {
                eprintln!("custom-ir proof: {error}");
                ExitCode::from(2)
            }
        },
        Some((Some("check"), _)) => {
            let args = match verdict_args(&rest, check::write_error) {
                Ok(args) => args,
                Err(error) => return check_failed(&error),
            };
            match CliOutput::run_to_verdict(io::stdout().lock(), |out| check::run_to(&args, out)) {
                Err(error) if is_help_option_error(&error) => help(command.as_ref()),
                Err(error) => check_failed(&error),
                Ok(check::Outcome::Holds) => ExitCode::SUCCESS,
                Ok(check::Outcome::Refuted) => ExitCode::from(1),
                Ok(check::Outcome::Unknown) => ExitCode::from(2),
            }
        }
        Some((Some("challenge" | "why"), _)) if rest.is_empty() || first_is_help => help(command.as_ref()),
        Some((Some("challenge"), _)) => match strings(rest).and_then(|args|
            CliOutput::run_to_verdict(io::stdout().lock(), |out| challenge::run(args, out))) {
            Ok(check::Outcome::Holds) => ExitCode::SUCCESS,
            Ok(check::Outcome::Refuted) => ExitCode::from(1),
            Ok(check::Outcome::Unknown) => ExitCode::from(2),
            Err(error) if is_help_option_error(&error) => help(command.as_ref()),
            Err(error) => {
                eprintln!("custom-ir challenge: {error}");
                ExitCode::from(2)
            }
        },
        Some((Some("why"), _)) => finish("why", strings(rest).and_then(|args| stdout(|out| why::run(args, out)))),
        Some((Some("learn"), _)) if first_is_help => help(command.as_ref()),
        Some((Some("learn"), _)) => finish("learn", stdout(|out| learn::run(&rest, out))),
        Some((_, other)) => finish("", Err(format!("unknown command {other:?}\n\n{USAGE}"))),
    }
}

fn help(command: Option<&OsString>) -> ExitCode {
    let text = match command.map(|c| (c.to_str(), c)) {
        None | Some((Some("help" | "--help" | "-h"), _)) => USAGE,
        Some((Some("inspect" | "elf" | "pe"), _)) => {
            return finish("help", stdout(|out| inspect::run_to(["--help".to_owned()].into_iter(), out)));
        }
        Some((Some("query"), _)) => {
            return finish("help", stdout(|out| {
                writeln!(out, "{QUERY_USAGE}\n{}", ir_index::driver::QUERY_USAGE).map_err(|e| e.to_string())
            }));
        }
        Some((Some("audit"), _)) => audit::USAGE,
        Some((Some("read-bytes"), _)) => image_bytes::USAGE,
        Some((Some("disasm"), _)) => disasm::USAGE,
        Some((Some("export-lean"), _)) => export_lean::USAGE,
        Some((Some("search-image"), _)) => search_image::USAGE,
        Some((Some("eval"), _)) => eval::USAGE,
        Some((Some("opt"), _)) => opt::USAGE,
        Some((Some("trace-audit"), _)) => trace_audit::USAGE,
        Some((Some("trace-diff"), _)) => trace_diff::USAGE,
        Some((Some("trace"), _)) => trace_import::USAGE,
        Some((Some("runtime"), _)) => runtime::USAGE,
        Some((Some("diff"), _)) => diff::USAGE,
        Some((Some("scorecard"), _)) => scorecard::USAGE,
        Some((Some("mcp"), _)) => mcp::USAGE,
        Some((Some("overlay"), _)) => overlay::USAGE,
        Some((Some("patch"), _)) => patch::USAGE,
        Some((Some("workspace"), _)) => workspace::USAGE,
        Some((Some("verify"), _)) => {
            let mut sink = Vec::new();
            return match verify::run_to(&["--help"], &mut sink) {
                Ok(_) => finish("help", stdout(|out| out.write_all(&sink).map_err(|e| e.to_string()))),
                Err(error) => verify_failed(&error.to_string()),
            };
        }
        Some((Some("check"), _)) => check::USAGE,
        Some((Some("compare"), _)) => compare::USAGE,
        Some((Some("proof"), _)) => proof::USAGE,
        Some((Some("challenge"), _)) => challenge::USAGE,
        Some((Some("why"), _)) => why::USAGE,
        Some((Some("n64"), _)) => return finish("help", stdout(|out| n64::usage(out).map_err(|e| e.to_string()))),
        Some((Some("learn"), _)) => learn::USAGE,
        Some((_, other)) => return finish("help", Err(format!("unknown command {other:?}\n\n{USAGE}"))),
    };
    finish("help", stdout(|out| writeln!(out, "{text}").map_err(|e| e.to_string())))
}

fn strings(args: Vec<OsString>) -> Result<Vec<String>, String> {
    args.into_iter()
        .map(|arg| arg.into_string().map_err(|arg| format!("argument {arg:?} is not UTF-8")))
        .collect()
}

fn verdict_args<'a>(
    rest: &'a [OsString],
    emit_error: impl FnOnce(&[Cow<'a, str>], &mut CliOutput<io::StdoutLock<'static>>, &str) -> Result<(), String>,
) -> Result<Vec<&'a str>, String> {
    let args: Result<Vec<_>, _> = rest.iter().map(|arg| {
        arg.to_str().ok_or_else(|| format!("argument {arg:?} is not UTF-8"))
    }).collect();
    if let Err(error) = &args
        && wants_json(rest.iter().map(|arg| arg.to_str())) {
        let display: Vec<_> = rest.iter().map(|arg| arg.to_string_lossy()).collect();
        stdout(|out| emit_error(&display, out, error))?;
    }
    args
}

fn wants_json<'a>(args: impl Iterator<Item = Option<&'a str>>) -> bool {
    // Detect the request even when parsing fails before reaching --format.
    let mut args = args.peekable();
    while let Some(arg) = args.next() {
        if arg == Some("--format") && args.peek() == Some(&Some("json")) { return true; }
    }
    false
}

fn stdout(render: impl FnOnce(&mut CliOutput<io::StdoutLock<'static>>) -> Result<(), String>) -> Result<(), String> {
    CliOutput::run(io::stdout().lock(), render)
}

fn finish(command: &str, result: Result<(), String>) -> ExitCode {
    finish_code(command, 1, result)
}

fn finish_code(command: &str, err_code: u8, result: Result<(), String>) -> ExitCode {
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) if !command.is_empty() && command != "help" && is_help_option_error(&error) => {
            help(Some(&OsString::from(command)))
        }
        Err(error) => {
            let prefix = if command.is_empty() { String::new() } else { format!(" {command}") };
            eprintln!("custom-ir{prefix}: {error}");
            ExitCode::from(err_code)
        }
    }
}

fn verify_failed(error: &dyn std::fmt::Display) -> ExitCode {
    eprintln!("custom-ir verify: {error}");
    ExitCode::from(2)
}

fn check_failed(error: &dyn std::fmt::Display) -> ExitCode {
    let _ = check::write_text_error(&mut io::stderr().lock(), error);
    ExitCode::from(2)
}
