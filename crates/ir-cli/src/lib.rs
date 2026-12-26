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
mod concolic;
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
       custom-ir help [COMMAND] | custom-ir --help | custom-ir -h
       custom-ir --version | custom-ir -V

Try the built-in Thumb fixture: custom-ir inspect --fixture thumb --format brief
Prove a demo against an IR spec: custom-ir verify --demo GetCameraCoords --sat

Inspect machine code:
  inspect       Lift functions, show pseudocode or build an index
  elf PATH      Short for inspect --elf PATH (x86-64 ELF64)
  pe PATH       Short for inspect --pe PATH (x86-64 PE32+ EXE or DLL)
  n64 PATH      Inspect or index the big-endian VR4300 boot payload
  read-bytes    Preview mapped image bytes, not live memory
  disasm        Decode mapped instructions around a guest address
  search-image  Find text, hex bytes or pointers in the mapped image

Read saved evidence:
  query INDEX   Search an index, e.g. custom-ir query INDEX --stats
  diff          Compare two indexes without lifting either image
  scorecard     Extract metrics from an index
  audit         Check callers, arithmetic, ROM table targets or global writes
  why           Explain indirect sites, guarded returns, retained calls or proofs

Run and check functions:
  eval          Interpret guest functions, recorded call sites or standalone IR
  opt           Verify and optionally optimize a standalone L1 function
  check         Query reachability, bounds, assertions, dependencies or sinks
  concolic      Explore paths, indirect targets and traps with sat-smt bitvectors
  compare       Check a shared property or compare two functions under a contract
  verify        Prove or test a guest against an IR spec and explicit interface
  proof         Check lemmas, cross call frames, propose premises or compare functions
  challenge     Check a claim at a specific phase of a machine instruction
  learn         Infer a finite state machine under an input contract
  export-lean   Emit Lean 4 definitions for one or two functions; does not run Lean

Work with images and agents:
  overlay       Manage names, types and notes without changing machine code
  patch         Manage fixed-length edits in JSON or export a new binary
  workspace     Plan refreshes and manage accepted premises
  mcp           Serve JSON-RPC tools on stdin/stdout; disk writes and live control are opt-in

Observe executions:
  runtime       Plan probes or control Linux x86-64, mGBA or GDB RSP targets
  trace         Import JSONL observations as an image-bound v2 trace
  trace-audit   Check observed transfers against indexed indirect sites
  trace-diff    Compare two captures of the same image

Live operations may execute or modify the target. Use only trusted inputs.
--version prints the CLI, adapter protocol, index schema and query cache versions.

Use --real DIR or --real --checkout DIR for a matched cartridge ELF and ROM.
With --real alone the directory comes from $POKEEMERALD_DIR. For inspect
--hardware use --checkout DIR. Missing images are an error.";

/// Usage of `custom-ir query`, followed by the shared query flags.
pub const QUERY_USAGE: &str = "\
Usage: custom-ir query INDEX QUERY... [OPTIONS]
       custom-ir query INDEX --batch [--batch-format text|jsonl] [--keep-going] [OPTIONS]
       custom-ir query INDEX --write-query-cache OUTPUT

Read recorded functions, calls and memory accesses without rebuilding the index.
Example: custom-ir query app.index --stats --top-globals 10 --format json

Start with --list-functions or --find PATTERN to pick a target. With just INDEX,
query prints text statistics. You can also put --index INDEX first.
  --cache FILE          Read a query cache checked against this index's SHA-256
                        (alias --cached-query). Keep the original index available.
  --write-query-cache OUTPUT
                        Create a cache only. OUTPUT must not already exist.
  --unmodeled           List functions with locally unmodeled instructions.
                        Use alone, with only --cache FILE and --format text|json.

Names and runtime observations:
  --project DIR         Use a matching project's annotations and optional overlay.json.
  --overlay PATH        Read this overlay instead of the project's overlay.
  --allow-sha1-mismatch Allow a different image hash for display labels only.
                        The overlay base and any supplied image must still match.
  --trace FILE          Add observed edges to --indirect-sites or activity to
                        --layout. For --touches, keep only observed function entries.
  --trace-base HEX      Static image base for --trace. Defaults to the index base;
                        supply it for an x86 index with no recorded placement.
  --snapshot FILE       Add snapshots to --layout with --trace. Use an ir-trace v2
                        file for the same image and module base, with distinct IDs.

Image options (custom-ir query only):
  Choose --elf FILE, --pe FILE, --n64 ROM or --real [PATH] matching INDEX.
  --base HEX sets the ELF PIE or PE load address (defaults: 0x555555554000
  for PIE, preferred base for PE). --real accepts a GBA ROM or ELF/ROM directory;
  omit PATH for the configured checkout or use --real --checkout DIR.
  --who-touches and --global-struct add initial bytes when available. --xrefs
  adds a preview and raw pointer candidates (at most 50, even with --all-witnesses).
  --indirect-tables can check slot candidates against image words.
  --refs-from TARGET --preview
      Show up to 64 initial bytes at each concrete referenced address.
  --field-search +0xN --include-local-displacements --function TARGET
      Also lift 1 to 8 functions (repeat --function; ELF/PE only, no batch).
      Show up to 200 candidates per function, separate from indexed results.
      The base need not be a parameter. --limit does not cap this extra scan.
  --literals PATTERN    Search the image for text and join indexed references.
      --encoding all|utf8|utf16le|utf16be   Default all; max 512 bytes per encoding.
      --ignore-case     Fold ASCII letters only (default: case-sensitive).
      --scope readonly|initial   Default readonly. Use initial to include mutable
                        image bytes, including N64 boot RAM.
      --referenced      Keep only hits with recorded references, not mere possible
                        overlaps. No recorded reference does not prove absence.
      --result-offset N Skip N matches (default 0). --limit N shows at most N
                        (default all in text, 50 in JSON; scan cap 4096 matches).
      Use --format text|json and --cache FILE as needed. Run separately from
      other queries; no project, overlay or trace options on a single search.

Batch input:
  --batch               Read one JSON array of option strings per stdin line.
                        Put image, cache, overlay and trace options on the command
                        line. Put query flags (including --literals) on each line.
  --batch-format text   Default: skip blank lines, concatenate output and stop
                        on the first error. Earlier output may already be visible.
  --keep-going          In text mode, print line errors to stdout and continue.
  --batch-format jsonl  Always continue. Each line, even a blank one, gets
                        {\"ok\":true,\"output\":\"...\"} or {\"ok\":false,\"error\":\"...\"}.
                        Output is a string even for a JSON query. In either
                        continuing mode, line errors alone do not fail the batch.
  printf '%s\\n' '[\"--stats\"]' '[\"--failures\"]' | custom-ir query app.index --batch";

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

/// Run the CLI on `args` without the program name. Exit codes depend on the command.
/// `verify`, `check` and `challenge` distinguish refutations (1) from errors or
/// unmet proof requirements (2). Inspect the verdict before treating success as proof.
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
        Some((Some("concolic"), _)) if rest.is_empty() || first_is_help => help(command.as_ref()),
        Some((Some("concolic"), _)) => {
            finish("concolic", strings(rest).and_then(|args| stdout(|out| concolic::run(args, out))))
        }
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
        Some((Some("concolic"), _)) => concolic::USAGE,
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
