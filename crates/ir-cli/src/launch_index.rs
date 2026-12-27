//! Thin argument conversion for the two archive commands. No analysis lives here.
use ir_sdk::{
    Elf64, Gba, N64, Pe64, Program, ReportFormat, Target,
    index::{
        EmbeddedFixture, FrameContract, GbaLoadPolicy, IndexBuildOptions, IndexBuildRequest,
        IndexOutput, Replay, open_index,
        query::{self, QueryRequest, Resources},
        trace::{self, AuditStatus, TraceAuditRequest},
    },
};
use std::{
    collections::BTreeSet,
    error::Error,
    ffi::{OsStr, OsString},
    io,
    path::{Path, PathBuf},
    process::ExitCode,
};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

pub(crate) fn help_index() -> &'static str {
    "Usage:
  custom-ir index elf PATH --index-out INDEX [OPTIONS]
  custom-ir index pe PATH --index-out INDEX [OPTIONS]
  custom-ir index gba --checkout DIR --index-out INDEX [OPTIONS]
  custom-ir index gba --rom ROM [--symbols ELF] --index-out INDEX [OPTIONS]
  custom-ir index n64 ROM --index-out INDEX [OPTIONS]

Build:
  --profile-out FILE                  Write the JSON build profile
  --project DIR                       Bind validated project declarations
  --overlay FILE                      Bind a presentation overlay
  --jobs N                            Workers (0: available parallelism)
  --max-functions N                   Bound discovered functions
  --symbol NAME | --entry HEX         Select a root (repeatable)
  --index-private-stack-values        Track ABI-private local values
  --strict-flat-memory                Disable ABI-private stack assumptions
  --sat-indirect                      Use SAT indirect-target resolution
  --replay [--source INDEX]           Record replay data; optionally reuse a prior archive

ELF / PE:
  --index-exports                     Save linkable export summaries
  --link NAME=INDEX                   Bind a library index (repeatable)
  --import-callbacks                  Include authenticated callback partitions
  --observed-vptr-stability           Opt into observed vptr stability
  --assume-default-mxcsr              Assume default MXCSR state

Cartridges:
  --mode arm|thumb                    Required with numeric GBA entries
  --assume-aligned-loads              Opt into aligned GBA or N64 loads
  --n64-immutable-payload             Assume all mapped boot bytes immutable
  --n64-immutable-rodata START..END   Immutable mapped boot range (repeatable)
  --n64-seed-parameter-tables         Require project code and immutable ranges

Profiling fixtures: index gba --fixture thumb, index n64 --fixture
Offline profile queries: index --query INDEX --stats [--top-globals N]
  or --function SELECTOR, --who-touches ADDRESS, --global-struct SYMBOL, --callers SYMBOL
"
}

pub(crate) fn help_trace_audit() -> &'static str {
    "Usage: custom-ir trace-audit INDEX TRACE [--format text|json]
Exit 0: consistent, 1: discrepancies, 2: invalid input.
"
}

fn text(s: &OsStr) -> Result<&str> {
    s.to_str()
        .ok_or_else(|| "expected UTF-8 option or selector".into())
}
fn parse_count(flag: &str, value: &OsStr) -> Result<usize> {
    let raw = text(value)?;
    raw.parse()
        .map_err(|_| format!("{flag} expects a nonnegative decimal integer, got {raw:?}").into())
}
fn hex(flag: &str, s: &str) -> Result<u64> {
    let digits = s
        .strip_prefix("0x")
        .or_else(|| s.strip_prefix("0X"))
        .unwrap_or(s);
    u64::from_str_radix(digits, 16)
        .map_err(|_| format!("{flag} expects hexadecimal addresses, got {s:?}").into())
}
fn wide(pc: u64) -> u64 {
    u32::try_from(pc).map_or(pc, |v| v as i32 as i64 as u64)
}

fn run(
    args: &[OsString],
    name: &str,
    help: &str,
    command: fn(&[OsString]) -> Result<ExitCode>,
) -> ExitCode {
    if args.iter().any(|a| a == "--help" || a == "-h") {
        print!("{help}");
        return ExitCode::SUCCESS;
    }
    match command(args) {
        Ok(code) => code,
        Err(e) => {
            eprintln!("custom-ir {name}: {e}\nTry 'custom-ir {name} --help'.");
            ExitCode::from(2)
        }
    }
}

pub(crate) fn run_index(args: &[OsString]) -> ExitCode {
    run(args, "index", help_index(), index)
}
pub(crate) fn run_trace_audit(args: &[OsString]) -> ExitCode {
    run(args, "trace-audit", help_trace_audit(), audit)
}

fn audit(args: &[OsString]) -> Result<ExitCode> {
    let [index, trace, rest @ ..] = args else {
        return Err("expected INDEX TRACE".into());
    };
    let format = match rest {
        [] => ReportFormat::Text,
        [flag, v] if flag == "--format" && v == "json" => ReportFormat::Json,
        [flag, v] if flag == "--format" && v == "text" => ReportFormat::Text,
        _ => return Err("expected --format text|json".into()),
    };
    let mut session = open_index(index)?;
    let index = session.report_snapshot()?;
    let trace = trace::load_trace(index, Path::new(trace), None)?;
    let report = trace::trace_audit(TraceAuditRequest {
        index,
        trace: &trace,
    })?;
    trace::write_audit(&report, format, &mut io::stdout().lock())?;
    Ok(match report.status {
        AuditStatus::Ok => ExitCode::SUCCESS,
        AuditStatus::Discrepancy => ExitCode::FAILURE,
    })
}

fn offline(args: &[OsString]) -> Result<ExitCode> {
    let [index, rest @ ..] = args else {
        return Err("--query requires INDEX and a selector".into());
    };
    let request =
        match rest {
            [flag] if flag == "--stats" => QueryRequest::Stats { top_globals: None },
            [stats, top, count] if stats == "--stats" && top == "--top-globals" => {
                QueryRequest::Stats {
                    top_globals: Some(parse_count("--top-globals", count)?),
                }
            }
            [flag, s] if flag == "--function" => QueryRequest::Function {
                selector: text(s)?.into(),
                verbose: false,
            },
            [flag, s] if flag == "--callers" => QueryRequest::Callers {
                selector: text(s)?.into(),
                include_possible: false,
                witness_limit: None,
            },
            [flag, s] if flag == "--global-struct" => QueryRequest::GlobalStruct {
                selector: text(s)?.into(),
                offset: None,
                reads_only: false,
                writes_only: false,
                include_possible: false,
                selector_breakdown: false,
                witness_limit: None,
            },
            [flag, s] if flag == "--who-touches" => QueryRequest::WhoTouches {
                selector: text(s)?.into(),
                offset: None,
                reads_only: false,
                writes_only: false,
                include_possible: false,
                selector_breakdown: false,
                witness_limit: None,
            },
            _ => return Err(
                "expected --stats [--top-globals N], --function, --callers, --global-struct or --who-touches"
                    .into(),
            ),
        };
    query::execute(
        &mut open_index(index)?,
        request,
        Resources::default(),
        io::stdout().lock(),
    )?;
    Ok(ExitCode::SUCCESS)
}

struct Build<'a> {
    options: IndexBuildOptions,
    output: IndexOutput,
    project: Option<PathBuf>,
    links: Vec<(String, PathBuf)>,
    symbols: Vec<&'a str>,
    entries: Vec<u64>,
}
impl Build<'_> {
    fn program<'a, T: Target>(
        mut self,
        p: &'a Program<T>,
        root: impl Fn(u64) -> ir_sdk::Result<ir_sdk::FuncRef<'a, T, ir_sdk::Base>>,
    ) -> Result<ExitCode> {
        for name in self.symbols.drain(..) {
            self.options.roots.push(p.function_by_name(name)?.address());
        }
        for pc in self.entries.drain(..) {
            self.options.roots.push(root(pc)?.address());
        }
        self.publish(IndexBuildRequest::new(p))
    }
    fn publish(self, mut request: IndexBuildRequest<'_>) -> Result<ExitCode> {
        if !self.symbols.is_empty() || !self.entries.is_empty() {
            return Err("fixture roots cannot be overridden".into());
        }
        request.options = self.options;
        request.output = Some(self.output);
        request.project = self.project;
        request.links = self.links;
        let result = request.build()?;
        for diagnostic in result.diagnostics {
            eprintln!("index: {diagnostic:?}");
        }
        eprintln!(
            "indexed {} functions; {} SCCs reused, {} reanalyzed",
            result.artifact.functions.len(),
            result.replay.reused_sccs,
            result.replay.reanalyzed_sccs
        );
        Ok(ExitCode::SUCCESS)
    }
}

fn index(args: &[OsString]) -> Result<ExitCode> {
    let [kind, rest @ ..] = args else {
        return Err("expected elf, pe, gba or n64".into());
    };
    let kind = text(kind)?;
    if kind == "--query" {
        return offline(rest);
    }
    if !matches!(kind, "elf" | "pe" | "gba" | "n64") {
        return Err(format!("unknown target {kind:?}").into());
    }
    let mut args = rest.iter();
    let mut seen = BTreeSet::new();
    let (mut path, mut checkout, mut rom, mut symbols) = (None, None, None, None);
    let (mut archive, mut profile, mut overlay, mut project) = (None, None, None, None);
    let mut links = vec![];
    let mut roots = vec![];
    let mut entries = vec![];
    let mut opts = IndexBuildOptions::default();
    let mut source = None;
    let mut fixture = None;
    let mut mode = None;
    while let Some(arg) = args.next() {
        if !arg.as_encoded_bytes().starts_with(b"-") {
            if path.replace(arg).is_some() {
                return Err("expected only one image path".into());
            }
            continue;
        }
        let flag = text(arg)?;
        if !seen.insert(flag)
            && !matches!(
                flag,
                "--link" | "--symbol" | "--entry" | "--n64-immutable-rodata"
            )
        {
            return Err(format!("repeated {flag}").into());
        }
        let mut next = || {
            args.next()
                .filter(|v| !v.is_empty() && !v.as_encoded_bytes().starts_with(b"--"))
                .ok_or_else(|| format!("{flag} requires a value"))
        };
        match flag {
            "--index-out" => archive = Some(next()?),
            "--profile-out" => profile = Some(next()?.into()),
            "--overlay" => overlay = Some(next()?.into()),
            "--project" => project = Some(next()?.into()),
            "--checkout" if kind == "gba" => checkout = Some(Path::new(next()?)),
            "--rom" if kind == "gba" => rom = Some(Path::new(next()?)),
            "--symbols" if kind == "gba" => symbols = Some(Path::new(next()?)),
            "--mode" if kind == "gba" => {
                mode = Some(match text(next()?)? {
                    "arm" => false,
                    "thumb" => true,
                    _ => return Err("--mode expects arm or thumb".into()),
                })
            }
            "--symbol" => roots.push(text(next()?)?),
            "--entry" => entries.push(hex(flag, text(next()?)?)?),
            "--fixture" if kind == "n64" => fixture = Some(EmbeddedFixture::N64),
            "--fixture" if kind == "gba" => {
                fixture = Some(match text(next()?)? {
                    "thumb" => EmbeddedFixture::Thumb,
                    "arm" => EmbeddedFixture::Arm,
                    _ => return Err("expected --fixture thumb or arm".into()),
                })
            }
            "--link" => {
                let (name, file) = text(next()?)?
                    .split_once('=')
                    .filter(|(k, p)| !k.is_empty() && !p.is_empty())
                    .ok_or("expected --link NAME=INDEX")?;
                links.push((name.into(), file.into()));
            }
            "--jobs" => {
                let jobs = parse_count(flag, next()?)?;
                opts.jobs = if jobs == 0 {
                    std::thread::available_parallelism()?.get()
                } else {
                    jobs
                };
            }
            "--max-functions" => opts.max_functions = Some(parse_count(flag, next()?)?),
            "--index-exports" => opts.index_exports = true,
            "--index-private-stack-values" => opts.private_stack_values = true,
            "--assume-default-mxcsr" => opts.assume_default_mxcsr = true,
            "--strict-flat-memory" => opts.frame = FrameContract::StrictFlatMemory,
            "--sat-indirect" => opts.sat_indirect = true,
            "--import-callbacks" => opts.import_callbacks = true,
            "--observed-vptr-stability" => opts.observed_vptr_stability = true,
            "--assume-aligned-loads" if kind == "gba" => {
                opts.gba_loads = GbaLoadPolicy::AssumeAligned
            }
            "--assume-aligned-loads" => opts.assume_aligned_loads = true,
            "--n64-immutable-payload" => opts.n64_immutable_payload = true,
            "--n64-immutable-rodata" => {
                let (start, end) = text(next()?)?
                    .split_once("..")
                    .ok_or("--n64-immutable-rodata expects START..END")?;
                opts.n64_immutable_rodata
                    .push(wide(hex(flag, start)?)..wide(hex(flag, end)?));
            }
            "--n64-seed-parameter-tables" => opts.n64_seed_parameter_tables = true,
            "--replay" => opts.replay = Replay::Record,
            "--source" => source = Some(next()?),
            _ => return Err(format!("unknown {kind} option {flag:?}").into()),
        }
    }
    if let Some(source) = source {
        if !seen.contains("--replay") {
            return Err("--source requires --replay".into());
        }
        opts.replay = Replay::From(source.into());
    }
    if kind == "gba" && mode.is_some() == entries.is_empty() {
        return Err("numeric GBA --entry and --mode arm|thumb must be used together".into());
    }
    let mut output = IndexOutput::new(archive.ok_or("missing --index-out INDEX")?);
    output.profile = profile;
    output.overlay = overlay;
    let build = Build {
        options: opts,
        output,
        project,
        links,
        symbols: roots,
        entries,
    };
    if let Some(mode) = fixture {
        if path.is_some() || rom.is_some() || checkout.is_some() || symbols.is_some() {
            return Err("--fixture cannot be combined with a real image".into());
        }
        return build.publish(IndexBuildRequest::fixture(mode));
    }
    if kind == "gba" {
        if path.is_some() {
            return Err("use --checkout DIR or --rom ROM [--symbols ELF]".into());
        }
        let p = match (checkout, rom, symbols) {
            (Some(dir), None, None) => Program::<Gba>::open_gba(
                dir.join("pokeemerald.gba"),
                Some(&dir.join("pokeemerald.elf")),
            )?,
            (None, Some(rom), symbols) => Program::<Gba>::open_gba(rom, symbols)?,
            _ => return Err("choose --checkout DIR or --rom ROM [--symbols ELF]".into()),
        };
        return build.program(&p, |pc| {
            if mode == Some(true) {
                p.thumb_function(pc)
            } else {
                p.arm_function(pc)
            }
        });
    }
    let image = path.ok_or("missing input image path")?;
    match kind {
        "elf" => {
            let p = Program::<Elf64>::open_elf(image)?;
            build.program(&p, |pc| p.function(pc))
        }
        "pe" => {
            let p = Program::<Pe64>::open_pe(image)?;
            build.program(&p, |pc| p.function(pc))
        }
        "n64" => {
            let p = Program::<N64>::open_n64(image)?;
            build.program(&p, |pc| p.fr0_function(wide(pc)))
        }
        _ => unreachable!(),
    }
}
