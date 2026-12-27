use super::*;

use crate::format::TextFormat;
use ir_workbench::workspace::Package;
use parse::{number, positive};
use request::ImageKind;

pub const USAGE: &str = "\
Check reachability, values or dependencies in one function, or list local effects.
Usage: custom-ir check INPUT QUERY... [OPTIONS]
       custom-ir check INPUT --emit-ir [OPTIONS]
Example: custom-ir check --elf app.elf --symbol masked_result --assert 'return:rax <= 31' --require-reachable

Inputs (choose one):
  --ir FILE                       Text IR with no immutable image bytes.
  --elf FILE | --pe FILE          Linux x86-64 ELF64 or Windows PE32+ EXE/DLL.
  --real [DIR]                    Matched GBA cartridge ELF and ROM. Omit DIR for
                                  the configured checkout or use --real --checkout DIR.
  --n64 PATH (--entry 0xPC | --symbol NAME)   N64 O32 ROM and boot code address or project name.
  For ELF, PE or GBA add --symbol NAME or --entry ADDR (decimal or 0xPC[/ctxN]).
  Use an absolute loaded address. GBA accepts a Thumb bit or ELF mapping.
  --base HEX                      Place a position-independent ELF or rebase a PE.
  --patch FILE.json               Analyze a patched image in memory, not the file.
                                  No project, summaries, index, inlining or seed export.

Sites and values:
  --emit-ir                       Print the checked function before any queries,
                                  with register names on images. Can be used alone.
  bbN identifies a block terminator; %N is an IR value. With --ir you can also
  use block labels and %names. Instead of a value, use regN or a machine register
  name (quote MIPS names like '$v0'). The check looks for the last write or an
  unoverwritten read in that block or along a single chain of non-call predecessors.
  return selects a unique explicit or frame-proved machine return. For --bounds
  return:REG it joins all such exits; one returning witness suffices.

Queries (repeatable):
  --reach bbN|0xPC|return         Find an entry witness or prove the site unreachable.
                                  Use a machine PC only with an image.
  --bounds bbN:%V                 Report unsigned and signed bounds and known bits.
                                  Loop bounds can be outer bounds without witnesses.
  --assert bbN:%V[OP RHS]         Check every run reaching the site. No OP means != 0.
      OP: == != < <= > >= (unsigned; also <u <=u >u >=u followed by a space)
      or s< s<= s> s>= (signed). Separate signed operators from names: %v s< 0.
      RHS: an in-range integer (decimal or 0x hex, optionally negative) or an
      in-scope value or register of the same width. Quote formulas containing
      comparisons, && or ||. Combine comparisons at one site; && binds tighter.
  --sink SELECTOR                 List reachability, witnesses and operand sets or bounds.
      trap: explicit traps, not implicit floating-point exceptions. device: device
      operations. indirect: indirect transfers except explicit or proved machine
      returns, plus recognized GBA register trampolines. block:bbN: one terminator.
      Only local sites count; inspect callees for transitive effects.
  --depends-on bbN:%V:INPUT       Can varying just INPUT change the value at bbN
      or whether a run reaches bbN versus returning without it? Compare two runs.
      INPUT: register, entry parameter (%N, %name, name or pN), or mem:ADDR:BYTES
      (decimal or 0x hex). Append [LO+COUNT] to a register or parameter to vary
      only those bits, numbered from the least significant bit.
      With --ram, fixed-address loads see fixed-address stores or entry bytes.
      Calls, device events, input callbacks and computed stores can lose precision.

Assumptions and analysis:
  --require-reachable  Require a replayed witness. Otherwise an assertion can be
                       proved even if its site is unreachable or reachability is unknown.
  --ram                Model ordinary byte RAM, including symbolic addresses and
                       aliasing stores on single runs. Other reads may be device replies
                       by default. Known read-only image bytes remain immutable.
  --private-stack      Assume private ABI stack locals on images. Add --ram to model
                       general RAM values outside the frame.
  --assume-default-mxcsr  ELF/PE: mask SSE exceptions, clear DAZ, FTZ and reserved
                       bits at modeled instructions. Rounding and flags stay dynamic.
  --assume-aligned-loads  N64: assume natural alignment for dynamic loads.
  --isa-safety                    Check conditional CPUID/XGETBV ISA-feature dispatch safety
                                  for one closed, acyclic x86-64 ELF/PE function (opt-in proof
                                  model; never an unconditional native-machine certificate).
                                  Exits 0 safe, 1 violation, 2 unknown/refused/error.
  --inline-depth N     GBA only, without overrides. Inline direct calls up to N levels
                       (default 0). Acyclic callees up to 64 blocks; expansion stops at
                       512 blocks or 8192 instructions. Retained calls are reported.
  --project DIR        Use an image-matched project or checked v5 proof package.
  --callee-summary DIR Use a v5 package instead of --project. Receipts imply RAM and
                       private stack. Guarded claims cover normal returns in their
                       checked domain; elsewhere the original callee runs.
  --index INDEX --use-caller-ranges
                       Restrict image --reach/--bounds to indexed caller ranges.
                       Check the reported scope before generalizing to other callers.
  --synthesize         Try checked recurrence invariants on residual loops for
                       --assert, --reach or --bounds and show the proof steps.
  --tactic-telemetry FILE  With --synthesize, create a new JSONL file of tactic outcomes.
  --emit-seed FILE     Save a replayed SMT witness to a new file for exactly one
                       --reach on an unmodified image, without project or summaries,
                       with inline depth at most 2.
  --format text|json   Default text. JSON emits one custom-ir-check-v3 report.

Positive limits (defaults shown):
  --max-blocks 64      Blocks in a projection.     --max-ops 512  Slice operations/work.
  --max-gates 100000   Bit-blasted gates.          --max-table-bytes 65536  Immutable bytes.
  --max-calls 512      Solver calls.               --max-ticks 200000000  Solver work.
  --max-steps 8192     Concrete replay steps.
  Repeated queries each get the calls and ticks left after shared preparation.
  Budget exhaustion is not a proof or counterexample.

Exit 2 if any query is unknown or errors; otherwise 1 for a refutation, dependence,
failed reachability requirement or unreachable reach/bounds/dependence/sink site;
otherwise 0. Witnesses and counterexamples require concrete replay.";

#[derive(Default)]
struct CliArgs<'a> {
    ir: Option<&'a Path>,
    real: bool,
    real_dir: Option<PathBuf>,
    checkout: Option<PathBuf>,
    executable: Option<(Kind, &'a Path)>,
    n64: Option<&'a Path>,
    entry: Option<&'a str>,
    symbol: Option<&'a str>,
    project: Option<&'a Path>,
    summaries: Option<&'a Path>,
    base: Option<u64>,
    patch_file: Option<&'a Path>,
    caller_index: Option<&'a Path>,
    use_caller_ranges: bool,
    format: TextFormat,
    emit_ir: bool,
    seed: Option<&'a Path>,
    telemetry: Option<&'a Path>,
    settings: BoundOptions,
    queries: Vec<(CheckKind, &'a str)>,
}

enum Input<'a> {
    Ir(&'a Path),
    Cartridge { checkout: Option<PathBuf>, root: ElfRoot<'a>, project: Option<Package<'a>> },
    N64 { path: &'a Path, root: ElfRoot<'a>, project: Option<Package<'a>> },
    Executable { path: &'a Path, kind: Kind, root: ElfRoot<'a>, base: Option<u64>, project: Option<Package<'a>> },
}

/// Run custom-ir check with arguments after the subcommand name.
pub fn run_to<T: AsRef<str>>(args: &[T], out: &mut impl Write) -> Result<Outcome, String> {
    if args.is_empty() || matches!(args, [only] if matches!(only.as_ref(), "--help" | "-h")) {
        writeln!(out, "{USAGE}").map_err(|e| e.to_string())?;
        return Ok(Outcome::Holds);
    }
    if has_isa_safety_flag(args) {
        return isa::run_to(args, out);
    }
    let mut cli = match parse(args) {
        Ok(cli) => cli,
        Err(reason) => {
            if !crate::is_help_option_error(&reason)
                && crate::wants_json(args.iter().map(|arg| Some(arg.as_ref())))
            {
                write_error(args, out, &reason)?;
            }
            return Err(reason);
        }
    };
    let format = cli.format;
    let (input, config) = match cli.prepare_input() {
        Ok(prepared) => prepared,
        Err(reason) => {
            if format == TextFormat::Json {
                write_error(args, out, &reason)?;
            }
            return Err(reason);
        }
    };
    let status =
        cli.queries.into_iter().map(|(kind, query)| kind.parse(None, query)).collect::<Result<Vec<_>, _>>().map_err(AnalysisError::from).and_then(
            |queries| {
                let request = CheckRequest { queries: &queries, config };
                input.check(out, request, cli.caller_index, cli.patch_file)
            },
        );
    match status {
        Ok(ReportStatus::Verdict(outcome, _)) => Ok(outcome),
        Ok(ReportStatus::QueryError(_)) if format == TextFormat::Json => Ok(Outcome::Unknown),
        Ok(ReportStatus::QueryError(reason)) => Err(reason),
        Err(reason) => {
            if format == TextFormat::Json {
                write_analysis_error(out, format, &reason)?;
            }
            Err(reason.to_string())
        }
    }
}

impl<'a> CliArgs<'a> {
    fn prepare_input(&mut self) -> Result<(Input<'a>, CheckConfig<'a>), String> {
        match (self.caller_index.is_some(), self.use_caller_ranges) {
            (true, false) => return Err("--index requires --use-caller-ranges".into()),
            (false, true) => return Err("--use-caller-ranges requires --index INDEX".into()),
            (true, true) | (false, false) => {}
        }
        if self.patch_file.is_some() {
            if self.caller_index.is_some() || self.use_caller_ranges {
                return Err("--patch cannot use caller ranges from the base index; remove --index and --use-caller-ranges".into());
            }
            if self.project.is_some() || self.summaries.is_some() {
                return Err("--patch cannot be combined with --project or --callee-summary (patched revisions never bind base receipts)".into());
            }
        }
        let input = self.input()?;
        let settings = self.settings;
        let config = CheckConfig {
            settings,
            format: self.format,
            use_caller_ranges: self.use_caller_ranges,
            emit_ir: self.emit_ir,
            seed: self.seed,
            telemetry: self.telemetry,
        };
        let image = input.image_contract();
        let mode = image.map_or(CheckMode::Inline, |(_, modified)| CheckMode::Image { modified });
        config.validate(mode, self.queries.iter().map(|&(kind, _)| kind))?;
        if let Some((kind, modified)) = image {
            kind.validate_contract(settings, modified)?;
        }
        Ok((input, config))
    }

    fn input(&mut self) -> Result<Input<'a>, String> {
        let checkout = crate::image_bytes::real_dir(self.real_dir.take(), self.checkout.take())?;
        if self.base.is_some() && self.executable.is_none() {
            return Err("--base places an --elf or --pe executable".into());
        }
        if self.project.is_some() && self.summaries.is_some() {
            return Err("choose --project or --callee-summary, not both".into());
        }
        let project = self.project.map(Package::Project).or_else(|| self.summaries.map(Package::Summary));
        if let Some(path) = self.n64 {
            if self.ir.is_some()
                || self.real
                || checkout.is_some()
                || self.executable.is_some()
            {
                return Err("--n64 cannot combine GBA, ELF, PE or IR options".into());
            }
            let root = match (self.symbol, self.entry) {
                (Some(name), None) if project.is_some() => ElfRoot::Symbol(name),
                (None, Some(entry)) => {
                    let at = crate::n64::address(entry)?.address();
                    ElfRoot::Entry(GuestSite::resolve(&O32, PcSelector { pc: at.pc, context: Some(at.context.0) })?)
                }
                _ => return Err("--n64 needs --entry or --symbol with --project".into()),
            };
            return Ok(Input::N64 { path, root, project });
        }
        if let Some((kind, path)) = self.executable {
            if self.ir.is_some()
                || self.real
                || checkout.is_some()
            {
                return Err(format!("{} cannot combine GBA, N64 or IR options", kind.option()));
            }
            let root = self.root(kind.target().abi())?;
            return Ok(Input::Executable { path, kind, root, base: self.base, project });
        }
        if self.real && self.ir.is_none() {
            return Ok(Input::Cartridge {
                checkout,
                root: self.root(&AAPCS)?,
                project,
            });
        }
        if let Some(path) = self.ir
            && !self.real
            && self.symbol.is_none()
            && self.entry.is_none()
        {
            if self.summaries.is_some() {
                return Err("--callee-summary requires a machine image".into());
            }
            if self.project.is_some() {
                return Err("--project cannot be combined with --ir".into());
            }
            if checkout.is_some() {
                return Err("--checkout requires --real".into());
            }
            return Ok(Input::Ir(path));
        }
        Err("choose one input: --ir FILE alone, --n64 PATH --entry 0xPC, or --elf FILE, --pe FILE or --real [DIR] with --symbol NAME or --entry ADDR".into())
    }

    fn root(&self, abi: &arch_common::Abi<'_>) -> Result<ElfRoot<'a>, String> {
        match (self.symbol, self.entry) {
            (Some(symbol), None) => Ok(ElfRoot::Symbol(symbol)),
            (None, Some(entry)) => entry_site(abi, entry).map(ElfRoot::Entry),
            _ => Err("choose one --symbol NAME or --entry ADDR".into()),
        }
    }
}

impl Input<'_> {
    fn image_contract(&self) -> Option<(ImageKind, bool)> {
        match self {
            Self::Ir(_) => None,
            Self::Cartridge { project, .. } => Some((ImageKind::Cartridge, project.is_some())),
            Self::N64 { project, .. } => Some((ImageKind::N64, project.is_some())),
            Self::Executable { project, .. } => Some((ImageKind::X86, project.is_some())),
        }
    }

    fn check(
        self,
        out: &mut impl Write,
        request: CheckRequest<'_>,
        index: Option<&Path>,
        patch_file: Option<&Path>,
    ) -> Result<ReportStatus, AnalysisError> {
        let (image, root, project, source) = match self {
            Self::Ir(path) => {
                if patch_file.is_some() {
                    return Err("--patch does not apply to standalone --ir input".into());
                }
                let request = request.validate_inline()?;
                return check_inline(out, crate::standalone::load(path)?, request).map_err(Into::into);
            }
            Self::Cartridge { checkout: dir, root, project } => {
                let path = checkout(dir)?;
                let Some(Images { elf, rom }) = read_images(&path)? else {
                    return Err(format!("missing GBA cartridge ELF or ROM in {}", path.display()).into());
                };
                (Image::cartridge(path, rom, elf)?, root, project, None)
            }
            Self::N64 { path, root, project } => {
                let rom = ir_core::io::read_file(path, ir_image::n64::MAX_ROM_BYTES).map_err(|e| format!("{}: {e}", path.display()))?;
                let image = Image::admit(path, ir_image::ImageSource::N64(rom), None)?;
                (image, root, project, None)
            }
            Self::Executable { path, kind, root, base, project } => {
                let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
                let source = match kind {
                    Kind::Elf => ir_image::ImageSource::Elf(&bytes),
                    Kind::Pe => ir_image::ImageSource::Pe(&bytes),
                };
                let image = Image::admit(path, source, base)?;
                (image, root, project, Some(bytes))
            }
        };
        if let Some(patch_path) = patch_file {
            let (patched, meta) = crate::patch::apply_to_image(image, patch_path)?;
            if index.is_some() {
                return Err(meta.unavailable_note("base").into());
            }
            return crate::guest::with_input(&patched, None, None, request.config.settings.mxcsr, |bound| {
                let request = request.validate_image(bound)?;
                BoundImage::check(out, BoundRoot::Explicit(root), request, None)
            });
        }
        crate::guest::with_input(&image, source, project, request.config.settings.mxcsr, |bound| {
            let request = request.validate_image(bound)?;
            BoundImage::check(out, BoundRoot::Explicit(root), request, index)
        })
    }
}

fn parse<T: AsRef<str>>(args: &[T]) -> Result<CliArgs<'_>, String> {
    let mut args = args.iter().map(AsRef::as_ref).peekable();
    let mut cli = CliArgs::default();
    while let Some(flag) = args.next() {
        let mut value = || {
            args.next().filter(|v| crate::image_bytes::is_value(v)).ok_or_else(|| format!("{flag} requires a value"))
        };
        match flag {
            "--ir" => cli.ir = Some(Path::new(value()?)),
            "--index" => set_once(&mut cli.caller_index, Path::new(value()?), flag)?,
            "--use-caller-ranges" => {
                if std::mem::replace(&mut cli.use_caller_ranges, true) {
                    return Err("repeated --use-caller-ranges".into());
                }
            }
            "--real" => {
                if std::mem::replace(&mut cli.real, true) {
                    return Err("repeated --real".into());
                }
                cli.real_dir = crate::image_bytes::optional_path(&mut args)?.map(PathBuf::from);
            }
            "--n64" => set_once(&mut cli.n64, Path::new(value().map_err(|_| crate::image_bytes::N64_PATH)?), flag)?,
            "--elf" | "--pe" => {
                let kind = if flag == "--elf" { Kind::Elf } else { Kind::Pe };
                set_once(&mut cli.executable, (kind, Path::new(value()?)), "--elf or --pe")?;
            }
            "--assume-default-mxcsr" => cli.settings.mxcsr = true,
            "--base" => {
                let raw = value()?;
                cli.base = Some(
                    u64::from_str_radix(raw.strip_prefix("0x").unwrap_or(raw), 16)
                        .map_err(|_| format!("--base expects a hexadecimal load address, got {raw:?}"))?,
                );
            }
            "--patch" => set_once(&mut cli.patch_file, Path::new(value()?), flag)?,
            "--rom" => return Err(crate::image_bytes::N64_PATH.into()),
            "--entry" => cli.entry = Some(value()?),
            "--symbol" => cli.symbol = Some(value()?),
            "--project" => cli.project = Some(Path::new(value()?)),
            "--checkout" => {
                set_once(&mut cli.checkout, PathBuf::from(crate::image_bytes::checkout_path(&mut args)?), flag)?
            }
            "--callee-summary" => cli.summaries = Some(Path::new(value()?)),
            "--assume-aligned-loads" => cli.settings.aligned = true,
            "--format" => {
                cli.format = match value()? {
                    "json" => TextFormat::Json,
                    "text" => TextFormat::Text,
                    _ => return Err("--format requires json or text".into()),
                }
            }
            "--private-stack" => cli.settings.private_stack = true,
            "--ram" => cli.settings.ordinary_ram = true,
            "--inline-depth" => cli.settings.inline_depth = host_size(number(value()?, flag)?, flag)?,
            "--emit-ir" => cli.emit_ir = true,
            "--emit-seed" => set_once(&mut cli.seed, Path::new(value()?), flag)?,
            "--require-reachable" => cli.settings.require_reachable = true,
            "--synthesize" => cli.settings.synthesize = true,
            "--tactic-telemetry" => set_once(&mut cli.telemetry, Path::new(value()?), flag)?,
            "--reach" => cli.queries.push((CheckKind::Reach, value()?)),
            "--bounds" => cli.queries.push((CheckKind::Bounds, value()?)),
            "--assert" => cli.queries.push((CheckKind::Assert, value()?)),
            "--sink" => cli.queries.push((CheckKind::Sink, value()?)),
            "--depends-on" => cli.queries.push((CheckKind::DependsOn, value()?)),
            "--max-steps" => cli.settings.replay_steps = size(value()?, flag)?,
            "--max-blocks" => cli.settings.limits.max_blocks = size(value()?, flag)?,
            "--max-ops" => cli.settings.limits.max_ops = size(value()?, flag)?,
            "--max-gates" => cli.settings.limits.max_gates = size(value()?, flag)?,
            "--max-calls" => cli.settings.limits.max_calls = size(value()?, flag)?,
            "--max-ticks" => cli.settings.limits.max_ticks = positive(value()?, flag)?,
            "--max-table-bytes" => cli.settings.limits.max_table_cells = size(value()?, flag)?,
            _ => return Err(format!("unknown option {flag:?}; try custom-ir help check")),
        }
    }
    Ok(cli)
}

pub(super) fn set_once<T>(slot: &mut Option<T>, value: T, flag: &str) -> Result<(), String> {
    if slot.replace(value).is_some() {
        return Err(format!("repeated {flag}"));
    }
    Ok(())
}

pub(super) fn entry_site(abi: &arch_common::Abi<'_>, text: &str) -> Result<GuestSite, String> {
    if text.starts_with("0x") || text.starts_with("0X") {
        return guest_site(abi, text);
    }
    let pc = text.parse().map_err(|_| format!("--entry expects a decimal address or 0xPC[/ctxN], got {text:?}"))?;
    GuestSite::resolve(abi, PcSelector { pc, context: None })
}

pub(super) fn size(text: &str, flag: &str) -> Result<usize, String> {
    host_size(positive(text, flag)?, flag)
}

pub(super) fn host_size(value: u64, flag: &str) -> Result<usize, String> {
    usize::try_from(value).map_err(|_| format!("{flag} does not fit the host size"))
}

fn has_isa_safety_flag<T: AsRef<str>>(args: &[T]) -> bool {
    let mut iter = args.iter().map(AsRef::as_ref);
    while let Some(arg) = iter.next() {
        if arg == "--isa-safety" {
            return true;
        }
        if matches!(
            arg,
            "--ir"
                | "--index"
                | "--n64"
                | "--elf"
                | "--pe"
                | "--base"
                | "--patch"
                | "--entry"
                | "--symbol"
                | "--project"
                | "--checkout"
                | "--callee-summary"
                | "--format"
                | "--inline-depth"
                | "--emit-seed"
                | "--tactic-telemetry"
                | "--reach"
                | "--bounds"
                | "--assert"
                | "--sink"
                | "--depends-on"
                | "--max-steps"
                | "--max-blocks"
                | "--max-ops"
                | "--max-gates"
                | "--max-calls"
                | "--max-ticks"
                | "--max-table-bytes"
        ) {
            let _ = iter.next();
        }
    }
    false
}
