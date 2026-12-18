use super::*;

use crate::format::TextFormat;
use parse::{number, positive};
use receipts::load_summaries;
use request::ImageKind;

pub const USAGE: &str = "\
Usage: custom-ir check (--ir FILE | --real [DIR] --symbol NAME [--checkout DIR] | --n64 PATH --entry ADDR
                        | (--elf FILE | --pe FILE) (--symbol NAME | --entry ADDR) [--base HEX]) QUERY... [OPTIONS]

Decide properties of one function at block terminators and sink sites, using the
bounded SAT/SMT path projection from entry, with cutpoint induction for supported
loops. Blocks and values use the printed IR numbering (bbN, %N); with --ir they
may also use the file's block labels, %names and parameters by name or position (p0, p1, ...).
The pseudo-block return denotes the unique explicit return or frame-proved machine return.
For --bounds return:REG it joins all such exits; --require-reachable needs one returning run.
Where a query takes a value %V it also takes a register REG, meaning the value REG holds
at the terminator of bbN: regN, or an architecture register name with --real, --n64,
--elf or --pe. It resolves to the last write (or an unoverwritten read) of REG in bbN
or in its single non-call predecessors; otherwise the query fails, naming the register.
--emit-ir prints the checked function (with --real, --n64, --elf or --pe, register accesses carry ABI names).
--elf checks one function of a Linux x86-64 ELF64 executable under the loader model of
custom-ir elf (known read-only and loader-protected RELRO bytes are immutable tables;
--base places a position-independent executable; --symbol takes an exact or unique partial name).
--pe checks one function of a Windows x86-64 PE32+ EXE or DLL under the loader model of
custom-ir pe. --base optionally rebases it; --symbol takes an exact export or the one
function whose name contains it; --entry takes an absolute loaded address.
--assume-default-mxcsr (ELF/PE) assumes all exception masks set, DAZ and FTZ off, and
reserved MXCSR bits clear at each modeled SSE instruction; RC and flags stay dynamic.

Queries (repeatable):
  --index INDEX --use-caller-ranges
                           condition image --reach/--bounds on observed direct callers only
  --reach bbN|0xPC|return  reachable, with an entry witness (exit 0), or proved unreachable (exit 1)
  --emit-seed FILE         export one replayed image-backed SMT reach witness to a new file
  --bounds bbN:%V          proved unsigned/signed bounds and known bits of %V (exit 0),
                           unreachable (exit 1), or no projection (exit 2; value-analysis facts only)
                           Loop bounds are outer only: they do not supply witnesses.
  --assert bbN:%V[OP RHS]  Combine comparisons with && (higher precedence) and || at the same site.
                           OP: == != < <= > >= (unsigned; also <u <=u >u >=u followed by a space)
                           or s< s<= s> s>= (signed); RHS: an integer (decimal, 0x hex, or negative:
                           -1, -0x80000000) in the operand's range for OP, or another value %W (or
                           register) of the same width in scope at bbN; without OP: %V != 0. A name
                           runs to the first non-name character, so write `%v s< 0` (`%vs<0`
                           compares %vs).
  --sink SELECTOR          analyze each trap, device operation, indirect control transfer,
                           or a block terminator (SELECTOR: trap, device, indirect, or block:bbN).
                           Report reachability, an entry witness, and operand sets or bounds.
                           The indirect selector excludes explicit and proved machine returns.
                           With --real it includes direct calls to recognized pure register trampolines.
                           Only local sites are counted; use --inline-depth or inspect callees for transitive effects.
  --depends-on bbN:%V:INPUT
                           VALUE DEPENDENT (exit 1): two runs reach bbN with different values.
                           EXECUTION DEPENDENT (exit 1): one reaches bbN, one returns without it.
                           Both witnesses agree on all entry inputs except INPUT. INDEPENDENT (exit 0)
                           rules out both forms; UNREACHABLE (exit 1) means neither run can reach bbN.
                           INPUT: a register (regN or a name for the selected ISA),
                           an entry parameter (%N, %name, name or pN), or mem:ADDR:BYTES (decimal or 0x hex). Register and
                           parameter inputs may end in [LO+COUNT] to vary just those bits,
                           numbered from the least significant bit. Under --ram, fixed-address
                           RAM loads see the path's own fixed-address stores, else entry bytes;
                           after a call, device event, input callback or store to a computed
                           address they are unknown (imprecise); other mutable reads may not be
                           modeled.

Inputs:
  --ir FILE                a text IR function; no immutable image bytes
  --real [DIR] --symbol NAME  canonical L1 of a GBA cartridge ELF function with immutable bytes as ROM tables;
                           --checkout DIR selects the image directory. --entry ADDR also accepts a Thumb bit or ELF mapping.
  --n64 PATH --entry ADDR  canonical O32 root (registers $v0, $a0, $sp, etc.); optional
                           --assume-aligned-loads is a precondition for --n64; --project DIR clips its code.
  --private-stack          (--real) assume the proved private stack frame of the AAPCS locals contract
                           (which includes --ram)
  --ram                    assume ordinary byte RAM on all queries; single-run queries model
                           symbolic addresses, including aliasing stores, and replay initial bytes
  --inline-depth N         (--real) inline direct calls to acyclic callees of at most 64 blocks, and
                           their calls, N levels deep (default 0: calls stay calls), while the
                           function stays within 512 blocks and 8192 instructions (a call past that
                           is kept and reported: call retained: expansion budget)
  --project DIR            (--real) apply byte-matched exact receipts, not human declarations.
                           Includes the private stack contract. Guarded postconditions constrain
                           normal returns only where the actual caller values meet their guard.
  --callee-summary DIR     (--real) substitute the exact callee summaries (L3 refinement receipts) of
                           project DIR at direct calls instead of inlining; a precondition the static
                           guard analysis cannot prove keeps the original call on the guard's false
                           edge, and a reachable false edge is reported as a possible precondition
                           failure (exit 2). Differential (fuzz) receipts are refused.

Options:
  --max-blocks N  --max-ops N  --max-gates N  --max-calls N  --max-ticks N  --max-table-bytes N
                           budgets per query (defaults 64, 512, 100000, 512, 200000000, 65536)
  --max-steps N            concrete replay step budget (default 8192)
  --emit-ir                print the checked function first
  --synthesize             refine residual loop assertions, reachability and bounds with
                           checked recurrence invariants; include deterministic proof steps
  --tactic-telemetry FILE  with --synthesize, create a new JSONL file of tactic outcomes
  --require-reachable      require a replayed reaching run; proved unreachable exits 1,
                           undecided reachability exits 2, even when the assertion is proved
  --format text|json       default text; json emits one custom-ir-check-v3 verdict

Exit status: 2 if any query errs or is unknown, else 1 if any query is unreachable, refuted or dependent,
else 0. An unknown names its reason: a budget (block, op, gate, table byte, call, tick or
refinement limit), unsupported semantics in the slice, a loop on an entry-to-site path, an
imprecise path (only an inexact part of the projection satisfies the query; the first
unmodeled site on such a path, e.g. a call, a device event or a load of mutable bytes), or
solver incompleteness. Witnesses and counterexamples require concrete replay;
budgets never prove or refute.";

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
    caller_index: Option<&'a Path>,
    use_caller_ranges: bool,
    format: TextFormat,
    emit_ir: bool,
    seed: Option<SeedOutput<'a>>,
    telemetry: Option<&'a Path>,
    settings: BoundOptions,
    queries: Vec<(CheckKind, &'a str)>,
}

enum Input<'a> {
    Ir(&'a Path),
    Cartridge { checkout: Option<PathBuf>, root: ElfRoot<'a>, project: Option<&'a Path>, summaries: Option<&'a Path> },
    N64 { path: &'a Path, entry: GuestSite, project: Option<&'a Path> },
    Executable { path: &'a Path, kind: Kind, root: ElfRoot<'a>, base: Option<u64> },
}

/// Run custom-ir check with arguments after the subcommand name.
pub fn run_to<T: AsRef<str>>(args: &[T], out: &mut impl Write) -> Result<Outcome, String> {
    if args.is_empty() || matches!(args, [only] if matches!(only.as_ref(), "--help" | "-h")) {
        writeln!(out, "{USAGE}").map_err(|e| e.to_string())?;
        return Ok(Outcome::Holds);
    }
    let mut cli = match parse(args) {
        Ok(cli) => cli,
        Err(reason) => {
            if crate::wants_json(args.iter().map(|arg| Some(arg.as_ref()))) {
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
        cli.queries.into_iter().map(|(kind, query)| kind.parse(None, query)).collect::<Result<Vec<_>, _>>().and_then(
            |queries| {
                let request = CheckRequest { queries: &queries, config };
                input.check(out, request, cli.caller_index.map(CallerSource::Archive))
            },
        );
    match status {
        Ok(ReportStatus::Verdict(outcome)) => Ok(outcome),
        Ok(ReportStatus::QueryError(_)) if format == TextFormat::Json => Ok(Outcome::Unknown),
        Ok(ReportStatus::QueryError(reason)) => Err(reason),
        Err(reason) => {
            if format == TextFormat::Json {
                write_analysis_error(out, format, &reason)?;
            }
            Err(reason)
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
        let input = self.input()?;
        let mut settings = self.settings;
        if matches!(input, Input::Cartridge { project: Some(_), .. }) {
            settings.private_stack = true;
        }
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
        config.validate(mode, ProofPolicy::Local, self.queries.iter().map(|&(kind, _)| kind))?;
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
        if let Some(path) = self.n64 {
            if self.ir.is_some()
                || self.real
                || self.symbol.is_some()
                || checkout.is_some()
                || self.summaries.is_some()
                || self.executable.is_some()
            {
                return Err("--n64 cannot combine GBA, ELF, PE or IR options".into());
            }
            let code = crate::n64::address(self.entry.ok_or("--n64 needs --entry")?)?;
            let at = code.address();
            let entry = GuestSite::resolve(&O32, PcSelector { pc: at.pc, context: Some(at.context.0) })?;
            return Ok(Input::N64 { path, entry, project: self.project });
        }
        if let Some((kind, path)) = self.executable {
            if self.ir.is_some()
                || self.real
                || checkout.is_some()
                || self.summaries.is_some()
                || self.project.is_some()
            {
                return Err(format!("{} cannot combine GBA, N64 or IR options, or --callee-summary", kind.option()));
            }
            let root = self.root(kind.target().abi())?;
            return Ok(Input::Executable { path, kind, root, base: self.base });
        }
        if self.real && self.ir.is_none() {
            if self.project.is_some() && self.summaries.is_some() {
                return Err("choose --project or --callee-summary, not both".into());
            }
            return Ok(Input::Cartridge {
                checkout,
                root: self.root(&AAPCS)?,
                project: self.project,
                summaries: self.summaries,
            });
        }
        if let Some(path) = self.ir
            && !self.real
            && self.symbol.is_none()
            && self.entry.is_none()
        {
            if self.summaries.is_some() {
                return Err("--callee-summary requires --real".into());
            }
            if self.project.is_some() {
                return Err("--project cannot be combined with --ir".into());
            }
            if checkout.is_some() {
                return Err("--checkout requires --real".into());
            }
            return Ok(Input::Ir(path));
        }
        Err("choose one input: --ir FILE, or --real --symbol NAME".into())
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
            Self::Cartridge { project, summaries, .. } => {
                Some((ImageKind::Cartridge, project.is_some() || summaries.is_some()))
            }
            Self::N64 { project, .. } => Some((ImageKind::N64, project.is_some())),
            Self::Executable { .. } => Some((ImageKind::X86, false)),
        }
    }

    fn check(
        self,
        out: &mut impl Write,
        request: CheckRequest<'_>,
        index: Option<CallerSource<'_>>,
    ) -> Result<ReportStatus, String> {
        let (image, root, project) = match self {
            Self::Ir(path) => {
                let request = request.validate_inline(ProofPolicy::Local)?;
                return check_inline(out, crate::standalone::load(path)?, request);
            }
            Self::Cartridge { checkout, root, project, summaries } => {
                return with_cartridge(checkout, project, summaries, |image| {
                    let request = request.validate_image(image, ProofPolicy::Local)?;
                    BoundImage::check(out, BoundRoot::Explicit(root), request, index)
                });
            }
            Self::N64 { path, entry, project } => {
                let image = crate::n64::image::Image::read(path)?;
                let digest = crate::inspect::target::hex_digest(image.sha1);
                (Image::N64 { image, digest }, ElfRoot::Entry(entry), project.map(Project::load).transpose()?)
            }
            Self::Executable { path, kind, root, base } => {
                let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
                let image = match kind {
                    Kind::Elf => Image::Elf(crate::elf::Executable::load(&bytes, base)?),
                    Kind::Pe => Image::Pe(crate::pe::Executable::load(&bytes, base)?),
                };
                (image, root, None)
            }
        };
        let bound = BoundImage {
            image: &image,
            project_data: project.as_ref(),
            cartridge: None,
            readonly: None,
            receipts: None,
            bound_summaries: None,
        };
        let request = request.validate_image(&bound, ProofPolicy::Local)?;
        BoundImage::check(out, BoundRoot::Explicit(root), request, index)
    }
}

fn with_cartridge<T>(
    dir: Option<PathBuf>,
    project: Option<&Path>,
    summaries: Option<&Path>,
    run: impl FnOnce(&BoundImage<'_, '_>) -> Result<T, String>,
) -> Result<T, String> {
    let path = checkout(dir)?;
    let Some(Images { elf, rom }) = read_images(&path)? else {
        return Err(format!("missing GBA cartridge ELF or ROM in {}", path.display()));
    };
    let digest = crate::inspect::target::hex_digest(arch_common::image_sha1(&rom));
    let image = Image::Real { bytes: rom, digest, elf: None, path };
    let Image::Real { bytes: rom, .. } = &image else { unreachable!("cartridge") };
    let elf = parse_elf(&elf)?;
    let cartridge = ExecutableRom::new(&elf, rom)?;
    let mut project = project.map(Project::load).transpose()?;
    let bound = if let Some(project) = &mut project {
        crate::inspect::keep_unshadowed_summaries(project);
        Some(bind_summaries(project, &cartridge, rom)?)
    } else {
        summaries.map(|dir| load_summaries(dir, &cartridge, rom, true)).transpose()?
    };
    let readonly =
        ReadOnlyImage::new(bound.as_ref().map_or_else(|| cartridge.readonly(), |view| view.ranges.as_ref()))?;
    let receipts = bound.as_ref().map(|view| ValidatedSummaries::new(&view.bound, &readonly, rom)).transpose()?;
    let bound = BoundImage {
        image: &image,
        cartridge: Some(&cartridge),
        readonly: Some(&readonly),
        receipts: receipts.as_ref(),
        project_data: project.as_ref(),
        bound_summaries: receipts.as_ref().map(ValidatedSummaries::bound),
    };
    run(&bound)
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
                        .map_err(|_| format!("bad load base {raw:?}"))?,
                );
            }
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
            "--emit-seed" => set_once(&mut cli.seed, SeedOutput::File(Path::new(value()?)), flag)?,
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

fn set_once<T>(slot: &mut Option<T>, value: T, flag: &str) -> Result<(), String> {
    if slot.replace(value).is_some() {
        return Err(format!("repeated {flag}"));
    }
    Ok(())
}

fn entry_site(abi: &arch_common::Abi<'_>, text: &str) -> Result<GuestSite, String> {
    if text.starts_with("0x") || text.starts_with("0X") {
        return guest_site(abi, text);
    }
    let pc = text.parse().map_err(|_| format!("bad entry {text:?}"))?;
    GuestSite::resolve(abi, PcSelector { pc, context: None })
}

fn size(text: &str, flag: &str) -> Result<usize, String> {
    host_size(positive(text, flag)?, flag)
}

fn host_size(value: u64, flag: &str) -> Result<usize, String> {
    usize::try_from(value).map_err(|_| format!("{flag} does not fit the host size"))
}
