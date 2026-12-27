//! Image selection and formatting only. Admission, discovery, proof checks and
//! all graph projections belong to the SDK.
use ir_sdk::{
    ByteLen, Elf64, Gba, LiftDiscipline, N64, Pe64, Program, ReportFormat, Target,
    inspect::{
        self, BlockId, GuestCodePc, GuestDataAddr, GuestSite, InspectionFormat, InspectionOptions,
        PcSelector, SearchMode, SearchRequest,
    },
};
use std::{
    collections::BTreeSet,
    error::Error,
    ffi::OsString,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::ExitCode,
};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

pub(crate) fn help_pseudo() -> &'static str {
    "Usage: custom-ir pseudo IMAGE SELECTOR [--format text|json] [--strict] [--zoom SPEC]\n\
     SELECTOR: symbol name or hex PC[/ctxN]; alternatively --entry PC or --symbol NAME.\n\
     Even PCs use the default context (ARM on GBA, FR0 on N64); use /ctxN to override.\n\
     SPEC: bbN[,bbM...] or pc:HEX[/ctxN][:RADIUS]. Zoom retains boundary bindings.\n\
     Image: --elf | --pe | --gba [--symbols ELF] | --n64 (auto-detect by default).\n\
     Analysis: --max-functions N --index FILE --assume-default-mxcsr --assume-aligned-loads\n\
     N64: --immutable-boot-payload assumes mapped boot RAM never changes.\n\
     --smt-prune requests checked pruning; incompatible with --strict (unelided L1).\n"
}

pub(crate) fn help_inspect() -> &'static str {
    "Usage: custom-ir inspect IMAGE SELECTOR [--mode ir|cfg|disasm|bytes|search] [--format text|json]\n\
     SELECTOR: symbol name or hex PC[/ctxN]; alternatively --entry PC or --symbol NAME.\n\
     Image: --elf | --pe | --gba [--symbols ELF] | --n64; --max-functions N.\n\
     IR: --assume-default-mxcsr | --assume-aligned-loads; N64: --immutable-boot-payload.\n\
     bytes: hex data address [--length N]. disasm: [--before N] [--after N] [--l0].\n\
     search: SELECTOR is text, hex:BYTES or ptr:ADDRESS [--scope readonly|initial]\n\
     [--encoding all|utf8|utf16le|utf16be] [--ignore-case] [--limit N] [--index FILE] [--referenced].\n"
}

pub(crate) fn run_pseudo(args: &[OsString]) -> ExitCode {
    launch(Command::Pseudo, args)
}
pub(crate) fn run_inspect(args: &[OsString]) -> ExitCode {
    launch(Command::Inspect, args)
}

#[derive(Clone, Copy, PartialEq)]
enum Command {
    Pseudo,
    Inspect,
}
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Elf,
    Pe,
    Gba,
    N64,
}
#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Pseudo,
    Ir,
    Cfg,
    Disasm,
    Bytes,
    Search,
}
enum Selector {
    Auto(String),
    Entry(PcSelector),
    Symbol(String),
}

struct Args {
    image: PathBuf,
    kind: Kind,
    symbols: Option<PathBuf>,
    selector: Selector,
    mode: Mode,
    format: ReportFormat,
    max_functions: Option<usize>,
    index: Option<PathBuf>,
    strict: bool,
    prune: bool,
    mxcsr: bool,
    aligned: bool,
    immutable_boot: bool,
    zoom: Option<String>,
    length: usize,
    before: usize,
    after: usize,
    l0: bool,
    scope: inspect::ScopeChoice,
    encoding: inspect::EncodingChoice,
    ignore_case: bool,
    limit: Option<usize>,
    referenced: bool,
}

fn launch(command: Command, args: &[OsString]) -> ExitCode {
    if args.iter().any(|arg| arg == "--help" || arg == "-h") {
        print!(
            "{}",
            if command == Command::Pseudo {
                help_pseudo()
            } else {
                help_inspect()
            }
        );
        return ExitCode::SUCCESS;
    }
    let action = || -> Result<()> {
        let args = parse(command, args)?;
        let mut out = io::stdout().lock();
        match args.kind {
            Kind::Elf => render(Program::<Elf64>::open_elf(&args.image)?, &args, &mut out),
            Kind::Pe => render(Program::<Pe64>::open_pe(&args.image)?, &args, &mut out),
            Kind::Gba => render(
                Program::<Gba>::open_gba(&args.image, args.symbols.as_deref())?,
                &args,
                &mut out,
            ),
            Kind::N64 => render(Program::<N64>::open_n64(&args.image)?, &args, &mut out),
        }?;
        out.flush()?;
        Ok(())
    };
    match action() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            let name = if command == Command::Pseudo {
                "pseudo"
            } else {
                "inspect"
            };
            eprintln!("custom-ir {name}: {error}\nTry 'custom-ir {name} --help'.");
            ExitCode::from(2)
        }
    }
}

fn detect(image: &Path) -> Result<Kind> {
    if image.is_dir()
        || image
            .extension()
            .is_some_and(|s| s.eq_ignore_ascii_case("gba"))
    {
        return Ok(Kind::Gba);
    }
    let mut magic = [0; 4];
    std::fs::File::open(image)?.read_exact(&mut magic)?;
    match magic {
        [0x7f, b'E', b'L', b'F'] => Ok(Kind::Elf),
        [b'M', b'Z', _, _] => Ok(Kind::Pe),
        [0x80, 0x37, 0x12, 0x40] | [0x37, 0x80, 0x40, 0x12] | [0x40, 0x12, 0x37, 0x80] => {
            Ok(Kind::N64)
        }
        _ => Err("unknown image format; specify --elf, --pe, --gba or --n64".into()),
    }
}
fn pc(value: &str) -> Result<PcSelector> {
    PcSelector::parse(value).ok_or_else(|| format!("expected hex PC[/ctxN], got {value:?}").into())
}
fn addr(value: &str) -> Result<u64> {
    inspect::parse_address(value)
        .ok_or_else(|| format!("expected hex data address, got {value:?}").into())
}
fn parse(command: Command, args: &[OsString]) -> Result<Args> {
    let mut image = None;
    let mut kind = None;
    let mut symbols = None;
    let mut mode = if command == Command::Pseudo {
        Mode::Pseudo
    } else {
        Mode::Ir
    };
    let mut selector = None;
    let mut format = ReportFormat::Text;
    let mut max_functions = None;
    let mut index = None;
    let mut length = inspect::DEFAULT_BYTE_LENGTH;
    let (mut before, mut after) = (inspect::DEFAULT_BEFORE, inspect::DEFAULT_AFTER);
    let mut zoom = None;
    let mut scope = inspect::ScopeChoice::Readonly;
    let mut encoding = inspect::EncodingChoice::All;
    let mut limit = None;
    let mut flags = BTreeSet::new();
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        if !arg.as_encoded_bytes().starts_with(b"-") && image.is_none() {
            image = Some(PathBuf::from(arg));
            continue;
        }
        let key = arg.to_str().ok_or("non-UTF-8 selector or option")?;
        if key.starts_with('-') && !flags.insert(key) {
            return Err(format!("repeated option {key}").into());
        }
        let mut next = || it.next().ok_or_else(|| format!("{key} requires a value"));
        let mut value = || {
            next()?
                .to_str()
                .ok_or_else(|| format!("{key} requires UTF-8"))
        };
        match key {
            "--elf" | "--pe" | "--gba" | "--real" | "--n64" => {
                if kind.is_some() {
                    return Err("choose one image format".into());
                }
                kind = Some(match key {
                    "--elf" => Kind::Elf,
                    "--pe" => Kind::Pe,
                    "--n64" => Kind::N64,
                    _ => Kind::Gba,
                });
            }
            "--symbols" => symbols = Some(PathBuf::from(next()?)),
            "--entry" | "--symbol" => {
                if selector.is_some() {
                    return Err("specify only one selector".into());
                }
                selector = Some(if key == "--entry" {
                    Selector::Entry(pc(value()?)?)
                } else {
                    Selector::Symbol(value()?.into())
                });
            }
            "--mode" if command == Command::Inspect => {
                mode = match value()? {
                    "ir" => Mode::Ir,
                    "cfg" => Mode::Cfg,
                    "disasm" => Mode::Disasm,
                    "bytes" => Mode::Bytes,
                    "search" => Mode::Search,
                    _ => return Err("expected --mode ir|cfg|disasm|bytes|search".into()),
                }
            }
            "--format" => {
                format = match value()? {
                    "text" => ReportFormat::Text,
                    "json" => ReportFormat::Json,
                    // The R89 scorecard also drives older binaries with this spelling.
                    "pseudo" if command == Command::Inspect => {
                        mode = Mode::Pseudo;
                        ReportFormat::Text
                    }
                    _ => return Err("expected --format text|json".into()),
                }
            }
            "--index" => index = Some(PathBuf::from(next()?)),
            "--zoom" => zoom = Some(value()?.into()),
            "--max-functions" => max_functions = Some(value()?.parse()?),
            "--length" => length = value()?.parse()?,
            "--before" => before = value()?.parse()?,
            "--after" => after = value()?.parse()?,
            "--scope" => scope = inspect::ScopeChoice::parse(value()?)?,
            "--encoding" => encoding = inspect::EncodingChoice::parse(value()?)?,
            "--limit" => limit = Some(value()?.parse()?),
            "--strict"
            | "--pseudo-strict"
            | "--root-only"
            | "--smt-prune"
            | "--assume-default-mxcsr"
            | "--assume-aligned-loads"
            | "--immutable-boot-payload"
            | "--l0"
            | "--referenced"
            | "--ignore-case" => {}
            s if s.starts_with('-') => return Err(format!("unknown option {key}").into()),
            s if selector.is_none() => selector = Some(Selector::Auto(s.into())),
            _ => return Err("specify only one image and one selector".into()),
        }
    }
    let mut image = image.ok_or("missing IMAGE")?;
    let kind = match kind {
        Some(kind) => kind,
        None => detect(&image)?,
    };
    if image.is_dir() && kind == Kind::Gba {
        if symbols.is_some() {
            return Err("--symbols requires a ROM file, not a checkout".into());
        }
        symbols = Some(image.join("pokeemerald.elf"));
        image.push("pokeemerald.gba");
    }
    let selector = selector.ok_or("missing SELECTOR; specify a PC or symbol")?;
    for flag in &flags {
        let valid = match *flag {
            "--symbols" => kind == Kind::Gba,
            "--strict" | "--pseudo-strict" | "--smt-prune" | "--zoom" | "--root-only" => {
                mode == Mode::Pseudo
            }
            "--max-functions" => matches!(mode, Mode::Pseudo | Mode::Ir | Mode::Cfg),
            "--assume-default-mxcsr" => {
                matches!(mode, Mode::Pseudo | Mode::Ir) && matches!(kind, Kind::Elf | Kind::Pe)
            }
            "--assume-aligned-loads" => {
                matches!(mode, Mode::Pseudo | Mode::Ir) && matches!(kind, Kind::Gba | Kind::N64)
            }
            "--immutable-boot-payload" => {
                matches!(mode, Mode::Pseudo | Mode::Ir) && kind == Kind::N64
            }
            "--index" => matches!(mode, Mode::Pseudo | Mode::Search),
            "--length" => mode == Mode::Bytes,
            "--l0" | "--before" | "--after" => mode == Mode::Disasm,
            "--encoding" | "--ignore-case" => {
                mode == Mode::Search
                    && matches!(&selector,Selector::Auto(s) if !s.starts_with("hex:") && !s.starts_with("ptr:"))
            }
            "--scope" | "--limit" | "--referenced" => mode == Mode::Search,
            _ => true,
        };
        if !valid {
            return Err(format!("{flag} does not apply to the selected mode or image").into());
        }
    }
    Ok(Args {
        image,
        kind,
        symbols,
        selector,
        mode,
        format,
        max_functions,
        index,
        strict: flags.contains("--strict") || flags.contains("--pseudo-strict"),
        prune: flags.contains("--smt-prune"),
        mxcsr: flags.contains("--assume-default-mxcsr"),
        aligned: flags.contains("--assume-aligned-loads"),
        immutable_boot: flags.contains("--immutable-boot-payload"),
        zoom,
        length,
        before,
        after,
        l0: flags.contains("--l0"),
        scope,
        encoding,
        ignore_case: flags.contains("--ignore-case"),
        limit,
        referenced: flags.contains("--referenced"),
    })
}

fn zoom<'a>(f: &'a inspect::DecompFunc, spec: &str) -> Result<inspect::Zoom<'a>> {
    if spec.starts_with("bb") {
        let blocks = spec
            .split(',')
            .map(|part| -> Result<_> {
                Ok(BlockId(
                    part.strip_prefix("bb").ok_or("expected bbN")?.parse()?,
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        return Ok(f.zoom(blocks)?);
    }
    let spec = spec.strip_prefix("pc:").unwrap_or(spec);
    let (coord, radius) = match spec.split_once(':') {
        Some((at, r)) => (at, r.parse()?),
        None => (spec, 0),
    };
    let selector = pc(coord)?;
    let mut at = GuestSite::resolve(f.subject().target.abi(), selector)?
        .code()
        .address();
    if selector.context.is_none() && selector.pc.is_multiple_of(2) {
        at.context = f.subject().entry.context;
    }
    f.zoom_at(at, radius).map_err(|error| match error {
        inspect::EditError::EmptySelection => format!(
            "no source sites for {:#x}/ctx{} in this function; use a reported PC or bbN",
            at.pc, at.context.0
        )
        .into(),
        other @ (inspect::EditError::InvalidName
        | inspect::EditError::ProofSubjectMismatch
        | inspect::EditError::UnknownBlock(_)
        | inspect::EditError::UnknownNode
        | inspect::EditError::InvalidExpression
        | inspect::EditError::NotARegion
        | inspect::EditError::NotAConditional
        | inspect::EditError::InvalidHint
        | inspect::EditError::InvalidWitness) => other.into(),
    })
}

fn render<T: Target>(program: Program<T>, args: &Args, out: &mut impl Write) -> Result<()> {
    let image = program.image();
    if args.mode == Mode::Search {
        let Selector::Auto(pattern) = &args.selector else {
            return Err("search requires a literal, hex:BYTES or ptr:ADDRESS".into());
        };
        let mode = if let Some(hex) = pattern.strip_prefix("hex:") {
            SearchMode::Bytes { hex: hex.into() }
        } else if let Some(target) = pattern.strip_prefix("ptr:") {
            SearchMode::Pointer {
                address: addr(target)?,
            }
        } else {
            SearchMode::Text {
                pattern: pattern.clone(),
                encoding: args.encoding,
                ignore_case: args.ignore_case,
            }
        };
        let mut index = args
            .index
            .as_ref()
            .map(ir_sdk::index::open_index)
            .transpose()?;
        if let Some(idx) = &index {
            ir_sdk::index::check_index_binding(image, idx.header())?;
        }
        let req = SearchRequest {
            mode,
            scope: args.scope,
            referenced_only: args.referenced,
            limit: args.limit,
            result_offset: 0,
        };
        let report = inspect::search_image_report(image, index.as_mut(), req, args.format)?;
        inspect::write_search_report(&report, args.format, out)?;
        return Ok(());
    }
    if args.mode == Mode::Bytes {
        let raw = match &args.selector {
            Selector::Entry(sel) if sel.context.is_none() => sel.pc,
            Selector::Auto(s) => addr(s)?,
            Selector::Entry(_) | Selector::Symbol(_) => {
                return Err("bytes requires a data address without a context".into());
            }
        };
        let data = inspect::read_bytes(
            image,
            GuestDataAddr::resolve(image.abi(), raw)?,
            ByteLen::new(args.length),
        )?;
        inspect::write_preview(out, &data, args.format)?;
        return Ok(());
    }
    let resolve = |name: &str| -> Result<_> {
        let entry = match args.kind {
            Kind::Elf | Kind::Pe => inspect::resolve_disasm_symbol(image, name)?,
            Kind::Gba | Kind::N64 => {
                let at = program.function_by_name(name)?.address();
                PcSelector {
                    pc: at.pc,
                    context: Some(at.context.0),
                }
            }
        };
        Ok(entry)
    };
    let selector = match &args.selector {
        Selector::Entry(pc) => *pc,
        Selector::Symbol(name) => resolve(name)?,
        Selector::Auto(s) => match PcSelector::function(s)? {
            Some(pc) => pc,
            None => resolve(s)?,
        },
    };
    if args.mode == Mode::Disasm {
        let req = inspect::DisasmRequest {
            selector,
            before: args.before,
            after: args.after,
            max_bytes: inspect::DEFAULT_MAX_BYTES,
            include_l0: args.l0,
        };
        inspect::write_disasm_report(out, &inspect::disassemble(image, &req)?, args.format)?;
        return Ok(());
    }
    let entry = GuestCodePc::resolve(image.abi(), selector)?.address();
    let mut options = InspectionOptions {
        root_only: true,
        pseudo_strict: args.strict,
        smt_prune: args.prune,
        assume_default_mxcsr: args.mxcsr,
        assume_aligned_loads: args.aligned,
        n64_immutable_payload: args.immutable_boot,
        ..Default::default()
    };
    if args.kind == Kind::N64 {
        if !args.immutable_boot {
            options.limits.max_indirect_targets = 32;
        }
        options.limits.max_functions = 16;
    }
    if let Some(max) = args.max_functions {
        if max == 0 {
            return Err("--max-functions must be positive".into());
        }
        options.limits.max_functions = max;
    }
    let text = if args.mode == Mode::Cfg {
        let function = program.function_at(T::MACHINE.pc(entry.context, entry.pc)?)?;
        function
            .lift_with_limits(LiftDiscipline::Numeric, options.limits)?
            .cfg_summary()?
            .render(args.format)?
    } else {
        let index = args
            .index
            .as_ref()
            .map(|p| inspect::read_index(image, p, &options))
            .transpose()?;
        options.resources.index = index.as_ref();
        options.format = match (args.mode == Mode::Pseudo, args.format) {
            (true, ReportFormat::Text) => InspectionFormat::Pseudo,
            (true, ReportFormat::Json) => InspectionFormat::PseudoJson,
            (false, ReportFormat::Text) => InspectionFormat::Ir,
            (false, ReportFormat::Json) => InspectionFormat::IrJson,
        };
        if let Some(spec) = &args.zoom {
            let f = inspect::decompile_image(image, entry, &options)?;
            let projection = zoom(&f, spec)?;
            match args.format {
                ReportFormat::Text => projection.render(),
                ReportFormat::Json => projection.to_json()?,
            }
        } else {
            inspect::inspect_image(image, entry, &options)?
        }
    };
    out.write_all(text.as_bytes())?;
    Ok(())
}
