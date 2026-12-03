use std::path::PathBuf;

use arch_gba::{ARM, THUMB};
use ir_analysis::discover::Limits;
use ir_core::ast::ContextId;

pub(super) const USAGE: &str = "inspect_module [--dossier] [--fixture [arm|thumb|x86] | --real [CHECKOUT] | --rom PATH | --hardware CHECKOUT TRACE...]
  --help                        Print this help; -- ends option parsing after a source selector
  --format text|brief|dossier    Output format (default: text; --dossier is an alias)
  --symbol NAME                 ELF function or code label (--real; repeatable)
  --entry HEX                   Absolute GBA guest entry, not a file offset (repeatable)
  --arm | --thumb               Require an ISA mode; ELF entries otherwise infer it from mappings
                                An odd Thumb pointer is normalized to its even instruction address
                                Raw ROM requires --entry and an explicit mode, at base 0x08000000
  --max-functions N             Positive discovery function limit (default: 256)
  --assume-aligned-loads         Separate GBA L1 view; dynamic load alignment is a precondition
  --view canonical|guided|clean L1 for analysis; canonical by default (not available with --hardware)
  --mem2reg                     Promote proved private stack locals; implies clean (not available with --hardware)
  --use-summaries               Separate L3 analysis projection; requires a byte-matched --project
  --index FILE                  Enrich brief with matched GBA index facts for unavailable direct callees (report only)
  --emit-ir                     Include annotated L1 (always included by brief)
  --slice return|reg:r0|mmio|site:bN:I|site:bN:term   Focus a slice (text/brief/dossier; repeatable)
  --slice-only                  Show a non-executable L1 excerpt; requires --format brief and --slice";

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum Format {
    #[default]
    Text,
    Brief,
    Dossier,
}

#[derive(Clone, Copy, Default)]
pub(super) enum View {
    #[default]
    Canonical,
    Guided,
    Clean { private_stack: bool },
}

#[derive(Default)]
pub(super) struct Options {
    pub format: Format,
    pub view: View,
    pub symbols: Vec<String>,
    pub entries: Vec<u64>,
    pub mode: Option<ContextId>,
    pub limits: Limits,
    pub assume_aligned_loads: bool,
    pub emit_ir: bool,
    pub slices: Vec<String>,
    pub slice_only: bool,
    pub index: ir_analysis::index::driver::IndexOptions,
    pub index_file: Option<PathBuf>,
    pub project: Option<ir_analysis::project::Project>,
    pub use_summaries: bool,
    pub bound: Option<ir_analysis::project::BoundSummaries>,
}

impl Options {
    pub fn queries_elf(&self) -> bool {
        !self.symbols.is_empty() || !self.entries.is_empty() || self.mode.is_some()
    }
}

pub(super) enum Source {
    Fixture(Option<String>),
    Real(Option<PathBuf>),
    Rom(PathBuf),
    Hardware { checkout: PathBuf, traces: Vec<PathBuf> },
    Help,
}

pub(super) fn parse(args: impl Iterator<Item = String>, mut options: Options) -> Result<(Source, Options), String> {
    let mut source = None;
    let mut positional = Vec::new();
    let mut format = None;
    let mut view = None;
    let mut mem2reg = false;
    let mut args = args.peekable();
    while let Some(arg) = args.next() {
        let mut value = || {
            if args.peek().is_none_or(|next| next.starts_with("--")) {
                return Err(format!("{arg} requires a value"));
            }
            Ok(args.next().expect("peeked argument"))
        };
        match arg.as_str() {
            "--fixture" | "--real" | "--rom" | "--hardware" | "--help" => {
                if source.replace(arg).is_some() {
                    return Err("specify only one of --fixture, --real, --rom, --hardware or --help".into());
                }
            }
            "--format" | "--dossier" => {
                let selected = if arg == "--dossier" { Format::Dossier } else {
                    match value()?.as_str() {
                        "text" => Format::Text,
                        "brief" => Format::Brief,
                        "dossier" => Format::Dossier,
                        other => return Err(format!("unknown output format {other:?}; expected text, brief or dossier")),
                    }
                };
                if format.replace(selected).is_some_and(|old| old != selected) {
                    return Err("conflicting --format/--dossier options".into());
                }
                options.format = selected;
            }
            "--view" => {
                let selected = match value()?.as_str() {
                    "canonical" => View::Canonical,
                    "guided" => View::Guided,
                    "clean" => View::Clean { private_stack: false },
                    other => return Err(format!("unknown L1 view {other:?}; expected canonical, guided or clean")),
                };
                if view.replace(selected).is_some() {
                    return Err("specify --view only once".into());
                }
            }
            "--mem2reg" => mem2reg = true,
            "--symbol" => options.symbols.push(value()?),
            "--entry" => {
                let raw = value()?;
                let hex = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")).unwrap_or(&raw);
                options.entries.push(u32::from_str_radix(hex, 16)
                    .map(u64::from).map_err(|_| format!("invalid 32-bit hexadecimal GBA entry {raw:?}"))?);
            }
            "--arm" | "--thumb" => {
                let mode = if arg == "--arm" { ARM } else { THUMB };
                if options.mode.replace(mode).is_some_and(|old| old != mode) {
                    return Err("--arm and --thumb are mutually exclusive".into());
                }
            }
            "--max-functions" => {
                let raw = value()?;
                options.limits.max_functions = raw.parse::<usize>().ok().filter(|&n| n != 0)
                    .ok_or_else(|| format!("invalid --max-functions {raw:?}; expected a positive integer"))?;
            }
            "--assume-aligned-loads" => options.assume_aligned_loads = true,
            "--use-summaries" => options.use_summaries = true,
            "--index" => {
                if options.index_file.replace(value()?.into()).is_some() {
                    return Err("specify --index only once".into());
                }
            }
            "--emit-ir" => options.emit_ir = true,
            "--slice" => options.slices.push(value()?),
            "--slice-only" => options.slice_only = true,
            "--" if source.is_some() => {
                positional.extend(args);
                break;
            }
            _ if arg.starts_with('-') => return Err(format!("unknown option {arg:?}\n{USAGE}")),
            _ if source.is_some() => positional.push(arg),
            _ => return Err(format!("unexpected argument {arg:?}\n{USAGE}")),
        }
    }
    if options.slice_only && (options.format != Format::Brief || options.slices.is_empty()) {
        return Err("--slice-only requires --format brief and an explicit --slice".into());
    }
    if options.index_file.is_some() {
        if options.index.index_out.is_some() {
            return Err("--index cannot be combined with --index-all/--index-out".into());
        }
        if matches!(source.as_deref(), Some("--hardware" | "--help")) {
            return Err("--index requires live GBA inspection (--real, --rom or a GBA fixture); not available with --hardware or --help".into());
        }
        if options.format != Format::Brief {
            return Err("--index requires --format brief".into());
        }
    }
    if options.use_summaries && (options.project.is_none() || options.index.index_out.is_some() || source.as_deref() == Some("--hardware")) {
        return Err("--use-summaries requires --project and a separate inspection, not canonical indexing or hardware replay".into());
    }
    if source.as_deref() == Some("--hardware") && (view.is_some() || mem2reg) {
        return Err("--hardware does not support --view or --mem2reg; capture replay and its correlation view are fixed. Use --real for opt-in analysis views".into());
    }
    options.view = match (view, mem2reg) {
        (Some(View::Canonical | View::Guided), true) => {
            return Err("--mem2reg requires --view clean (or omit --view)".into());
        }
        (_, true) => View::Clean { private_stack: true },
        (selected, false) => selected.unwrap_or_default(),
    };
    let has_queries = !options.symbols.is_empty() || !options.entries.is_empty();
    let mut values = positional.into_iter();
    let source = match source.as_deref() {
        Some("--help") => Source::Help,
        None | Some("--fixture") => {
            if has_queries {
                return Err("--symbol and --entry select roots only in --real or --rom mode".into());
            }
            let mut fixture = values.next();
            if let Some(mode) = options.mode {
                let required = if mode == ARM { "arm" } else { "thumb" };
                if fixture.as_deref().is_some_and(|found| found != required) {
                    return Err(format!("--{required} conflicts with the selected fixture architecture"));
                }
                fixture.get_or_insert_with(|| required.to_owned());
            }
            if options.assume_aligned_loads && fixture.as_deref() == Some("x86") {
                return Err("--assume-aligned-loads is a GBA-only contract, not available for the x86 fixture".into());
            }
            if options.index_file.is_some() && !matches!(fixture.as_deref(), Some("arm" | "thumb")) {
                return Err("--index requires one GBA fixture (--fixture arm|thumb)".into());
            }
            Source::Fixture(fixture)
        }
        Some("--real") => {
            if options.mode.is_some() && !has_queries {
                return Err("--arm or --thumb with --real requires --entry or --symbol".into());
            }
            Source::Real(values.next().map(PathBuf::from))
        }
        Some("--rom") => {
            if !options.symbols.is_empty() {
                return Err("--rom has no symbol table; use --entry or select --real for --symbol".into());
            }
            if (options.entries.is_empty() || options.mode.is_none()) && options.project.is_none() {
                return Err("--rom requires at least one absolute --entry HEX and an explicit --arm or --thumb mode".into());
            }
            Source::Rom(values.next().map(PathBuf::from).ok_or_else(|| "--rom requires a path".to_owned())?)
        }
        Some("--hardware") => {
            let checkout = values.next().map(PathBuf::from).ok_or(USAGE)?;
            let traces: Vec<_> = values.by_ref().map(PathBuf::from).collect();
            if traces.is_empty() { return Err(USAGE.into()); }
            if has_queries || options.mode.is_some() {
                return Err("--hardware uses trace entry roots and ELF mapping modes; use --real for --symbol, --entry, --arm or --thumb".into());
            }
            Source::Hardware { checkout, traces }
        }
        _ => unreachable!("recognized source option"),
    };
    if let Some(extra) = values.next() {
        return Err(format!("unexpected argument {extra:?}\n{USAGE}"));
    }
    Ok((source, options))
}
