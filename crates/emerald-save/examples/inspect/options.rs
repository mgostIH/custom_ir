use std::path::PathBuf;

use arch_gba::{ARM, THUMB};
use ir_analysis::discover::Limits;
use ir_core::ast::ContextId;

pub(super) const USAGE: &str = "inspect_module [--dossier] [--fixture [arm|thumb|x86] | --real [CHECKOUT] | --rom PATH | --hardware CHECKOUT TRACE...]
  --format text|brief|dossier    Output format (default: text; --dossier is an alias)
  --symbol NAME                 ELF function or code label (--real; repeatable)
  --entry HEX                   Absolute GBA guest entry, not a file offset (repeatable)
  --arm | --thumb               Require an ISA mode; ELF entries otherwise infer it from mappings
                                An odd Thumb pointer is normalized to its even instruction address
                                Raw ROM requires --entry and an explicit mode, at base 0x08000000
  --max-functions N             Positive discovery function limit (default: 256)
  --assume-aligned-loads         Separate GBA L1 view; dynamic load alignment is a precondition
  --emit-ir                     Include annotated L1 (always included by brief)
  --slice return|reg:r0|mmio|site:bN:I   Focus a slice in the reported L1 (repeatable)";

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum Format {
    #[default]
    Text,
    Brief,
    Dossier,
}

#[derive(Default)]
pub(super) struct Options {
    pub format: Format,
    pub symbols: Vec<String>,
    pub entries: Vec<u64>,
    pub mode: Option<ContextId>,
    pub limits: Limits,
    pub assume_aligned_loads: bool,
    pub emit_ir: bool,
    pub slices: Vec<String>,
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

pub(super) fn parse(args: impl Iterator<Item = String>) -> Result<(Source, Options), String> {
    let mut options = Options::default();
    let mut source = None;
    let mut positional = Vec::new();
    let mut format = None;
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
            "--emit-ir" => options.emit_ir = true,
            "--slice" => options.slices.push(value()?),
            "--" if source.is_some() => {
                positional.extend(args);
                break;
            }
            _ if arg.starts_with('-') => return Err(format!("unknown option {arg:?}\n{USAGE}")),
            _ if source.is_some() => positional.push(arg),
            _ => return Err(format!("unexpected argument {arg:?}\n{USAGE}")),
        }
    }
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
            if options.entries.is_empty() || options.mode.is_none() {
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
