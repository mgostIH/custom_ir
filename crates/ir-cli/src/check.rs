//! `custom-ir check`: reachability, bounds and assertions at block terminators of
//! one function, decided over the bounded SAT/SMT path projection
//! ([`ir_sat::check`], [`ir_sat::symabs`]).
use std::{
    io::Write,
    path::{Path, PathBuf},
};
use arch_gba::{AAPCS, Gba, THUMB};
use gba_image::{ExecutableRom, Images, checkout, parse_elf, read_images};
use ir_analysis::{
    discover::{self, discover},
    frame::{Frame, FrameContract},
    value::{AbsVal, ValueAnalysis},
    view::{IrView, SupportInputs, prepare_module},
};
use ir_core::ast::{BlockId, Bits, Function, Operand, ValueId};
use ir_passes::ReadOnlyImage;
use ir_sat::{
    check::{self, Cmp, Scope, Verdict, Witness},
    path::Limits,
    resolve::PathSatResolver,
    symabs::{self, Status},
};

pub const USAGE: &str = "\
Usage: custom-ir check (--ir FILE | --real --symbol NAME [--checkout DIR]) QUERY... [OPTIONS]

Decide properties of one function at the terminator of block bbN, over every normal
execution from entry, with the bounded SAT/SMT path projection. Blocks and values use
the printed IR numbering (bbN, %N); --emit-ir prints the checked function.

Queries (repeatable):
  --reach bbN              reachable, with an entry witness (exit 0), or proved unreachable (exit 1)
  --bounds bbN:%V          proved unsigned/signed bounds and known bits of %V (exit 0),
                           unreachable (exit 1), or no projection (exit 2; value-analysis facts only)
  --assert bbN:%V[OP C]    %V OP C on every execution reaching bbN, OP one of == != < <= > >=
                           (unsigned; without OP: %V != 0): proved (exit 0) or a counterexample (exit 1)

Inputs:
  --ir FILE                a text IR function; no immutable image bytes
  --real --symbol NAME     the canonical discovery L1 of an Emerald ELF function, with the image's
                           immutable bytes as ROM tables; --checkout DIR, else $POKEEMERALD_DIR
  --private-stack          (--real) assume the proved private stack frame of the AAPCS locals contract

Options:
  --max-blocks N  --max-ops N  --max-gates N  --max-calls N  --max-ticks N  --max-table-bytes N
  --emit-ir                print the checked function first

Exit status: 2 if any query errs or is unknown (unsupported slice or a budget), else 1 if any
query is unreachable or refuted, else 0. Witnesses and counterexamples come only from the exact
part of a projection; budgets never prove or refute.";

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Outcome {
    /// Every query is reachable, bounded or proved.
    Holds,
    /// Some query is unreachable or has a counterexample.
    Refuted,
    /// Some query is unknown.
    Unknown,
}

enum Query {
    Reach(BlockId),
    Bounds(BlockId, ValueId),
    Assert(BlockId, ValueId, Option<(Cmp, u64)>),
}

enum Source<'a> {
    Ir(&'a Path),
    Real { checkout: Option<PathBuf>, symbol: &'a str },
}

struct Options<'a> {
    source: Source<'a>,
    queries: Vec<Query>,
    limits: Limits,
    emit_ir: bool,
    private_stack: bool,
}

/// The checked function with its value analysis and optional frame contract.
struct Subject {
    label: String,
    function: Function,
    facts: ValueAnalysis,
    frame: Option<Frame>,
}

/// Run `custom-ir check` with its arguments (after the subcommand name).
pub fn run_to<T: AsRef<str>>(args: &[T], out: &mut impl Write) -> Result<Outcome, String> {
    let Some(options) = parse(args)? else {
        writeln!(out, "{USAGE}").map_err(|e| e.to_string())?;
        return Ok(Outcome::Holds);
    };
    match &options.source {
        Source::Ir(path) => {
            let text = std::fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
            let function = ir_core::text::parse(&text).map_err(|e| format!("{}: {e}", path.display()))?;
            ir_core::verify::verify(&function).map_err(|e| format!("{}: {e}", path.display()))?;
            let facts = ir_analysis::value::analyze(&function)?;
            let subject = Subject { label: format!("{} (@{})", path.display(), function.name), function, facts, frame: None };
            report(out, &options, &subject, &ReadOnlyImage::new(&[])?)
        }
        Source::Real { checkout: dir, symbol } => {
            let dir = checkout(dir.clone())?;
            let Some(Images { elf, rom }) = read_images(&dir)? else {
                return Err(format!("missing pokeemerald.elf or pokeemerald.gba in {}", dir.display()));
            };
            let elf = parse_elf(&elf)?;
            let cartridge = ExecutableRom::new(&elf, &rom)?;
            let subject = lift(&cartridge, symbol, options.private_stack)?;
            report(out, &options, &subject, &ReadOnlyImage::new(cartridge.readonly())?)
        }
    }
}

/// The canonical discovery L1 of `symbol` alone (calls stay calls), as `custom-ir
/// inspect` lifts it.
fn lift(cartridge: &ExecutableRom<'_, '_>, symbol: &str, private_stack: bool) -> Result<Subject, String> {
    let selection = cartridge.select(&[symbol.to_owned()], &[], None)?;
    let &[root] = selection.roots.as_slice() else {
        return Err(format!("symbol {symbol} selects {} entries", selection.roots.len()));
    };
    let limits = discover::Limits { max_functions: 1, ..discover::Limits::default() };
    let mut resolver = PathSatResolver::default();
    let discovered =
        discover(&[root], &AAPCS, cartridge.readonly(), limits, |at| cartridge.decode(at, &Gba), Some(&mut resolver))?;
    let function = discovered.functions.get(&root).ok_or("discovery did not lift the symbol")?.clone();
    let mode = if root.context == THUMB { "thumb" } else { "arm" };
    let label = format!("{symbol} @ {:#010x} ({mode}; canonical discovery L1, callees not inlined)", root.pc);
    let (facts, frame) = if private_stack {
        // Under the frame contract the facts may also use values of proved private spills.
        let contract = FrameContract::AbiPrivateLocals;
        let prepared = prepare_module(&discovered, &AAPCS, contract, IrView::Canonical, None, SupportInputs::default())?;
        let mut analysis = prepared.analyze(&AAPCS, 100_000, contract, cartridge.readonly())?;
        let frame = analysis.frames.remove(&root).ok_or("no private stack frame was proved for the function")?;
        (analysis.ranges.remove(&root).ok_or("missing value analysis")?, Some(frame))
    } else {
        // No contract beyond the immutable image, which the projection models itself.
        (ir_analysis::value::analyze(&function)?, None)
    };
    Ok(Subject { label, function, facts, frame })
}

fn report(out: &mut impl Write, options: &Options<'_>, subject: &Subject, readonly: &ReadOnlyImage<'_>) -> Result<Outcome, String> {
    let Subject { label, function, facts, frame } = subject;
    let w = |e: std::io::Error| e.to_string();
    writeln!(out, "Function: {label}, {} blocks", function.blocks.len()).map_err(w)?;
    let image = if readonly.is_empty() { "none (every load unmodeled)" } else { "immutable bytes as ROM tables" };
    let stack = if frame.is_some() { "proved private frame (AbiPrivateLocals)" } else { "none (stack memory unmodeled)" };
    writeln!(out, "Contracts: image: {image}; private stack: {stack}").map_err(w)?;
    if options.emit_ir {
        write!(out, "{function}").map_err(w)?;
    }
    let scope = Scope { function, facts, readonly, frame: frame.as_ref(), limits: options.limits };
    let mut outcome = Outcome::Holds;
    for query in &options.queries {
        let (line, result) = match query {
            Query::Reach(at) => {
                let (text, result) = match check::reach(&scope, *at)? {
                    Verdict::Witnessed(witness) => (format!("REACHABLE; witness {}", entry(&witness)), Outcome::Holds),
                    Verdict::Proved => ("UNREACHABLE (proved)".to_owned(), Outcome::Refuted),
                    Verdict::Unknown(why) => (format!("UNKNOWN ({why})"), Outcome::Unknown),
                };
                (format!("reach bb{}: {text}", at.0), result)
            }
            Query::Bounds(at, value) => {
                let operand = Operand::Value(*value);
                if facts.operand(*at, &operand).is_none() && facts.reachable(*at) {
                    return Err(format!("%{} is not in scope at the terminator of bb{}", value.0, at.0));
                }
                let report = symabs::tighten(function, facts, *at, &operand, readonly, frame.as_ref(), options.limits)?;
                let (status, result) = match report.status {
                    Status::Unreachable => ("unreachable (proved)", Outcome::Refuted),
                    Status::NotProjected => ("not projected: value-analysis facts only", Outcome::Unknown),
                    Status::Partial => ("partial: query budget exhausted, bounds sound", Outcome::Holds),
                    Status::Complete => ("complete: optimal for the projection", Outcome::Holds),
                };
                let mut text = format!("bounds bb{}:%{}: ", at.0, value.0);
                if let Some(outer) = report.outer {
                    text += &bounds(outer);
                    text += "; ";
                }
                text += &format!("{status}; {} solver calls", report.calls);
                if !report.witnesses.is_empty() {
                    let shown: Vec<String> = report.witnesses.iter().take(8).map(|v| format!("{v:#x}")).collect();
                    text += &format!("; witnesses {}", shown.join(", "));
                }
                (text, result)
            }
            Query::Assert(at, value, relation) => {
                let operand = Operand::Value(*value);
                let (cmp, constant, shown) = match *relation {
                    Some((cmp, constant)) => (cmp, constant, format!("%{} {} {constant:#x}", value.0, symbol(cmp))),
                    None => (Cmp::Ne, 0, format!("%{} != 0", value.0)),
                };
                let (text, result) = match check::assert(&scope, *at, &operand, cmp, constant)? {
                    Verdict::Proved => ("PROVED".to_owned(), Outcome::Holds),
                    Verdict::Witnessed(witness) => {
                        let got = witness.value.as_ref().map_or_else(String::new, |v| format!("%{} = {}; ", value.0, hex(v)));
                        (format!("COUNTEREXAMPLE {got}{}", entry(&witness)), Outcome::Refuted)
                    }
                    Verdict::Unknown(why) => (format!("UNKNOWN ({why})"), Outcome::Unknown),
                };
                (format!("assert bb{}: {shown}: {text}", at.0), result)
            }
        };
        writeln!(out, "{line}").map_err(w)?;
        outcome = outcome.max(result);
    }
    Ok(outcome)
}

fn entry(witness: &Witness) -> String {
    let params: Vec<String> = witness.params.iter().map(hex).collect();
    let registers: Vec<String> = witness.registers.iter().map(|(reg, v)| format!("reg{}={}", reg.0, hex(v))).collect();
    match (params.is_empty(), registers.is_empty()) {
        (true, true) => "(any entry state)".to_owned(),
        (false, true) => format!("params [{}]", params.join(", ")),
        (true, false) => format!("entry registers {}", registers.join(" ")),
        (false, false) => format!("params [{}], entry registers {}", params.join(", "), registers.join(" ")),
    }
}

/// `0x`-prefixed hexadecimal of a value of any width.
fn hex(value: &Bits) -> String {
    let digits: String = value.to_le_bytes().iter().rev().map(|b| format!("{b:02x}")).collect();
    let digits = digits.trim_start_matches('0');
    format!("0x{}", if digits.is_empty() { "0" } else { digits })
}

fn bounds(value: AbsVal) -> String {
    let (Some((ulo, uhi)), Some((slo, shi)), Some((zero, one))) = (value.unsigned(), value.signed(), value.known_bits())
    else {
        return format!("{} bits: no bounds", value.width().bits());
    };
    format!("unsigned [{ulo:#x}, {uhi:#x}], signed [{slo}, {shi}], known zero {zero:#x} one {one:#x}")
}

fn symbol(cmp: Cmp) -> &'static str {
    match cmp {
        Cmp::Eq => "==",
        Cmp::Ne => "!=",
        Cmp::Ult => "<",
        Cmp::Ule => "<=",
        Cmp::Ugt => ">",
        Cmp::Uge => ">=",
    }
}

fn parse<T: AsRef<str>>(args: &[T]) -> Result<Option<Options<'_>>, String> {
    if args.is_empty() || matches!(args, [only] if matches!(only.as_ref(), "--help" | "-h")) {
        return Ok(None);
    }
    let mut args = args.iter().map(AsRef::as_ref);
    let (mut ir, mut real, mut symbol, mut dir) = (None, false, None, None);
    let (mut emit_ir, mut private_stack) = (false, false);
    let mut queries = Vec::new();
    let mut limits = Limits::default();
    while let Some(flag) = args.next() {
        let mut value = || args.next().filter(|v| !v.starts_with("--") && !v.is_empty()).ok_or_else(|| format!("{flag} requires a value"));
        match flag {
            "--ir" => ir = Some(Path::new(value()?)),
            "--real" => real = true,
            "--symbol" => symbol = Some(value()?),
            "--checkout" => dir = Some(PathBuf::from(value()?)),
            "--private-stack" => private_stack = true,
            "--emit-ir" => emit_ir = true,
            "--reach" => queries.push(Query::Reach(block(value()?)?)),
            "--bounds" => {
                let (at, rest) = site(value()?)?;
                queries.push(Query::Bounds(at, operand(rest)?));
            }
            "--assert" => {
                let (at, rest) = site(value()?)?;
                queries.push(assertion(at, rest)?);
            }
            "--max-blocks" => limits.max_blocks = size(value()?, flag)?,
            "--max-ops" => limits.max_ops = size(value()?, flag)?,
            "--max-gates" => limits.max_gates = size(value()?, flag)?,
            "--max-calls" => limits.max_calls = size(value()?, flag)?,
            "--max-ticks" => limits.max_ticks = positive(value()?, flag)?,
            "--max-table-bytes" => limits.max_table_cells = size(value()?, flag)?,
            _ => return Err(format!("unknown option {flag:?}; try custom-ir help check")),
        }
    }
    let source = match (ir, real, symbol) {
        (Some(path), false, None) => {
            if dir.is_some() || private_stack {
                return Err("--checkout and --private-stack require --real".into());
            }
            Source::Ir(path)
        }
        (None, true, Some(symbol)) => Source::Real { checkout: dir, symbol },
        (None, true, None) => return Err("--real requires --symbol NAME".into()),
        _ => return Err("choose one input: --ir FILE, or --real --symbol NAME".into()),
    };
    if queries.is_empty() && !emit_ir {
        return Err("no query: use --reach, --bounds or --assert (or --emit-ir)".into());
    }
    Ok(Some(Options { source, queries, limits, emit_ir, private_stack }))
}

fn block(text: &str) -> Result<BlockId, String> {
    let digits = text.strip_prefix("bb").ok_or_else(|| format!("expected a block bbN, got {text:?}"))?;
    let id = digits.parse().map_err(|_| format!("expected a block bbN, got {text:?}"))?;
    Ok(BlockId(id))
}

/// `bbN:REST` → (`bbN`, `REST`).
fn site(text: &str) -> Result<(BlockId, &str), String> {
    let (at, rest) = text.split_once(':').ok_or_else(|| format!("expected bbN:%V..., got {text:?}"))?;
    Ok((block(at)?, rest))
}

fn operand(text: &str) -> Result<ValueId, String> {
    let digits = text.trim().strip_prefix('%').ok_or_else(|| format!("expected a value %N, got {text:?}"))?;
    let id = digits.parse().map_err(|_| format!("expected a value %N, got {text:?}"))?;
    Ok(ValueId(id))
}

fn assertion(at: BlockId, text: &str) -> Result<Query, String> {
    const OPS: [(&str, Cmp); 6] =
        [("==", Cmp::Eq), ("!=", Cmp::Ne), ("<=", Cmp::Ule), (">=", Cmp::Uge), ("<", Cmp::Ult), (">", Cmp::Ugt)];
    let found = OPS.iter().filter_map(|&(op, cmp)| text.find(op).map(|index| (index, op, cmp))).min_by_key(|&(index, op, _)| (index, std::cmp::Reverse(op.len())));
    let Some((index, op, cmp)) = found else {
        return Ok(Query::Assert(at, operand(text)?, None));
    };
    let constant = number(text[index + op.len()..].trim(), "assertion constant")?;
    Ok(Query::Assert(at, operand(&text[..index])?, Some((cmp, constant))))
}

fn number(text: &str, what: &str) -> Result<u64, String> {
    let (radix, digits) =
        if let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) { (16, hex) } else { (10, text) };
    u64::from_str_radix(digits, radix).map_err(|error| format!("invalid {what} {text:?}: {error}"))
}

fn positive(text: &str, flag: &str) -> Result<u64, String> {
    let value = number(text, flag)?;
    if value == 0 {
        return Err(format!("{flag} must be positive"));
    }
    Ok(value)
}

fn size(text: &str, flag: &str) -> Result<usize, String> {
    usize::try_from(positive(text, flag)?).map_err(|_| format!("{flag} does not fit the host size"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn assertions_parse_operators_by_position_and_length() -> Result<(), String> {
        for (text, cmp, constant) in
            [("%3<=0x10", Cmp::Ule, 16), ("%3 < 7", Cmp::Ult, 7), ("%3>=1", Cmp::Uge, 1), ("%3!=0", Cmp::Ne, 0)]
        {
            let Query::Assert(BlockId(2), ValueId(3), Some(got)) = assertion(BlockId(2), text)? else {
                return Err(format!("{text}: not an assertion on %3"));
            };
            assert_eq!(got, (cmp, constant), "{text}");
        }
        assert!(matches!(assertion(BlockId(0), "%4")?, Query::Assert(_, ValueId(4), None)));
        assert!(assertion(BlockId(0), "%4 <").is_err());
        assert!(site("4:%1").is_err());
        Ok(())
    }
}
