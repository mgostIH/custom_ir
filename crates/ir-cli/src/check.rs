//! `custom-ir check`: reachability, bounds and assertions at block terminators of
//! one function, decided over the bounded SAT/SMT path projection
//! ([`ir_sat::check`], [`ir_sat::symabs`]).
use std::{
    collections::{BTreeMap, VecDeque},
    io::Write,
    path::{Path, PathBuf},
};
use arch_gba::{AAPCS, Gba, THUMB};
use gba_image::{ExecutableRom, Images, checkout, parse_elf, read_images};
use ir_analysis::{
    discover::{self, Discovery, discover},
    frame::{Frame, FrameContract},
    value::{AbsVal, ValueAnalysis},
    view::{IrView, SupportInputs, prepare_module},
};
use ir_core::{
    ast::{BlockId, Bits, ContextId, Function, Operand, Term, ValueId},
    provenance::{Address, Provenance, Site},
    text::{Names, parse_with_names},
};
use ir_passes::inline::{CalleeReturn, inline_call, is_acyclic};
use ir_passes::ReadOnlyImage;
use ir_sat::{
    check::{self, BigInt, Cmp, Rhs, Scope, Verdict, Witness},
    path::Limits,
    resolve::PathSatResolver,
    symabs::{self, Status},
};

pub const USAGE: &str = "\
Usage: custom-ir check (--ir FILE | --real --symbol NAME [--checkout DIR]) QUERY... [OPTIONS]

Decide properties of one function at the terminator of block bbN, over every normal
execution from entry, with the bounded SAT/SMT path projection. Blocks and values use
the printed IR numbering (bbN, %N); with --ir they may also use the file's block labels
and %names. --emit-ir prints the checked function.

Queries (repeatable):
  --reach bbN              reachable, with an entry witness (exit 0), or proved unreachable (exit 1)
  --bounds bbN:%V          proved unsigned/signed bounds and known bits of %V (exit 0),
                           unreachable (exit 1), or no projection (exit 2; value-analysis facts only)
  --assert bbN:%V[OP RHS]  %V OP RHS on every execution reaching bbN: proved (exit 0) or a
                           counterexample with both values (exit 1). OP: == != < <= > >= (unsigned)
                           or s< s<= s> s>= (signed); RHS: an integer (decimal, 0x hex, or negative:
                           -1, -0x80000000) in the operand's range for OP, or another value %W of the
                           same width in scope at bbN; without OP: %V != 0. A name runs to the first
                           non-name character, so write `%v s< 0` (`%vs<0` compares %vs).

Inputs:
  --ir FILE                a text IR function; no immutable image bytes
  --real --symbol NAME     the canonical discovery L1 of an Emerald ELF function, with the image's
                           immutable bytes as ROM tables; --checkout DIR, else $POKEEMERALD_DIR
  --private-stack          (--real) assume the proved private stack frame of the AAPCS locals contract
  --inline-depth N         (--real) inline direct calls to acyclic callees of at most 64 blocks, and
                           their calls, N levels deep (default 0: calls stay calls)

Options:
  --max-blocks N  --max-ops N  --max-gates N  --max-calls N  --max-ticks N  --max-table-bytes N
                           budgets per query (defaults 64, 512, 100000, 512, 200000000, 65536)
  --emit-ir                print the checked function first

Exit status: 2 if any query errs or is unknown, else 1 if any query is unreachable or refuted,
else 0. An unknown names its reason: a budget (block, op, gate, table byte, call, tick or
refinement limit), unsupported semantics in the slice, an imprecise path (only an inexact part of
the projection satisfies the query), or solver incompleteness. Witnesses and counterexamples come
only from the exact part of a projection; budgets never prove or refute.";

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Outcome {
    /// Every query is reachable, bounded or proved.
    Holds,
    /// Some query is unreachable or has a counterexample.
    Refuted,
    /// Some query is unknown.
    Unknown,
}

/// A query as written: blocks and values are resolved once the function is known.
enum Query<'a> {
    Reach(&'a str),
    Bounds(&'a str, &'a str),
    Assert(&'a str, &'a str, Option<(Cmp, Operand2<'a>)>),
}

/// The right-hand side of an assertion as written.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Operand2<'a> {
    Constant(BigInt),
    Value(&'a str),
}

enum Source<'a> {
    Ir(&'a Path),
    Real { checkout: Option<PathBuf>, symbol: &'a str },
}

struct Options<'a> {
    source: Source<'a>,
    queries: Vec<Query<'a>>,
    limits: Limits,
    emit_ir: bool,
    private_stack: bool,
    inline_depth: usize,
}

/// The checked function with its value analysis, optional frame contract and, for
/// `--ir`, its source names.
struct Subject {
    label: String,
    function: Function,
    facts: ValueAnalysis,
    frame: Option<Frame>,
    names: Option<Names>,
    /// Callees inlined into `function`, in inlining order.
    inlined: Vec<String>,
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
            let (function, names) = parse_with_names(&text).map_err(|e| format!("{}: {e}", path.display()))?;
            ir_core::verify::verify(&function).map_err(|e| format!("{}: {e}", path.display()))?;
            let facts = ir_analysis::value::analyze(&function)?;
            let label = format!("{} (@{})", path.display(), function.name);
            let subject = Subject { label, function, facts, frame: None, names: Some(names), inlined: Vec::new() };
            report(out, &options, &subject, &ReadOnlyImage::new(&[])?)
        }
        Source::Real { checkout: dir, symbol } => {
            let dir = checkout(dir.clone())?;
            let Some(Images { elf, rom }) = read_images(&dir)? else {
                return Err(format!("missing pokeemerald.elf or pokeemerald.gba in {}", dir.display()));
            };
            let elf = parse_elf(&elf)?;
            let cartridge = ExecutableRom::new(&elf, &rom)?;
            let subject = lift(&cartridge, symbol, options.private_stack, options.inline_depth)?;
            report(out, &options, &subject, &ReadOnlyImage::new(cartridge.readonly())?)
        }
    }
}

/// Inlined callees have at most this many blocks and no cycle.
const INLINE_MAX_BLOCKS: usize = 64;

/// The canonical discovery L1 of the function at `entry` alone (calls stay calls), as
/// `custom-ir inspect` lifts it, with its provenance.
fn discover_one(cartridge: &ExecutableRom<'_, '_>, entry: Address) -> Result<(Discovery, Function, Provenance), String> {
    let limits = discover::Limits { max_functions: 1, ..discover::Limits::default() };
    let mut resolver = PathSatResolver::default();
    let discovered =
        discover(&[entry], &AAPCS, cartridge.readonly(), limits, |at| cartridge.decode(at, &Gba), Some(&mut resolver))?;
    let function = discovered.functions.get(&entry).ok_or("discovery did not lift the function")?.clone();
    let provenance = discovered.provenance.get(&entry).cloned().unwrap_or_default();
    Ok((discovered, function, provenance))
}

/// The direct calls of `f`: call block, callee, and the address the callee returns to,
/// the end of the call instruction (the last instruction in the call's provenance).
fn direct_calls(f: &Function, provenance: &Provenance) -> Vec<(BlockId, Address, Address)> {
    let mut calls = Vec::new();
    for (index, block) in f.blocks.iter().enumerate() {
        let Term::Call { context: Operand::Imm(context), target: Operand::Imm(target), .. } = &block.term else {
            continue;
        };
        let Ok(context) = u32::try_from(context.low_u64()) else { continue };
        let at = BlockId(index as u32);
        let Some(call) = provenance.get(&Site::Term(at)).and_then(|bundle| bundle.last()) else { continue };
        let Some(pc) = call.address.pc.checked_add(call.bytes.len() as u64) else { continue };
        let callee = Address { context: ContextId(context), pc: target.low_u64() };
        calls.push((at, callee, Address { context: call.address.context, pc }));
    }
    calls
}

/// The canonical discovery L1 of `symbol`, with direct calls to small acyclic callees
/// (and theirs) inlined `inline_depth` levels deep.
fn lift(cartridge: &ExecutableRom<'_, '_>, symbol: &str, private_stack: bool, inline_depth: usize) -> Result<Subject, String> {
    let selection = cartridge.select(&[symbol.to_owned()], &[], None)?;
    let &[root] = selection.roots.as_slice() else {
        return Err(format!("symbol {symbol} selects {} entries", selection.roots.len()));
    };
    let (discovered, mut function, provenance) = discover_one(cartridge, root)?;
    let mut pending: VecDeque<(BlockId, Address, Address, usize)> =
        direct_calls(&function, &provenance).into_iter().map(|(at, callee, back)| (at, callee, back, 1)).collect();
    let mut callees: BTreeMap<Address, Option<(Function, Provenance)>> = BTreeMap::new();
    let mut inlined = Vec::new();
    while let Some((at, callee, back, level)) = pending.pop_front() {
        if level > inline_depth {
            continue;
        }
        let body = callees.entry(callee).or_insert_with(|| {
            discover_one(cartridge, callee).ok().map(|(_, f, p)| (f, p)).filter(|(f, _)| {
                f.blocks.len() <= INLINE_MAX_BLOCKS
                    && is_acyclic(f)
                    && !f.blocks.iter().any(|b| matches!(b.term, Term::Return(_)))
            })
        });
        let Some((body, body_provenance)) = body else { continue };
        let next = inline_call(&function, at, body, CalleeReturn::Jump(back))?;
        function = next.function;
        let name = selection.names.get(&callee).cloned().unwrap_or_else(|| format!("{:#010x}", callee.pc));
        inlined.push(name);
        // Earlier call sites move with their blocks (or vanish when only this callee's
        // return reached them).
        pending = pending.into_iter()
            .filter_map(|(site, inner, inner_back, depth)| Some((next.caller[site.0 as usize]?, inner, inner_back, depth)))
            .collect();
        for (site, inner, inner_back) in direct_calls(body, body_provenance) {
            pending.push_back((next.callee[site.0 as usize], inner, inner_back, level + 1));
        }
    }
    let mode = if root.context == THUMB { "thumb" } else { "arm" };
    let label = if inline_depth == 0 {
        format!("{symbol} @ {:#010x} ({mode}; canonical discovery L1, callees not inlined)", root.pc)
    } else {
        let names = if inlined.is_empty() { "none".to_owned() } else { inlined.join(", ") };
        format!("{symbol} @ {:#010x} ({mode}; canonical discovery L1, inline depth {inline_depth}; inlined: {names})", root.pc)
    };
    let (facts, frame) = if private_stack && !inlined.is_empty() {
        // The frame contract covers the inlined callees' frames too: they lie below the
        // caller's stack pointer at the call. Facts are contract-free.
        let frame = ir_analysis::frame::recover_with_contract(&function, &AAPCS, FrameContract::AbiPrivateLocals)?;
        (ir_analysis::value::analyze(&function)?, Some(frame))
    } else if private_stack {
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
    Ok(Subject { label, function, facts, frame, names: None, inlined })
}

fn report(out: &mut impl Write, options: &Options<'_>, subject: &Subject, readonly: &ReadOnlyImage<'_>) -> Result<Outcome, String> {
    let Subject { label, function, facts, frame, names, inlined } = subject;
    let names = names.as_ref();
    let w = |e: std::io::Error| e.to_string();
    writeln!(out, "Function: {label}, {} blocks", function.blocks.len()).map_err(w)?;
    let image = if readonly.is_empty() { "none (every load unmodeled)" } else { "immutable bytes as ROM tables" };
    let stack = if frame.is_some() { "proved private frame (AbiPrivateLocals)" } else { "none (stack memory unmodeled)" };
    let calls = if inlined.is_empty() { "calls stay calls".to_owned() } else { format!("inlined callees: {}", inlined.join(", ")) };
    writeln!(out, "Contracts: image: {image}; private stack: {stack}; {calls}").map_err(w)?;
    if options.emit_ir {
        write!(out, "{function}").map_err(w)?;
    }
    let scope = Scope { function, facts, readonly, frame: frame.as_ref(), limits: options.limits };
    let blocks = function.blocks.len();
    let mut outcome = Outcome::Holds;
    for query in &options.queries {
        let (line, result) = match query {
            Query::Reach(at_text) => {
                let at = resolve_block(names, blocks, at_text)?;
                let (text, result) = match check::reach(&scope, at)? {
                    Verdict::Witnessed(witness) => (format!("REACHABLE; witness {}", entry(&witness)), Outcome::Holds),
                    Verdict::Proved => ("UNREACHABLE (proved)".to_owned(), Outcome::Refuted),
                    Verdict::Unknown(why) => (format!("UNKNOWN ({why})"), Outcome::Unknown),
                };
                (format!("reach {}: {text}", shown_block(at, at_text)), result)
            }
            Query::Bounds(at_text, value_text) => {
                let (at, value) = (resolve_block(names, blocks, at_text)?, resolve_value(names, value_text)?);
                let operand = Operand::Value(value);
                if facts.operand(at, &operand).is_none() && facts.reachable(at) {
                    return Err(format!("%{} is not in scope at the terminator of bb{}", value.0, at.0));
                }
                let report = symabs::tighten(function, facts, at, &operand, readonly, frame.as_ref(), options.limits)?;
                let why = report.stopped.as_ref().map_or_else(|| "no reason recorded".to_owned(), ToString::to_string);
                let (status, result) = match report.status {
                    Status::Unreachable => ("unreachable (proved)".to_owned(), Outcome::Refuted),
                    Status::NotProjected => (format!("not projected ({why}): value-analysis facts only"), Outcome::Unknown),
                    Status::Partial => (format!("partial ({why}): bounds sound"), Outcome::Holds),
                    Status::Complete => ("complete: optimal for the projection".to_owned(), Outcome::Holds),
                };
                let mut text = format!("bounds {}:{}: ", shown_block(at, at_text), shown_value(value, value_text));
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
            Query::Assert(at_text, value_text, relation) => {
                let at = resolve_block(names, blocks, at_text)?;
                // `%vs<0` names `%vs`: a signed operator needs a space before it.
                let value = resolve_value(names, value_text).map_err(|error| {
                    let unsigned_order = relation.as_ref().is_some_and(|(cmp, _)| matches!(cmp, Cmp::Ult | Cmp::Ule | Cmp::Ugt | Cmp::Uge));
                    if unsigned_order && value_text.trim_end().ends_with('s') && error.starts_with("unknown value") {
                        format!("{error} (hint: add a space before signed operators like '%v s< 0')")
                    } else {
                        error
                    }
                })?;
                let mut compared = vec![(value, shown_value(value, value_text))];
                if let Some((_, Operand2::Value(text))) = relation {
                    let other = resolve_value(names, text)?;
                    compared.push((other, shown_value(other, text)));
                }
                let operands: Vec<Operand> = compared.iter().map(|&(id, _)| Operand::Value(id)).collect();
                let name = &compared[0].1;
                let (cmp, rhs, shown) = match relation {
                    Some((cmp, Operand2::Constant(c))) => (*cmp, Rhs::Constant(c.clone()), format!("{name} {} {}", cmp.symbol(), literal(*cmp, c))),
                    Some((cmp, Operand2::Value(_))) => (*cmp, Rhs::Value(&operands[1]), format!("{name} {} {}", cmp.symbol(), compared[1].1)),
                    None => (Cmp::Ne, Rhs::constant(0), format!("{name} != 0")),
                };
                let (text, result) = match check::assert(&scope, at, &operands[0], cmp, rhs)? {
                    Verdict::Proved => ("PROVED".to_owned(), Outcome::Holds),
                    Verdict::Witnessed(witness) => {
                        let got: String = compared.iter().zip(&witness.values).map(|((id, _), v)| format!("%{} = {}; ", id.0, hex(v))).collect();
                        (format!("COUNTEREXAMPLE {got}{}", entry(&witness)), Outcome::Refuted)
                    }
                    Verdict::Unknown(why) => (format!("UNKNOWN ({why})"), Outcome::Unknown),
                };
                (format!("assert {}: {shown}: {text}", shown_block(at, at_text)), result)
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
    let state = match (params.is_empty(), registers.is_empty()) {
        (true, true) => "(any entry state)".to_owned(),
        (false, true) => format!("params [{}]", params.join(", ")),
        (true, false) => format!("entry registers {}", registers.join(" ")),
        (false, false) => format!("params [{}], entry registers {}", params.join(", "), registers.join(" ")),
    };
    if witness.inputs.is_empty() {
        return state;
    }
    let replies: Vec<String> = witness
        .inputs
        .iter()
        .map(|reply| format!("bb{}[{}] source {} = {}", reply.site.0.0, reply.site.1, reply.source, hex(&reply.value)))
        .collect();
    format!("{state}; input replies {}", replies.join(", "))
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

/// An assertion constant as written back: decimal for signed comparisons and for
/// negative values, otherwise hexadecimal.
fn literal(cmp: Cmp, value: &BigInt) -> String {
    let signed = matches!(cmp, Cmp::Slt | Cmp::Sle | Cmp::Sgt | Cmp::Sge);
    if signed || *value < BigInt::from(0u8) { value.to_string() } else { format!("{value:#x}") }
}

fn parse<T: AsRef<str>>(args: &[T]) -> Result<Option<Options<'_>>, String> {
    if args.is_empty() || matches!(args, [only] if matches!(only.as_ref(), "--help" | "-h")) {
        return Ok(None);
    }
    let mut args = args.iter().map(AsRef::as_ref);
    let (mut ir, mut real, mut symbol, mut dir) = (None, false, None, None);
    let (mut emit_ir, mut private_stack, mut inline_depth) = (false, false, 0);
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
            "--inline-depth" => {
                inline_depth = usize::try_from(number(value()?, flag)?).map_err(|_| format!("{flag} does not fit the host size"))?;
            }
            "--emit-ir" => emit_ir = true,
            "--reach" => queries.push(Query::Reach(value()?)),
            "--bounds" => {
                let (at, rest) = site(value()?)?;
                queries.push(Query::Bounds(at, rest));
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
            if dir.is_some() || private_stack || inline_depth != 0 {
                return Err("--checkout, --private-stack and --inline-depth require --real".into());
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
    Ok(Some(Options { source, queries, limits, emit_ir, private_stack, inline_depth }))
}

/// `bbN` or, with source names, a block label. A label spelled like the printed number
/// of another of the `blocks` blocks is ambiguous.
fn resolve_block(names: Option<&Names>, blocks: usize, text: &str) -> Result<BlockId, String> {
    let digits = text.strip_prefix("bb").filter(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()));
    let printed = digits.and_then(|digits| digits.parse().ok()).map(BlockId);
    let label = names.and_then(|names| names.blocks.get(text).copied());
    match (printed, label) {
        (Some(number), Some(label)) if number != label && (number.0 as usize) < blocks => {
            Err(format!("ambiguous block {text:?}: the label of bb{}, or the printed block bb{}", label.0, number.0))
        }
        (_, Some(id)) | (Some(id), None) => Ok(id),
        (None, None) if digits.is_some() => Err(format!("block number {text:?} is out of range")),
        (None, None) if names.is_some() => Err(format!("expected a block bbN or a block label, got {text:?}")),
        (None, None) => Err(format!("expected a block bbN, got {text:?}")),
    }
}

/// `%N` or, with source names, a `%name` from the IR file.
fn resolve_value(names: Option<&Names>, text: &str) -> Result<ValueId, String> {
    let text = text.trim();
    let name = text.strip_prefix('%').filter(|name| !name.is_empty()).ok_or_else(|| format!("expected a value %N, got {text:?}"))?;
    if name.bytes().all(|b| b.is_ascii_digit()) {
        return Ok(ValueId(name.parse().map_err(|_| format!("value number {text:?} is out of range"))?));
    }
    match names {
        Some(names) => names.values.get(name).copied().ok_or_else(|| format!("unknown value {text:?}: no such name in the IR")),
        None => Err(format!("expected a value %N, got {text:?} (value names need --ir)")),
    }
}

/// `bbN`, followed by the label the query used if it differs.
fn shown_block(at: BlockId, text: &str) -> String {
    let number = format!("bb{}", at.0);
    if text == number { number } else { format!("{number} ({text})") }
}

/// `%N`, followed by the name the query used if it differs.
fn shown_value(value: ValueId, text: &str) -> String {
    let (number, text) = (format!("%{}", value.0), text.trim());
    if text == number { number } else { format!("{number} ({text})") }
}

/// `BLOCK:REST` → (`BLOCK`, `REST`).
fn site(text: &str) -> Result<(&str, &str), String> {
    text.split_once(':').ok_or_else(|| format!("expected BLOCK:%VALUE..., got {text:?}"))
}

/// `%V`, `%V OP C` or `%V OP %W`. A value is `%` and a maximal run of name characters,
/// so the operator starts at the first character that cannot continue the name.
fn assertion<'a>(at: &'a str, text: &'a str) -> Result<Query<'a>, String> {
    const OPS: [(&str, Cmp); 10] = [
        ("s<=", Cmp::Sle), ("s>=", Cmp::Sge), ("s<", Cmp::Slt), ("s>", Cmp::Sgt),
        ("==", Cmp::Eq), ("!=", Cmp::Ne), ("<=", Cmp::Ule), (">=", Cmp::Uge), ("<", Cmp::Ult), (">", Cmp::Ugt),
    ];
    let text = text.trim();
    let (value, rest) = text.split_at(value_end(text).ok_or_else(|| format!("expected a value %N or %name, optionally then OP RHS, got {text:?}"))?);
    let rest = rest.trim_start();
    if rest.is_empty() {
        return Ok(Query::Assert(at, value, None));
    }
    let Some(&(op, cmp)) = OPS.iter().find(|(op, _)| rest.starts_with(op)) else {
        return Err(format!("expected an operator (== != < <= > >= s< s<= s> s>=) after {value}, got {rest:?}"));
    };
    let rhs = rest[op.len()..].trim();
    let rhs = if rhs.starts_with('%') {
        if value_end(rhs) != Some(rhs.len()) {
            return Err(format!("expected a value %W after {op}, got {rhs:?}"));
        }
        Operand2::Value(rhs)
    } else {
        Operand2::Constant(integer(rhs)?)
    };
    Ok(Query::Assert(at, value, Some((cmp, rhs))))
}

/// The end of the `%name` at the start of `text`, if one is there.
fn value_end(text: &str) -> Option<usize> {
    let name = text.strip_prefix('%')?;
    let len = name.find(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '-'))).unwrap_or(name.len());
    (len > 0).then_some(1 + len)
}

/// A decimal or `0x` hexadecimal integer of any size, optionally signed.
fn integer(text: &str) -> Result<BigInt, String> {
    let (negative, unsigned) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text.strip_prefix('+').unwrap_or(text)),
    };
    let (radix, digits) = unsigned.strip_prefix("0x").or_else(|| unsigned.strip_prefix("0X")).map_or((10, unsigned), |hex| (16, hex));
    let magnitude = digits
        .chars()
        .all(|c| c.is_digit(radix))
        .then(|| BigInt::parse_bytes(digits.as_bytes(), radix))
        .flatten()
        .ok_or_else(|| format!("invalid assertion constant {text:?}"))?;
    Ok(if negative { -magnitude } else { magnitude })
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
        let c = |value: i128| Operand2::Constant(BigInt::from(value));
        let wide = |text: &str| BigInt::parse_bytes(text.as_bytes(), 16).map(Operand2::Constant).ok_or("hex");
        for (text, value, cmp, rhs) in [
            ("%3<=0x10", "%3", Cmp::Ule, c(16)),
            ("%3 < 7", "%3", Cmp::Ult, c(7)),
            ("%3>=1", "%3", Cmp::Uge, c(1)),
            ("%3!=0", "%3", Cmp::Ne, c(0)),
            ("%3 >= +0", "%3", Cmp::Uge, c(0)),
            ("%3 s<= -1", "%3", Cmp::Sle, c(-1)),
            ("%3 s>-0x80", "%3", Cmp::Sgt, c(-128)),
            ("%3 s< 0X7f", "%3", Cmp::Slt, c(127)),
            ("%3 s>= -0x8000000000000000", "%3", Cmp::Sge, c(-(1 << 63))),
            ("%3 <= 0xffffffffffffffffffffffffffffffff", "%3", Cmp::Ule, wide("ffffffffffffffffffffffffffffffff")?),
            ("%3 s>= -0x100000000000000000000000000000000", "%3", Cmp::Sge, Operand2::Constant(-BigInt::from(1) << 128)),
            ("%3==-1", "%3", Cmp::Eq, c(-1)),
            ("%3<-1", "%3", Cmp::Ult, c(-1)),
            ("%3>=%4", "%3", Cmp::Uge, Operand2::Value("%4")),
            (" %a.b-c s< %d_e ", "%a.b-c", Cmp::Slt, Operand2::Value("%d_e")),
            // A name runs to the first character that cannot continue it.
            ("%vs<0", "%vs", Cmp::Ult, c(0)),
            ("%v s<0", "%v", Cmp::Slt, c(0)),
        ] {
            let Query::Assert("bb2", got_value, Some(got)) = assertion("bb2", text)? else {
                return Err(format!("{text}: not an assertion at bb2"));
            };
            assert_eq!((got_value, got), (value, (cmp, rhs)), "{text}");
        }
        assert!(matches!(assertion("bb0", "%4")?, Query::Assert(_, "%4", None)));
        assert!(matches!(assertion("bb0", " %low ")?, Query::Assert(_, "%low", None)));
        for bad in ["%4 <", "% < 1", "%4 = 1", "%4 <> 1", "%4 < --1", "%4 < -", "%4 < +-1", "%4 < 0x", "%4 < 0x+1", "%4 < 1 2",
            "%4 < 1_0", "%4 < %", "%4 < %5 + 1", "4 < 1", "%4 s 1", "%4 =< 1", "%v<=s1"]
        {
            assert!(assertion("bb0", bad).is_err(), "{bad}");
        }
        assert!(site("bb4").is_err());
        assert!(resolve_block(None, 8, "4").is_err());
        Ok(())
    }
}
