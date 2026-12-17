//! `custom-ir check`: bounded SAT/SMT queries at block terminators and sinks.
use std::{
    borrow::Cow,
    collections::{BTreeMap, HashMap, VecDeque},
    ops::Range,
    io::Write,
    path::{Path, PathBuf},
};
use arch_common::Lifter;
use ir_index::{GuestDataAddr, GuestSite, NumericAdmission, NumericRejection, overlay::PcSelector};
use arch_gba::{AAPCS, Gba, THUMB};
use arch_mips::{O32, Vr4300};
use serde_json::{Value, json};
use gba_image::{ExecutableRom, Images, checkout, parse_elf, read_images, rom_bytes};
use ir_analysis::{
    codeptr::Trampoline,
    discover,
    extract::destination,
    frame::{Frame, FrameContract, SlotLifetime},
    l3::{Application, RetainedCall},
    project::{BoundSummaries, Project, SummaryStack},
    value::AbsVal,
    view::{CheckContract, CheckDiscovery, ExecutableMap, PreparedFunction, ValidatedSummaries},
};
use ir_core::{
    ast::{Binary, BlockId, Bits, ContextId, Function, Op, Operand, RegId, Term, ValueId},
    provenance::{Address, Provenance, Site},
    text::Names,
};
use ir_passes::inline::{CalleeReturn, inline_call, is_acyclic};
use ir_passes::ReadOnlyImage;
use ir_sat::{
    check::{self, BigInt, CheckOptions, Cmp, GuardedCall, GuardedCalls, Rhs, Scope, SiteReachability, Verdict, Witness},
    dep,
    path::{Limits, SolverBudget},
    resolve::PathSatResolver,
    sink,
    symabs::{self, Status},
};

use crate::inspect::executable::{self, Kind, PeDecoder};
use crate::image_bytes::{Image, LoadedExecutable, ReadonlyPurpose, VerifiedBoot};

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

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Outcome {
    /// Every query is reachable, bounded or proved.
    Holds,
    /// Some query is unreachable or has a counterexample.
    Refuted,
    /// Some query is unknown.
    Unknown,
}

/// Query execution status, independent of how the report was rendered.
pub(super) enum ReportStatus {
    Verdict(Outcome),
    QueryError(String),
}

const JSON_FORMAT: &str = "custom-ir-check-v3";

/// A query as written: blocks and values are resolved once the function is known.
enum Query<'a> {
    Reach(&'a str),
    Bounds(&'a str, &'a str),
    Assert(&'a str, Vec<Vec<AssertionAtom<'a>>>),
    Sink(&'a str),
    DependsOn(&'a str, &'a str, &'a str),
}

pub(super) type AssertionAtom<'a> = (&'a str, Cmp, Operand2<'a>);

/// The right-hand side of an assertion as written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Operand2<'a> {
    Constant(BigInt),
    Value(&'a str),
}

#[derive(Clone, Copy)]
pub(crate) enum ElfRoot<'a> { Symbol(&'a str), Entry(GuestSite) }

/// An automatic selector retains its spelling until the image-specific resolver
/// decides whether the text denotes a valid PC or an exact project name.
#[derive(Clone, Copy)]
pub(super) enum BoundRoot<'a> { Auto(&'a str), Explicit(ElfRoot<'a>) }

impl<'a> From<&'a str> for BoundRoot<'a> {
    fn from(text: &'a str) -> Self { Self::Auto(text) }
}

impl<'a> BoundRoot<'a> {
    fn executable(self, abi: &arch_common::Abi<'_>) -> Result<ElfRoot<'a>, String> {
        match self {
            Self::Auto(text) if text.starts_with("0x") || text.starts_with("0X") =>
                guest_site(abi, text).map(ElfRoot::Entry),
            Self::Auto(text) => Ok(ElfRoot::Symbol(text)),
            Self::Explicit(root) => Ok(root),
        }
    }
}

enum Source<'a> {
    Ir(Option<&'a Path>),
    Real { checkout: Option<PathBuf>, root: ElfRoot<'a>, project: Option<&'a Path> },
    N64 { rom: &'a Path, entry: ir_index::GuestCodePc, project: Option<&'a Path>, aligned: bool },
    Executable { kind: Kind, path: &'a Path, root: ElfRoot<'a>, base: Option<u64>, assume_default_mxcsr: bool },
    Bound { image: &'a Image, root: BoundRoot<'a>, aligned: bool, mxcsr: bool },
}

impl Source<'_> {
    fn abi(&self) -> Option<&'static arch_common::Abi<'static>> {
        match self {
            Self::Ir(_) => None,
            Self::Real { .. } => Some(&AAPCS),
            Self::N64 { .. } => Some(&O32),
            Self::Executable { kind, .. } => Some(kind.target().abi()),
            Self::Bound { image, .. } => Some(image.abi()),
        }
    }

    fn arch(&self) -> Option<&'static dyn Lifter> {
        match self {
            Self::Ir(_) => None,
            Self::Real { .. } | Self::Bound { image: Image::Real { .. }, .. } => Some(&Gba),
            Self::N64 { .. } | Self::Bound { image: Image::N64 { .. }, .. } => Some(&Vr4300),
            Self::Executable { .. } | Self::Bound { image: Image::Elf(_) | Image::Pe(_), .. } => Some(&arch_x86::X86),
        }
    }

    fn aligned(&self) -> bool {
        matches!(self, Self::N64 { aligned: true, .. } | Self::Bound { aligned: true, .. })
    }
}

fn guest_site(abi: &arch_common::Abi<'_>, text: &str) -> Result<GuestSite, String> {
    GuestSite::resolve(abi, PcSelector::parse(text).ok_or_else(|| format!("invalid PC {text:?}"))?)
}

fn entry_site(abi: &arch_common::Abi<'_>, text: &str) -> Result<GuestSite, String> {
    if text.starts_with("0x") || text.starts_with("0X") { return guest_site(abi, text); }
    let pc = text.parse().map_err(|_| format!("bad entry {text:?}"))?;
    GuestSite::resolve(abi, PcSelector { pc, context: None })
}

#[derive(Clone, Copy)]
enum SeedOutput<'a> { File(&'a Path), Inline }

enum CallerSource<'a> { Archive(&'a Path), Bound(&'a ir_index::Index) }

struct Options<'a> {
    caller_index: Option<CallerSource<'a>>,
    source: Source<'a>,
    queries: Vec<Query<'a>>,
    limits: Limits,
    budget: Option<&'a SolverBudget>,
    replay_steps: Option<usize>,
    emit_ir: bool,
    seed: Option<SeedOutput<'a>>,
    synthesize: bool,
    telemetry: Option<&'a Path>,
    require_reachable: bool,
    json: bool,
    private_stack: bool,
    ordinary_ram: bool,
    inline_depth: usize,
    summaries: Option<&'a Path>,
}

/// The checked function with its value analysis, optional frame contract and, for
/// `--ir`, its source names.
pub(crate) struct Subject<'a, 'i> {
    pub(crate) label: String,
    pub(crate) entry: Option<Address>,
    image_sha1: Option<String>,
    admission: Option<ir_index::ImageAdmission>,
    placement: ir_index::ImagePlacement,
    boot_mapping: Option<ir_index::GlobalRegion>,
    pub(crate) prepared: PreparedFunction<'a, 'i>,
    names: Option<Names>,
    pub(crate) provenance: Provenance,
    reentry_call: Option<discover::DirectCallSite>,
    redirected_calls: Vec<discover::DirectCallSite>,
    trampolines: BTreeMap<BlockId, (RegId, String)>,
    /// Callees inlined into `function`, in inlining order.
    inlined: Vec<String>,
    /// Scalar receipt applications and calls kept.
    pub(crate) summarized: Vec<SummaryCall>,
    pub(crate) retained: Vec<KeptCall>,
    /// Entry-SP offset ranges the erased calls of applied summaries may write (their
    /// private windows below SP at each call).
    pub(crate) windows: Vec<Range<i64>>,
    pub(crate) guarded_calls: Option<GuardedCalls>,
    receipts: Vec<ReceiptIdentity>,
}

impl Subject<'_, '_> {
    fn uses_receipts(&self) -> bool {
        !self.summarized.is_empty() || self.guarded_calls.is_some()
    }

    pub(super) fn guarded_calls(&self) -> impl Iterator<Item = (&BlockId, &GuardedCall)> {
        self.guarded_calls.iter().flat_map(|calls| calls.calls())
    }

    pub(super) fn resolve_query_block(&self, text: &str, abi: &arch_common::Abi<'_>) -> Result<BlockId, String> {
        let function = self.prepared.function();
        if text.starts_with("0x") {
            return pc_site(&self.provenance, self.prepared.facts(), guest_site(abi, text)?).map(|(block, _)| block);
        }
        let frame = if text == "return" && self.prepared.frame().is_none() {
            Some(ir_analysis::frame::recover_with_contract(function, abi, FrameContract::StrictFlatMemory)?)
        } else { None };
        let scope = Scope::new(&self.prepared, Limits::default());
        query_block(&scope, text, self.names.as_ref(), self.prepared.frame().or(frame.as_ref()), !self.inlined.is_empty())
    }
}

#[derive(Clone, Copy)]
pub(super) struct OpenCfg {
    pub block: Option<BlockId>,
    pub source: Option<Address>,
    pub call: Option<discover::DirectCallSite>,
    pub reason: &'static str,
}

impl std::fmt::Display for OpenCfg {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, "open CFG: {}", self.reason)?;
        if let Some(source) = self.source { write!(out, " at {:#x}/ctx{}", source.pc, source.context.0)?; }
        else if let Some(block) = self.block { write!(out, " at bb{}", block.0)?; }
        if let Some(call) = self.call {
            write!(out, " (machine target {:#x}/ctx{}", call.original_target.pc, call.original_target.context.0)?;
            if call.original_target != call.linked_target {
                write!(out, ", linked target {:#x}/ctx{}", call.linked_target.pc, call.linked_target.context.0)?;
            }
            write!(out, ")")?;
        }
        Ok(())
    }
}

/// Behavior not represented by explicit edges can reach retained machine code.
pub(super) fn open_transfer(subject: &Subject<'_, '_>, abi: &arch_common::Abi<'_>) -> Result<Option<OpenCfg>, String> {
    open_transfer_except(subject,abi,|_,_| false)
}

pub(super) fn open_transfer_except(subject: &Subject<'_, '_>, abi: &arch_common::Abi<'_>,
    mut matched: impl FnMut(BlockId,Address) -> bool) -> Result<Option<OpenCfg>, String> {
    let f = subject.prepared.function();
    let open = |n, reason| {
        let block = BlockId(n as u32);
        let source = subject.provenance.get(&Site::Term(block)).and_then(|bundle| bundle.last()).map(|inst| inst.address);
        OpenCfg { block: Some(block), source, call: None, reason }
    };
    if let Some(call) = subject.reentry_call {
        return Ok(Some(OpenCfg { block: None, source: Some(call.source), call: Some(call), reason: "direct call into retained code" }));
    }
    // A receipt proves boundary behavior, not which machine PCs the callee
    // visits before returning. Substitution can erase a visit to this caller.
    if let Some(summary) = subject.summarized.first() {
        let source = summary.pc.map(Address::from);
        let call = source.map(|source| discover::DirectCallSite {
            source, original_target: summary.entry, linked_target: summary.entry,
        });
        return Ok(Some(OpenCfg { block: None, source, call, reason: "substituted receipt does not rule out re-entry" }));
    }
    for (n, block) in f.blocks.iter().enumerate() {
        if ir_sat::prune::synthetic_exit(block) {
            return Ok(Some(open(n, "synthetic lift exit")));
        }
        if matches!(block.term, Term::Call { .. }) {
            // A continuation is not the callee body.
            let Some(target) = destination(&block.term) else { return Ok(Some(open(n, "unresolved indirect call"))); };
            if matched(BlockId(n as u32),target) { continue; }
            let mut issue = open(n, "opaque direct call may re-enter retained code");
            issue.source = subject.provenance.get(&Site::Term(BlockId(n as u32)))
                .and_then(|bundle| bundle.first()).map(|inst| inst.address);
            issue.call = issue.source.map(|source|
                subject.redirected_calls.iter().find(|call| call.source == source && call.linked_target == target)
                    .copied().unwrap_or(discover::DirectCallSite { source, original_target: target, linked_target: target }));
            return Ok(Some(issue));
        }
    }
    let mut jumps = f.blocks.iter().enumerate().filter(|(_, b)| matches!(b.term, Term::IndirectJump { .. }));
    let Some(first) = jumps.next() else { return Ok(None); };
    let recovered;
    let frame = if let Some(frame) = subject.prepared.frame() {
        frame
    } else {
        recovered = if let Some(entry) = subject.entry {
            ir_analysis::frame::recover_at(f, abi, FrameContract::StrictFlatMemory, entry.context)?
        } else {
            ir_analysis::frame::recover_with_contract(f, abi, FrameContract::StrictFlatMemory)?
        };
        &recovered
    };
    Ok(std::iter::once(first).chain(jumps).find(|(n, _)| !frame.machine_returns.contains_key(&BlockId(*n as u32)))
        .map(|(n, _)| open(n, "unresolved indirect jump")))
}

#[derive(serde::Serialize)]
struct ReceiptIdentity {
    entry: ir_analysis::Pc,
    image_sha1: String,
    body_sha1: String,
    spec_sha1: String,
    receipt_sha1: String,
    verification: ir_analysis::project::Verification,
}

#[derive(serde::Serialize)]
pub(crate) struct KeptCall {
    name: String,
    entry: Option<ir_analysis::Pc>,
    pc: Option<ir_analysis::Pc>,
    reason: String,
}

impl std::fmt::Display for KeptCall {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "call to {}", self.name)?;
        if let Some(pc) = self.pc { write!(f, " at {:#010x}", pc.1)?; }
        write!(f, " kept: {}", self.reason)
    }
}

pub(crate) struct Memory<'a, 'i> {
    pub(crate) readonly: &'a ReadOnlyImage<'i>,
    pub(crate) private_stack: bool,
    pub(crate) ordinary_ram: bool,
}

/// A call replaced by its callee's summary: its description, and the blocks that
/// still make the original call when the summary's precondition guard is false.
pub(crate) struct SummaryCall {
    pub(crate) entry: Address,
    pub(crate) line: String,
    pub(crate) callee: String,
    pc: Option<ir_analysis::Pc>,
    guarded: bool,
    pub(crate) fallbacks: Vec<BlockId>,
}

/// Run `custom-ir check` with its arguments (after the subcommand name).
pub fn run_to<T: AsRef<str>>(args: &[T], out: &mut impl Write) -> Result<Outcome, String> {
    let (mut options, raw_queries) = match parse(args) {
        Ok(Some(parsed)) => parsed,
        Ok(None) => {
            writeln!(out, "{USAGE}").map_err(|e| e.to_string())?;
            return Ok(Outcome::Holds);
        }
        Err(reason) => {
            if crate::wants_json(args.iter().map(|arg| Some(arg.as_ref()))) {
                write_error(args, out, &reason)?;
            }
            return Err(reason);
        }
    };
    options.queries = match raw_queries.into_iter().map(|(flag, query)| parse_query(flag, query)).collect::<Result<_, String>>() {
        Ok(queries) => queries,
        Err(reason) => {
            if options.json { write_analysis_error(out, crate::format::TextFormat::Json, &reason)?; }
            return Err(reason);
        }
    };
    let budget = SolverBudget::new(options.limits.max_calls, options.limits.max_ticks);
    let options = Options { budget: Some(&budget), ..options };
    match run_prepared(&options, out) {
        Ok(ReportStatus::Verdict(outcome)) => Ok(outcome),
        Ok(ReportStatus::QueryError(_)) if options.json => Ok(Outcome::Unknown),
        Ok(ReportStatus::QueryError(reason)) => Err(reason),
        Err(reason) => {
            if options.json { write_analysis_error(out, crate::format::TextFormat::Json, &reason)?; }
            Err(reason)
        }
    }
}

pub(crate) fn write_error<T: AsRef<str>>(args: &[T], out: &mut impl Write, reason: &str) -> Result<(), String> {
    write_json_error(out, reason, Some(json!(args.iter().map(AsRef::as_ref).collect::<Vec<_>>())))
}

pub(super) fn write_analysis_error(out: &mut impl Write, format: crate::format::TextFormat, reason: &str) -> Result<(), String> {
    match format {
        crate::format::TextFormat::Json => write_json_error(out, reason, None),
        crate::format::TextFormat::Text => write_text_error(out, &reason).map_err(|e| e.to_string()),
    }
}

pub(super) fn write_text_error(out: &mut impl Write, reason: &dyn std::fmt::Display) -> std::io::Result<()> {
    writeln!(out, "custom-ir check: {reason}")
}

fn write_json_error(out: &mut impl Write, reason: &str, arguments: Option<Value>) -> Result<(), String> {
    let mut record = json!({"format":JSON_FORMAT,
        "verdict":"error","termination":"not_applicable","evidence_kind":"inconclusive","error":reason,"observations":[],
        "receipt_applications":[],"guards":[],"retained_calls":[]});
    if let Some(arguments) = arguments { record["arguments"] = arguments; }
    serde_json::to_writer(&mut *out, &record).map_err(|e| e.to_string())?;
    writeln!(out).map_err(|e| e.to_string())
}

fn run_prepared(options: &Options<'_>, out: &mut impl Write) -> Result<ReportStatus, String> {
    match &options.source {
        Source::Ir(Some(path)) => {
            let (function, names) = crate::standalone::load(path)?;
            report_standalone(out, options, function, names)
        }
        Source::Ir(None) => unreachable!("inline IR is already parsed"),
        Source::N64 { rom, entry, project, aligned } => {
            let root = crate::n64::check_root(rom, *entry, *project, *aligned, discovery_limits(true))?;
            with_n64_subject(options, root, None, |subject| report(out, options, subject))
        }
        Source::Executable { kind, path, root, base, assume_default_mxcsr } => {
            let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
            match kind {
                Kind::Elf => with_loaded_executable(options, *root, *assume_default_mxcsr,
                    LoadedExecutable::Elf(&crate::elf::Executable::load(&bytes, *base)?), (false, None), |subject| report(out, options, subject)),
                Kind::Pe => with_loaded_executable(options, *root, *assume_default_mxcsr,
                    LoadedExecutable::Pe(&crate::pe::Executable::load(&bytes, *base)?), (false, None), |subject| report(out, options, subject)),
            }
        }
        Source::Real { checkout: dir, root, project } => {
            let dir = checkout(dir.clone())?;
            let Some(Images { elf, rom }) = read_images(&dir)? else {
                return Err(format!("missing GBA cartridge ELF or ROM in {}", dir.display()));
            };
            let elf = parse_elf(&elf)?;
            let cartridge = ExecutableRom::new(&elf, &rom)?;
            let bound = if let Some(dir) = project {
                Some(load_summaries(dir, &cartridge, &rom, false)?)
            } else {
                options.summaries.map(|dir| exact_summaries(dir, &cartridge, &rom)).transpose()?
            };
            let indirect = options.queries.iter().any(|query| matches!(query, Query::Sink("indirect")));
            let image = ReadOnlyImage::new(bound.as_ref().map_or_else(|| cartridge.readonly(), |view| view.ranges.as_ref()))?;
            let validated = bound.as_ref().map(|view| ValidatedSummaries::new(&view.bound, &image, &rom)).transpose()?;
            let memory = Memory { readonly: &image, private_stack: options.private_stack, ordinary_ram: options.ordinary_ram };
            let mut subject = lift_with_receipts(&cartridge, *root, memory, options.inline_depth,
                validated.as_ref(), indirect,
                LiftMode { receipts: if project.is_some() { ReceiptUse::Project } else { ReceiptUse::Check },
                    solver: options.budget.map(|budget| (options.limits, budget)), bounded: true, phase: false })?;
            subject.image_sha1 = Some(crate::inspect::target::hex_digest(arch_common::image_sha1(&rom)));
            subject.admission = options.caller_index.as_ref().map(|_| cartridge_admission(&cartridge,image.ranges()));
            report(out, options, &subject)
        }
        Source::Bound { .. } => unreachable!("MCP uses the startup-bound runner"),
    }
}

fn report_standalone(out: &mut impl Write, options: &Options<'_>, function: Function, names: Names) -> Result<ReportStatus, String> {
    let image = ReadOnlyImage::new(&[])?;
    let label = format!("standalone IR (@{})", function.name);
    let prepared = PreparedFunction::new(Cow::Owned(function), &image, None, options.ordinary_ram)?;
    let subject = Subject {
        label, prepared, names: Some(names), entry: None, image_sha1: None, admission:None, placement:Default::default(), boot_mapping:None, provenance: Provenance::new(),
        reentry_call: None,
        redirected_calls: Vec::new(),
        inlined: Vec::new(), summarized: Vec::new(), retained: Vec::new(), windows: Vec::new(),
        receipts: Vec::new(), guarded_calls: None, trampolines: BTreeMap::new(),
    };
    report(out, options, &subject)
}

pub(super) fn check_inline(out: &mut impl Write, (function, names): (Function, Names), flag: &str, query: &str,
    settings: BoundOptions, format: crate::format::TextFormat,
) -> Result<ReportStatus, String> {
    let budget = SolverBudget::new(settings.limits.max_calls, settings.limits.max_ticks);
    let options = Options {
        caller_index: None, source: Source::Ir(None), queries: vec![parse_query(flag, query)?], limits: settings.limits,
        budget: Some(&budget), replay_steps: Some(settings.replay_steps), emit_ir: false,
        synthesize: settings.synthesize, telemetry: None, seed: None,
        require_reachable: settings.require_reachable, json: format == crate::format::TextFormat::Json,
        private_stack: false, ordinary_ram: settings.ordinary_ram, inline_depth: 0, summaries: None,
    };
    report_standalone(out, &options, function, names)
}

fn with_n64_subject<T>(options: &Options<'_>, root: crate::n64::CheckRoot, boot: Option<&VerifiedBoot<'_>>,
    use_subject: impl FnOnce(&Subject<'_, '_>) -> Result<T, String>,
) -> Result<T, String> {
    let crate::n64::CheckRoot { function: f, entry: root, digest, provenance, reentry_call,boot_entry,mapping,admission } = root;
    let image = ReadOnlyImage::new(boot.map_or(&[][..], |b| &b.spans))?;
    let prepared = PreparedFunction::new(Cow::Owned(f), &image, options.private_stack.then_some(&O32), options.ordinary_ram)?;
    let aligned = options.source.aligned();
    let subject = Subject { label: format!("N64 {:#018x} sha1={digest} aligned_loads={aligned}", root.pc),
        entry: Some(root), image_sha1: Some(digest), admission:Some(admission), prepared, names: None, provenance, reentry_call,
        placement:boot.map_or(ir_index::ImagePlacement::MappedBoot { entry:boot_entry, memory:ir_index::BootMemory::Mutable }, |b| b.placement),
        boot_mapping:Some(mapping),
        redirected_calls: Vec::new(),
        inlined: Vec::new(), summarized: Vec::new(), retained: Vec::new(), windows: Vec::new(),
        trampolines: BTreeMap::new(), guarded_calls: None, receipts: Vec::new() };
    use_subject(&subject)
}

/// Immutable resources already opened and validated by the CLI or MCP server.
pub(super) struct BoundImage<'a, 'elf> {
    pub image: &'a Image,
    pub cartridge: Option<&'a ExecutableRom<'elf, 'a>>,
    pub readonly: Option<&'a ReadOnlyImage<'a>>,
    pub receipts: Option<&'a ValidatedSummaries<'a, 'a>>,
    pub project_data: Option<&'a Project>,
    pub bound_summaries: Option<&'a BoundSummaries>,
}

pub(super) struct BoundOptions {
    pub limits: Limits,
    pub replay_steps: usize,
    pub inline_depth: usize,
    pub private_stack: bool,
    pub ordinary_ram: bool,
    pub aligned: bool,
    pub mxcsr: bool,
    pub require_reachable: bool,
    pub synthesize: bool,
    pub emit_seed: bool,
}

pub(super) const DEFAULT_REPLAY_STEPS: usize = 8192;

impl Default for BoundOptions {
    fn default() -> Self {
        Self { limits: Limits::default(), replay_steps: DEFAULT_REPLAY_STEPS, inline_depth: 0,
            private_stack: false, ordinary_ram: false, aligned: false, mxcsr: false, require_reachable: false, synthesize: false, emit_seed: false }
    }
}

impl BoundImage<'_, '_> {
    pub(super) fn abi(&self) -> &'static arch_common::Abi<'static> { self.image.abi() }

    /// The arithmetic lifter uses concrete loader bytes, not the static
    /// import model. Compute this once, outside the per-function budget.
    pub(super) fn audit_admission<'a>(&self, index: &'a ir_index::Index, boot: Option<&VerifiedBoot<'_>>) -> NumericAdmission<'a> {
        let placement = boot.map_or_else(|| self.image.placement(), |b| b.placement);
        ir_index::AdmissionCapabilities::numeric(index, placement, false, ir_index::MxcsrAssumption::Checked, || match self.image {
            Image::Elf(image) => LoadedExecutable::Elf(image).admission(None,&crate::eval::concrete_readonly(self.image)),
            Image::Pe(image) => LoadedExecutable::Pe(image).admission(None,&crate::eval::concrete_readonly(self.image)),
            Image::Real { .. } => {
                let cartridge = self.cartridge.ok_or(NumericRejection::MissingMatchedElf)?;
                Some(cartridge_admission(cartridge,cartridge.readonly()))
            }
            // A verified mutable boot mapping has code evidence but no immutable spans.
            Image::N64 { .. } => boot.map(|b| b.admission),
        }.ok_or(NumericRejection::MissingConcreteEvidence))
    }

    pub(super) fn check(&self, out: &mut impl Write, root: BoundRoot<'_>, (flag, query): (&str, &str),
        settings: BoundOptions, format: crate::format::TextFormat, index: Option<&ir_index::Index>,
    ) -> Result<ReportStatus, String> {
        let budget = SolverBudget::new(settings.limits.max_calls, settings.limits.max_ticks);
        let mut options = self.options(root, settings, &budget)?;
        options.caller_index = index.map(CallerSource::Bound);
        options.json = format == crate::format::TextFormat::Json;
        options.queries.push(parse_query(flag, query)?);
        self.prepare_subject(&options, false, |subject| report(out, &options, subject))
    }

    pub(super) fn with_subject<T>(&self, root: BoundRoot<'_>, settings: BoundOptions, phase: bool,
        use_subject: impl FnOnce(&Subject<'_, '_>, &dyn Lifter, &SolverBudget) -> Result<T, String>,
    ) -> Result<T, String> {
        let budget = SolverBudget::new(settings.limits.max_calls, settings.limits.max_ticks);
        let options = self.options(root, settings, &budget)?;
        let arch = options.source.arch().expect("bound guest architecture");
        self.prepare_subject(&options, phase, |subject| use_subject(subject, arch, &budget))
    }

    /// Keep discovery and all projections for an index prefix on one allowance.
    pub(super) fn with_budget<T>(&self, entry: ir_index::GuestCodePc, settings: BoundOptions, budget: &SolverBudget,
        boot: Option<&VerifiedBoot<'_>>,
        use_subject: impl FnOnce(&Subject<'_, '_>) -> Result<T, String>,
    ) -> Result<T, String> {
        let code = entry;
        let entry = code.address();
        let thumb = matches!(self.image, Image::Real { .. }) && entry.context == arch_gba::THUMB;
        let root = format!("{:#x}", entry.pc | u64::from(thumb));
        let options = self.options(root.as_str().into(), settings, budget)?;
        if matches!(self.image, Image::Elf(_) | Image::Pe(_)) {
            // Index labels and analysis-only thunk redirects are not
            // executable facts. Use replay's admission and immutable spans.
            let lifter = crate::elf::analysis_lifter(false);
            let spans = crate::eval::concrete_readonly(self.image);
            return with_executable_subject(&options, entry, self.abi(), &spans,
                (root.clone(), self.image.digest(), self.image.placement(), None), (false, None),
                |root, at| {
                    let mut unit = crate::eval::guard_loader_bytes(self.image, at, || match self.image {
                        Image::Elf(image) => executable::elf_decode(image, root, at, &lifter),
                        Image::Pe(image) => image.decode_scoped(root, at, &lifter),
                        Image::Real { .. } | Image::N64 { .. } => unreachable!(),
                    }, |_, _| Err("instruction overlaps unverified loader bytes".into()))?;
                    if let Some(unit) = &mut unit {
                        crate::audit::mark_div_zero_guards(unit);
                        crate::eval_lift::prepare_x86(unit)?;
                    }
                    Ok(unit)
                }, use_subject);
        }
        if let Image::N64 { image, .. } = self.image {
            let root = crate::n64::check_loaded_root(
                image, code, self.project_data, options.source.aligned(), discovery_limits(true), false, boot,
            )?;
            return with_n64_subject(&options, root, boot, use_subject);
        }
        self.prepare_subject(&options, false, use_subject)
    }

    fn options<'a>(&'a self, root: BoundRoot<'a>, settings: BoundOptions, budget: &'a SolverBudget) -> Result<Options<'a>, String> {
        let BoundOptions { limits, replay_steps, inline_depth, private_stack, ordinary_ram, aligned, mxcsr, require_reachable, synthesize, emit_seed } = settings;
        if emit_seed && (self.project_data.is_some() || self.receipts.is_some()) {
            return Err("seed export requires an unmodified image without project or summary overrides".into());
        }
        if mxcsr && !matches!(self.image, Image::Elf(_) | Image::Pe(_)) {
            return Err("assume_default_mxcsr requires an ELF or PE image".into());
        }
        if aligned && !matches!(self.image, Image::N64 { .. }) {
            return Err("assume_aligned_loads requires an N64 image".into());
        }
        if inline_depth != 0 && (self.project_data.is_some() || !matches!(self.image, Image::Real { .. })) {
            return Err("inlining requires a cartridge image without a project".into());
        }
        let root = match (self.image, root) {
            (Image::N64 { .. }, BoundRoot::Auto(text)) => BoundRoot::Explicit(crate::n64::automatic(text, self.project_data)?),
            _ => root,
        };
        Ok(Options {
            caller_index: None, source: Source::Bound { image: self.image, root, aligned, mxcsr },
            queries: Vec::new(), limits, budget: Some(budget), replay_steps: Some(replay_steps), emit_ir: false, json: false,
            synthesize, telemetry: None, seed: emit_seed.then_some(SeedOutput::Inline),
            require_reachable, private_stack: private_stack || self.receipts.is_some(), ordinary_ram, inline_depth, summaries: None,
        })
    }

    fn prepare_subject<T>(&self, options: &Options<'_>, phase: bool,
        use_subject: impl FnOnce(&Subject<'_, '_>) -> Result<T, String>,
    ) -> Result<T, String> {
        let Source::Bound { root, mxcsr, aligned, .. } = options.source else { unreachable!("bound source") };
        match self.image {
            Image::Elf(image) => with_loaded_executable(options, root.executable(self.abi())?, mxcsr, LoadedExecutable::Elf(image), (phase, self.project_data), use_subject),
            Image::Pe(image) => with_loaded_executable(options, root.executable(self.abi())?, mxcsr, LoadedExecutable::Pe(image), (phase, self.project_data), use_subject),
            Image::Real { digest, .. } => {
                let cartridge = self.cartridge.ok_or("guest analysis requires a matched cartridge ELF and ROM")?;
                let fallback_image;
                let readonly = if let Some(readonly) = self.readonly { readonly } else {
                    fallback_image = ReadOnlyImage::new(cartridge.readonly())?;
                    &fallback_image
                };
                let memory = Memory { readonly, private_stack: options.private_stack, ordinary_ram: options.ordinary_ram };
                // A receipt's boundary relation does not certify intermediate machine phases.
                let receipts = self.receipts.filter(|_| !phase);
                let mut subject = lift_with_receipts(cartridge, root.executable(self.abi())?, memory, options.inline_depth, receipts, false,
                    LiftMode { receipts: if receipts.is_some() { ReceiptUse::Project } else { ReceiptUse::Check },
                        solver: options.budget.map(|budget| (options.limits, budget)), bounded: true, phase })?;
                subject.image_sha1 = Some(digest.clone());
                subject.admission = options.caller_index.as_ref().map(|_| cartridge_admission(cartridge,readonly.ranges()));
                use_subject(&subject)
            }
            Image::N64 { image, .. } => {
                let target = match root.executable(self.abi())? {
                    ElfRoot::Entry(site) => site.code(),
                    ElfRoot::Symbol(name) => crate::n64::project_entry(name, self.project_data)?,
                };
                let root = crate::n64::check_loaded_root(image, target, self.project_data, aligned, discovery_limits(true), phase, None)?;
                with_n64_subject(options, root, None, use_subject)
            }
        }
    }
}

use crate::inspect::cartridge_admission;

impl LoadedExecutable<'_> {
    fn admission(&self, project:Option<&Project>, spans:&[(u64,&[u8])]) -> Option<ir_index::ImageAdmission> {
        let (ranges,scopes) = match self {
            Self::Elf(image) => (image.decode_ranges(),image.decode_scopes()),
            Self::Pe(image) => (image.decode_ranges(),image.decode_scopes()),
        };
        let clipped = project.filter(|p| !p.manifest.code.is_empty()).map(|p| p.intersect_code(&ranges));
        let admitted = clipped.as_deref().unwrap_or(&ranges);
        if !self.admits_numeric(admitted, spans) { return None; }
        if self.split_readonly() {
            let static_spans = self.readonly(ReadonlyPurpose::StaticDispatch);
            let dispatch = project_spans(project, &static_spans);
            return Some(ir_index::ImageAdmission::from_scoped_ranges(admitted, &scopes, &dispatch)
                .with_eval_readonly(spans));
        }
        Some(ir_index::ImageAdmission::from_scoped_ranges(admitted,&scopes,spans))
    }
}

fn with_loaded_executable<T>(options: &Options<'_>, root: ElfRoot<'_>, mxcsr: bool,
    loaded: LoadedExecutable<'_>, (phase, project): (bool, Option<&Project>), use_subject: impl FnOnce(&Subject<'_, '_>) -> Result<T, String>,
) -> Result<T, String> {
    let use_ranges = options.caller_index.is_some();
    let purpose = if use_ranges { ReadonlyPurpose::EvalNumeric } else { ReadonlyPurpose::StaticDispatch };
    let spans = loaded.readonly(purpose);
    let spans = project_spans(project, &spans);
    let admission = if use_ranges { loaded.admission(project, &spans) } else { None };
    let mxcsr_note = if mxcsr { crate::elf::DEFAULT_MXCSR_NOTE } else { "" };
    let label = |kind: Kind, entry: Address, functions: &BTreeMap<Address, (String, u64)>, digest: &str| {
        let name = functions.get(&entry)
            .map_or_else(|| Cow::Owned(format!("{:#x}", entry.pc)), |(name, _)| Cow::Borrowed(name.as_str()));
        format!("x86-64 {} {name}@{:#x} sha1={digest}{mxcsr_note}", kind.name(), entry.pc)
    };
    match loaded {
        LoadedExecutable::Elf(image) => {
            let entry = match root {
                ElfRoot::Symbol(name) => executable::elf_symbol(image, name)?,
                ElfRoot::Entry(pc) => executable::code_entry(pc.code(), |pc| image.code_end(pc))?,
            };
            let lifter = crate::elf::analysis_lifter(mxcsr);
            with_executable_subject(options, entry, Kind::Elf.target().abi(), &spans,
                (label(Kind::Elf, entry, &image.functions, &image.digest), &image.digest, image.placement(), admission), (phase, project),
                |root, at| executable::elf_decode(image, root, at, &lifter), use_subject)
        }
        LoadedExecutable::Pe(image) => {
            let entry = match root {
                ElfRoot::Symbol(name) => executable::pe_symbol(image, name)?,
                ElfRoot::Entry(pc) => executable::code_entry(pc.code(), |pc| image.code_end(pc))?,
            };
            let lifter = crate::pe::analysis_lifter(mxcsr);
            let decoder = PeDecoder::new(image, &spans, &lifter, project)?;
            with_executable_subject(options, entry, Kind::Pe.target().abi(), &spans,
                (label(Kind::Pe, entry, &image.functions, &image.digest), &image.digest, image.placement(), admission), (phase, project),
                |root, at| decoder.decode(root, at, purpose), use_subject)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn with_executable_subject<T>(
    options: &Options<'_>, entry: Address, abi: &arch_common::Abi<'_>,
    spans: &[(u64, &[u8])], (label, digest, placement, admission): (String, &str, ir_index::ImagePlacement, Option<ir_index::ImageAdmission>),
    (phase, project): (bool, Option<&Project>),
    mut decode: impl FnMut(Address, Address) -> Result<Option<arch_common::Lifted>, String>,
    use_subject: impl FnOnce(&Subject<'_, '_>) -> Result<T, String>,
) -> Result<T, String> {
    if admission.is_some_and(|a| a.eval_readonly_sha256 != ir_index::ImageAdmission::from_ranges(&[],spans).readonly_sha256) {
        return Err("caller-range assumptions disagree with concrete immutable bytes".into());
    }
    let limits = discovery_limits(true);
    let restricted = project.filter(|project| !project.manifest.code.is_empty());
    let decode = |root, address| {
        if restricted.is_some_and(|project| !project.admits_code(address, 1)) { return Ok(None); }
        let unit = decode(root, address)?;
        Ok(unit.filter(|unit| restricted.is_none_or(|project| project.admits_code(address, unit.len as u64))))
    };
    let mut discovered = if phase {
        discover::discover_scoped_phase(&[entry], abi, spans, limits, decode, None, discover::Tails::REFUSED)?
    } else {
        discover::discover_scoped(&[entry], abi, spans, limits, decode, None, discover::Tails::REFUSED)?
    };
    let f = discovered.functions.remove(&entry).ok_or("no lifted root function")?;
    let provenance = discovered.provenance.remove(&entry).unwrap_or_default();
    let readonly = ReadOnlyImage::new(spans)?;
    let prepared = PreparedFunction::new(Cow::Owned(f), &readonly, options.private_stack.then_some(abi), options.ordinary_ram)?;
    let subject = Subject {
        entry: Some(entry), image_sha1: Some(digest.to_owned()), placement, admission, boot_mapping:None, label, prepared, names: None, provenance,
        reentry_call: discovered.reentry_call(entry),
        redirected_calls: discovered.take_redirected_calls(entry),
        inlined: Vec::new(), summarized: Vec::new(), retained: Vec::new(),
        windows: Vec::new(), trampolines: BTreeMap::new(), guarded_calls: None, receipts: Vec::new(),
    };
    use_subject(&subject)
}

fn project_spans<'s, 'i>(project: Option<&Project>, spans: &'s [(u64, &'i [u8])]) -> Cow<'s, [(u64, &'i [u8])]> {
    if let Some(project) = project.filter(|project| !project.manifest.memory.is_empty()) {
        Cow::Owned(project.readonly(spans))
    } else { Cow::Borrowed(spans) }
}

/// Inlined callees have at most this many blocks and no cycle.
const INLINE_MAX_BLOCKS: usize = 64;
/// Inlining stops growing the function past these totals.
const INLINE_MAX_TOTAL_BLOCKS: usize = 512;
const INLINE_MAX_TOTAL_INSTS: usize = 8192;

/// The block and instruction counts of `caller` after `inline_call` (with a jump
/// return) inlines `callee` at one call, at most: each callee machine return also adds
/// a fallback block and three guard instructions.
fn inlined_size(caller: &Function, callee: &Function) -> (usize, usize) {
    let insts = |f: &Function| f.blocks.iter().map(|b| b.insts.len()).sum::<usize>();
    let returns = callee.blocks.iter().filter(|b| matches!(b.term, Term::IndirectJump { .. })).count();
    (caller.blocks.len() + callee.blocks.len() + returns, insts(caller) + insts(callee) + 3 * returns)
}

fn discovery_limits(bounded: bool) -> discover::Limits {
    let mut limits = discover::Limits { max_functions: 1, ..discover::Limits::default() };
    if bounded {
        limits.max_blocks_per_function = INLINE_MAX_TOTAL_BLOCKS;
        limits.max_indirect_targets = 32;
    }
    limits
}

struct DiscoveryBudget<'a> {
    lifts_left: usize,
    projections_left: usize,
    resolver: PathSatResolver<'a>,
}

impl<'a> DiscoveryBudget<'a> {
    fn new((limits, budget): (Limits, &'a SolverBudget), bounded: bool) -> Self {
        let projections_left = 8;
        // Keep the per-site discovery cap, but let small budgets spend at least
        // one call on discovery. The request-wide allowance still takes priority.
        let resolver = PathSatResolver::new(Limits {
            max_calls: limits.max_calls.div_ceil(projections_left),
            max_ticks: limits.max_ticks.div_ceil(projections_left as u64),
            ..limits
        }).with_solver_budget(budget);
        Self { lifts_left: if bounded { 16 } else { usize::MAX }, projections_left, resolver }
    }
}

impl discover::IndirectResolver for DiscoveryBudget<'_> {
    fn resolve(&mut self, request: discover::IndirectRequest<'_>) -> Result<discover::IndirectTargets, String> {
        if self.projections_left == 0 {
            return Ok(discover::IndirectTargets { stopped: Some(discover::ResolverStop::BudgetExhausted), ..Default::default() });
        }
        self.projections_left -= 1;
        discover::IndirectResolver::resolve(&mut self.resolver, request)
    }

    fn proof_kind(&self) -> discover::ResolverProofKind { discover::IndirectResolver::proof_kind(&self.resolver) }
}

/// Discover the function at `entry` alone, with its provenance. Receipt checks
/// also keep the caller's register writes visible at intermediate terminators.
fn discover_one<'m, 'a, 'i>(code: &'m ExecutableMap<'i>, entry: Address, readonly: &'a ReadOnlyImage<'i>,
    (observe_terminators, phase): (bool, bool), budget: Option<&mut DiscoveryBudget<'_>>, bounded: bool,
) -> Result<(CheckDiscovery<'m, 'a, 'i>, Function, Provenance), String> {
    let limits = discovery_limits(bounded);
    let mut default = PathSatResolver::default();
    let resolver: &mut dyn discover::IndirectResolver = if let Some(budget) = budget {
        if budget.lifts_left == 0 { return Err("callees kept: discovery budget".into()); }
        budget.lifts_left -= 1;
        budget
    } else { &mut default };
    let discovered = if phase {
        CheckDiscovery::new_phase(entry, &AAPCS, readonly, code, limits, &Gba, Some(resolver))?
    } else {
        CheckDiscovery::new(entry, &AAPCS, readonly, code, limits, &Gba, Some(resolver), observe_terminators)?
    };
    let function = discovered.discovery().functions.get(&entry).ok_or("discovery did not lift the function")?.clone();
    let provenance = discovered.discovery().provenance.get(&entry).cloned().unwrap_or_default();
    Ok((discovered, function, provenance))
}

/// For each direct call: block, callee, return PC and first instruction PC.
fn direct_calls(f: &Function, provenance: &Provenance) -> Vec<(BlockId, Address, Address, Address)> {
    let mut calls = Vec::new();
    for (index, block) in f.blocks.iter().enumerate() {
        let Term::Call { context: Operand::Imm(context), target: Operand::Imm(target), .. } = &block.term else {
            continue;
        };
        let Ok(context) = u32::try_from(context.low_u64()) else { continue };
        let at = BlockId(index as u32);
        let Some(bundle) = provenance.get(&Site::Term(at)) else { continue };
        let (Some(first), Some(call)) = (bundle.first(), bundle.last()) else { continue };
        let Some(pc) = call.address.pc.checked_add(call.bytes.len() as u64) else { continue };
        let callee = Address { context: ContextId(context), pc: target.low_u64() };
        calls.push((at, callee, Address { context: call.address.context, pc }, first.address));
    }
    calls
}

/// The canonical discovery L1 of `symbol`, with direct calls to small acyclic callees
/// (and theirs) inlined `inline_depth` levels deep, or with `summaries` substituted at
/// direct calls.
pub(crate) fn lift<'a, 'i>(
    cartridge: &ExecutableRom<'_, 'i>,
    selector: ElfRoot<'_>,
    memory: Memory<'a, 'i>,
    inline_depth: usize,
    summaries: Option<&BoundSummaries>,
    trampolines: bool,
) -> Result<Subject<'a, 'i>, String> {
    let validated = summaries.map(|bound| ValidatedSummaries::new(bound, memory.readonly, cartridge.image_bytes())).transpose()?;
    lift_with_receipts(cartridge, selector, memory, inline_depth, validated.as_ref(), trampolines,
        LiftMode { receipts: ReceiptUse::AbiComposition, solver: None, bounded: false, phase: false })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ReceiptUse { AbiComposition, Check, Project }

struct LiftMode<'a> {
    receipts: ReceiptUse,
    solver: Option<(Limits, &'a SolverBudget)>,
    bounded: bool,
    phase: bool,
}

fn lift_with_receipts<'a, 'i>(
    cartridge: &ExecutableRom<'_, 'i>,
    selector: ElfRoot<'_>,
    memory: Memory<'a, 'i>,
    inline_depth: usize,
    validated: Option<&ValidatedSummaries<'_, 'i>>,
    trampolines: bool,
    mode: LiftMode<'_>,
) -> Result<Subject<'a, 'i>, String> {
    let Memory { readonly, private_stack, ordinary_ram } = memory;
    let summaries = validated.map(ValidatedSummaries::bound);
    let receipt_use = mode.receipts;
    let mut budget = mode.solver.map(|solver| DiscoveryBudget::new(solver, mode.bounded));
    let catalog = cartridge.function_catalog();
    let code = crate::inspect::cartridge_map(cartridge, &catalog, true)?;
    let mut discover = |at, observe| discover_one(&code, at, readonly, (observe, mode.phase), budget.as_mut(), mode.bounded);
    let selection = match selector {
        ElfRoot::Symbol(name) => cartridge.select(&[name.to_owned()], &[], None)?,
        ElfRoot::Entry(site) => {
            let selector = site.selector();
            cartridge.select(&[], &[selector.pc], selector.context.map(ContextId))?
        }
    };
    let &[root] = selection.roots.as_slice() else { return Err("select one executable entry".into()); };
    let symbol = selection.names.get(&root).map_or("entry", String::as_str);
    let observe_terminators = summaries.is_some() && receipt_use != ReceiptUse::AbiComposition;
    let (discovered, mut function, mut provenance) = discover(root, observe_terminators)?;
    let mut pending = VecDeque::new();
    if inline_depth != 0 {
        pending.extend(direct_calls(&function, &provenance).into_iter().map(|(at, callee, back, pc)| (at, callee, back, pc, 1)));
    }
    let mut callees: BTreeMap<Address, Option<(Function, Provenance)>> = BTreeMap::new();
    let mut inlined = Vec::new();
    let mut over_budget = Vec::new();
    while let Some((at, callee, back, pc, level)) = pending.pop_front() {
        if level > inline_depth {
            continue;
        }
        let body = callees.entry(callee).or_insert_with(|| {
            discover(callee, false).ok().map(|(_, f, p)| (f, p)).filter(|(f, _)| {
                f.blocks.len() <= INLINE_MAX_BLOCKS
                    && is_acyclic(f)
                    && !f.blocks.iter().any(|b| matches!(b.term, Term::Return(_)))
            })
        });
        let Some((body, body_provenance)) = body else { continue };
        let name = selection.names.get(&callee).cloned().unwrap_or_else(|| format!("{:#010x}", callee.pc));
        // The expansion budget is checked before `inline_call` copies the caller.
        let (blocks, ops) = inlined_size(&function, body);
        if blocks > INLINE_MAX_TOTAL_BLOCKS || ops > INLINE_MAX_TOTAL_INSTS {
            over_budget.push(KeptCall { name, entry: Some(callee.into()), pc: Some(pc.into()),
                reason: format!("expansion budget (inlining would reach {blocks} blocks, {ops} instructions)") });
            continue;
        }
        let next = inline_call(&function, at, body, CalleeReturn::Jump(back))?;
        fn move_site(site: Site, remap: impl FnOnce(BlockId) -> Option<BlockId>) -> Option<Site> {
            Some(match site {
                Site::Inst(at, i) => Site::Inst(remap(at)?, i),
                Site::Term(at) => Site::Term(remap(at)?),
            })
        }
        provenance = std::mem::take(&mut provenance).into_iter().filter_map(|(site, bundle)| {
            Some((move_site(site, |at| next.caller[at.0 as usize])?, bundle))
        }).chain(body_provenance.iter().filter_map(|(&site, bundle)| {
            Some((move_site(site, |at| Some(next.callee[at.0 as usize]))?, bundle.clone()))
        })).collect();
        function = next.function;
        inlined.push(name);
        // Earlier call sites move with their blocks (or vanish when only this callee's
        // return reached them).
        pending = pending.into_iter()
            .filter_map(|(site, inner, back, pc, depth)| Some((next.caller[site.0 as usize]?, inner, back, pc, depth)))
            .collect();
        for (site, inner, back, pc) in direct_calls(body, body_provenance) {
            pending.push_back((next.callee[site.0 as usize], inner, back, pc, level + 1));
        }
    }
    let mode = if root.context == THUMB { "thumb" } else { "arm" };
    let label = if let Some(bound) = summaries {
        format!("{symbol} @ {:#010x} ({mode}; from canonical discovery L1, {} bound callee summaries)", root.pc, bound.len())
    } else if inline_depth == 0 {
        format!("{symbol} @ {:#010x} ({mode}; canonical discovery L1, callees not inlined)", root.pc)
    } else {
        let names = if inlined.is_empty() { "none".to_owned() } else { inlined.join(", ") };
        format!("{symbol} @ {:#010x} ({mode}; canonical discovery L1, inline depth {inline_depth}; inlined: {names})", root.pc)
    };
    let (mut summarized, mut retained, mut windows) = (Vec::new(), over_budget, Vec::new());
    let mut guarded_calls = None;
    let final_source;
    let prepared = if let Some(bound) = summaries {
        let frame = if private_stack { FrameContract::AbiPrivateLocals } else { FrameContract::StrictFlatMemory };
        // GBA's physical register identifiers are dense. Verify composition
        // separately enforces an ABI-only observation contract.
        let registers: Vec<_> = if receipt_use == ReceiptUse::AbiComposition { Vec::new() }
            else { (0..).map_while(|id| Gba.register(RegId(id))).collect() };
        let contract = CheckContract { frame, ordinary_ram, registers: &registers };
        let (proof, source, log) = discovered.proof_function(root, 100_000, validated, contract)?;
        let log = log.ok_or("summary projection kept no log")?;
        let applied: Vec<Application> = log.applied.into_iter().map(|(_, application)| application).collect();
        let kept = log.retained.into_iter().map(|(_, call)| call);
        if private_stack {
            // An erased call may write its private window below the caller's SP at the
            // call: no slot there may become private once the call is gone.
            let before = discovered.discovery().functions.get(&root).ok_or("the canonical function is missing")?;
            let erased = erased_windows(before, &provenance, &applied, bound)?;
            let hidden = hidden_slots(proof.frame().ok_or("no private stack frame was proved for the function")?, &erased);
            windows = erased;
            if !hidden.is_empty() {
                return Err(format!(
                    "callee summaries would make stack bytes at entry-SP offsets {hidden:?} private although an erased call may \
                     write them (they lie in its window below SP at the call); rerun without --callee-summary"
                ));
            }
        }
        let name = |at: Address| catalog.get(&at).map_or_else(|| format!("{:#010x}", at.pc), |(name, _)| name.clone());
        for application in &applied {
            // The receipt's proof returns through a same-mode BL link from outside the
            // callee body (see verify's parametricity check); nothing else is covered.
            let summary = bound.get(&application.callee).ok_or("an applied summary is not bound")?;
            let body = application.callee.pc..application.callee.pc.saturating_add(summary.record.body_len);
            if !application.pc.is_some_and(|pc| pc.context == application.callee.context && !body.contains(&pc.pc)) {
                return Err(format!(
                    "the summary of {} would apply at a call that is not a same-mode call from outside its body, which an exact receipt does not cover",
                    name(application.callee)
                ));
            }
        }
        summarized = applied.iter().map(|a| summary_call(a, proof.function(), &source, &name(a.callee))).collect();
        retained = kept.map(|call: RetainedCall| KeptCall {
            entry: call.callee.map(Into::into), pc: call.pc.map(Into::into), reason: call.reason,
            name: call.callee.map_or_else(|| "an indirect target".to_owned(), name),
        }).collect();
        let proof = if receipt_use == ReceiptUse::Project {
            let validated = validated.ok_or("missing validated guarded receipts")?;
            let (proof, calls) = GuardedCalls::from_receipts(proof, validated)?;
            guarded_calls = calls;
            proof
        } else {
            proof
        };
        final_source = source;
        proof
    } else if private_stack && inlined.is_empty() {
        // Under the frame contract the facts may also use values of proved private spills.
        let contract = CheckContract { frame: FrameContract::AbiPrivateLocals, ordinary_ram, registers: &[] };
        let (proof, source, _) = discovered.proof_function(root, 100_000, None, contract)?;
        final_source = source;
        proof
    } else {
        // The final body may have been inlined; keep its remapped sources.
        final_source = provenance;
        PreparedFunction::new(Cow::Owned(function), readonly, private_stack.then_some(&AAPCS), ordinary_ram)?
    };
    // Block IDs refer to the final body, including surviving calls after inlining
    // or summary substitution. Recognition always uses a canonical callee body, and
    // runs only for `--sink indirect`, its only consumer.
    let mut trampoline_registers = BTreeMap::new();
    let mut recognized = BTreeMap::new();
    for (index, block) in prepared.function().blocks.iter().enumerate().filter(|_| trampolines) {
        let Some(callee) = destination(&block.term) else { continue };
        let register = trampoline_registers.entry(callee).or_insert_with(|| {
            let recognize = |body: &Function| Trampoline::recognize(body, &AAPCS).map(|trampoline| trampoline.register);
            if let Some(Some((body, _))) = callees.get(&callee) {
                recognize(body)
            } else {
                discover(callee, false).ok().and_then(|(_, body, _)| recognize(&body))
            }
        });
        if let Some(reg) = *register {
            let name = selection.names.get(&callee).cloned().unwrap_or_else(|| format!("{:#010x}", callee.pc));
            recognized.insert(BlockId(index as u32), (reg, name));
        }
    }
    let receipts = if let Some(bound) = summaries {
        let used: std::collections::BTreeSet<_> = summarized.iter().map(|call| call.entry).chain(guarded_calls.iter()
            .flat_map(|calls| calls.calls().keys()).filter_map(|site| destination(&prepared.function().blocks[site.0 as usize].term))).collect();
        used.into_iter().filter_map(|entry| {
            let record = &bound.get(&entry)?.record;
            Some(ReceiptIdentity { entry: entry.into(), image_sha1: record.image_sha1.clone(), body_sha1: record.body_sha1.clone(),
                spec_sha1: record.spec_sha1.clone(), receipt_sha1: record.receipt_sha1.clone(), verification: record.verification.clone() })
        }).collect()
    } else { Vec::new() };
    Ok(Subject { entry: Some(root), image_sha1: None, admission:None, placement:ir_index::ImagePlacement::Cartridge { load_base:gba_image::ROM },
        boot_mapping:None, label, prepared, names: None, provenance: final_source, inlined, summarized, retained, windows,
        reentry_call: discovered.discovery().reentry_call(root), redirected_calls: Vec::new(), trampolines: recognized, guarded_calls, receipts })
}

/// The exact callee summaries of project `dir` bound to this cartridge image; a
/// differential (fuzz) receipt is refused: it is a sample, not a proof.
pub(crate) fn exact_summaries<'a>(dir: &Path, cartridge: &'a ExecutableRom<'_, 'a>, rom: &'a [u8])
    -> Result<ir_analysis::project::ReadonlySummaries<'a>, String> {
    load_summaries(dir, cartridge, rom, true)
}

pub(super) fn load_summaries<'a>(dir: &Path, cartridge: &'a ExecutableRom<'_, 'a>, rom: &'a [u8], required: bool)
    -> Result<ir_analysis::project::ReadonlySummaries<'a>, String> {
    let mut project = Project::load(dir)?;
    if !required { crate::inspect::keep_unshadowed_summaries(&mut project); }
    let bound = bind_summaries(&project, cartridge, rom)?;
    if required && bound.bound.is_empty() {
        return Err(format!("{}: the project has no callee summary", dir.display()));
    }
    Ok(bound)
}

pub(super) fn bind_summaries<'a>(project: &Project, cartridge: &'a ExecutableRom<'_, 'a>, rom: &'a [u8])
    -> Result<ir_analysis::project::ReadonlySummaries<'a>, String> {
    let catalog = cartridge.function_catalog();
    let bound = project.bind_summaries_with_readonly(rom, "gba", "aapcs", &AAPCS, cartridge.readonly(), |entry, len| {
        if catalog.get(&entry).is_none_or(|(_, size)| *size != len || len == 0) {
            return Err(format!("summary extent does not match executable ELF function {entry:?}"));
        }
        rom_bytes(rom, entry.pc, usize::try_from(len).map_err(|error| error.to_string())?)
    })?;
    if let Some((address, summary)) = bound.bound.iter().find(|(_, summary)| !summary.record.verification.is_exact()) {
        let name = catalog.get(address).map_or_else(|| format!("{:#010x}", address.pc), |(name, _)| name.clone());
        return Err(format!(
            "callee summary {name} is differential evidence ({:?}), not a proof; --callee-summary accepts only exact receipts",
            summary.record.verification
        ));
    }
    Ok(bound)
}

/// Entry-SP offsets of the non-escaping slots of a summary-substituted `frame` that lie
/// in an erased call's private `windows`: the call may have written them.
fn hidden_slots(frame: &Frame, windows: &[Range<i64>]) -> Vec<i64> {
    frame.slots.iter()
        .filter(|&(&(offset, width), slot)| {
            let end = offset + i64::from(width.bits() / 8);
            slot.lifetime == SlotLifetime::NonEscaping && windows.iter().any(|w| offset < w.end && end > w.start)
        })
        .map(|(&(offset, _), _)| offset)
        .collect()
}

/// The caller entry-SP offset ranges the erased calls of `applied` may write: the
/// receipt's `below_sp` bytes below SP at each call of the unsubstituted `f`. A
/// stack-free receipt writes no window.
fn erased_windows(f: &Function, source: &Provenance, applied: &[Application], bound: &BoundSummaries) -> Result<Vec<Range<i64>>, String> {
    let offsets = call_stack_offsets(f);
    let mut windows = Vec::new();
    for application in applied {
        let summary = bound.get(&application.callee).ok_or("an applied summary is not bound")?;
        let below = match summary.record.contract.stack {
            SummaryStack::AbiPrivate { below_sp } => i64::try_from(below_sp).map_err(|_| "summary stack window too large")?,
            SummaryStack::None => continue,
        };
        let call = (0..f.blocks.len()).map(|n| BlockId(n as u32)).find(|&at| {
            matches!(f.blocks[at.0 as usize].term, Term::Call { .. })
                && source.get(&Site::Term(at)).and_then(|bundle| bundle.first()).map(|inst| inst.address) == application.pc
        });
        let sp = call.and_then(|at| offsets.get(&at).copied().flatten()).ok_or_else(|| {
            format!("SP at the summarized call {:?} is not a known offset of the entry SP", application.pc)
        })?;
        if sp.rem_euclid(i64::from(AAPCS.pointer_width.bits() / 8)) != 0 {
            return Err(format!("SP at the summarized call {:?} is not word-aligned", application.pc));
        }
        windows.push(sp - below..sp);
    }
    Ok(windows)
}

/// The entry-SP offset of SP at each call terminator of `f`, where SP is the entry SP
/// plus one constant on every path (AAPCS calls preserve SP). Offsets wrap at the
/// 32-bit pointer width. Every fact only weakens (a known offset to unknown), and
/// sweeps repeat until none changes, so a call reading a dominator's value directly
/// sees its final fact.
fn call_stack_offsets(f: &Function) -> BTreeMap<BlockId, Option<i64>> {
    type Entry = (Option<i64>, Vec<Option<i64>>);
    let join = |a: Option<i64>, b: Option<i64>| if a == b { a } else { None };
    let wrap = |x: i64| i64::from(x as i32);
    let sp = AAPCS.stack_pointer;
    let mut values: HashMap<ValueId, Option<i64>> = HashMap::new();
    let mut entries: Vec<Option<Entry>> = vec![None; f.blocks.len()];
    let mut calls: BTreeMap<BlockId, Option<i64>> = BTreeMap::new();
    entries[0] = Some((Some(0), vec![None; f.params.len()]));
    let mut changed = true;
    while changed {
        changed = false;
        for (n, block) in f.blocks.iter().enumerate() {
            let Some((mut at, params)) = entries[n].clone() else { continue };
            let mut set = |values: &mut HashMap<ValueId, Option<i64>>, id: ValueId, new: Option<i64>| {
                let joined = values.get(&id).map_or(new, |old| join(*old, new));
                if values.insert(id, joined) != Some(joined) {
                    changed = true;
                }
            };
            for (binding, offset) in block.params.iter().zip(params) {
                set(&mut values, binding.id, offset);
            }
            for inst in &block.insts {
                let offset = |operand: &Operand| match operand {
                    Operand::Value(id) => values.get(id).copied().flatten(),
                    Operand::Imm(_) => None,
                };
                let constant = |operand: &Operand| match operand {
                    Operand::Imm(bits) => Some(i64::from(bits.low_u64() as u32 as i32)),
                    Operand::Value(_) => None,
                };
                let result = match (&inst.op, inst.args.as_slice()) {
                    (Op::ReadReg(reg, _), []) if *reg == sp => at,
                    (Op::WriteReg(reg, _), [value]) if *reg == sp => {
                        at = offset(value);
                        None
                    }
                    (Op::Binary(Binary::Add), [a, b]) => {
                        offset(a).zip(constant(b)).or_else(|| offset(b).zip(constant(a))).map(|(base, k)| wrap(base + k))
                    }
                    (Op::Binary(Binary::Sub), [a, b]) => offset(a).zip(constant(b)).map(|(base, k)| wrap(base - k)),
                    _ => None,
                };
                for binding in &inst.results {
                    set(&mut values, binding.id, result);
                }
            }
            if matches!(block.term, Term::Call { .. }) {
                let id = BlockId(n as u32);
                let joined = calls.get(&id).map_or(at, |old| join(*old, at));
                if calls.insert(id, joined) != Some(joined) {
                    changed = true;
                }
            }
            for edge in block.term.edges() {
                let args = edge.args.iter().map(|arg| match arg {
                    Operand::Value(id) => values.get(id).copied().flatten(),
                    Operand::Imm(_) => None,
                });
                let next: Entry = (at, args.collect());
                let slot = &mut entries[edge.block.0 as usize];
                let joined = match slot {
                    Some((old_sp, old_params)) => {
                        (join(*old_sp, next.0), old_params.iter().zip(&next.1).map(|(a, b)| join(*a, *b)).collect())
                    }
                    None => next,
                };
                if slot.as_ref() != Some(&joined) {
                    *slot = Some(joined);
                    changed = true;
                }
            }
        }
    }
    calls
}

/// The report line of an applied summary and, when its precondition is guarded, the
/// blocks of `f` that still make the original call (same callee and call address).
fn summary_call(application: &Application, f: &Function, source: &Provenance, callee: &str) -> SummaryCall {
    let at = application.pc.map_or_else(String::new, |pc| format!(" at {:#010x}", pc.pc));
    let guard = if application.guarded { "; guarded: its false edge keeps the original call" } else { "" };
    let line = format!("summary of {callee}{at} applied ({}){guard}; {}", application.mode, application.reason);
    let fallbacks = if application.guarded {
        f.blocks.iter().enumerate().filter_map(|(n, block)| {
            let at = BlockId(n as u32);
            let Term::Call { context: Operand::Imm(context), target: Operand::Imm(target), .. } = &block.term else { return None };
            let callee = Address { context: ContextId(u32::try_from(context.low_u64()).ok()?), pc: target.low_u64() };
            let pc = source.get(&Site::Term(at)).and_then(|bundle| bundle.first()).map(|inst| inst.address);
            (callee == application.callee && pc == application.pc).then_some(at)
        }).collect()
    } else {
        Vec::new()
    };
    SummaryCall { line, entry: application.callee, callee: callee.to_owned(), pc: application.pc.map(Into::into),
        guarded: application.guarded, fallbacks }
}

/// Account for a repeated query without debiting the other queries' allowance.
struct QueryWork<'a> {
    budget: SolverBudget,
    total: &'a mut (usize, u64),
}

impl Drop for QueryWork<'_> {
    fn drop(&mut self) {
        let (calls, ticks) = self.budget.work();
        self.total.0 = self.total.0.saturating_add(calls);
        self.total.1 = self.total.1.saturating_add(ticks);
    }
}

pub(super) fn entry_domains(ranges: Option<&ir_index::CallerRanges>) -> Result<Vec<(RegId,AbsVal)>,String> {
    ranges.into_iter().flat_map(|c| &c.registers).map(|f|
        Ok((RegId(f.register),f.domain().ok_or("invalid caller range")?))).collect()
}

#[derive(serde::Serialize)]
struct CallerPremise<'a> {
    #[serde(flatten)]
    ranges: &'a ir_index::CallerRanges,
    scope: &'static str,
    image_sha1: &'a str,
    entry: ir_analysis::Pc,
    contracts_sha256: String,
    declared_callers: bool,
    proved_receipt_callers: bool,
}

fn caller_premise<'a>(index: &'a ir_index::Index, subject: &Subject<'_, '_>, source: &Source<'_>) -> Result<CallerPremise<'a>,String> {
    let contract = &index.header.semantic_contract;
    let identity = match source {
        Source::Bound { image,.. } => { image.audit_boot_ranges(&index.header)?; None }
        Source::Real { .. } => Some(crate::inspect::target::Target::Gba.identity()),
        Source::N64 { .. } => Some(("mips",O32.name)),
        Source::Executable { kind,.. } => Some(kind.target().identity()),
        Source::Ir(_) => return Err("caller ranges require a guest image".into()),
    };
    if let Some(target) = identity {
        Image::check_identity(&index.header,subject.image_sha1.as_deref().ok_or("missing image digest")?,target,subject.placement)?;
    }
    let mxcsr = matches!(source,Source::Bound { mxcsr:true,.. } | Source::Executable { assume_default_mxcsr:true,.. });
    if subject.boot_mapping.is_some_and(|region|
        contract.memory_regions != [region] || !contract.boot_rodata.is_empty() || contract.admission.readonly_sha256.is_some())
    {
        return Err("caller-range index mapping or analysis assumptions do not match check".into());
    }
    let token = match ir_index::AdmissionCapabilities::numeric(index, subject.placement, source.aligned(),
        executable::mxcsr(mxcsr), || subject.admission.ok_or(NumericRejection::MissingConcreteEvidence)) {
        NumericAdmission::Admitted(token) => token,
        NumericAdmission::Withheld(reason) => return Err(format!("caller-range index mapping or analysis assumptions do not match check: {reason}")),
    };
    let entry = subject.entry.ok_or("caller ranges require a guest entry")?.into();
    let f = index.functions.iter().find(|f| f.entry == entry).ok_or("function absent from caller-range index")?;
    let ranges = token.callers(f).ok_or("no observed caller ranges for this entry")?;
    Ok(CallerPremise { ranges, scope: if ranges.callers_closed { "closed_callers" } else { "observed_callers_only" },
        entry, image_sha1: &contract.sha1, contracts_sha256: ir_index::display::contracts_sha256(&index.header).map_err(|e|e.to_string())?,
        declared_callers:f.declared_callers, proved_receipt_callers:f.proved_receipt_callers })
}

fn report(out: &mut impl Write, options: &Options<'_>, subject: &Subject<'_, '_>) -> Result<ReportStatus, String> {
    let mut session;
    let premise = match options.caller_index {
        Some(CallerSource::Archive(path)) => {
            session = ir_index::WorkspaceSession::open(path)?;
            Some(caller_premise(session.report_snapshot()?,subject,&options.source)?)
        }
        Some(CallerSource::Bound(index)) => Some(caller_premise(index,subject,&options.source)?),
        None => None,
    };
    let ranges = premise.as_ref().map(|p| p.ranges);
    let mut extra_work = (0, 0);
    let mut seed = None;
    if !options.json {
        return Ok(report_queries(out, options, subject, ranges, None, None, &mut extra_work, &mut seed)
            .map_or_else(ReportStatus::QueryError, ReportStatus::Verdict));
    }
    let mut observations = Vec::new();
    let mut detail = Vec::new();
    let mut guards = Vec::new();
    let result = report_queries(&mut detail, options, subject, ranges, Some(&mut observations), Some(&mut guards), &mut extra_work, &mut seed);
    let (source, entry, isa) = if matches!(options.source, Source::Ir(_)) {
        (json!(crate::standalone::SOURCE), json!(subject.prepared.function().name), "ir")
    } else {
        let (kind, isa) = match &options.source {
            Source::Real { .. } | Source::Bound { image: Image::Real { .. }, .. } => ("cartridge", "gba"),
            Source::N64 { .. } | Source::Bound { image: Image::N64 { .. }, .. } => ("n64", "mips"),
            Source::Executable { kind: Kind::Elf, .. } | Source::Bound { image: Image::Elf(_), .. } => ("elf", "x86"),
            Source::Executable { kind: Kind::Pe, .. } | Source::Bound { image: Image::Pe(_), .. } => ("pe", "x86"),
            Source::Ir(_) => unreachable!("guest source"),
        };
        let resolved_pc = || json!(subject.entry.map(|entry| format!("{:#x}", entry.pc)));
        let show = |root| match root {
            ElfRoot::Symbol(s) => json!(s), ElfRoot::Entry(_) => resolved_pc(),
        };
        let entry = match &options.source {
            Source::N64 { .. } => resolved_pc(),
            Source::Real { root, .. } | Source::Executable { root, .. } => show(*root),
            Source::Bound { image, root, .. } => show(root.executable(image.abi())?),
            Source::Ir(_) => unreachable!("guest source"),
        };
        (json!({"kind":kind,"sha1":subject.image_sha1}), entry, isa)
    };
    let view = if subject.uses_receipts() { "summary_l1" }
        else if !subject.inlined.is_empty() { "inlined_l1" }
        else if matches!(options.source, Source::Ir(_)) { "supplied_ir" }
        else { "canonical_l1" };
    let callee_summary = subject.uses_receipts() || options.summaries.is_some();
    let mut record = json!({"format":JSON_FORMAT,"subject":{"source":source,"label":subject.label,"entry":entry,
        "entry_address":subject.entry.map(ir_analysis::Pc::from),"isa":isa,"abi":options.source.abi().map(|abi|abi.name)},
        "view":view,
        "contract":{"bus":"ir_byte_addresses","readonly_tables":!subject.prepared.readonly().is_empty(),"private_stack":subject.prepared.frame().is_some(),
            "ordinary_ram":subject.prepared.ordinary_ram() || subject.prepared.frame().is_some(),
            "aligned_loads":options.source.aligned(),
            "assume_default_mxcsr":matches!(options.source,Source::Executable{assume_default_mxcsr:true,..} | Source::Bound{mxcsr:true,..}),
            "callee_summary":callee_summary},
        "limits":{"blocks":options.limits.max_blocks,"ops":options.limits.max_ops,"gates":options.limits.max_gates,
            "calls":options.limits.max_calls,"ticks":options.limits.max_ticks,"table_bytes":options.limits.max_table_cells,
            "replay_steps":options.replay_steps,"inline_depth":options.inline_depth},
        "solver_work":options.budget.map(|budget| {
            let (calls, ticks) = budget.work();
            json!({"calls":calls.saturating_add(extra_work.0),"ticks":ticks.saturating_add(extra_work.1)})
        }),
        "receipt_applications":subject.summarized.iter().map(|c| json!({"name":c.callee, "entry":ir_analysis::Pc::from(c.entry),
            "pc":c.pc, "guarded":c.guarded, "fallback_blocks":c.fallbacks.iter().map(|b| b.0).collect::<Vec<_>>()})).collect::<Vec<_>>(),
        "receipts":subject.receipts,
        "guarded_receipt_calls":subject.guarded_calls().map(|(site, _)|site.0).collect::<Vec<_>>(),
        "guarded_receipts":subject.guarded_calls().map(|(site, call)| json!({
            "block":site.0, "pc":subject.provenance.get(&Site::Term(*site)).and_then(|b|b.last()).map(|i|ir_analysis::Pc::from(i.address)),
            "callee_entry":destination(&subject.prepared.function().blocks[site.0 as usize].term).map(ir_analysis::Pc::from),
            "result_register":call.result.0, "width":call.width.bits(), "entry_divisor_min":call.minimum,
            "claim":"unsigned_result_below_entry_divisor_on_normal_return", "witness":false
        })).collect::<Vec<_>>(),
        "guards":guards, "retained_calls":subject.retained,
        "reachability_required":options.require_reachable,
        "observations":observations,"termination":"not_applicable",
        "verdict":match &result { Ok(Outcome::Holds)=>"holds", Ok(Outcome::Refuted)=>"refuted", Ok(Outcome::Unknown)=>"unknown", Err(_)=>"error" },
        "error":result.as_ref().err(),"report":String::from_utf8(detail).map_err(|e|e.to_string())?});
    if let Some(premise) = premise {
        let mut encoded = Vec::new();
        ir_index::display::write_address_json(&mut encoded,&premise).map_err(|e|e.to_string())?;
        record["contract"]["caller_ranges"] = serde_json::from_slice(&encoded).map_err(|e|e.to_string())?;
    }
    if let Some(seed) = seed { record["seed"] = seed; }
    serde_json::to_writer(&mut *out, &record).map_err(|e| e.to_string())?;
    writeln!(out).map_err(|e|e.to_string())?;
    Ok(result.map_or_else(ReportStatus::QueryError, ReportStatus::Verdict))
}

pub(super) fn tactic_steps(trace: &check::Synthesis, open: bool) -> Vec<Value> {
    trace.take().into_iter().map(|s| json!({
        "goal":{"kind":s.goal,"block":s.at.0,"operands":s.operands}, "tactic":s.tactic,
        "budget":{"calls":s.budget.0,"ticks":s.budget.1}, "cost":{"calls":s.cost.0,"ticks":s.cost.1},
        "outcome":s.outcome, "contributed":s.contributed && (!open || s.outcome == "witnessed"),
        "invariants":s.invariants,
    })).collect()
}

pub(super) fn explain_steps(steps: &[Value]) -> String {
    let mut text = String::new();
    for step in steps {
        text += &format!("\n  {}: {} ({} calls, {} ticks)", step["tactic"].as_str().expect("tactic"),
            step["outcome"].as_str().expect("outcome"), step["cost"]["calls"], step["cost"]["ticks"]);
        for clause in step["invariants"].as_array().expect("invariants") {
            text += "\n    ";
            text += clause.as_str().expect("checked invariant");
        }
    }
    text
}

#[allow(clippy::too_many_arguments)]
fn report_queries(out: &mut impl Write, options: &Options<'_>, subject: &Subject<'_, '_>, ranges: Option<&ir_index::CallerRanges>, mut records: Option<&mut Vec<Value>>,
    mut guards: Option<&mut Vec<Value>>, extra_work: &mut (usize, u64), seed: &mut Option<Value>) -> Result<Outcome, String> {
    let Subject { label, prepared, names, inlined, summarized, retained, trampolines, .. } = subject;
    let domains = entry_domains(ranges)?;
    let scope = Scope::new(prepared, options.limits).with_entry_ranges(&domains)?;
    let scope = if let Some(calls) = &subject.guarded_calls { scope.with_guarded_calls(calls)? } else { scope };
    let scope = options.budget.map_or(scope, |budget| scope.with_solver_budget(budget));
    let scope = options.replay_steps.map_or(scope, |steps| scope.with_replay_steps(steps));
    let scope = if summarized.is_empty() { scope } else { scope.with_receipt_projection() };
    let scope = if options.ordinary_ram { scope } else { scope.without_ram_values() };
    let scope = if options.seed.is_some() { scope.with_smt_witness_only() } else { scope };
    let (function, facts, readonly, frame) = (scope.function(), scope.facts(), scope.readonly(), scope.frame());
    let names = names.as_ref();
    let w = |e: std::io::Error| e.to_string();
    writeln!(out, "Function: {label}, {} blocks", function.blocks.len()).map_err(w)?;
    if let Some(c) = ranges {
        writeln!(out,"Conditional premise: caller_ranges callers_closed={} sites={} {} {:?}", c.callers_closed,c.sites,
            if c.callers_closed { "closed_callers" } else { "observed_callers_only" },c.registers).map_err(w)?;
    }
    let image = if readonly.is_empty() { "no immutable bytes" } else { "immutable bytes as ROM tables" };
    let stack = if frame.is_some() { "proved private frame (AbiPrivateLocals)" } else { "no private frame contract" };
    let calls = if subject.uses_receipts() || options.summaries.is_some() {
        let mut calls = format!("callee summaries: {} applied, {} calls kept", summarized.len(), retained.len());
        if let Some(guarded) = &subject.guarded_calls {
            calls.push_str(&format!("; guarded receipt postconditions: {}", guarded.calls().len()));
        }
        calls
    } else if inlined.is_empty() {
        "calls stay calls".to_owned()
    } else {
        format!("inlined callees: {}", inlined.join(", "))
    };
    let depends = options.queries.iter().any(|query| matches!(query, Query::DependsOn(..)));
    let ram = match (depends, prepared.ordinary_ram() || frame.is_some()) {
        (true, true) => "; dependence memory: ordinary byte RAM",
        (true, false) => "; dependence memory: reads may be device replies",
        (false, true) => "; memory: ordinary byte RAM",
        (false, false) => "",
    };
    writeln!(out, "Contracts: image: {image}; private stack: {stack}{ram}; {calls}").map_err(w)?;
    for call in summarized { writeln!(out, "  {}", call.line).map_err(w)?; }
    for (site, call) in subject.guarded_calls() {
        writeln!(out, "  proved-receipt at bb{}: normal-return register {} is below the entry divisor when the divisor is at least {}; no call witness",
            site.0, register_name(Some(&Gba), call.result), call.minimum).map_err(w)?;
    }
    for call in retained { writeln!(out, "  {call}").map_err(w)?; }
    let arch = options.source.arch();
    let entry = |w: &Witness| witness_entry(w, arch);
    if options.emit_ir {
        if let Some(lifter) = arch {
            write!(out, "{}", with_register_names(&function.to_string(), lifter)).map_err(w)?;
        } else {
            write!(out, "{function}").map_err(w)?;
        }
    }
    let resolve = |at: BlockId, text: &str| resolve_operand(names, arch, function, at, text);
    let needs_returns = options.queries.iter().any(|q| match q {
        Query::Reach(b) | Query::Bounds(b, _) | Query::Assert(b, ..) | Query::DependsOn(b, ..) => *b == "return",
        Query::Sink(s) => matches!(*s, "block:return" | "indirect"),
    });
    let strict_frame = if needs_returns && frame.is_none() {
        options.source.abi().map(|abi| ir_analysis::frame::recover_with_contract(function, abi, FrameContract::StrictFlatMemory)).transpose()?
    } else { None };
    let returns = frame.or(strict_frame.as_ref());
    let resolve_query_block = |scope: &Scope<'_, '_>, text: &str| query_block(scope, text, names, returns, !inlined.is_empty());
    let aligned = options.source.aligned();
    // Test closure only for universal machine claims. Opaque continuations
    // cannot invalidate a concrete run through the retained instructions.
    let closure_issue = std::cell::LazyCell::new(|| options.source.abi().and_then(|abi| {
        match open_transfer(subject, abi) {
            Ok(open) => open.map(|issue| issue.to_string()),
            Err(reason) => Some(format!("could not establish machine CFG closure: {reason}")),
        }
    }));
    let mut outcome = Outcome::Holds;
    // A guarded summary's false edge keeps the original call: reaching it means the
    // precondition can fail there, and that path stays inexact (fail closed).
    for call in summarized {
        if call.guarded && call.fallbacks.is_empty() {
            if let Some(events) = guards.as_deref_mut() {
                events.push(json!({"entry":ir_analysis::Pc::from(call.entry),"pc":call.pc,"block":null,"status":"unlocated"}));
            }
            writeln!(out, "precondition of {}: UNKNOWN (the guard-failure call was not located)", call.callee).map_err(w)?;
            outcome = outcome.max(Outcome::Unknown);
        }
        for &fallback in &call.fallbacks {
            let verdict = check::reach(&scope, fallback)?;
            let open = if matches!(verdict, Verdict::Proved) { closure_issue.as_deref() } else { None };
            let (text, result, status) = match verdict {
                Verdict::Proved => match open {
                    Some(reason) => (format!("UNKNOWN ({reason}); bb{} unreachable only in the lifted CFG", fallback.0), Outcome::Unknown, "unknown"),
                    None => (format!("holds on every path (the original call at bb{} is unreachable)", fallback.0), Outcome::Holds, "unreachable"),
                },
                Verdict::Witnessed(witness) => {
                    (format!("MAY FAIL: the original call at bb{} is reachable; witness {}", fallback.0, entry(&witness)), Outcome::Unknown, "reachable")
                }
                Verdict::Unknown(why) => (format!("UNKNOWN ({why}) at the original call at bb{}", fallback.0), Outcome::Unknown, "unknown"),
            };
            if let Some(events) = guards.as_deref_mut() {
                let mut event = json!({"entry":ir_analysis::Pc::from(call.entry),"pc":call.pc,"block":fallback.0,"status":status});
                if let Some(reason) = open {
                    event["reason"] = reason.into();
                    event["proof_scope"] = "lifted_cfg_only".into();
                    event["lifted_cfg_status"] = "unreachable".into();
                }
                events.push(event);
            }
            writeln!(out, "precondition of {}: {text}", call.callee).map_err(w)?;
            outcome = outcome.max(result);
        }
    }
    // Discovery and receipt fallbacks ran once. Each repeated CLI query pays
    // the same preparation cost, but does not pay for the preceding queries.
    // Single-query CLI and MCP keep using the original end-to-end ledger.
    let allowance = options.budget.filter(|_| options.queries.len() > 1).map(SolverBudget::remaining);
    let mut telemetry = options.telemetry.map(std::fs::File::create_new).transpose()
        .map_err(|e| format!("cannot create tactic telemetry: {e}"))?;
    for query in &options.queries {
        let work = allowance.map(|(calls, ticks)| QueryWork { budget: SolverBudget::new(calls, ticks), total: &mut *extra_work });
        let scope = work.as_ref().map_or(scope, |work| scope.with_solver_budget(&work.budget));
        if options.synthesize && matches!(query, Query::DependsOn(..) | Query::Sink(_)) {
            return Err("--synthesize supports --assert, --bounds and --reach".into());
        }
        let trace = check::Synthesis::default();
        let scope = if options.synthesize { scope.with_synthesis(&trace) } else { scope };
        let block = |text: &str| {
            let id = resolve_query_block(&scope, text)?;
            if aligned { check_alignment(&scope, [id])?; }
            Ok::<_, String>(id)
        };
        let mut data = records.as_ref().map(|_| json!({}));
        let mut decision = ("unknown", "inconclusive");
        let mut reachability = SiteReachability::Undetermined;
        let mut reachability_unknown = None;
        let requires_closure;
        let (mut line, mut result) = match query {
            Query::Reach(at_text) => {
                let (at, site) = if at_text.starts_with("0x") {
                    let abi = options.source.abi().ok_or("standalone IR has no machine PC provenance")?;
                    let selector = guest_site(abi, at_text)?;
                    let pc = selector.code().address().pc;
                    let (at, site) = pc_site(&subject.provenance, facts, selector)?;
                    if aligned { check_alignment_at(&scope, [site])?; }
                    if let Some(d) = &mut data { d["pc"] = json!(format!("{pc:#x}")); }
                    (at, site)
                } else {
                    let at = block(at_text)?;
                    (at, Site::Term(at))
                };
                let report = check::reach_site_with_options(&scope, site, CheckOptions { require_reachable: options.require_reachable })?;
                reachability = report.site_reachability;
                requires_closure = matches!(report.verdict, Verdict::Proved);
                let (text, result) = match (report.verdict, report.loop_proof) {
                    // Reachability may be decided by abstract facts alone; don't call it SMT UNSAT.
                    (Verdict::Witnessed(witness), _) => {
                        decision = ("reachable", "witness");
                        if let Some(d) = &mut data { d["witness"] = witness_json(&witness); d["replayed"] = true.into(); }
                        if let Some(output) = options.seed {
                            let payload = reach_seed(options, subject, at_text, &witness)?;
                            if let SeedOutput::File(path) = output {
                                publish_seed(path, &payload)?;
                            }
                            *seed = Some(payload);
                        }
                        (format!("REACHABLE; witness {}", entry(&witness)), Outcome::Holds)
                    }
                    (Verdict::Proved, Some(proof)) => {
                        decision = ("unreachable", "inductive_proof");
                        if let Some(d) = &mut data { d["invariants"] = json!(proof.invariants); }
                        (format!("UNREACHABLE (Houdini; {} solver calls); {}", proof.calls, proof.invariants.join("; ")), Outcome::Refuted)
                    }
                    (Verdict::Proved, None) => { decision = ("unreachable", "bounded_proof"); ("UNREACHABLE (proved)".to_owned(), Outcome::Refuted) }
                    (Verdict::Unknown(why), _) => {
                        let text = format!("UNKNOWN ({why})");
                        reachability_unknown = Some(why);
                        (text, Outcome::Unknown)
                    }
                };
                (format!("reach {}: {text}", shown_block(at, at_text)), result)
            }
            Query::Bounds(at_text, value_text) => {
                let value_text = value_text.trim();
                let exits = if *at_text == "return" && register(value_text, arch).is_ok() {
                    let exits = return_blocks(&scope, returns, !inlined.is_empty(), None)?;
                    if aligned { check_alignment(&scope, exits.iter().copied())?; }
                    exits
                } else { vec![block(at_text)?] };
                let multi = exits.len() > 1;
                let mut joined = JoinedBounds::default();
                let mut shown = value_text.to_owned();
                for &at in &exits {
                    if multi && !facts.reachable(at) { continue; }
                    let (operand, label) = resolve(at, value_text)?;
                    if !multi { shown = label; }
                    if facts.operand(at, &operand).is_none() && facts.reachable(at) {
                        return Err(format!("{shown} is not in scope at the terminator of bb{}", at.0));
                    }
                    joined.include(at, symabs::tighten(&scope, at, &operand)?)?;
                }
                let report = joined;
                let inductive = report.inductive;
                requires_closure = true;
                reachability = if report.status == Status::Unreachable { SiteReachability::Unreachable }
                    else if report.witnesses.is_empty() { SiteReachability::Undetermined }
                    else { SiteReachability::Witnessed };
                if options.require_reachable && reachability == SiteReachability::Undetermined {
                    reachability = SiteReachability::Unreachable;
                    for &at in &report.possible {
                        let mut site = SiteReachability::Undetermined;
                        complete_reachability(&scope, at, true, &mut site, &mut reachability_unknown, data.as_mut())?;
                        if site == SiteReachability::Witnessed {
                            reachability = site;
                            reachability_unknown = None;
                            if multi && let Some(d) = &mut data { d["witness_block"] = at.0.into(); }
                            break;
                        }
                        if site == SiteReachability::Undetermined { reachability = site; }
                    }
                }
                if let Some(d) = &mut data {
                    if multi { d["return_blocks"] = json!(exits.iter().map(|b| b.0).collect::<Vec<_>>()); }
                    d["outer"] = json!(report.outer.map(|v| json!({"width":v.width().bits(),"unsigned":v.unsigned(),"signed":v.signed(),"known_bits_zero_one":v.known_bits()})));
                    d["solver_calls"] = report.calls.into();
                    d["values"] = json!(report.witnesses);
                    d["projection_exact"] = report.projection_exact.into();
                    if let Some(why) = &report.stopped { d["stopped"] = json!(why.to_string()); }
                }
                let replay_failed = matches!(report.stopped, Some(check::Unknown::Replay(_)));
                let why = report.stopped.as_ref().map_or_else(|| "no reason recorded".to_owned(), ToString::to_string);
                decision = match report.status {
                    Status::Unreachable if inductive => ("unreachable", "cutpoint_induction_unreachable"),
                    Status::Unreachable => ("unreachable","bounded_proof"), Status::NotProjected => ("not_projected","inconclusive"),
                    Status::Partial if replay_failed => ("unknown", "inconclusive"),
                    Status::Partial => ("sound_outer_bounds","partial_projection"), Status::Complete => ("complete_bounds","bounded_proof"),
                    Status::OuterOnly => ("sound_outer_bounds", "inductive_projection"),
                };
                let (status, result) = match report.status {
                    Status::Unreachable => ("unreachable (proved)".to_owned(), Outcome::Refuted),
                    Status::NotProjected => (format!("not projected ({why}): value-analysis facts only"), Outcome::Unknown),
                    Status::Partial if replay_failed => (format!("UNKNOWN ({why}): bounds sound"), Outcome::Unknown),
                    Status::Partial => (format!("partial ({why}): bounds sound"), Outcome::Holds),
                    Status::Complete => ("complete: optimal for the projection".to_owned(), Outcome::Holds),
                    Status::OuterOnly => (
                        report.stopped.as_ref().map_or_else(
                            || "outer only (inductive overapproximation)".to_owned(),
                            |_| format!("outer only (inductive overapproximation; {why})"),
                        ),
                        Outcome::Holds,
                    ),
                };
                let location = if multi {
                    format!("return ({})", exits.iter().map(|b| format!("bb{}", b.0)).collect::<Vec<_>>().join(", "))
                } else { shown_block(exits[0], at_text) };
                let mut text = format!("bounds {location}:{shown}: ");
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
            Query::Assert(at_text, clauses) => {
                let at = block(at_text)?;
                let mut operands = Vec::new();
                let mut groups = Vec::new();
                let mut names = Vec::new();
                for clause in clauses {
                    let mut group = Vec::new();
                    let mut labels = Vec::new();
                    for &(lhs, cmp, ref right) in clause {
                        let (value, name) = resolve(at, lhs).map_err(|error| {
                            if lhs.ends_with('s') && matches!(cmp, Cmp::Ult|Cmp::Ule|Cmp::Ugt|Cmp::Uge) && error.starts_with("unknown value") {
                                format!("{error} (hint: add a space before signed operators like '%v s< 0')")
                            } else { error }
                        })?;
                        let index = operands.len();
                        operands.push(value);
                        let label = match right {
                            Operand2::Constant(c) => literal(cmp, c),
                            Operand2::Value(other) => {
                                let (v, label) = resolve(at, other)?;
                                operands.push(v);
                                label
                            }
                        };
                        labels.push(format!("{name} {} {label}", cmp.symbol()));
                        group.push((index, cmp, right));
                    }
                    names.push(labels.join(" && "));
                    groups.push(group);
                }
                let shown = names.join(" || ");
                let formula: Vec<_> = groups.iter().map(|g| g.iter().map(|&(i,cmp,r)| {
                    (&operands[i],cmp,match r { Operand2::Value(_) => Rhs::Value(&operands[i+1]), Operand2::Constant(c) => Rhs::Constant(c.clone()) })
                }).collect()).collect();
                if let Some(d) = &mut data { d["predicate"] = json!(shown); }
                let report = check::assert_formula_report(&scope, at, &formula,
                    CheckOptions { require_reachable: options.require_reachable })?;
                reachability = report.site_reachability;
                reachability_unknown = report.reachability_unknown;
                requires_closure = matches!(report.verdict, Verdict::Proved) || reachability == SiteReachability::Unreachable;
                if let (Some(d), Some(witness)) = (&mut data, &report.reachability_witness) {
                    d["reachability_witness"] = witness_json(witness);
                }
                let (text, result) = match (report.verdict, report.loop_proof) {
                    (Verdict::Proved, Some(proof)) => {
                        decision = ("proved","inductive_proof");
                        if let Some(d) = &mut data {
                            d["invariants"] = json!(proof.invariants);
                            d["strictly_increasing_backedge_lane"] = json!(proof.increasing.map(|v|v.0));
                        }
                        let rank = proof.increasing.map_or(String::new(), |v| format!("; backedge ranking: %{} strictly increases without wrap",v.0));
                        (format!("PROVED (Houdini; {} solver calls{rank}); {}",proof.calls,proof.invariants.join("; ")), Outcome::Holds)
                    }
                    (Verdict::Proved, None) => { decision = ("proved","bounded_proof"); ("PROVED".to_owned(), Outcome::Holds) }
                    (Verdict::Witnessed(witness), _) => {
                        decision = ("refuted", "counterexample");
                        if let Some(d) = &mut data { d["witness"] = witness_json(&witness); d["replayed"] = true.into(); }
                        let label = |operand: &Operand| match operand {
                            Operand::Value(id) => format!("%{}", id.0),
                            Operand::Imm(bits) => hex(bits),
                        };
                        let got: String = operands.iter().zip(&witness.values).map(|(operand, v)| format!("{} = {}; ", label(operand), hex(v))).collect();
                        (format!("COUNTEREXAMPLE {got}{}", entry(&witness)), Outcome::Refuted)
                    }
                    (Verdict::Unknown(why), _) => (format!("UNKNOWN ({why})"), Outcome::Unknown),
                };
                (format!("assert {}: {shown}: {text}", shown_block(at, at_text)), result)
            }
            Query::Sink(text) => {
                let selector = match *text {
                    "trap" => sink::Selector::Trap,
                    "device" => sink::Selector::Device,
                    "indirect" => sink::Selector::Indirect,
                    selector => {
                        let label = selector.strip_prefix("block:").ok_or("expected a sink selector: trap, device, indirect or block:bbN")?;
                        sink::Selector::Block(block(label)?)
                    }
                };
                let mut sites = records.as_ref().map(|_| Vec::new());
                let result = report_sinks(out, &scope, (selector, text), trampolines, arch, returns,
                    (aligned, options.require_reachable), closure_issue.as_deref(), sites.as_mut())?;
                if let (Some(rows), Some(sites)) = (records.as_deref_mut(), sites) {
                    rows.push(json!({"query":"sink","selector":text,"verdict":match result {Outcome::Holds=>"reported",Outcome::Refuted=>"includes_unreachable",Outcome::Unknown=>"incomplete"},"evidence_kind":"local_site_analysis","sites":sites}));
                }
                outcome = outcome.max(result);
                continue;
            }
            Query::DependsOn(at_text, value_text, input_text) => {
                let at = block(at_text)?;
                let (output, shown) = resolve(at, value_text)?;
                let input = dependence_input(names, &options.source, function, input_text)?;
                let input_reg = if let dep::Input::Register(reg, _) = input { Some(reg) } else { None };
                let width = if let dep::Input::Register(reg, _) = input {
                    arch.and_then(|isa| isa.register(reg)).map(|r| r.width)
                } else { None };
                let verdict = dep::analyze_with_register_width(&scope, at, &output, input, width)?;
                requires_closure = matches!(verdict, dep::Verdict::UnreadRegister | dep::Verdict::Independent | dep::Verdict::Unreachable);
                let (status, result) = match verdict {
                    dep::Verdict::UnreadRegister => {
                        reachability = SiteReachability::Witnessed;
                        decision = ("independent","unread_input");
                        let input_label = input_reg.map_or(Cow::Borrowed(*input_text), |reg| register_name(arch, reg));
                        (format!("INDEPENDENT (input register {input_label} is unread)"), Outcome::Holds)
                    }
                    dep::Verdict::Independent => {
                        decision = ("independent","bounded_proof");
                        complete_reachability(&scope, at, options.require_reachable, &mut reachability, &mut reachability_unknown, data.as_mut())?;
                        ("INDEPENDENT (proved: neither value nor execution dependence)".to_owned(), Outcome::Holds)
                    }
                    dep::Verdict::Unreachable => {
                        reachability = SiteReachability::Unreachable;
                        decision = ("unreachable","bounded_proof");
                        (format!("UNREACHABLE (proved: no execution reaches bb{}, so no pair of runs observes the value)", at.0), Outcome::Refuted)
                    }
                    dep::Verdict::ValueDependent { first, second } => {
                        reachability = SiteReachability::Witnessed;
                        decision = ("dependent","counterexample");
                        if let Some(d) = &mut data {
                            d["dependence_kind"] = "value".into();
                            d["witnesses"] = json!([witness_json(&first),witness_json(&second)]);
                            d["replayed"] = true.into();
                        }
                        let show = |w: &Witness| {
                            let values = w.values.iter().map(hex).collect::<Vec<_>>().join(", ");
                            format!("output [{values}]; {}", entry(w))
                        };
                        (format!("VALUE DEPENDENT\n  witness 1: {}\n  witness 2: {}", show(&first), show(&second)), Outcome::Refuted)
                    }
                    dep::Verdict::ExecutionDependent { reaches, exits } => {
                        reachability = SiteReachability::Witnessed;
                        decision = ("dependent","counterexample");
                        if let Some(d) = &mut data {
                            d["dependence_kind"] = "execution".into();
                            d["witnesses"] = json!([witness_json(&reaches),witness_json(&exits)]);
                            d["witness_execution"] = json!(["reaches_site", "returns_without_site"]);
                            d["replayed"] = true.into();
                        }
                        (format!("EXECUTION DEPENDENT\n  reaches site: {}\n  returns without site: {}", entry(&reaches), entry(&exits)), Outcome::Refuted)
                    }
                    dep::Verdict::Unknown(why) => {
                        let text = format!("UNKNOWN ({why})");
                        // A local reachability query omits unresolved transfers that
                        // the dependence query must consider as possible reentries.
                        reachability_unknown = Some(why);
                        (text, Outcome::Unknown)
                    }
                };
                (format!("depends-on {}:{shown}:{input_text}: {status}", shown_block(at, at_text)), result)
            }
        };
        let open = if requires_closure { closure_issue.as_deref() } else { None };
        if let Some(reason) = open {
            if reachability == SiteReachability::Unreachable {
                reachability = SiteReachability::Undetermined;
                reachability_unknown = Some(check::Unknown::Incomplete(reason.to_owned()));
            }
            if let Some(row) = &mut data {
                row["reason"] = reason.into();
                row["proof_scope"] = "lifted_cfg_only".into();
                row["lifted_cfg_verdict"] = decision.0.into();
                for key in ["outer", "invariants", "strictly_increasing_backedge_lane"] {
                    if let Some(value) = row.get_mut(key) {
                        let local = value.take();
                        row[format!("lifted_cfg_{key}")] = local;
                    }
                }
                if matches!(query, Query::Bounds(..)) { row["projection_exact"] = false.into(); }
            }
            line = format!("UNKNOWN ({reason}); lifted CFG only: {line}");
            decision = ("unknown", "inconclusive_open_cfg");
            result = Outcome::Unknown;
        }
        append_reachability(&mut line, &mut result, reachability, options.require_reachable, reachability_unknown.as_ref(), data.as_mut());
        if options.synthesize {
            let steps = tactic_steps(&trace, open.is_some());
            if let Some(file) = &mut telemetry {
                for step in &steps { writeln!(file, "{step}").map_err(w)?; }
            }
            line += &explain_steps(&steps);
            if let Some(d) = &mut data { d["tactics"] = Value::Array(steps); }
        }
        if let (Some(rows),Some(mut row)) = (records.as_deref_mut(),data) {
            let (query,at,operand,input) = match query {
                Query::Reach(b) => ("reach",*b,None,None), Query::Bounds(b,v) => ("bounds",*b,Some(*v),None),
                Query::Assert(b,clauses) => ("assert",*b,Some(clauses[0][0].0),None), Query::DependsOn(b,v,i) => ("depends_on",*b,Some(*v),Some(*i)),
                Query::Sink(_) => unreachable!("sink already recorded"),
            };
            row["query"]=query.into(); row["block"]=at.into(); row["operand"]=json!(operand); row["input"]=json!(input);
            row["verdict"]=decision.0.into(); row["evidence_kind"]=decision.1.into(); row["detail"]=json!(line); rows.push(row);
        }
        writeln!(out, "{line}").map_err(w)?;
        outcome = outcome.max(result);
    }
    Ok(outcome)
}

// Universal bounds join every potentially reachable exit. Exactness and
// completion require every contributing projection; a witness needs just one.
struct JoinedBounds {
    outer: Option<AbsVal>,
    status: Status,
    witnesses: Vec<u64>,
    possible: Vec<BlockId>,
    calls: usize,
    projection_exact: bool,
    inductive: bool,
    stopped: Option<check::Unknown>,
}

impl Default for JoinedBounds {
    fn default() -> Self {
        Self { outer: None, status: Status::Unreachable, witnesses: Vec::new(), possible: Vec::new(),
            calls: 0, projection_exact: true, inductive: false, stopped: None }
    }
}

impl JoinedBounds {
    fn include(&mut self, at: BlockId, report: symabs::Report) -> Result<(), String> {
        self.calls += report.calls;
        self.inductive |= report.projection_origin == symabs::ProjectionOrigin::CutpointInduction;
        if report.status == Status::Unreachable {
            if self.possible.is_empty() { self.projection_exact = report.projection_exact; }
            return Ok(());
        }
        let next = report.outer.ok_or("missing bounds for a possible return")?;
        self.outer = Some(if let Some(prev) = self.outer {
            if prev.width() != next.width() { return Err("register width differs between returns".into()); }
            prev.join(next)
        } else { next });
        self.projection_exact = (self.possible.is_empty() || self.projection_exact) && report.projection_exact;
        self.possible.push(at);
        self.witnesses.extend(report.witnesses);
        let rank = |status| match status {
            Status::Unreachable => 0, Status::Complete => 1, Status::OuterOnly => 2,
            Status::Partial => 3, Status::NotProjected => 4,
        };
        if rank(report.status) > rank(self.status) { self.status = report.status; }
        if self.stopped.is_none() || matches!(report.stopped, Some(check::Unknown::Replay(_))) {
            self.stopped = report.stopped;
        }
        Ok(())
    }
}

fn query_block(scope: &Scope<'_, '_>, text: &str, names: Option<&Names>, returns: Option<&Frame>, inlined: bool) -> Result<BlockId, String> {
    if text != "return" { return resolve_block(names, scope.function().blocks.len(), text); }
    let literal = names.and_then(|n| n.blocks.get("return")).copied();
    let exits = return_blocks(scope, returns, inlined, literal)?;
    if exits.len() != 1 { return Err("ambiguous return target; select the desired bbN".to_owned()); }
    Ok(exits[0])
}

// Only single-site selectors may resolve a literal label. Aggregate return
// bounds must cover every semantic exit, regardless of block spelling.
fn return_blocks(scope: &Scope<'_, '_>, returns: Option<&Frame>, inlined: bool, literal: Option<BlockId>) -> Result<Vec<BlockId>, String> {
    let function = scope.function();
    let exits: Vec<_> = function.blocks.iter().enumerate().filter_map(|(n, b)| {
        let id = BlockId(n as u32);
        (matches!(b.term, Term::Return(_)) || returns.is_some_and(|fr| fr.machine_returns.contains_key(&id))).then_some(id)
    }).collect();
    let Some(&at) = exits.first() else {
        return literal.map(|b| vec![b]).ok_or_else(||
            "no explicit or frame-proved machine return (a machine return may need --private-stack)".to_owned());
    };
    if literal != Some(at) || exits.len() > 1 {
        for (n, b) in function.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            if matches!(b.term, Term::IndirectJump { .. }) && !returns.is_some_and(|fr| fr.machine_returns.contains_key(&id))
                && (!inlined || check::reach(scope, id)? != Verdict::Proved) {
                return Err("unclassified indirect exit; select an explicit bbN".to_owned());
            }
        }
    }
    if literal.is_some_and(|label| label != at || exits.len() > 1) {
        return Err("ambiguous return target; select the desired bbN".to_owned());
    }
    Ok(exits)
}

fn complete_reachability(
    scope: &Scope<'_, '_>, at: BlockId, required: bool, site: &mut SiteReachability,
    unknown: &mut Option<check::Unknown>, data: Option<&mut Value>,
) -> Result<(), String> {
    if required && *site == SiteReachability::Undetermined {
        let report = check::reach_site_with_options(scope, Site::Term(at), CheckOptions { require_reachable: true })?;
        *site = report.site_reachability;
        match report.verdict {
            Verdict::Witnessed(witness) => if let Some(row) = data { row["reachability_witness"] = witness_json(&witness); },
            Verdict::Unknown(why) => *unknown = Some(why),
            Verdict::Proved => {}
        }
    }
    Ok(())
}

fn append_reachability(
    line: &mut String, outcome: &mut Outcome, site: SiteReachability, required: bool,
    unknown: Option<&check::Unknown>, data: Option<&mut Value>,
) {
    use std::fmt::Write as _;
    let separator = if line.contains('\n') { "\n  " } else { "; " };
    let _ = write!(line, "{separator}site reachability: {}", site.as_str());
    let requirement = if required {
        match site {
            SiteReachability::Witnessed => { line.push_str(" (required, met)"); Some("met") }
            SiteReachability::Unreachable => {
                line.push_str(" (required, not met)");
                *outcome = (*outcome).max(Outcome::Refuted);
                Some("not_met")
            }
            SiteReachability::Undetermined => {
                line.push_str(" (required, UNKNOWN");
                if let Some(why) = unknown { let _ = write!(line, ": {why}"); }
                line.push(')');
                *outcome = Outcome::Unknown;
                Some("undetermined")
            }
        }
    } else { None };
    if let Some(row) = data {
        row["site_reachability"] = site.as_str().into();
        if let Some(requirement) = requirement { row["reachability_requirement"] = requirement.into(); }
        if let Some(why) = unknown { row["reachability_reason"] = why.to_string().into(); }
    }
}

pub(super) fn pc_site(provenance: &Provenance, facts: &ir_analysis::value::ValueAnalysis,
    selector: GuestSite) -> Result<(BlockId, Site), String> {
    let pc = selector.code().address().pc;
    let mut matching = BTreeMap::new();
    for (&site, bundle) in provenance {
        if !bundle.iter().any(|source| selector.matches(source.address)) { continue; }
        let at = match site { Site::Inst(at, _) | Site::Term(at) => at };
        // Site orders instructions before terminators; keep the earliest within a block.
        matching.entry(at).or_insert(site);
    }
    if matching.is_empty() { return Err(format!("no retained L1 site has PC {pc:#x}")); }
    // One instruction may lift to several blocks (guards and the continuing arm).
    // Its earliest retained dominating site is the boundary, not the last micro-op.
    matching.iter().find(|&(at, _)| matching.keys().all(|other| facts.dominates(at.0 as usize, other.0 as usize)))
        .map(|(&at, &site)| (at, site))
        .ok_or_else(|| format!("PC {pc:#x} has multiple block sites; select a bbN"))
}

pub(super) fn check_alignment(scope: &Scope<'_, '_>, blocks: impl IntoIterator<Item = BlockId>) -> Result<(), String> {
    check_alignment_at(scope, blocks.into_iter().map(Site::Term))
}

/// Check the pre-effect prefix at each site and full predecessor blocks,
/// including prior visits to the selected block through a backedge.
pub(super) fn check_alignment_at(scope: &Scope<'_, '_>, sites: impl IntoIterator<Item = Site>) -> Result<(), String> {
    let f = scope.function();
    let mut preds = vec![Vec::new(); f.blocks.len()];
    for (n, b) in f.blocks.iter().enumerate() {
        for edge in b.term.edges() { preds[edge.block.0 as usize].push(BlockId(n as u32)); }
    }
    let mut seen = vec![None; f.blocks.len()];
    let mut pending: Vec<_> = sites.into_iter().collect();
    while let Some(site) = pending.pop() {
        let (at, stop) = match site {
            Site::Inst(at, i) => (at, i),
            Site::Term(at) => (at, f.blocks[at.0 as usize].insts.len()),
        };
        let n = at.0 as usize;
        if seen[n].is_some_and(|end| end >= stop) { continue; }
        let previous = seen[n].replace(stop);
        for inst in &f.blocks[n].insts[previous.unwrap_or(0)..stop] {
            if let Op::ReadMem(access) = inst.op && access.align > 1 {
                let mask = u64::from(access.align - 1);
                if !scope.facts().operand(at, &inst.args[0]).and_then(|v| v.known_bits()).is_some_and(|(z, _)| z & mask == mask) {
                    return Err(format!("load alignment at bb{n} is not proved; check the lossless body without --assume-aligned-loads"));
                }
            }
        }
        if previous.is_none() { pending.extend(preds[n].iter().copied().map(Site::Term)); }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn report_sinks(
    out: &mut impl Write,
    scope: &Scope<'_, '_>,
    (selector, text): (sink::Selector, &str),
    trampolines: &BTreeMap<BlockId, (RegId, String)>,
    arch: Option<&dyn Lifter>,
    returns: Option<&Frame>,
    (aligned, required): (bool, bool),
    open: Option<&str>,
    mut records: Option<&mut Vec<Value>>,
) -> Result<Outcome, String> {
    let w = |e: std::io::Error| e.to_string();
    // A strict machine return needs no private-stack assumption. Saved-link
    // returns must satisfy the frame contract selected for this same function.
    let reports = sink::analyze(scope, selector, trampolines, |at| returns.is_some_and(|fr| fr.machine_returns.contains_key(&at)))?;
    if aligned {
        check_alignment(scope, reports.iter().map(|r| match r.site { Site::Inst(b, _) | Site::Term(b) => b }))?;
    }
    writeln!(out, "sink {text}: {} sites; per site, the backward slice of the site and its reported operands / all ops", reports.len()).map_err(w)?;
    if reports.is_empty() && matches!(selector, sink::Selector::Trap | sink::Selector::Device | sink::Selector::Indirect) {
        let calls = scope.function().blocks.iter().filter(|block| destination(&block.term).is_some()).count();
        if calls != 0 {
            writeln!(out, "  0 local sites; {calls} un-inlined calls — use --inline-depth or inspect callees for transitive effects").map_err(w)?;
        }
    }
    if selector == sink::Selector::Trap {
        writeln!(out, "  sites are explicit trap and trap_exit operations; floating-point exception traps are not enumerated").map_err(w)?;
    }
    let mut outcome = Outcome::Holds;
    for report in reports {
        let site = match report.site {
            Site::Inst(block, index) => format!("bb{}[{index}]", block.0),
            Site::Term(block) => format!("bb{} terminator", block.0),
        };
        let size = report.slice_ops.map_or_else(
            || format!("slice size unavailable / {} ops", report.total_ops),
            |count| format!("{count} / {} ops", report.total_ops),
        );
        write!(out, "  {site} {} ({size}): ", report.kind).map_err(w)?;
        let mut row = records.as_ref().map(|_| json!({"site":site, "kind":report.kind}));
        let scoped = open.filter(|_| match &report.result {
            sink::Verdict::Unreachable => true,
            sink::Verdict::Reachable { operands, .. } => !operands.is_empty(),
            sink::Verdict::Unknown(_) => false,
        });
        if let Some(reason) = scoped {
            outcome = Outcome::Unknown;
            if let Some(d) = &mut row {
                d["proof_scope"] = "lifted_cfg_only".into();
                d["reason"] = reason.into();
            }
        }
        let reachability = match &report.result {
            sink::Verdict::Reachable { witness, .. } => {
                if let Some(d) = &mut row { d["reachability_witness"] = witness_json(witness); }
                SiteReachability::Witnessed
            }
            sink::Verdict::Unreachable if scoped.is_some() => SiteReachability::Undetermined,
            sink::Verdict::Unreachable => SiteReachability::Unreachable,
            sink::Verdict::Unknown(_) => SiteReachability::Undetermined,
        };
        let mut suffix = String::new();
        let reason = if let sink::Verdict::Unknown(why) = &report.result { Some(why) } else { None };
        append_reachability(&mut suffix, &mut outcome, reachability, required, reason, row.as_mut());
        if let (Some(rows), Some(row)) = (records.as_deref_mut(), row) { rows.push(row); }
        match report.result {
            sink::Verdict::Reachable { witness, operands } => {
                writeln!(out, "REACHABLE; witness {}{suffix}", witness_entry(&witness, arch)).map_err(w)?;
                if let Some(reason) = scoped {
                    writeln!(out, "    operand bounds UNKNOWN ({reason}); lifted CFG only:").map_err(w)?;
                }
                for (label, values) in operands {
                    let values = match values {
                        sink::Values::Constants(values) => format!("{{{}}}", values.iter().map(hex).collect::<Vec<_>>().join(", ")),
                        sink::Values::Unsigned { min, max } => format!("unsigned [{} .. {}]", hex(&min), hex(&max)),
                        sink::Values::Unknown(why) => {
                            outcome = Outcome::Unknown;
                            format!("UNKNOWN ({why})")
                        }
                    };
                    writeln!(out, "    {label}: {values}").map_err(w)?;
                }
            }
            sink::Verdict::Unreachable => {
                if let Some(reason) = scoped {
                    writeln!(out, "UNKNOWN ({reason}); unreachable only in the lifted CFG{suffix}").map_err(w)?;
                } else {
                    writeln!(out, "UNREACHABLE (proved){suffix}").map_err(w)?;
                    outcome = outcome.max(Outcome::Refuted);
                }
            }
            sink::Verdict::Unknown(why) => {
                writeln!(out, "UNKNOWN ({why}){suffix}").map_err(w)?;
                outcome = Outcome::Unknown;
            }
        }
    }
    Ok(outcome)
}

pub(super) const SEED_PROVENANCE: &str = "smt-replayed-witness";

/// Same-directory hard links publish a complete file without replacing an
/// existing destination. Never remove the destination, even on an I/O error.
fn publish_seed(path: &Path, payload: &Value) -> Result<(), String> {
    let mut name = path.file_name().ok_or("seed output needs a filename")?.to_owned();
    name.push(format!(".{}.tmp", std::process::id()));
    let tmp = path.with_file_name(name);
    let mut file = std::fs::File::create_new(&tmp).map_err(|e| format!("{}: {e}", tmp.display()))?;
    let result = (|| -> std::io::Result<()> {
        let mut writer = std::io::BufWriter::new(&mut file);
        writeln!(writer, "{payload}")?;
        writer.flush()?;
        drop(writer);
        file.sync_all()?;
        drop(file);
        std::fs::hard_link(&tmp, path)
    })();
    let cleanup = std::fs::remove_file(&tmp);
    result.and(cleanup).map_err(|e| format!("{}: {e}", path.display()))
}

fn reach_seed(options: &Options<'_>, subject: &Subject<'_, '_>, target: &str, w: &Witness) -> Result<Value, String> {
    let entry = subject.entry.ok_or("seed requires a guest entry")?;
    let digest = subject.image_sha1.as_deref().ok_or("seed requires a bound image")?;
    let arch = options.source.arch().ok_or("seed requires a guest architecture")?;
    let abi = options.source.abi().ok_or("seed requires a guest ABI")?;
    let isa = match options.source {
        Source::Real { .. } | Source::Bound { image: Image::Real { .. }, .. } => "gba",
        Source::N64 { .. } | Source::Bound { image: Image::N64 { .. }, .. } => "mips",
        Source::Executable { .. } | Source::Bound { image: Image::Elf(_) | Image::Pe(_), .. } => "x86",
        Source::Ir(_) => return Err("seed requires a guest image".into()),
    };
    if subject.uses_receipts() || !w.params.is_empty() || options.inline_depth > 2 {
        return Err("seed requires a replayable guest prefix without summary projections or SSA parameters and inline depth <= 2".into());
    }
    let mut registers = BTreeMap::new();
    for (&id, value) in &w.registers {
        let desc = arch.register(id).ok_or_else(|| format!("unknown seed register {}", id.0))?;
        if desc.width != value.width() || registers.insert(desc.name, hex(value)).is_some() {
            return Err("incompatible seed register".into());
        }
    }
    let inputs = w.inputs.iter().map(|r| json!({"block":r.site.0.0,"inst":r.site.1,"source":r.source,
        "width":r.value.width(),"value":hex(&r.value)})).collect::<Vec<_>>();
    let pc = entry.pc | u64::from(isa == "gba" && entry.context == THUMB);
    Ok(json!({"seed_version":1,"provenance":SEED_PROVENANCE,"replayed":true,
        "entry":format!("{pc:#x}"),"image_sha1":digest,"image_base":format!("{:#x}",
            if matches!(subject.placement,ir_index::ImagePlacement::Cartridge { .. }) { 0 } else { subject.placement.load_base() }),
        "isa":isa,"abi":abi.name,"target":target,"registers":registers,"memory":w.memory,"inputs":inputs,
        "private_stack":subject.prepared.frame().is_some(),"ram":options.ordinary_ram,
        "aligned":options.source.aligned(),"inline_depth":options.inline_depth,
        "mxcsr":matches!(options.source,Source::Executable{assume_default_mxcsr:true,..} | Source::Bound{mxcsr:true,..})}))
}

pub(super) fn replay_seed(subject: &Subject<'_, '_>, abi: &arch_common::Abi<'_>, target: &str,
    witness: &Witness, max_steps: usize) -> Result<(), String> {
    let site = if target.starts_with("0x") {
        pc_site(&subject.provenance, subject.prepared.facts(), guest_site(abi, target)?)?.1
    } else {
        Site::Term(subject.resolve_query_block(target, abi)?)
    };
    let limits = Limits { max_blocks: max_steps, ..Limits::default() };
    Scope::new(&subject.prepared, limits).with_replay_steps(max_steps).replay_reach(site, witness)
}

pub(super) fn witness_json(w: &Witness) -> Value {
    json!({"parameters":w.params.iter().map(hex).collect::<Vec<_>>(),
        "registers":w.registers.iter().map(|(r,b)| (r.0,hex(b))).collect::<Vec<_>>(),
        "memory":w.memory,"values":w.values.iter().map(hex).collect::<Vec<_>>(),
        "input_replies":w.inputs.iter().map(|r|json!({"block":r.site.0.0,"inst":r.site.1,"source":r.source,"value":hex(&r.value)})).collect::<Vec<_>>()})
}

fn witness_entry(witness: &Witness, arch: Option<&dyn Lifter>) -> String {
    let params: Vec<String> = witness.params.iter().map(hex).collect();
    let registers: Vec<String> = witness.registers.iter().map(|(r, v)| match arch.and_then(|isa| isa.register(*r)) {
        Some(desc) => format!("{}={}", desc.name, hex(v)),
        None => format!("reg{}={}", r.0, hex(v)),
    }).collect();
    let mut parts = Vec::new();
    if !params.is_empty() {
        parts.push(format!("params [{}]", params.join(", ")));
    }
    if !registers.is_empty() {
        parts.push(format!("entry registers {}", registers.join(" ")));
    }
    if !witness.memory.is_empty() {
        let bytes = witness.memory.iter().map(|(address, byte)| format!("{address:#x}={byte:#04x}")).collect::<Vec<_>>();
        parts.push(format!("entry memory {}", bytes.join(" ")));
    }
    // Replay completes the projection's free entry values with zeros.
    let state = if parts.is_empty() { "(entry state the projection leaves free, replayed as zero)".to_owned() } else { parts.join(", ") };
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
pub(super) fn hex(value: &Bits) -> String {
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

type Parsed<'a> = (Options<'a>, Vec<(&'a str, &'a str)>);

fn parse<T: AsRef<str>>(args: &[T]) -> Result<Option<Parsed<'_>>, String> {
    if args.is_empty() || matches!(args, [only] if matches!(only.as_ref(), "--help" | "-h")) {
        return Ok(None);
    }
    let mut args = args.iter().map(AsRef::as_ref).peekable();
    let (mut ir, mut real, mut symbol, mut dir) = (None, false, None, None);
    let mut real_dir = None;
    let (mut caller_index,mut use_ranges) = (None,false);
    let (mut executable, mut base) = (None, None);
    let mut assume_default_mxcsr = false;
    let (mut emit_ir, mut private_stack, mut inline_depth, mut summaries) = (false, false, 0, None);
    let mut ordinary_ram = false;
    let (mut synthesize, mut telemetry) = (false, None);
    let mut require_reachable = false;
    let mut replay_steps = None;
    let mut seed = None;
    let (mut rom, mut entry, mut project, mut aligned, mut json) = (None, None, None, false, false);
    let mut queries = Vec::new();
    let mut limits = Limits::default();
    while let Some(flag) = args.next() {
        let mut value = || args.next().filter(|v| !v.starts_with("--") && !v.is_empty()).ok_or_else(|| format!("{flag} requires a value"));
        match flag {
            "--ir" => ir = Some(Path::new(value()?)),
            "--index" => {
                if caller_index.replace(Path::new(value()?)).is_some() { return Err("repeated --index".into()); }
            }
            "--use-caller-ranges" => {
                if std::mem::replace(&mut use_ranges,true) { return Err("repeated --use-caller-ranges".into()); }
            }
            "--real" => {
                if real { return Err("repeated --real".into()); }
                real = true;
                real_dir = args.next_if(|arg| !arg.starts_with("--") && !arg.is_empty()).map(PathBuf::from);
            }
            "--n64" => {
                if rom.replace(Path::new(value().map_err(|_| crate::image_bytes::N64_PATH)?)).is_some() {
                    return Err("repeated --n64".into());
                }
            }
            "--elf" | "--pe" => {
                let kind = if flag == "--elf" { Kind::Elf } else { Kind::Pe };
                if executable.replace((kind, Path::new(value()?))).is_some() {
                    return Err("select only one executable with --elf or --pe".into());
                }
            }
            "--assume-default-mxcsr" => assume_default_mxcsr = true,
            "--base" => {
                let raw = value()?;
                base = Some(u64::from_str_radix(raw.strip_prefix("0x").unwrap_or(raw), 16).map_err(|_| format!("bad load base {raw:?}"))?);
            }
            "--rom" => return Err(crate::image_bytes::N64_PATH.into()),
            "--entry" => entry = Some(value()?),
            "--project" => project = Some(Path::new(value()?)),
            "--assume-aligned-loads" => aligned = true,
            "--format" => json = match value()? { "json" => true, "text" => false, _ => return Err("--format requires json or text".into()) },
            "--symbol" => symbol = Some(value()?),
            "--checkout" => {
                if dir.replace(PathBuf::from(value()?)).is_some() { return Err("repeated --checkout".into()); }
            }
            "--private-stack" => private_stack = true,
            "--ram" => ordinary_ram = true,
            "--inline-depth" => {
                inline_depth = usize::try_from(number(value()?, flag)?).map_err(|_| format!("{flag} does not fit the host size"))?;
            }
            "--callee-summary" => summaries = Some(Path::new(value()?)),
            "--emit-ir" => emit_ir = true,
            "--emit-seed" => {
                if seed.replace(SeedOutput::File(Path::new(value()?))).is_some() { return Err("repeated --emit-seed".into()); }
            }
            "--require-reachable" => require_reachable = true,
            "--max-steps" => replay_steps = Some(size(value()?, flag)?),
            "--synthesize" => synthesize = true,
            "--tactic-telemetry" => {
                if telemetry.replace(Path::new(value()?)).is_some() { return Err("repeated --tactic-telemetry".into()); }
            }
            "--reach" | "--bounds" | "--assert" | "--sink" | "--depends-on" => queries.push((flag, value()?)),
            "--max-blocks" => limits.max_blocks = size(value()?, flag)?,
            "--max-ops" => limits.max_ops = size(value()?, flag)?,
            "--max-gates" => limits.max_gates = size(value()?, flag)?,
            "--max-calls" => limits.max_calls = size(value()?, flag)?,
            "--max-ticks" => limits.max_ticks = positive(value()?, flag)?,
            "--max-table-bytes" => limits.max_table_cells = size(value()?, flag)?,
            _ => return Err(format!("unknown option {flag:?}; try custom-ir help check")),
        }
    }
    if caller_index.is_some() && !use_ranges {
        return Err("--index requires --use-caller-ranges (image-backed --reach or --bounds only)".into());
    }
    if use_ranges && (caller_index.is_none() || ir.is_some() || !(real || rom.is_some() || executable.is_some())
        || queries.is_empty() || queries.iter().any(|(q, _)| !matches!(*q, "--reach" | "--bounds"))) {
        return Err("--use-caller-ranges requires --index INDEX and image-backed --reach or --bounds".into());
    }
    if let Some(path) = real_dir {
        if dir.as_ref().is_some_and(|checkout| *checkout != path) {
            return Err("conflicting image directories for --real DIR and --checkout DIR".into());
        }
        dir = Some(path);
    }
    if assume_default_mxcsr && executable.is_none() {
        return Err("--assume-default-mxcsr requires --elf or --pe".into());
    }
    if base.is_some() && executable.is_none() {
        return Err("--base places an --elf or --pe executable".into());
    }
    let source = if let Some(rom) = rom {
        if ir.is_some() || real || symbol.is_some() || dir.is_some() || summaries.is_some() || inline_depth != 0 || executable.is_some() {
            return Err("--n64 cannot combine GBA, ELF, PE or IR options".into());
        }
        Source::N64 { rom, entry: crate::n64::address(entry.ok_or("--n64 needs --entry")?)?, project, aligned }
    } else if let Some((kind, path)) = executable {
        if ir.is_some() || real || dir.is_some() || summaries.is_some() || inline_depth != 0 || project.is_some() || aligned {
            return Err(format!("{} cannot combine GBA, N64 or IR options, --callee-summary or --inline-depth", kind.option()));
        }
        let root = match (symbol, entry) {
            (Some(symbol), None) => ElfRoot::Symbol(symbol),
            (None, Some(s)) => ElfRoot::Entry(entry_site(kind.target().abi(), s)?),
            _ => return Err(format!("{} requires one --symbol NAME or --entry ADDR", kind.option())),
        };
        Source::Executable { kind, path, root, base, assume_default_mxcsr }
    } else {
        if ir.is_some() && project.is_some() { return Err("--project cannot be combined with --ir".into()); }
        if aligned { return Err("--assume-aligned-loads needs --n64".into()); }
        if entry.is_some() && (!real || symbol.is_some()) { return Err("choose one --symbol or --entry with --real".into()); }
        match (ir, real, symbol) {
        (Some(path), false, None) => {
            if summaries.is_some() {
                return Err("--callee-summary requires --real".into());
            }
            if dir.is_some() || private_stack || inline_depth != 0 {
                return Err("--checkout, --private-stack and --inline-depth require --real".into());
            }
            Source::Ir(Some(path))
        }
        (None, true, Some(symbol)) => Source::Real { checkout: dir, root: ElfRoot::Symbol(symbol), project },
        (None, true, None) => {
            let s = entry.ok_or("--real requires --symbol NAME or --entry ADDR")?;
            Source::Real { checkout:dir,root:ElfRoot::Entry(entry_site(&AAPCS, s)?), project }
        }
        _ => return Err("choose one input: --ir FILE, or --real --symbol NAME".into()),
        }
    };
    if summaries.is_some() && inline_depth != 0 {
        return Err("choose --callee-summary or --inline-depth, not both".into());
    }
    if matches!(source, Source::Real { project: Some(_), .. }) {
        if summaries.is_some() || inline_depth != 0 {
            return Err("choose --project, --callee-summary or --inline-depth, not a combination".into());
        }
        private_stack = true;
    }
    if seed.is_some() && (project.is_some() || summaries.is_some()) {
        return Err("--emit-seed requires an unmodified image without --project or --callee-summary".into());
    }
    if seed.is_some() && (!matches!(queries.as_slice(), [("--reach", _)]) || matches!(source, Source::Ir(_))) {
        return Err("--emit-seed requires exactly one image-backed --reach query".into());
    }
    if queries.is_empty() && !emit_ir {
        return Err("no query: use --reach, --bounds, --assert, --sink or --depends-on (or --emit-ir)".into());
    }
    if telemetry.is_some() && !synthesize { return Err("--tactic-telemetry requires --synthesize".into()); }
    let replay_steps = Some(replay_steps.unwrap_or(DEFAULT_REPLAY_STEPS));
    Ok(Some((Options { caller_index: caller_index.map(CallerSource::Archive), source, queries: Vec::new(), limits, budget: None, replay_steps, emit_ir, seed, require_reachable,
        json, private_stack, ordinary_ram, inline_depth, summaries, synthesize, telemetry }, queries)))
}

fn parse_query<'a>(flag: &str, text: &'a str) -> Result<Query<'a>, String> {
    Ok(match flag {
        "--reach" => Query::Reach(text),
        "--bounds" => { let (at, operand) = site(text)?; Query::Bounds(at, operand) }
        "--assert" => { let (at, formula) = site(text)?; return assertion(at, formula); }
        "--sink" => Query::Sink(text),
        "--depends-on" => {
            let (at, rest) = site(text)?;
            let (output, input) = rest.split_once(':').ok_or("expected BLOCK:%VALUE:INPUT")?;
            Query::DependsOn(at, output, input)
        }
        _ => return Err(format!("unknown check query {flag:?}")),
    })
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
        (_, Some(id)) => Ok(id),
        (Some(id), None) if (id.0 as usize) < blocks => Ok(id),
        (Some(id), None) => Err(format!("block {} does not exist", id.0)),
        (None, None) if let Some(digits) = digits => Err(format!("block {digits} does not exist")),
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

fn register_digits(text: &str) -> Option<&str> {
    text.strip_prefix("reg").filter(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()))
}

/// A register as a query names it: `regN`, or with `--real` a GBA name (`r0`..`r12`,
/// `sp`, `lr`, `pc`, `n`, `z`, `c`, `v`, `t`).
pub(super) fn register(text: &str, arch: Option<&dyn Lifter>) -> Result<RegId, String> {
    if let Some(digits) = register_digits(text) {
        let id = digits.parse().map(RegId).map_err(|_| format!("register number {text:?} is out of range"))?;
        if arch.is_some_and(|isa| isa.register(id).is_none()) {
            return Err(format!("unknown register {text:?} for this architecture"));
        }
        return Ok(id);
    }
    let named = |lifter: &dyn Lifter| (0..=u16::MAX).filter_map(|id| lifter.register(RegId(id))).find(|r| r.name == text).map(|r| r.id);
    match arch {
        Some(lifter) => named(lifter).ok_or_else(|| format!("unknown register {text:?} for this architecture; expected regN or an ABI name")),
        None if named(&Gba).is_some() => Err(format!("register name {text:?} needs --real (with --ir write regN)")),
        None => Err(format!("unknown register {text:?}: expected regN")),
    }
}

pub(super) fn register_name(arch: Option<&dyn Lifter>, reg: RegId) -> Cow<'static, str> {
    arch.and_then(|isa| isa.register(reg)).map_or_else(|| Cow::Owned(format!("reg{}", reg.0)), |r| Cow::Borrowed(r.name))
}

/// A query operand at the terminator of `at`, with how it is shown: a value `%N` or
/// `%name`, or what a register holds there ([`check::register_at_terminator`]: a value,
/// or the constant its last write stored).
pub(super) fn resolve_operand(names: Option<&Names>, arch: Option<&dyn Lifter>, f: &Function, at: BlockId, text: &str) -> Result<(Operand, String), String> {
    let text = text.trim();
    if arch.is_none() && register_digits(text).is_none()
        && let Some(slot) = names.and_then(|names| crate::standalone::parameter(f, names, text))
    {
        let value = f.params[slot].id;
        return Ok((Operand::Value(value), shown_value(value, text)));
    }
    if text.starts_with('%') {
        let value = resolve_value(names, text)?;
        return Ok((Operand::Value(value), shown_value(value, text)));
    }
    let reg = register(text, arch)?;
    let name = arch.and_then(|isa| isa.register(reg)).map(|r| r.name);
    let operand = check::register_at_terminator_named(f, at, reg, name).map_err(|error| format!("{text}: {error}"))?;
    let shown = match &operand {
        Operand::Value(value) => format!("%{} ({text})", value.0),
        Operand::Imm(bits) => format!("{} ({text})", hex(bits)),
    };
    Ok((operand, shown))
}

/// Printed IR with each register access annotated by its GBA name (`//` comments).
fn with_register_names(text: &str, arch: &dyn Lifter) -> String {
    let mut out = String::with_capacity(text.len() + text.len() / 4);
    for line in text.lines() {
        out.push_str(line);
        let name = ["read_reg[", "write_reg["].iter()
            .find_map(|op| line.find(op).map(|at| &line[at + op.len()..]))
            .and_then(|rest| rest.split(|c: char| !c.is_ascii_digit()).next())
            .and_then(|digits| digits.parse().ok())
            .and_then(|id| arch.register(RegId(id)));
        if let Some(reg) = name {
            out.push_str("  // ");
            out.push_str(reg.name);
        }
        out.push('\n');
    }
    out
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

fn dependence_input(names: Option<&Names>, source: &Source<'_>, f: &Function, text: &str) -> Result<dep::Input, String> {
    let arch = source.arch();
    if let Some(memory) = text.strip_prefix("mem:") {
        let (address, bytes) = memory.split_once(':').ok_or("expected mem:ADDR:BYTES")?;
        let address = number(address, "memory address")?;
        let bytes = u8::try_from(positive(bytes, "memory byte count")?).map_err(|_| "memory byte count is out of range")?;
        let address = match source.abi() {
            Some(abi) => GuestDataAddr::span(abi, address, bytes.into())?.get(),
            None => address,
        };
        return Ok(dep::Input::Memory { address, bytes });
    }
    let (name, bits) = if let Some((name, range)) = text.split_once('[') {
        let (lo, count) = range.strip_suffix(']').and_then(|range| range.split_once('+')).ok_or("expected a bit range [LO+COUNT]")?;
        let lo = u16::try_from(number(lo, "low bit")?).map_err(|_| "low bit is out of range")?;
        let count = u16::try_from(positive(count, "bit count")?).map_err(|_| "bit count is out of range")?;
        (name, Some((lo, count)))
    } else {
        (text, None)
    };
    let name = name.trim();
    if arch.is_none() && register_digits(name).is_none()
        && let Some(slot) = names.and_then(|names| crate::standalone::parameter(f, names, name))
    {
        return Ok(dep::Input::Parameter(f.params[slot].id, bits));
    }
    if name.starts_with('%') {
        Ok(dep::Input::Parameter(resolve_value(names, name)?, bits))
    } else {
        let register = register(name, arch).map_err(|error| format!("{error}; an input is a register, %parameter or mem:ADDR:BYTES"))?;
        Ok(dep::Input::Register(register, bits))
    }
}

/// `%V`, `%V OP C` or `%V OP %W`, where a value may also be a register name. A value
/// is `%` and a maximal run of name characters (or a register name), so the operator
/// starts at the first character that cannot continue it.
fn assertion<'a>(at: &'a str, text: &'a str) -> Result<Query<'a>, String> {
    let clauses = text.split("||").map(|group| group.split("&&").map(|atom| {
        let atom = atom.trim();
        let atom = atom.strip_prefix(at).and_then(|tail| tail.strip_prefix(':')).unwrap_or(atom);
        assertion_atom(atom)
    }).collect::<Result<Vec<_>,_>>()).collect::<Result<Vec<_>,_>>()?;
    Ok(Query::Assert(at, clauses))
}

pub(super) fn assertion_atom(text: &str) -> Result<AssertionAtom<'_>, String> {
    const OPS: [(&str, Cmp); 14] = [
        ("s<=", Cmp::Sle), ("s>=", Cmp::Sge), ("s<", Cmp::Slt), ("s>", Cmp::Sgt),
        ("<=u", Cmp::Ule), (">=u", Cmp::Uge), ("<u", Cmp::Ult), (">u", Cmp::Ugt),
        ("==", Cmp::Eq), ("!=", Cmp::Ne), ("<=", Cmp::Ule), (">=", Cmp::Uge), ("<", Cmp::Ult), (">", Cmp::Ugt),
    ];
    let text = text.trim();
    let (value, rest) = text.split_at(value_end(text).ok_or_else(|| format!("expected a value %N, %name or register, optionally then OP RHS, got {text:?}"))?);
    let rest = rest.trim_start();
    if rest.is_empty() {
        return Ok((value, Cmp::Ne, Operand2::Constant(BigInt::from(0))));
    }
    let Some(&(op, cmp)) = OPS.iter().find(|(op, _)| rest.strip_prefix(*op).is_some_and(|rhs| {
        !op.ends_with('u') || rhs.as_bytes().first().is_some_and(u8::is_ascii_whitespace)
    })) else {
        return Err(format!("expected an operator (== != < <= > >= <u <=u >u >=u s< s<= s> s>=) after {value}, got {rest:?}"));
    };
    let rhs = rest[op.len()..].trim();
    let rhs = match value_end(rhs) {
        Some(end) if end == rhs.len() => Operand2::Value(rhs),
        Some(_) => return Err(format!("expected a value %W after {op}, got {rhs:?}")),
        None if rhs.starts_with('%') => return Err(format!("expected a value %W after {op}, got {rhs:?}")),
        None => Operand2::Constant(integer(rhs)?),
    };
    Ok((value, cmp, rhs))
}

/// Lex an operand name; the selected architecture validates register names later.
fn value_end(text: &str) -> Option<usize> {
    if let Some(name) = text.strip_prefix('%') {
        let len = name.find(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '-'))).unwrap_or(name.len());
        return (len > 0).then_some(1 + len);
    }
    let prefix = usize::from(text.starts_with('$'));
    let name = &text[prefix..];
    let first = *name.as_bytes().first()?;
    if !(first.is_ascii_alphabetic() || first == b'_' || prefix != 0 && first.is_ascii_digit()) { return None; }
    Some(prefix + name.find(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '-'))).unwrap_or(name.len()))
}

/// A decimal or `0x` hexadecimal integer of any size, optionally signed.
pub(super) fn integer(text: &str) -> Result<BigInt, String> {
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
    fn receipt_fallback_checks_spend_the_verdicts_solver_allowance() -> Result<(), String> {
        let image = ReadOnlyImage::new(&[])?;
        let f = ir_core::text::parse("fn @guard(%p: bv1) -> () { entry:
            br_if %p, fallback, continuation
          fallback:
            ret
          continuation:
            ret
        }")?;
        let subject = Subject {
            entry: None, image_sha1: None, admission:None, placement:Default::default(),boot_mapping:None, label: "guarded projection".into(),
            prepared: PreparedFunction::new(Cow::Owned(f), &image, None, false)?,
            names: None, provenance: Provenance::new(), inlined: Vec::new(), retained: Vec::new(),
            reentry_call: None,
            redirected_calls: Vec::new(),
            windows: Vec::new(), trampolines: BTreeMap::new(), guarded_calls: None, receipts: Vec::new(),
            summarized: vec![SummaryCall { entry: Address { context: ContextId(0), pc: 0x1000 },
                line: "guarded callee".into(), callee: "guarded".into(), pc: None, guarded: true, fallbacks: vec![BlockId(1)] }],
        };
        let limits = Limits { max_calls: 1, ..Limits::default() };
        let budget = SolverBudget::new(limits.max_calls, limits.max_ticks);
        let options = Options {
            caller_index: None, source: Source::Ir(None), queries: vec![Query::Reach("bb2")],
            limits, budget: Some(&budget), replay_steps: None, emit_ir: false, require_reachable: false, json: true,
            synthesize: false, telemetry: None, seed: None,
            private_stack: false, ordinary_ram: false, inline_depth: 0, summaries: None,
        };
        let mut out = Vec::new();
        report(&mut out, &options, &subject)?;
        let result: Value = serde_json::from_slice(&out).map_err(|error| error.to_string())?;
        assert_eq!(result["solver_work"]["calls"], 1, "{result}");
        assert_eq!(result["guards"][0]["status"], "reachable", "{result}");
        assert_eq!(result["observations"][0]["verdict"], "unknown", "{result}");
        assert!(result["observations"][0]["detail"].as_str().is_some_and(|s| s.contains("call limit")), "{result}");
        Ok(())
    }

    #[test]
    fn repeated_return_selectors_charge_their_own_dead_exit_proofs() -> Result<(), String> {
        let image = ReadOnlyImage::new(&[])?;
        // Model the leftover indirect fallback after inlining an always-returning callee.
        let f = ir_core::text::parse("fn @caller(%x: bv32) -> () { entry:
            %n: bv32 = add %x, 1:bv32
            %p: bv32 = mul %x, %n
            %odd: bv1 = trunc[bv1] %p
            br_if %odd, fallback, done
          fallback:
            indirect_jump 1:bv32, %x
          done:
            ret
        }")?;
        let subject = Subject {
            entry: None, image_sha1: None, admission:None, placement:Default::default(),boot_mapping:None, label: "inlined caller".into(),
            prepared: PreparedFunction::new(Cow::Owned(f), &image, None, false)?,
            names: None, provenance: Provenance::new(), inlined: vec!["callee".into()],
            reentry_call: None,
            redirected_calls: Vec::new(),
            summarized: Vec::new(), retained: Vec::new(), windows: Vec::new(),
            trampolines: BTreeMap::new(), guarded_calls: None, receipts: Vec::new(),
        };
        for (max_calls, expected) in [(1, "unknown"), (2, "reachable")] {
            let limits = Limits { max_calls, ..Limits::default() };
            let budget = SolverBudget::new(max_calls, limits.max_ticks);
            let options = Options {
                caller_index: None, source: Source::Ir(None), queries: vec![Query::Reach("return"), Query::Reach("return")],
                limits, budget: Some(&budget), replay_steps: None, emit_ir: false, require_reachable: false, json: true,
                synthesize: false, telemetry: None, seed: None,
                private_stack: false, ordinary_ram: false, inline_depth: 1, summaries: None,
            };
            let mut out = Vec::new();
            report(&mut out, &options, &subject)?;
            let result: Value = serde_json::from_slice(&out).map_err(|error| error.to_string())?;
            assert!(result["error"].is_null(), "{result}");
            for n in 0..2 {
                let row = &result["observations"][n];
                assert_eq!(row["verdict"], expected, "{result}");
                if max_calls == 1 { assert!(row["detail"].as_str().is_some_and(|s| s.contains("call limit")), "{result}"); }
            }
            assert_eq!(result["solver_work"]["calls"], max_calls * 2, "{result}");
        }
        Ok(())
    }

    /// A caller stores a word below its SP, calls, then reads it back: the callee's
    /// private window covers that word, so erasing the call must not make it private.
    /// With SP lowered past the word before the call, the word is the caller's own.
    #[test]
    fn erasing_a_call_must_not_privatize_a_word_in_its_window() -> Result<(), String> {
        let caller = |frame: &str, call: &str| ir_core::text::parse(&format!(
            "fn @caller() -> () {{ entry:
                %sp: bv32 = read_reg[13, bv32]
                %low: bv32 = add %sp, 0xfffffff8:bv32
                write_mem[bv32, le, align=4] %low, 0:bv32
                %lowered: bv32 = add %sp, {frame}:bv32
                write_reg[13, bv32] %lowered
                {call}
            after:
                %slot: bv32 = add %sp, 0xfffffff8:bv32
                %word: bv32 = read_mem[bv32, le, align=4] %slot
                write_reg[0, bv32] %word
                write_reg[13, bv32] %sp
                ret
            }}"
        ));
        let call = "call 1:bv32, 0x08001000:bv32, after";
        let at_call = |frame: &str| -> Result<_, String> { Ok(call_stack_offsets(&caller(frame, call)?)) };
        assert_eq!(at_call("0")?, BTreeMap::from([(BlockId(0), Some(0))]));
        assert_eq!(at_call("0xfffffff0")?, BTreeMap::from([(BlockId(0), Some(-16))]));
        let erased = ir_analysis::frame::recover_with_contract(&caller("0", "jump after")?, &AAPCS, ir_analysis::frame::FrameContract::AbiPrivateLocals)?;
        let window = |w: Range<i64>| hidden_slots(&erased, std::slice::from_ref(&w));
        // An 8-byte window below SP at the call covers the word; a 4-byte one does not.
        assert_eq!(window(-8..0), [-8]);
        assert!(window(-4..0).is_empty());
        // SP 16 bytes lower at the call: the window [-24, -16) leaves the word alone.
        assert!(window(-24..-16).is_empty());
        Ok(())
    }

    /// SP offsets at calls wrap at the pointer width, and a call that reads a
    /// dominator's joined value directly sees the joined (unknown) offset.
    #[test]
    fn call_stack_offsets_wrap_and_follow_joined_values() -> Result<(), String> {
        let wrapped = ir_core::text::parse(
            "fn @wrap() -> () { entry:
                %sp: bv32 = read_reg[13, bv32]
                %a: bv32 = add %sp, 0x40000000:bv32
                %b: bv32 = add %a, 0x40000000:bv32
                %c: bv32 = add %b, 0x40000000:bv32
                %d: bv32 = add %c, 0x40000000:bv32
                write_reg[13, bv32] %d
                call 1:bv32, 0x08001000:bv32, after
            after:
                ret
            }",
        )?;
        assert_eq!(call_stack_offsets(&wrapped), BTreeMap::from([(BlockId(0), Some(0))]));
        let joined = ir_core::text::parse(
            "fn @join() -> () { entry:
                %sp: bv32 = read_reg[13, bv32]
                %x: bv32 = read_reg[0, bv32]
                %bit: bv1 = trunc[bv1] %x
                br_if %bit, short, long
            short:
                %s8: bv32 = add %sp, 0xfffffff8:bv32
                jump merge(%s8)
            merge(%saved: bv32):
                jump call
            call:
                write_reg[13, bv32] %saved
                call 1:bv32, 0x08001000:bv32, after
            after:
                ret
            long:
                jump longer
            longer:
                %s4: bv32 = add %sp, 0xfffffffc:bv32
                jump merge(%s4)
            }",
        )?;
        assert_eq!(call_stack_offsets(&joined), BTreeMap::from([(BlockId(3), None)]));
        Ok(())
    }

    /// Review regression: the expansion budget counts what `inline_call` adds for each
    /// callee machine return (a fallback block and its guard), not just the two bodies.
    #[test]
    fn the_inline_budget_bounds_the_inlined_function() -> Result<(), String> {
        let caller = ir_core::text::parse(
            "fn @caller() -> () { entry:
                call 1:bv32, 0x08001000:bv32, after
            after:
                ret
            }",
        )?;
        let callee = ir_core::text::parse(
            "fn @callee() -> () { entry:
                %lr: bv32 = read_reg[14, bv32]
                %bit: bv1 = extract[0, bv1] %lr
                br_if %bit, thumb, arm
            thumb:
                indirect_jump 1:bv32, %lr
            arm:
                indirect_jump 0:bv32, %lr
            }",
        )?;
        let back = Address { context: THUMB, pc: 0x0800_0004 };
        let inlined = inline_call(&caller, BlockId(0), &callee, CalleeReturn::Jump(back))?.function;
        let insts = inlined.blocks.iter().map(|b| b.insts.len()).sum::<usize>();
        assert_eq!(inlined_size(&caller, &callee), (inlined.blocks.len(), insts));
        Ok(())
    }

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
            assert_eq!(assertion_atom(text)?, (value, cmp, rhs), "{text}");
        }
        assert_eq!(assertion_atom(" %low ")?, ("%low", Cmp::Ne, c(0)));
        for bad in ["%4 <", "% < 1", "%4 = 1", "%4 <> 1", "%4 < --1", "%4 < -", "%4 < +-1", "%4 < 0x", "%4 < 0x+1", "%4 < 1 2",
            "%4 < 1_0", "%4 < %", "%4 < %5 + 1", "4 < 1", "%4 s 1", "%4 =< 1", "%v<=1s"]
        {
            assert!(assertion("bb0", bad).is_err(), "{bad}");
        }
        assert!(site("bb4").is_err());
        assert!(resolve_block(None, 8, "4").is_err());
        Ok(())
    }

    #[test]
    fn assertion_rhs_register_name_is_validated_by_the_isa() -> Result<(), String> {
        let (_, _, Operand2::Value(rhs)) = assertion_atom("%v<=s1")? else {
            return Err("expected a register candidate on the assertion RHS".into());
        };
        let f = ir_core::text::parse("fn @leaf() -> () { entry: ret }")?;
        for arch in [&arch_x86::X86 as &dyn Lifter, &Gba, &Vr4300] {
            let err = resolve_operand(None, Some(arch), &f, BlockId(0), rhs)
                .expect_err("accepted s1 as an ISA register name");
            assert_eq!(err, "unknown register \"s1\" for this architecture; expected regN or an ABI name");
        }
        Ok(())
    }
}
