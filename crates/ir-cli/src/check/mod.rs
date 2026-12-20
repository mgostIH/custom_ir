//! `custom-ir check`: bounded SAT/SMT queries at block terminators and sinks.
use ir_image::ImageBytes;
use arch_common::Lifter;
use arch_common::abi::AAPCS;
use arch_common::registers::gba::THUMB;
use arch_gba::Gba;
use arch_common::abi::O32;
use arch_mips::Vr4300;
use gba_image::{ExecutableRom, Images, checkout, read_images};
use ir_analysis::{
    codeptr::Trampoline,
    discover,
    extract::destination,
    frame::{Frame, FrameContract},
    project::Project,
    value::AbsVal,
    view::{CheckContract, CheckDiscovery, ExecutableMap, PreparedFunction},
};
use ir_core::{
    ast::{Bits, BlockId, ContextId, Function, Op, Operand, RegId, Term, ValueId},
    provenance::{Address, Provenance, Site},
    text::Names,
};
use ir_index::{GuestDataAddr, GuestSite, NumericAdmission, NumericRejection, overlay::PcSelector};
use ir_passes::ReadOnlyImage;
use ir_passes::inline::{CalleeReturn, inline_call, is_acyclic};
use ir_sat::{
    check::{
        self, BigInt, CheckOptions, Cmp, Rhs, Scope, SiteReachability, Verdict, Witness,
    },
    dep,
    path::{Limits, SolverBudget},
    resolve::PathSatResolver,
    sink,
    symabs::{self, Status},
};
use serde_json::{Value, json};
use std::{
    borrow::Cow,
    collections::{BTreeMap, VecDeque},
    io::Write,
    path::{Path, PathBuf},
};

use crate::image_bytes::{Image, VerifiedBoot};
use ir_image::{LoadedExecutable, ReadonlyPurpose};
use crate::inspect::executable::{self, Kind, PeDecoder};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Outcome {
    /// Every query is reachable, bounded or proved.
    Holds,
    /// Some query is unreachable or has a counterexample.
    Refuted,
    /// Some query is unknown.
    Unknown,
}

#[derive(Debug)]
pub(crate) enum AnalysisError {
    Message(String),
    Receipt(ir_sat::receipt::Refusal),
}
impl From<String> for AnalysisError {
    fn from(s: String) -> Self { Self::Message(s) }
}
impl From<&str> for AnalysisError {
    fn from(s: &str) -> Self { Self::Message(s.into()) }
}
impl From<ir_sat::receipt::Refusal> for AnalysisError {
    fn from(e: ir_sat::receipt::Refusal) -> Self { Self::Receipt(e) }
}
impl std::fmt::Display for AnalysisError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Message(s) => f.write_str(s),
            Self::Receipt(e) => write!(f, "receipt: {e}"),
        }
    }
}

/// Query execution status, independent of how the report was rendered.
pub(super) enum ReportStatus {
    Verdict(Outcome),
    QueryError(String),
}

#[derive(Clone, Copy)]
pub(crate) enum ElfRoot<'a> {
    Symbol(&'a str),
    Entry(GuestSite),
}

/// An automatic selector retains its spelling until the image-specific resolver
/// decides whether the text denotes a valid PC or an exact project name.
#[derive(Clone, Copy)]
pub(super) enum BoundRoot<'a> {
    Auto(&'a str),
    Explicit(ElfRoot<'a>),
}

impl<'a> From<&'a str> for BoundRoot<'a> {
    fn from(text: &'a str) -> Self {
        Self::Auto(text)
    }
}

impl<'a> BoundRoot<'a> {
    fn executable(self, abi: &arch_common::Abi<'_>) -> Result<ElfRoot<'a>, String> {
        match self {
            Self::Auto(text) if text.starts_with("0x") || text.starts_with("0X") => {
                guest_site(abi, text).map(ElfRoot::Entry)
            }
            Self::Auto(text) => Ok(ElfRoot::Symbol(text)),
            Self::Explicit(root) => Ok(root),
        }
    }
}

#[derive(Clone, Copy)]
enum Source<'a> {
    Ir,
    Bound { image: &'a Image, root: BoundRoot<'a>, aligned: bool, mxcsr: bool },
}

impl Source<'_> {
    fn abi(self) -> Option<&'static arch_common::Abi<'static>> {
        match self {
            Self::Ir => None,
            Self::Bound { image, .. } => Some(image.abi()),
        }
    }

    fn arch(self) -> Option<&'static dyn Lifter> {
        match self {
            Self::Ir => None,
            Self::Bound { image, .. } => match image.bytes() {
                ImageBytes::Gba { .. } => Some(&Gba),
                ImageBytes::N64(_) => Some(&Vr4300),
                ImageBytes::Elf(_) | ImageBytes::Pe(_) => Some(&arch_x86::X86),
            },
        }
    }

    fn aligned(self) -> bool {
        matches!(self, Self::Bound { aligned: true, .. })
    }

    fn mxcsr(self) -> bool {
        matches!(self, Self::Bound { mxcsr: true, .. })
    }
}

fn guest_site(abi: &arch_common::Abi<'_>, text: &str) -> Result<GuestSite, String> {
    GuestSite::resolve(abi, PcSelector::parse(text).ok_or_else(|| format!("invalid PC {text:?}"))?)
}

pub(crate) enum CallerSource<'a> {
    Archive(&'a Path),
    Bound(&'a ir_index::Index),
}

struct Options<'a> {
    caller_index: Option<CallerSource<'a>>,
    source: Source<'a>,
    queries: &'a [CheckQuery<'a>],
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
    summary_requested: bool,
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
    pub(crate) retained: Vec<KeptCall>,
    pub(crate) calls: Option<ir_sat::receipt::PathPlan>,
}

impl Subject<'_, '_> {
    fn uses_receipts(&self) -> bool {
        self.calls.as_ref().is_some_and(|p| p.sites().next().is_some())
    }

    pub(super) fn resolve_query_block(&self, text: &str, abi: &arch_common::Abi<'_>) -> Result<BlockId, String> {
        let function = self.prepared.function();
        if text.starts_with("0x") {
            return pc_site(&self.provenance, self.prepared.facts(), guest_site(abi, text)?).map(|(block, _)| block);
        }
        let frame = if text == "return" && self.prepared.frame().is_none() {
            Some(ir_analysis::frame::recover_with_contract(function, abi, FrameContract::StrictFlatMemory)?)
        } else {
            None
        };
        let scope = Scope::new(&self.prepared, Limits::default());
        query_block(
            &scope,
            text,
            self.names.as_ref(),
            self.prepared.frame().or(frame.as_ref()),
            !self.inlined.is_empty(),
        )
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
        if let Some(source) = self.source {
            write!(out, " at {:#x}/ctx{}", source.pc, source.context.0)?;
        } else if let Some(block) = self.block {
            write!(out, " at bb{}", block.0)?;
        }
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
        if let Some(pc) = self.pc {
            write!(f, " at {:#010x}", pc.1)?;
        }
        write!(f, " kept: {}", self.reason)
    }
}

pub(crate) struct Memory<'a, 'i> {
    pub(crate) readonly: &'a ReadOnlyImage<'i>,
    pub(crate) private_stack: bool,
    pub(crate) ordinary_ram: bool,
}

/// Immutable resources already opened and validated by the CLI or MCP server.
pub(super) struct BoundImage<'a, 'elf> {
    pub image: &'a Image,
    pub cartridge: Option<&'a ExecutableRom<'elf, 'a>>,
    pub readonly: Option<&'a ReadOnlyImage<'a>>,
    pub receipts: Option<&'a receipts::Session<'a>>,
    pub project_data: Option<&'a Project>,
}

mod assertion;
mod bounds;
mod cartridge;
mod cfg;
mod cli;
mod dependency;
mod executable_view;
mod lift;
mod parse;
mod premise;
mod reach;
mod receipts;
mod render;
mod request;
mod seed;
mod sinks;
mod solve;
#[cfg(test)]
mod tests;

pub(crate) use cfg::{check_alignment_at, open_transfer, open_transfer_except, pc_site};
pub use cli::{USAGE, run_to};
pub(crate) use lift::check_inline;
pub(crate) use parse::{Operand2, assertion_atom, integer, register, register_name, resolve_operand};
pub(crate) use receipts::{Session, binding_report, binding_rows};
pub(crate) use render::{
    explain_steps, hex, tactic_steps, witness_json, write_analysis_error, write_error, write_text_error,
};
pub(crate) use request::{
    BoundOptions, CheckConfig, CheckKind, CheckMode, CheckQuery, CheckRequest, DEFAULT_REPLAY_STEPS, MAX_INLINE_DEPTH,
    ProofPolicy, SeedOutput, ValidatedImageCheck, ValidatedInlineCheck, validate_limits,
};
pub(crate) use seed::{SEED_PROVENANCE, replay_seed};
pub(crate) use solve::entry_domains;

use cfg::{check_alignment, query_block, return_blocks};
use parse::dependence_input;
use premise::caller_premise;
use render::{bounds as render_bounds, literal, shown_block, witness_entry, write_subject};
use seed::{publish_seed, reach_seed};
use sinks::report_sinks;
use solve::complete_reachability;
