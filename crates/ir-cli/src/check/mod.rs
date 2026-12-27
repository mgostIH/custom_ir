//! CLI input, resource selection and rendering for workbench checks.
use crate::{
    image_bytes::Image,
    inspect::executable::{self, Kind},
};
use arch_common::{
    Lifter,
    abi::{AAPCS, O32},
    registers::gba::THUMB,
};
use arch_gba::Gba;
use arch_mips::Vr4300;
use gba_image::{ExecutableRom, Images, checkout, read_images};
use ir_analysis::project::Project;
use ir_core::{
    ast::{BlockId, Function, RegId},
    provenance::{Address, Site},
    text::Names,
};
use ir_image::ImageBytes;
use ir_index::{GuestSite, NumericAdmission, NumericRejection, overlay::PcSelector};
use ir_passes::ReadOnlyImage;
use ir_sat::{
    check::{Scope, Witness},
    path::{Limits, SolverBudget},
};
pub use ir_workbench::claim::Outcome;
use ir_workbench::claim::{
    self, Decision, IrSubject, MachineMemory, MachinePreparation, MachineSubject, QueryBatch, QueryLimits, Subject,
    parse,
};
pub(crate) use ir_workbench::claim::{
    CheckKind, CheckQuery, PreparationError as AnalysisError, explain_steps, hex, pc_site, witness_json,
};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    io::Write,
    path::{Path, PathBuf},
};

/// Query execution status, independent of how the report was rendered.
pub(super) enum ReportStatus {
    Verdict(Outcome, Option<claim::PropertySummary>),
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
    Bound {
        image: &'a Image,
        root: BoundRoot<'a>,
        aligned: bool,
        mxcsr: bool,
    },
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
    GuestSite::resolve(
        abi,
        PcSelector::parse(text).ok_or_else(|| format!("invalid PC {text:?}"))?,
    )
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
/// Immutable resources already opened and validated by the CLI or MCP server.
pub(super) struct BoundImage<'a, 'elf> {
    pub image: &'a Image,
    pub cartridge: Option<&'a ExecutableRom<'elf, 'a>>,
    pub receipts: Option<&'a receipts::Session<'a>>,
    pub project_data: Option<&'a Project>,
}

mod cli;
mod isa;
mod lift;
mod premise;
mod receipts;
mod render;
mod request;
mod seed;
mod solve;
#[cfg(test)]
mod tests;

pub use cli::{USAGE, run_to};
pub(crate) use isa::write_text as write_isa_text;
pub(crate) use lift::check_inline;
pub(crate) use parse::{Operand2, assertion_atom, integer, register, register_name};
use premise::caller_premise;
pub(crate) use receipts::{Session, binding_report, binding_rows};
use render::write_subject;
pub(crate) use render::{write_analysis_error, write_error, write_text_error};
pub(crate) use request::{
    BoundOptions, CheckConfig, CheckMode, CheckRequest, DEFAULT_REPLAY_STEPS, MAX_INLINE_DEPTH, ProofPolicy,
    SeedOutput, ValidatedImageCheck, ValidatedInlineCheck, validate_limits,
};
pub(crate) use seed::{SEED_PROVENANCE, publish_seed, replay_seed};
use seed::reach_seed;
