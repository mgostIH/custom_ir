//! Structured presentation of the supplied L1 view. Edits never modify L1.
mod ast;
mod calls;
mod cfg;
mod display_types;
mod edit;
mod facts;
mod immutable;
mod json;
mod lower;
mod mechanics;
mod plan;
mod predicate;
mod presentation;
mod proof;
mod provenance;
pub mod schedule;
mod status;
mod render;
mod verify;
#[cfg(test)]
mod tests;

pub use ast::{
    BoundaryEdge, DecompEdge, DecompExpr, DecompFunc, DecompNode, DecompRequest, DecompSource,
    DecompSubject, ExprId, ExprKind, NodeId, NodeKind, OmittedRegion, ParallelBind, TransferKind, Zoom,
};
pub use edit::{EditError, ProofAnnotation};
pub use presentation::{DisplayHint, Invalidation, Refresh};
pub use proof::{BranchArm, BranchWitness, ProofRun, ProofStatus};
pub use lower::{decompile, decompile_report};
pub use plan::{ElisionReason, PlanDisposition, SummaryKind};
pub use provenance::{NodeOrigins, ProvenanceMap};
pub use schedule::DisplayProgram;
pub use verify::DecompVerifier;

pub use json::{PSEUDO_JSON_VERSION, render_pseudo_json, render_pseudo_json_compact, render_pseudo_json_pretty, render_pseudo_json_to_string};

#[derive(Clone, Copy, Debug)]
pub enum EffectAvailability<'a> {
    Available(&'a Effects),
    NotNeeded,
    Unavailable(&'a str),
}

use crate::{brief::indexed, dossier::{Input, ReadonlyContract}};
use ir_analysis::effects::{self, Effects};
use ir_core::{ast::{Bits, BlockId, Function, Op, Term, TrapReason, ValueId}, provenance::Address};
use ir_passes::ReadOnlyImage;
use std::{collections::{BTreeMap, BTreeSet}, io::{self, Write}};

/// Source of an external annotation bundle supplied to the pseudocode renderer.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ProofSource {
    SatSmt,
    External,
    #[default]
    Unknown,
}

/// Completeness of the annotated proof facts relative to the displayed body.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ProofCompleteness {
    Complete,
    Partial,
    #[default]
    Unknown,
}

/// Validity status of the annotated proof facts.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ProofValidity {
    Valid,
    Conditional,
    #[default]
    Unverified,
}

/// Orthogonal evidence authority attached to [`FunctionProofs`].
/// `ir-report` never depends on `ir-sat`; callers construct this summary
/// explicitly, and unverified annotations are never stamped as proved.
/// JSON is descriptive only, never a source of suppression authority.
/// ```compile_fail,E0277
/// let _ = serde_json::from_str::<ir_report::pseudo::ProofAuthority>("{}");
/// ```
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ProofAuthority {
    pub source: ProofSource,
    /// `None` for evidence without a bounded planner run, e.g. a site receipt.
    pub run: Option<ProofRun>,
    pub scope: Option<String>,
    pub completeness: ProofCompleteness,
    pub validity: ProofValidity,
    pub premises: Vec<String>,
}

impl ProofAuthority {
    pub fn sat_smt(scope: Option<String>, completeness: ProofCompleteness, premises: Vec<String>) -> Self {
        let validity = if premises.is_empty() {
            ProofValidity::Valid
        } else {
            ProofValidity::Conditional
        };
        Self {
            source: ProofSource::SatSmt,
            run: None,
            scope,
            completeness,
            validity,
            premises,
        }
    }

    pub fn is_verified_sat(&self) -> bool {
        self.source == ProofSource::SatSmt
            && matches!(self.completeness, ProofCompleteness::Complete | ProofCompleteness::Partial)
            && matches!(self.validity, ProofValidity::Valid | ProofValidity::Conditional)
    }

    pub fn suffix(&self) -> String {
        let mut tags = Vec::new();
        if self.completeness == ProofCompleteness::Partial {
            tags.push("partial".to_string());
        }
        if self.validity == ProofValidity::Conditional {
            if self.premises.is_empty() {
                tags.push("conditional: unspecified premises".to_string());
            } else {
                tags.push(format!("conditional: {}", self.premises.join(", ")));
            }
        }
        if tags.is_empty() {
            String::new()
        } else {
            format!(" ({})", tags.join("; "))
        }
    }
}

/// Immutable, dependency-free descriptive projection of a checked callee
/// elimination attempt at one exact call site (mirrors `ir_sat::receipt::ApplicationRecord`
/// without importing `ir-sat` into `ir-report`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SiteReceiptAnnotation {
    pub call_block: BlockId,
    pub invocation: Address,
    pub source: ProofSource,
    pub scope: Option<String>,
    pub observer: String,
    pub premises: Vec<String>,
    pub completeness: ProofCompleteness,
    pub validity: ProofValidity,
    pub guard_status: String,
    pub termination: String,
    pub reads: String,
    pub writes: String,
    pub original_used: bool,
}

impl SiteReceiptAnnotation {
    pub fn format_summary(&self) -> String {
        let source = match self.source {
            ProofSource::SatSmt => "sat-smt",
            ProofSource::External => "external",
            ProofSource::Unknown => "unknown",
        };
        let completeness = match self.completeness {
            ProofCompleteness::Complete => "complete",
            ProofCompleteness::Partial => "partial",
            ProofCompleteness::Unknown => "unknown",
        };
        let validity = match self.validity {
            ProofValidity::Valid => "valid",
            ProofValidity::Conditional => "conditional",
            ProofValidity::Unverified => "unverified",
        };
        let esc = |s: &str| {
            let safe = render::note_text(s);
            if safe.is_empty() || safe.chars().any(|c| c.is_whitespace() || matches!(c, '=' | ',' | '[' | ']' | '"' | ';')) {
                format!("{safe:?}")
            } else {
                safe.into_owned()
            }
        };
        let scope = esc(self.scope.as_deref().unwrap_or("unspecified"));
        let premises = if self.premises.is_empty() {
            "none".to_string()
        } else {
            self.premises.iter().map(|p| esc(p)).collect::<Vec<_>>().join(",")
        };
        format!(
            "receipt@{:#x}/ctx{}: source={source} scope={scope} observer={} completeness={completeness} validity={validity} premises=[{premises}] guard={} termination={} reads={} writes={} original_used={}",
            self.invocation.pc,
            self.invocation.context.0,
            esc(&self.observer),
            esc(&self.guard_status),
            esc(&self.termination),
            esc(&self.reads),
            esc(&self.writes),
            self.original_used,
        )
    }
}

/// Annotations bound to the exact subject/body supplied to the renderer.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct FunctionProofs {
    pub subject_entry: Option<Address>,
    pub body_id: Option<ir_analysis::body::BodyId>,
    pub authority: ProofAuthority,
    pub constants: BTreeMap<ValueId, Bits>,
    pub branches: Vec<String>,
    pub site_receipts: Vec<SiteReceiptAnnotation>,
}

/// Optional structured block window or slice projection applied after building
/// and accounting the full [`PseudoPlan`]. Window omissions are never semantic elisions.
#[derive(Clone, Debug)]
pub enum PseudoWindow {
    Head {
        limit_blocks: usize,
    },
    Blocks {
        blocks: BTreeSet<usize>,
        limit_blocks: Option<usize>,
    },
    AroundPc {
        pc: u64,
        context: Option<ir_core::ast::ContextId>,
        radius_blocks: usize,
        limit_blocks: Option<usize>,
    },
    Slice {
        direction: &'static str,
        seed: String,
        seed_sites: BTreeSet<ir_core::provenance::Site>,
        retained_sites: BTreeSet<ir_core::provenance::Site>,
        retained_blocks: BTreeSet<usize>,
        radius_blocks: Option<usize>,
        limit_blocks: Option<usize>,
        header_notes: Vec<String>,
    },
}

#[derive(Clone, Copy, Debug)]
pub struct PseudoOptions<'a> {
    /// Keep statements, flag writes, branch conditions, and trap blocks verbatim.
    pub strict: bool,
    /// Spell binary expressions in infix notation even when retaining L1 effects.
    pub infix: bool,
    pub verbose: bool,
    /// Admitted loader-bound immutable data has no device, trace, or host
    /// observers. Does not imply mapping, alignment or total access. Ignored
    /// by strict rendering, including local fallback.
    pub assume_unobserved_immutable_reads: bool,
    pub max_inline_callees: usize,
    pub proofs: Option<&'a BTreeMap<Address, FunctionProofs>>,
    pub window: Option<&'a PseudoWindow>,
    pub window_root: Option<Address>,
}

impl<'a> PseudoOptions<'a> {
    fn proofs_for(&self, input: &Input<'_>, entry: Address) -> Option<&'a FunctionProofs> {
        if self.strict { return None; }
        self.proofs?.get(&entry).filter(|p| {
            p.subject_entry == Some(entry) && p.body_id.is_some()
                && p.body_id == input.functions.body_id(&entry)
        })
    }
}

impl Default for PseudoOptions<'_> {
    fn default() -> Self {
        Self {
            strict: false,
            infix: false,
            verbose: false,
            assume_unobserved_immutable_reads: false,
            max_inline_callees: 8,
            proofs: None,
            window: None,
            window_root: None,
        }
    }
}

/// Runtime witnesses and exact static RTTI address-point labels.
#[derive(Clone, Copy)]
pub struct TracePresentation<'a> {
    pub trace: &'a ir_index::trace::Trace,
    pub classes: &'a std::collections::BTreeMap<u64, String>,
}

/// A candidate struct-field overlay entry for a memory access interval.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FieldCandidate<'a> {
    pub name: &'a str,
    pub offset: i64,
    pub width_bits: u16,
    pub type_hint: Option<&'a str>,
}

/// Result of matching an L1 memory access interval against overlay struct fields.
/// Overlay labels remain strictly non-authoritative.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FieldMatch<'a> {
    /// Unique field whose offset and bit width match the L1 access exactly.
    Exact(FieldCandidate<'a>),
    /// One or more overlapping/subfield/different-width candidates; callers
    /// must display an explicit byte view and mark candidates as alternatives.
    Overlapping {
        access_offset: i64,
        access_bits: u16,
        candidates: Vec<FieldCandidate<'a>>,
    },
}

/// Presentation-only labels. No method supplies a semantic fact or a proof.
pub trait PresentationOverlay {
    fn function_name(&self, _entry: Address) -> Option<&str> {
        None
    }
    fn param_name(&self, _entry: Address, _reg_name: &str) -> Option<&str> {
        None
    }
    /// Optional structure hint for the entry value of an ABI parameter.
    fn param_type(&self, _entry: Address, _reg_name: &str) -> Option<&str> {
        None
    }
    fn function_comment(&self, _entry: Address) -> Option<&str> {
        None
    }
    fn global_name(&self, _addr: u64) -> Option<&str> {
        None
    }
    fn global_type(&self, _addr: u64) -> Option<&str> {
        None
    }
    fn has_struct(&self, _struct_hint: &str) -> bool {
        false
    }
    fn struct_size(&self, _struct_hint: &str) -> Option<u64> {
        None
    }
    fn has_enum(&self, _enum_name: &str) -> bool {
        false
    }
    fn abi_local_type(&self, _entry: Address, _reg_name: &str, _body_id: Option<&str>) -> Option<&str> {
        None
    }
    fn struct_field(&self, _struct_hint: &str, _offset: i64) -> Option<(&str, Option<&str>)> {
        None
    }
    /// Width- and endian-aware interval lookup against overlay struct fields.
    /// Endianness comes strictly from the L1 `Access`, never from `layout.rs`.
    /// Implementors must explicitly perform exact width/endian interval matching;
    /// there is no legacy width-unchecked fallback.
    fn struct_access(
        &self,
        _struct_hint: &str,
        _offset: i64,
        _access_bits: u16,
        _endian: ir_core::ast::Endian,
    ) -> Option<FieldMatch<'_>> {
        None
    }
    /// Optional display-only return-lane hint `(name, type_hint, enum_ref)`.
    fn return_hint(&self, _entry: Address) -> Option<(Option<&str>, Option<&str>, Option<&str>)> {
        None
    }
    /// Persistent presentation coordinates, not proof or type evidence.
    fn local_anchors(&self, _entry: Address) -> &[ir_index::overlay::AnchoredLocal] {
        &[]
    }
    /// Optional exact-width enum/bitflag label when a unique matching overlay
    /// enum recognizes `value` at width `access_bits` (preserving residual bits).
    fn enum_hint(&self, _value: u64, _access_bits: u16) -> Option<(String, String)> {
        None
    }
    /// Optional exact-width enum/bitflag label for a named overlay enum.
    fn enum_hint_named(&self, _enum_ref: &str, _value: u64, _access_bits: u16) -> Option<String> {
        None
    }
    fn site_note(&self, _entry: Address, _pc: Address) -> Option<&str> {
        None
    }
    fn site_note_utf16le(&self, _entry: Address, _pc: Address) -> Option<&str> {
        None
    }
    fn image_preview(&self, _addr: u64) -> Option<String> {
        None
    }
}

impl PresentationOverlay for ir_index::overlay::Overlay {
    fn function_name(&self, entry: Address) -> Option<&str> {
        self.function(entry.into())?.name_str()
    }

    fn param_name(&self, entry: Address, register: &str) -> Option<&str> {
        self.function(entry.into())?.param_names.get(register).map(|s| s.value.as_str())
    }

    fn param_type(&self, entry: Address, register: &str) -> Option<&str> {
        self.function(entry.into())?.param_types.get(register).map(|s| s.value.as_str())
    }

    fn function_comment(&self, entry: Address) -> Option<&str> {
        self.function(entry.into())?.comment_str()
    }

    fn global_name(&self, addr: u64) -> Option<&str> {
        self.global(addr)?.name_str()
    }

    fn global_type(&self, addr: u64) -> Option<&str> {
        self.global(addr)?.type_hint.as_ref().map(|s| s.value.as_str())
    }

    fn has_struct(&self, hint: &str) -> bool {
        let hint = hint.trim_end_matches('*').trim();
        let hint = hint.strip_prefix("struct ").unwrap_or(hint);
        self.structs.contains_key(hint)
    }

    fn struct_size(&self, hint: &str) -> Option<u64> {
        let hint = hint.trim_end_matches('*').trim();
        let hint = hint.strip_prefix("struct ").unwrap_or(hint);
        self.structs.get(hint)?.size.as_ref().map(|s| s.value)
    }

    fn has_enum(&self, enum_name: &str) -> bool {
        self.enums.contains_key(enum_name)
    }

    fn abi_local_type(&self, entry: Address, reg_name: &str, body_id: Option<&str>) -> Option<&str> {
        let mut exact: Option<&str> = None;
        let mut exact_conflict = false;
        let mut unbound: Option<&str> = None;
        let mut unbound_conflict = false;
        for local in self.local_anchors(entry) {
            let ir_index::overlay::LocalAnchor::AbiParam(p) = &local.anchor else { continue; };
            if p.reg != reg_name {
                continue;
            }
            let Some(ty) = local.type_hint.as_ref().map(|s| s.value.as_str()) else { continue; };
            match local.body_id.as_deref() {
                Some(want) => {
                    // Fail closed when active body_id is unknown; match hex case-insensitively.
                    if body_id.is_some_and(|active| want.eq_ignore_ascii_case(active)) {
                        match exact {
                            None => exact = Some(ty),
                            Some(prev) if prev == ty => {}
                            Some(_) => exact_conflict = true,
                        }
                    }
                }
                None => match unbound {
                    None => unbound = Some(ty),
                    Some(prev) if prev == ty => {}
                    Some(_) => unbound_conflict = true,
                },
            }
        }
        if exact.is_some() {
            return (!exact_conflict).then_some(exact).flatten();
        }
        (!unbound_conflict).then_some(unbound).flatten()
    }

    fn struct_field(&self, hint: &str, offset: i64) -> Option<(&str, Option<&str>)> {
        let hint = hint.trim_end_matches('*').trim();
        let hint = hint.strip_prefix("struct ").unwrap_or(hint);
        let fields = &self.structs.get(hint)?.fields;
        let field = fields.get(fields.partition_point(|field| field.offset < offset))?;
        (field.offset == offset).then_some((field.name.as_str(), field.type_hint.as_deref()))
    }

    fn struct_access(
        &self,
        hint: &str,
        offset: i64,
        access_bits: u16,
        endian: ir_core::ast::Endian,
    ) -> Option<FieldMatch<'_>> {
        let hint = hint.trim_end_matches('*').trim();
        let hint = hint.strip_prefix("struct ").unwrap_or(hint);
        let fields = &self.structs.get(hint)?.fields;
        let access_bytes = (i128::from(access_bits) + 7) / 8;
        if access_bytes <= 0 {
            return None;
        }
        let access_start = i128::from(offset);
        let access_end = access_start + access_bytes;
        let mut candidates = Vec::new();
        for field in fields {
            let field_start = i128::from(field.offset);
            let field_bytes = (i128::from(field.width) + 7) / 8;
            let overlaps = if field_bytes == 0 {
                access_start <= field_start && field_start < access_end
            } else {
                let field_end = field_start + field_bytes;
                field_start < access_end && access_start < field_end
            };
            if overlaps {
                candidates.push(FieldCandidate {
                    name: field.name.as_str(),
                    offset: field.offset,
                    width_bits: field.width,
                    type_hint: field.type_hint.as_deref(),
                });
            }
        }
        if candidates.is_empty() {
            return None;
        }
        if candidates.len() == 1
            && candidates[0].offset == offset
            && candidates[0].width_bits == access_bits
        {
            return Some(FieldMatch::Exact(candidates[0]));
        }
        // Fields use byte offsets, independent of byte order. For a combined
        // view present alternatives from low to high significance in the load.
        if endian == ir_core::ast::Endian::Big {
            candidates.sort_by_key(|field| std::cmp::Reverse(field.offset));
        }
        Some(FieldMatch::Overlapping {
            access_offset: offset,
            access_bits,
            candidates,
        })
    }

    fn site_note(&self, entry: Address, pc: Address) -> Option<&str> {
        let note = self.site(entry.into(), pc.into())?;
        note.decoded_string.as_deref().or(note.evaluated_bytes_hex.as_deref()).or(note.comment_str())
    }

    fn site_note_utf16le(&self, entry: Address, pc: Address) -> Option<&str> {
        self.site(entry.into(), pc.into())?.decoded_utf16le.as_deref()
    }

    fn return_hint(&self, entry: Address) -> Option<(Option<&str>, Option<&str>, Option<&str>)> {
        let hint = &self.function(entry.into())?.return_hint.as_ref()?.value;
        Some((hint.name.as_deref(), hint.type_hint.as_deref(), hint.enum_ref.as_deref()))
    }

    fn local_anchors(&self, entry: Address) -> &[ir_index::overlay::AnchoredLocal] {
        self.function(entry.into()).map_or(&[], |note| note.locals.as_slice())
    }

    fn enum_hint(&self, value: u64, access_bits: u16) -> Option<(String, String)> {
        let mut matched = None;
        for (name, def) in &self.enums {
            if let Some(formatted) = def.format_value(value, access_bits) {
                if matched.is_some() {
                    // Ambiguous across multiple enums of the same width; never guess.
                    return None;
                }
                matched = Some((name.clone(), formatted));
            }
        }
        matched
    }

    fn enum_hint_named(&self, enum_ref: &str, value: u64, access_bits: u16) -> Option<String> {
        self.enums.get(enum_ref)?.format_value(value, access_bits)
    }
}

fn image_contract(out: &mut impl Write, input: &Input<'_>, opts: &PseudoOptions) -> io::Result<()> {
    use ir_index::{ElfPlacement, ImagePlacement, MxcsrAssumption, RelroModel};
    let contract = input.image.readonly_contract;
    if opts.strict || contract == ReadonlyContract::Supplied || opts.verbose && contract == ReadonlyContract::LoadBound {
        return writeln!(out, "// Image contract: {}", render::note_text(input.image.origin));
    }
    let prefix = if opts.verbose { "// Image contract: " } else { "// " };
    let load_bound = match input.image.placement {
        ImagePlacement::Elf64 { mode, load_base, relro, .. } => {
            write!(out, "{prefix}Linux x86-64 ELF64 executable, ")?;
            match mode {
                ElfPlacement::Fixed => write!(out, "fixed addresses")?,
                ElfPlacement::PositionIndependent => write!(out, "position-independent, loaded at base {load_base:#x}")?,
            }
            match relro {
                RelroModel::ProtectedFullPages => "read-only relocated PT_LOAD/RELRO and bound imports immutable; unresolved relocations mutable",
                RelroModel::NotAssumed => "read-only relocated PT_LOAD and bound imports immutable; unresolved relocations mutable",
            }
        }
        ImagePlacement::Pe32Plus { load_base, .. } => {
            write!(out, "{prefix}Windows x86-64 PE32+ at base {load_base:#x}")?;
            "read-only relocated image and load-bound IAT; delay IAT and loader slots mutable"
        }
        ImagePlacement::Unmapped | ImagePlacement::Cartridge { .. } | ImagePlacement::MappedBoot { .. } =>
            return writeln!(out, "// Image contract: {}", render::note_text(input.image.origin)),
    };
    if let ReadonlyContract::Eval { relro, initial_data } = contract {
        write!(out, "; eval immutable mappings only; no synthetic import bytes")?;
        if relro { write!(out, "; includes verified RELRO bytes")?; }
        if initial_data { write!(out, "; initial data assumed at entry only")?; }
    } else {
        write!(out, "; {load_bound}")?;
    }
    let mxcsr = if input.supplements.assume_default_mxcsr == MxcsrAssumption::DefaultControlsAtOpSites {
        "; --assume-default-mxcsr: exceptions masked, DAZ/FTZ off, reserved bits clear (rounding/sticky flags dynamic)"
    } else { "" };
    writeln!(out, "; assumes 48-bit canonical dynamic data spans and near control targets{mxcsr}")
}

enum EffectRun {
    Available(BTreeMap<Address, Effects>),
    NotNeeded,
    Unavailable(String),
}

impl EffectRun {
    fn compute(input: &Input<'_>, strict: bool) -> Self {
        let needed = input.functions.values().flat_map(|f| &f.blocks).any(|b| {
            matches!(b.term, Term::Call { .. }) || !strict && matches!(b.term, Term::IndirectJump { .. })
        });
        if !needed { return Self::NotNeeded; }
        let summarized = if let Some((detached, _)) = input.supplements.residual_entry {
            effects::summarize_detached(input.functions, input.analysis, input.abi, input.memory, detached)
        } else {
            effects::summarize_with_memory(input.functions, input.analysis, input.abi, input.memory)
        };
        match summarized {
            Ok(effects) => Self::Available(effects),
            Err(error) => Self::Unavailable(error.into()),
        }
    }

    #[cfg(test)]
    fn at(&self, entry: Address) -> EffectAvailability<'_> {
        match self {
            Self::Available(effects) => EffectAvailability::Available(&effects[&entry]),
            Self::NotNeeded => EffectAvailability::NotNeeded,
            Self::Unavailable(error) => EffectAvailability::Unavailable(error.as_str()),
        }
    }
}

fn locally_unmodeled(body: &Function) -> bool {
    body.blocks.iter().any(|block| {
        matches!(block.term, Term::TrapExit(TrapReason::Unimplemented))
            || block.insts.iter().any(|inst| matches!(inst.op, Op::Trap(TrapReason::Unimplemented)))
    })
}

fn effects_diagnostic(error: &str) -> impl std::fmt::Display + '_ {
    struct Diagnostic<'a>(&'a str);
    impl std::fmt::Display for Diagnostic<'_> {
        fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(out, "// effects unavailable: {}", render::note_text(self.0))
        }
    }
    Diagnostic(error)
}

/// Render the selected functions (all supplied functions unless report roots were set).
pub fn write_diagnostics<'a>(
    out: &mut impl Write,
    diagnostics: impl IntoIterator<Item = &'a ir_analysis::discover::Diagnostic>,
    detailed: bool,
    root_only: bool,
    prefix: &str,
) -> io::Result<()> {
    use ir_analysis::discover::DiagnosticKind;
    if detailed {
        for diagnostic in diagnostics {
            write!(out, "// {prefix}{:?} at {} (function {}", diagnostic.kind,
                ir_analysis::Pc::from(diagnostic.source), ir_analysis::Pc::from(diagnostic.function))?;
            if let Some(target) = diagnostic.target { write!(out, ", target {}", ir_analysis::Pc::from(target))?; }
            writeln!(out, ")")?;
        }
        return Ok(());
    }
    use std::collections::BTreeSet;
    #[derive(Default)]
    struct OwnerCounts {
        limits: usize,
        root_refusals: usize,
        external_targets: BTreeSet<ir_analysis::Pc>,
        residual: usize,
        readonly_missing: usize,
    }
    let mut grouped = BTreeMap::<ir_analysis::Pc, OwnerCounts>::new();
    let mut deferred = Vec::new();
    for diagnostic in diagnostics {
        let owner = ir_analysis::Pc::from(diagnostic.function);
        match diagnostic.kind {
            DiagnosticKind::MachineReturn | DiagnosticKind::MxcsrControlGuard => (),
            DiagnosticKind::FunctionLimit => {
                let entry = grouped.entry(owner).or_default();
                if root_only {
                    match diagnostic.target.map(ir_analysis::Pc::from) {
                        Some(target) if target != owner => { entry.external_targets.insert(target); }
                        Some(_) | None => entry.root_refusals += 1,
                    }
                } else {
                    entry.limits += 1;
                }
            }
            DiagnosticKind::ResidualIndirect => {
                grouped.entry(owner).or_default().residual += 1;
            }
            DiagnosticKind::ReadOnlyBytesUnavailable => {
                grouped.entry(owner).or_default().readonly_missing += 1;
            }
            DiagnosticKind::Unavailable
            | DiagnosticKind::DecodeFailed(_)
            | DiagnosticKind::InvalidLift(_)
            | DiagnosticKind::UnsupportedInstruction
            | DiagnosticKind::InvalidTarget
            | DiagnosticKind::BlockLimit
            | DiagnosticKind::IndirectLimit
            | DiagnosticKind::IndirectAnalysisLimit
            | DiagnosticKind::ValueBudgetExceeded
            | DiagnosticKind::ValueAnalysisFailed(_)
            | DiagnosticKind::ResolverFailed(_)
            | DiagnosticKind::ResolverStopped(_)
            | DiagnosticKind::ObservedGuard
            | DiagnosticKind::ObservedExternalEntry => deferred.push(diagnostic),
        }
    }
    for (owner, counts) in grouped {
        let mut parts = Vec::new();
        if counts.root_refusals != 0 {
            parts.push(format!("{} root refusal(s) at function limit", counts.root_refusals));
        }
        if !counts.external_targets.is_empty() {
            parts.push(format!("{} distinct external body(ies) not lifted", counts.external_targets.len()));
        }
        if counts.limits != 0 {
            parts.push(format!("{} function-limit site(s)", counts.limits));
        }
        if counts.residual != 0 {
            parts.push(format!("{} residual indirect site(s)", counts.residual));
        }
        if counts.readonly_missing != 0 {
            parts.push(format!("{} readonly-bytes-unavailable site(s)", counts.readonly_missing));
        }
        let scope = if root_only { "root-only; " } else { "" };
        writeln!(out, "// {prefix}Discovery ({owner}): {scope}{}.", parts.join("; "))?;
    }
    for diagnostic in deferred {
        write!(out, "// {prefix}{:?} at {} (function {}", diagnostic.kind,
            ir_analysis::Pc::from(diagnostic.source), ir_analysis::Pc::from(diagnostic.function))?;
        if let Some(target) = diagnostic.target { write!(out, ", target {}", ir_analysis::Pc::from(target))?; }
        writeln!(out, ")")?;
    }
    Ok(())
}

pub fn render_pseudo(
    out: &mut impl Write,
    input: &Input<'_>,
    opts: &PseudoOptions,
    overlay: Option<&dyn PresentationOverlay>,
) -> io::Result<()> {
    // Buffer output until rendering succeeds so errors (such as an `--around-pc`
    // address folded out of L1) never leak partial header comments to stdout.
    let mut buf = Vec::new();
    render_pseudo_inner(&mut buf, input, opts, overlay, None, render::function)?;
    out.write_all(&buf)
}

// The text renderer and owned AST consume the very same completed plan,
// including the strict fallback on unavailable effects or unmodeled instructions.
fn render_pseudo_inner<W: Write>(
    out: &mut W,
    input: &Input<'_>,
    opts: &PseudoOptions,
    overlay: Option<&dyn PresentationOverlay>,
    focus: Option<Address>,
    mut emit: impl FnMut(&mut W, &plan::PseudoPlan<'_>) -> io::Result<()>,
) -> io::Result<()> {
    indexed::validate(input)?;
    indexed::validate_pseudo_placement(input)?;
    let effect_run = EffectRun::compute(input, opts.strict);
    writeln!(out, "// {} / {}; view={:?}; frame={:?}; memory={:?}", input.isa, input.abi_name,
        input.view, input.frame, input.memory)?;
    let detailed = opts.strict || opts.verbose;
    image_contract(out, input, opts)?;
    if let Some(notice) = input.supplements.type_notice {
        writeln!(out, "// Notice: {}", render::note_text(notice))?;
    }
    let requested = opts;
    let fallback;
    let opts = if let EffectRun::Unavailable(error) = &effect_run {
        writeln!(out, "{}; retaining L1 effects verbatim.", effects_diagnostic(error))?;
        fallback = PseudoOptions { strict: true, infix: opts.strict && opts.infix, proofs: None, ..*opts };
        &fallback
    } else {
        opts
    };
    if !opts.strict {
        if facts::abi_elisions(input) {
            let flags = if facts::open_call_flag_elisions(input) { ", dead flags" } else { "" };
            writeln!(out, "// Assumes ABI calls (private spills, synthetic PC{flags}); aligned mapped private stack, return slots and home space; no hidden stack arguments or aliases.")?;
        }
        if facts::x86_flag_input_elisions(input) {
            writeln!(out, "// x86: dead undefined-flag inputs may be elided.")?;
        }
        if opts.verbose {
            writeln!(out, "// Call assignments precede transfer; results are continuation-live may-writes. Calls may push a return address. Proved returns and terminating trap snapshots may be elided.")?;
        }
        if facts::abi_elisions(input) && input.supplements.index.is_some_and(|index| index.matches_canonical_register_contract(input)) {
            writeln!(out, "// Indexed register preservation and definite overwrites, when used, rest on the matched canonical snapshot and normal-memory ABI frame contract.")?;
        }
    }
    if input.supplements.assume_aligned_loads { writeln!(out, "// Contract: assumes naturally aligned loads")?; }
    let mut notes = Comments { out, start: true };
    if detailed {
        input.supplements.write_declared_contracts(&mut notes, "Contract: ")?;
        input.write_mxcsr_guards(&mut notes)?;
    } else if !input.supplements.declared_contracts.is_empty() {
        writeln!(notes, "Live body assumptions: {} declared contract(s)",
            input.supplements.declared_contracts.len())?;
    }
    indexed::write_contracts(&mut notes, input, opts.verbose, !opts.strict)?;
    let image = ReadOnlyImage::new(input.image.readonly).map_err(io::Error::other)?;
    // No effects-dependent facts are computed when the summary failed.
    // The strict listing only uses the map for optional modeled-callee notes.
    let none = BTreeMap::new();
    let effects = match &effect_run {
        EffectRun::Available(effects) => effects,
        EffectRun::NotNeeded | EffectRun::Unavailable(_) => &none,
    };
    let (flag_reads, caller_registers) = if opts.strict {
        (facts::CallFlagReads::default(), BTreeMap::new())
    } else {
        let reads = facts::CallFlagReads::new(input, effects);
        let registers = reads.register_returns(input, effects);
        (reads, registers)
    };
    // A single-function AST narrows plan emission, not the discovery scope
    // of the listing. In particular retain the strict peer diagnostics.
    let selected = |entry| input.supplements.report_roots.is_none_or(|roots| roots.contains(&entry));
    write_diagnostics(
        out,
        input.discovery.graph.diagnostics.iter().filter(|d| selected(d.function)),
        detailed,
        input.supplements.report_roots.is_some(),
        "",
    )?;
    let register_names = std::cell::OnceCell::new();
    for (&entry, body) in input.functions {
        if selected(entry) && focus.is_none_or(|at| entry == at) {
            if input.discovery.is_declared(entry) {
                let evidence = input.supplements.declared_evidence(input.discovery, entry).unwrap_or("project declaration");
                writeln!(out, "// declared-contract at {entry:?}: {}", render::note_text(evidence))?;
            }
            if let Some(index) = input.supplements.index {
                let targets: std::collections::BTreeSet<_> = input.discovery.edges().iter()
                    .filter(|edge| edge.function == entry
                        && edge.evidence == ir_analysis::discover::EdgeEvidence::Direct
                        && !input.functions.contains_key(&edge.target)
                        && index.summary(edge.target).is_some_and(|row| row.failure().is_none()))
                    .map(|edge| edge.target).collect();
                let limit = if opts.verbose { targets.len() } else if opts.strict { opts.max_inline_callees } else { 0 };
                if !targets.is_empty() {
                    write!(out, "// indexed callees (snapshot evidence only): {}", targets.len())?;
                    for (n, &target) in targets.iter().take(limit).enumerate() {
                        write!(out, "{}{} @{:#x}", if n == 0 { ": " } else { ", " },
                            calls::name(input, overlay, target), target.pc)?;
                    }
                    if targets.len() > limit && detailed { write!(out, " … ({} more)", targets.len() - limit)?; }
                    writeln!(out)?;
                }
                let linked = |target| index.summary(target).is_some_and(|row| row.failure().is_none() && row.local().linked_library);
                let mut notes = Comments { out, start: true };
                let displayed_linked = targets.iter().take(limit).copied().any(linked);
                if linked(entry)
                    || (!displayed_linked && targets.iter().skip(limit).copied().any(linked))
                    || body.blocks.iter().enumerate().any(|(n, block)| {
                        matches!(block.term, Term::Call { .. })
                            && ir_analysis::extract::destination(&block.term).or_else(|| {
                                input.analysis.calls.get(&(entry, BlockId(n as u32))).and_then(|call| call.target)
                            }).is_some_and(|target| (!displayed_linked || input.functions.contains_key(&target)) && linked(target))
                    })
                {
                    if !detailed {
                        writeln!(notes, "linked-library premise: snapshot facts depend on the linked libraries the process loads")?;
                    } else {
                        indexed::write_linked_premise(&mut notes, index)?;
                    }
                }
                for target in targets.into_iter().take(limit) { indexed::write_target(&mut notes, input, target)?; }
            }
            let function_options = if !opts.strict && locally_unmodeled(body) {
                writeln!(out, "// Local unmodeled instruction: retaining L1 effects verbatim.")?;
                PseudoOptions { strict: true, infix: false, proofs: None, ..*opts }
            } else {
                *opts
            };
            let mut plan = plan::PseudoPlan::build(
                input,
                entry,
                body,
                &function_options,
                overlay,
                &image,
                effects,
                &register_names,
                facts::FlagObservations {
                    callers: flag_reads.flags_at_return(entry),
                    registers: caller_registers.get(&entry),
                    reads: &flag_reads,
                },
            ).map_err(io::Error::other)?;
            if function_options.strict {
                // A fallback removes all rewrite authority, not the record of
                // an attempted bounded run. Explicit strict ignores both.
                plan.annotations.fallback_run = requested.proofs_for(input, entry)
                    .map(|p| &p.authority)
                    .filter(|a| a.run.is_some() && a.is_verified_sat());
            }
            if let EffectRun::Unavailable(error) = &effect_run {
                plan.effects_error = Some(error);
            }
            emit(out, &plan)?;
        }
    }
    Ok(())
}

struct Comments<'a, W> { out: &'a mut W, start: bool }

impl<W: Write> Write for Comments<'_, W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let text = std::str::from_utf8(bytes).map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
        for line in text.split_inclusive('\n') {
            if self.start { self.out.write_all(b"// ")?; }
            let content = line.strip_suffix('\n');
            self.out.write_all(render::note_text(content.unwrap_or(line)).as_bytes())?;
            self.start = content.is_some();
            if self.start { self.out.write_all(b"\n")?; }
        }
        Ok(bytes.len())
    }
    fn flush(&mut self) -> io::Result<()> { self.out.flush() }
}

pub fn render_pseudo_to_string(
    input: &Input<'_>,
    opts: &PseudoOptions,
    overlay: Option<&dyn PresentationOverlay>,
) -> io::Result<String> {
    let mut bytes = Vec::new();
    render_pseudo(&mut bytes, input, opts, overlay)?;
    String::from_utf8(bytes).map_err(io::Error::other)
}

#[cfg(test)]
#[test]
fn rendered_line_comments_escape_control_characters() -> io::Result<()> {
    let mut bytes = Vec::new();
    let mut comments = Comments { out: &mut bytes, start: true };
    write!(comments, "diagnostic: ")?;
    writeln!(comments, "café\u{1b}[2J\u{7}\u{85}\r\nnext\tline")?;
    assert_eq!(bytes, "// diagnostic: café\\u{1b}[2J\\u{7}\\u{85}\\r\n// next\\tline\n".as_bytes());
    Ok(())
}

#[cfg(test)]
#[test]
fn failed_effects_keep_call_preparation_and_report_the_error() -> Result<(), Box<dyn std::error::Error>> {
    use crate::dossier::{Image, Supplements};
    use ir_analysis::{discover::{Discovery, Limits}, frame::FrameContract, view::IrView};
    use ir_core::{ast::{ContextId, Width}, memory::MemoryContract, text::parse};

    let entry = Address { pc: 0x1000, context: ContextId(0) };
    let body = parse("fn @caller() -> () {
      bb0:
        write_reg[0, bv32] 7:bv32
        call 0:bv32, 0x2000:bv32, bb1
      bb1:
        ret
    }")?;
    let functions = BTreeMap::from([(entry, body)]);
    let provenance = BTreeMap::new();
    let frame = FrameContract::AbiPrivateLocals;
    let analysis = ir_analysis::analyze_with_options(&functions, &arch_common::abi::AAPCS, 100_000, &provenance, frame)?;
    // Effect analysis explicitly rejects wide pointers before inspecting the body.
    let abi = arch_common::Abi { pointer_width: Width::try_from(128)?, ..arch_common::abi::AAPCS };
    let discovery = Discovery::default();
    let mut input = Input {
        module: "fixture", isa: "gba", abi_name: abi.name, abi: &abi,
        image: Image { readonly_contract: ReadonlyContract::Supplied, placement: ir_index::ImagePlacement::Unmapped,
            origin: "fixture", digest: None, mappings: &[], readonly: &[] },
        discovery: &discovery, view: IrView::Canonical, functions: &functions, provenance: &provenance,
        analysis: &analysis, memory: MemoryContract::Normal, frame, limits: Limits::default(),
        supplements: Supplements::default(),
    };

    let opts = PseudoOptions::default();
    let error = "effect summary pointer width exceeds 64 bits";
    for detached in [None, Some((entry, Address { pc: 0x3000, ..entry }))] {
        input.supplements.residual_entry = detached;
        assert!(matches!(EffectRun::compute(&input, opts.strict).at(entry),
            EffectAvailability::Unavailable(message) if message == error));
        let text = render_pseudo_to_string(&input, &opts, None)?;
        assert!(text.contains(&format!("// effects unavailable: {error}")), "{text}");
        assert!(text.contains("write_reg[0, bv32] 7:bv32"), "{text}");
        assert!(!text.contains("continuation-live may-writes"), "{text}");
    }
    input.abi = &arch_common::abi::AAPCS;
    input.supplements.residual_entry = None;
    assert!(matches!(EffectRun::compute(&input, opts.strict).at(entry), EffectAvailability::Available(_)));
    Ok(())
}

#[test]
fn phase58_4_capabilities_stride_and_site_receipts() -> Result<(), Box<dyn std::error::Error>> {
    use crate::dossier::{Image, ReadonlyContract, Supplements};
    use ir_analysis::{
        discover::{Discovery, Limits},
        frame::FrameContract,
        stride::{AddressArithmetic, IndexKind, SymbolicBound},
        value::Relation,
        view::IrView,
    };
    use ir_core::memory::MemoryContract;
    let f = ir_core::text::parse(
        "fn @f(%p: bv64, %i: bv64) -> bv32 {\n\
         entry:\n\
           %a: bv64 = add %p, 0x10:bv64\n\
           %v: bv32 = read_mem[bv32, be, align=4] %a\n\
           ret %v\n\
         }",
    )?;
    let entry = Address { context: ir_core::ast::ContextId(0), pc: 0x8020_0000 };
    let functions = BTreeMap::from([(entry, f)]);
    let provenance = BTreeMap::new();
    let frame = FrameContract::default();
    let mut analysis = ir_analysis::analyze_with_options(&functions, &arch_common::abi::O32, 100_000, &provenance, frame)?;
    let node = ir_analysis::Node(analysis.types.len());
    let mut inferred = ir_analysis::Inferred::default();
    inferred.tags.insert(ir_analysis::Tag::Pointer);
    inferred.tags.insert(ir_analysis::Tag::CodePointer);
    analysis.types.push(inferred);
    let mut sig = ir_analysis::Signature::default();
    sig.inputs.insert(ir_core::ast::RegId(4), node);
    analysis.signatures.insert(entry, sig);
    analysis.strided.insert(
        (entry, ir_core::provenance::Site::Inst(BlockId(0), 1)),
        ir_analysis::StridedAccess {
            base: node,
            constant_base: None,
            offset: 16,
            arithmetic: AddressArithmetic::SignExtended { word: ir_core::ast::Width::B32, outer_offset: 8 },
            stride: 4,
            index: ValueId(1),
            index_kind: IndexKind::Value,
            count_bound: Some((0, 7)),
            symbolic_bound: Some(SymbolicBound { relation: Relation::Ult, rhs: ValueId(1) }),
            field: ir_analysis::Field::observed(ir_core::ast::Width::B32, ir_core::ast::Endian::Big, ir_analysis::AccessKind::Load),
            payload: node,
        },
    );
    let proofs = BTreeMap::from([(entry, FunctionProofs {
        subject_entry: Some(entry),
        body_id: None,
        authority: ProofAuthority::sat_smt(Some("caller".into()), ProofCompleteness::Complete, vec![]),
        constants: BTreeMap::new(),
        branches: vec![],
        site_receipts: vec![SiteReceiptAnnotation {
            call_block: BlockId(0),
            invocation: Address { context: ir_core::ast::ContextId(0), pc: 0x8020_1000 },
            source: ProofSource::SatSmt,
            scope: Some("callee_check".into()),
            observer: "MipsSignExtended32".into(),
            premises: vec![],
            completeness: ProofCompleteness::Complete,
            validity: ProofValidity::Valid,
            guard_status: "AlwaysSatisfied".into(),
            termination: "Total".into(),
            reads: "Empty".into(),
            writes: "Preserve".into(),
            original_used: false,
        }],
    })]);
    let discovery = Discovery::default();
    let input = Input {
        module: "fixture",
        isa: "mips",
        abi_name: "o32",
        abi: &arch_common::abi::O32,
        image: Image {
            readonly_contract: ReadonlyContract::Supplied,
            placement: ir_index::ImagePlacement::Unmapped,
            origin: "test",
            digest: None,
            mappings: &[],
            readonly: &[],
        },
        discovery: &discovery,
        view: IrView::Canonical,
        functions: &functions,
        provenance: &provenance,
        analysis: &analysis,
        memory: MemoryContract::Normal,
        frame,
        limits: Limits::default(),
        supplements: Supplements::default(),
    };
    let compact = render_pseudo_to_string(&input, &PseudoOptions::default(), None)?;
    assert!(!compact.contains("byte-stride:"), "{compact}");
    let text = render_pseudo_to_string(&input, &PseudoOptions { verbose: true, proofs: Some(&proofs), ..Default::default() }, None)?;
    assert!(text.contains("byte-stride: sext_bv32(low_bv32(base)+0x10+4*%1)+0x8; index_bound=[0x0..=0x7]; index <u %1"), "{text}");
    assert!(text.contains("be align=4"), "{text}");
    let strict = render_pseudo_to_string(&input, &PseudoOptions { strict: true, proofs: Some(&proofs), ..Default::default() }, None)?;
    assert!(!strict.contains("byte-stride:"), "{strict}");
    let summary = proofs[&entry].site_receipts[0].format_summary();
    assert!(summary.contains("receipt@0x80201000/ctx0: source=sat-smt scope=callee_check observer=MipsSignExtended32 completeness=complete validity=valid premises=[none] guard=AlwaysSatisfied termination=Total reads=Empty writes=Preserve original_used=false"), "{summary}");
    Ok(())
}

#[test]
fn compact_diagnostics_count_distinct_bodies_and_root_refusals() -> io::Result<()> {
    use ir_analysis::discover::{Diagnostic, DiagnosticKind};
    let owner = Address { context: ir_core::ast::ContextId(0), pc: 0x1000 };
    let ext = Address { context: ir_core::ast::ContextId(0), pc: 0x2000 };
    let diags = [
        Diagnostic { kind: DiagnosticKind::FunctionLimit, function: owner, source: Address { pc: 0x1004, ..owner }, target: Some(ext) },
        Diagnostic { kind: DiagnosticKind::FunctionLimit, function: owner, source: Address { pc: 0x1008, ..owner }, target: Some(ext) },
        Diagnostic { kind: DiagnosticKind::FunctionLimit, function: owner, source: owner, target: Some(owner) },
    ];
    let mut out = Vec::new();
    write_diagnostics(&mut out, &diags, false, true, "")?;
    let text = String::from_utf8(out).expect("utf8");
    assert!(text.contains("1 root refusal(s) at function limit"), "{text}");
    assert!(text.contains("1 distinct external body(ies) not lifted"), "{text}");
    Ok(())
}
