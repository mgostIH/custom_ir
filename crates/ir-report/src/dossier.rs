//! Deterministic NDJSON over an already discovered and analyzed module.
//!
//! The first record describes the contracts and analysis view. Subsequent records keep
//! static candidates, proved facts, unknown effects and observed transfers distinct.
//! Addresses are local to this module's address space; code addresses also include a context.
mod function;
mod objects;
mod query;
pub use query::query_focus;
#[cfg(test)]
mod tests;

use ir_analysis::{Analysis, discover::{Diagnostic, DiagnosticKind, DiscoveredEdge, Discovery, EdgeEvidence, Limits, ObservedTargetKind}, effects, frame::FrameContract, globals, layout::Layout, slice::MemoryPolicy, value::{SatSample, SaturationCounts}};
use arch_common::{Abi, ArgBankLayout, PointerDisplacement};
use ir_analysis::view::IrView;
use ir_index::HardwareLookup;
use ir_core::{
    ast::{Function, RegId, Term},
    memory::MemoryContract,
    provenance::{Address, Provenance, Site},
};
use serde_json::{Value, json};
use std::{collections::{BTreeMap, BTreeSet}, io::{self, Write}};

pub const FORMAT: &str = "custom-ir.dossier.v1";

/// Mapping from bytes in the reported image to guest addresses. Decode admission is
/// independent of mappings and readonly ranges. `len` is in bytes, end exclusive.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ImageMapping {
    pub guest: Address,
    pub file_offset: u64,
    pub len: u64,
}

/// Facts supplied by the image owner, not inferred from memory observations.
#[derive(Clone, Copy, Debug)]
pub struct Image<'a> {
    pub origin: &'a str,
    pub digest: Option<&'a str>,
    pub placement: ir_index::ImagePlacement,
    pub mappings: &'a [ImageMapping],
    pub readonly: &'a [(u64, &'a [u8])],
}

impl Image<'_> {
    /// Decode spans from image mappings restricted by the project, and the
    /// already restricted immutable bytes used by analysis.
    pub fn admission(&self, project: Option<&ir_analysis::project::Project>) -> ir_index::ImageAdmission {
        use ir_analysis::project::CodeRange;
        let mut code: Vec<_> = self.mappings.iter().filter_map(|m| {
            Some(CodeRange { context: m.guest.context.0, start: m.guest.pc, end: m.guest.pc.checked_add(m.len)? })
        }).collect();
        if let Some(project) = project.filter(|project| !project.manifest.code.is_empty()) {
            code = project.intersect_code(&code);
        }
        ir_index::ImageAdmission::from_ranges(&code, self.readonly)
    }
}

/// Architectural spelling of a physical IR register; `None` leaves it unnamed.
pub type RegNameFn<'a> = dyn Fn(RegId) -> Option<&'static str> + 'a;

/// Optional, independently supplied measurements or focused analysis requests.
#[derive(Default)]
pub struct Supplements<'a> {
    pub names: Option<&'a BTreeMap<Address, String>>,
    /// Validated image-bound overlay. Declarations change analysis only when supplied in `declared_contracts`.
    pub project: Option<&'a ir_analysis::project::Project>,
    /// Index-format contracts for the declarations enabled in this live view, not from `index`.
    pub declared_contracts: &'a [String],
    /// Live receipt admission, distinct from project declarations and snapshot evidence.
    pub proved_receipt_contracts: &'a [String],
    pub proved_receipts: Option<&'a BTreeMap<Address, String>>,
    /// Matched snapshot for report-only callee evidence in brief output.
    pub index: Option<&'a crate::brief::CalleeIndex>,
    /// Runtime observations for pseudo comments only.
    pub trace: Option<crate::pseudo::TracePresentation<'a>>,
    /// Explicit L3 analysis projection. Receipt evidence is not an implicit runtime replacement.
    pub summary: Option<&'a ir_analysis::view::SummaryLog<'a>>,
    pub saturation: Option<&'a BTreeMap<Address, SaturationCounts>>,
    pub sat: &'a [SatSample],
    pub focus: &'a [Focus<'a>],
    /// Restrict brief's L1 listing to the union of successful focus slices.
    /// With no successful slice, brief lists no L1 body at all.
    pub slice_only: bool,
    /// Brief lists evidence and per-function signature/effect headers, no L1 blocks.
    pub summary_only: bool,
    /// Brief-only presentation scope; analysis and callee evidence are unchanged.
    pub report_roots: Option<&'a [Address]>,
    /// Presentation identity of a residual analyzed separately from its original callee.
    pub residual_entry: Option<(Address, Address)>,
    /// Type-analysis fallback diagnostics, independent of discovery.
    pub type_notice: Option<&'a str>,
    pub hardware: Option<&'a HardwareLookup<'a>>,
    pub reg_names: Option<&'a RegNameFn<'a>>,
    /// Analysis-view precondition, not an assertion about the lossless lift.
    pub assume_aligned_loads: bool,
    pub assume_default_mxcsr: ir_index::MxcsrAssumption,
    /// Image admission used to build the live body, required before importing
    /// indexed register proofs. A report-only snapshot match does not supply it.
    pub register_admission: Option<ir_index::ImageAdmission>,
    pub memory_bus: ir_index::MemoryBusPolicy,
    /// Include annotated IR records in the dossier, in the same site namespace.
    pub emit_ir: bool,
}

impl Supplements<'_> {
    pub(crate) fn display_entry(&self, entry: Address) -> Address {
        self.residual_entry.filter(|&(residual, _)| residual == entry).map_or(entry, |(_, original)| original)
    }

    /// Evidence for a live declared body, independent of any snapshot evidence.
    pub fn declared_evidence(&self, discovery: &Discovery, entry: Address) -> Option<&str> {
        if !discovery.is_declared(entry) { return None; }
        self.project?.contracts.get(&entry).map(|contract| contract.evidence.as_str())
    }

    pub fn proved_receipt_evidence(&self, discovery: &Discovery, entry: Address) -> Option<&str> {
        if !discovery.is_proved_receipt(entry) { return None; }
        self.proved_receipts?.get(&entry).map(String::as_str)
    }

    pub fn write_proved_receipt_contracts(&self, out: &mut impl Write, prefix: &str) -> io::Result<()> {
        for line in self.proved_receipt_contracts {
            writeln!(out, "{prefix}{line}")?;
        }
        Ok(())
    }

    /// Write exactly the live declaration contract lines, not assumptions from a snapshot.
    pub fn write_declared_contracts(&self, out: &mut impl Write, prefix: &str) -> io::Result<()> {
        self.write_declared_contracts_among(out, prefix, None).map(|_| ())
    }

    /// The declared contracts, a declared body's own line only where
    /// `related`, when given, holds its entry. Returns how many it left out.
    pub fn write_declared_contracts_among(
        &self, out: &mut impl Write, prefix: &str, related: Option<&BTreeSet<Address>>,
    ) -> io::Result<usize> {
        let entries: Option<BTreeSet<String>> = related.map(|related| {
            related.iter().map(|&entry| ir_analysis::Pc::from(entry).to_string()).collect()
        });
        let mut omitted = 0;
        for line in self.declared_contracts {
            let entry = line.strip_prefix(ir_index::whole::DECLARED_BODY_PREFIX).and_then(|rest| rest.split_once(": ")).map(|(pc, _)| pc);
            if let (Some(entries), Some(entry)) = (&entries, entry) && !entries.contains(entry) {
                omitted += 1;
                continue;
            }
            writeln!(out, "{prefix}{line}")?;
        }
        Ok(omitted)
    }
}

/// All borrowed IR, sites and logical observations describe one guest address space.
/// `analysis` and `provenance` must describe `functions` exactly, not the discovery
/// view unless it is being analyzed unchanged. `frame` is the contract used by `analysis`.
/// `memory` identifies the boundary register-visibility assumption of the supplied L1;
/// focused slices additionally label their independently selected bus/RAM policy.
/// The immutable literals in `analysis` must use the same readonly ranges as `image`.
pub struct Input<'a> {
    pub module: &'a str,
    /// Stable target identifiers shared with project manifests and index headers.
    pub isa: &'a str,
    pub abi_name: &'a str,
    pub abi: &'a Abi<'a>,
    pub image: Image<'a>,
    pub discovery: &'a Discovery,
    pub view: IrView,
    pub functions: &'a BTreeMap<Address, Function>,
    pub provenance: &'a BTreeMap<Address, Provenance>,
    pub analysis: &'a Analysis,
    pub memory: MemoryContract,
    pub frame: FrameContract,
    pub limits: Limits,
    pub supplements: Supplements<'a>,
}

impl Input<'_> {
    /// Show modeled FP-control guards apart from unsupported instructions.
    pub fn write_mxcsr_guards(&self, out: &mut impl Write) -> io::Result<()> {
        let mut functions = std::collections::BTreeSet::new();
        let mut sites = 0;
        for d in &self.discovery.diagnostics {
            if d.kind == DiagnosticKind::MxcsrControlGuard
                && self.supplements.report_roots.is_none_or(|roots| roots.contains(&d.function))
            {
                sites += 1;
                functions.insert(d.function);
            }
        }
        if sites != 0 {
            writeln!(out, "  MXCSR-control guards: {sites} sites in {} functions (--assume-default-mxcsr under the default-control precondition)", functions.len())?;
        }
        Ok(())
    }

    /// Declared bodies actually used by this function's analysis, including its own.
    pub fn declared_dependencies<'a>(&'a self, entry: Address, effects: &'a effects::Effects)
        -> impl Iterator<Item = (Address, &'a str)> + 'a {
        (!self.supplements.declared_contracts.is_empty()).then_some(entry).into_iter().flat_map(move |entry| {
            std::iter::once(entry)
                .chain(effects.transitive_callees.iter().copied().filter(move |&callee| callee != entry))
        })
            .filter_map(|at| {
                self.supplements.declared_evidence(self.discovery, at).map(|evidence| (at, evidence))
            })
    }

    /// Mark live effects that rely on a declaration, naming the declaration and its evidence.
    pub fn write_declared_dependencies(&self, out: &mut impl Write, entry: Address, effects: &effects::Effects)
        -> io::Result<()> {
        for (at, evidence) in self.declared_dependencies(entry, effects) {
            let via = if at == entry { "" } else { " via callee" };
            writeln!(out, "  declared-contract{via} {}: {evidence}", ir_analysis::Pc::from(at))?;
        }
        Ok(())
    }

    pub(crate) fn proved_receipt_dependencies<'a>(&'a self, entry: Address, effects: &'a effects::Effects)
        -> impl Iterator<Item = (Address, &'a str)> + 'a {
        self.supplements.proved_receipts.filter(|receipts| !receipts.is_empty()).into_iter()
            .flat_map(move |_| std::iter::once(entry)
                .chain(effects.transitive_callees.iter().copied().filter(move |&callee| callee != entry)))
            .filter_map(|at| self.supplements.proved_receipt_evidence(self.discovery, at).map(|digest| (at, digest)))
    }

    pub fn write_proved_receipt_dependencies(&self, out: &mut impl Write, entry: Address, effects: &effects::Effects)
        -> io::Result<()> {
        for (at, digest) in self.proved_receipt_dependencies(entry, effects) {
            let via = if at == entry { "" } else { " via callee" };
            writeln!(out, "  proved-receipt{via} {}: SHA-1 {digest}", ir_analysis::Pc::from(at))?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum SliceDirection {
    Backward,
    Forward,
}

/// Query dependence at one site in the exact analyzed IR. A frame supplied in the
/// memory policy must be the frame for this exact function.
#[derive(Clone, Copy, Debug)]
pub struct Focus<'a> {
    pub function: Address,
    pub seed: Site,
    pub direction: SliceDirection,
    pub policy: MemoryPolicy<'a>,
    pub label: &'a str,
}

/// Write one object and one line feed. Callers can append labeled architecture-specific
/// records (for example trace event identities) without modifying the generic records.
pub fn write_row(out: &mut impl Write, row: &Value) -> io::Result<()> {
    if !row.is_object() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "dossier record is not an object"));
    }
    serde_json::to_writer(&mut *out, row)?;
    out.write_all(b"\n")
}

/// Present the supplied L1 and analysis results without running discovery, saturation
/// or a solver. Only individual records are materialized for serialization.
pub fn write(out: &mut impl Write, input: &Input<'_>) -> io::Result<()> {
    let effects = effects::summarize_with_memory(input.functions, input.analysis, input.abi, input.memory)
        .map_err(io::Error::other)?;
    let layout = Layout::build(input.analysis).map_err(io::Error::other)?;
    write_header(out, input)?;
    if let Some(log) = input.supplements.summary { write_summary_sites(out,input,log)?; }
    function::write(out, input, &layout, &effects)?;
    if input.supplements.emit_ir {
        let mut bytes = Vec::new();
        for &function in input.functions.keys() {
            bytes.clear();
            crate::brief::write_ir_with_layout(&mut bytes, input, function, &layout)?;
            let ir = std::str::from_utf8(&bytes).map_err(io::Error::other)?;
            write_row(out, &json!({"kind": "annotated_l1", "function": address(function), "ir": ir}))?;
        }
    }
    let globals = globals::aggregate(input.analysis, input.functions, &effects);
    objects::write(out, input, &layout, &globals)?;
    if let Some(project) = input.supplements.project {
        crate::render::write_dossier(out, project, &globals, input.analysis)?;
    }
    for edge in input.discovery.edges() {
        write_edge(out, input, edge)?;
    }
    let mut diagnostics: Vec<_> = input.discovery.diagnostics.iter().collect();
    diagnostics.sort_unstable();
    for diagnostic in diagnostics {
        write_diagnostic(out, diagnostic)?;
    }
    Ok(())
}

fn analyzed_ir(input:&Input<'_>) -> &'static str {
    if input.supplements.summary.is_some() { "l3_conditional_projection" } else { input.view.name() }
}

fn write_summary_sites(out:&mut impl Write, input:&Input<'_>, log:&ir_analysis::view::SummaryLog<'_>) -> io::Result<()> {
    for (caller,a) in &log.applied {
        write_row(out,&json!({"kind":"summary_inline","caller":address(*caller),"callee":address(a.callee),
            "base_view_site":site(a.site),"witness":a.pc.map(address),"guarded_original_fallback":a.guarded,
            "evidence":a.mode.to_string(),"projection":a.projection.contract(),"justification":a.reason}))?;
    }
    for (caller,r) in &log.retained {
        write_row(out,&json!({"kind":"retained_call","caller":address(*caller),"callee":r.callee.map(address),
            "base_view_site":site(r.site),"witness":r.pc.map(address),"reason":r.reason}))?;
    }
    for (&(caller,block),call) in input.analysis.stateful_calls() {
        use ir_analysis::l3::StatefulDisposition;
        let (mode,reason)=match &call.disposition {StatefulDisposition::Applied=>("conditional_interface",None),
            StatefulDisposition::Retained {reason}=>("unknown_boundary",Some(reason))};
        write_row(out,&json!({"kind":"summary_stateful","caller":address(caller),"callee":address(call.callee),
            "site":analyzed_site(input,caller,Site::Term(block)),"status":mode,"reason":reason,
            "verification":call.verification(),"contract":call.contract()}))?;
    }
    Ok(())
}

fn write_header(out: &mut impl Write, input: &Input<'_>) -> io::Result<()> {
    let abi = input.abi;
    let mut mappings: Vec<_> = input.image.mappings.iter().collect();
    mappings.sort_unstable();
    let mut readonly: Vec<_> = input.image.readonly.iter().collect();
    readonly.sort_unstable_by_key(|&&(start, bytes)| (start, bytes.len()));
    write_row(out, &json!({
        "kind": "header",
        "format": FORMAT,
        "module": input.module,
        "isa": input.isa,
        "analyzed_ir": analyzed_ir(input),
        "base_ir": input.view.name(),
        "type_analysis_notice": input.supplements.type_notice,
        "l3_auxiliary_inputs": input.supplements.summary.map(|log|json!({
            "scope":"static incoming ABI argument reads only; not an exhaustive callee/body or substitution proof",
            "max_functions":log.support.limits.map(|l|l.max_functions),
            "max_blocks_per_function":log.support.limits.map(|l|l.max_blocks_per_function),
            "max_indirect_targets":log.support.limits.map(|l|l.max_indirect_targets),
            "scanned":log.support.scanned,"diagnostic":log.support.diagnostic,
            "read_sets":log.support.direct.iter().map(|(at,regs)|json!({"target":address(*at),"regs":regs})).collect::<Vec<_>>(),
        })),
        "l3_projection_contract": input.supplements.summary.map(|log| log.contract()),
        "l3_callees": input.supplements.summary.map(|log| log.counts(input.analysis).iter().map(|(at,(inlined,modeled,retained))| {
            let record=log.bound.get(at).map(|s|&s.record);
            json!({"callee":address(*at),"receipt":record,"scalar_inlines":inlined,"modeled_stateful_interfaces":modeled,"retained_sites":retained})
        }).collect::<Vec<_>>()),
        "rule_packs": match input.view {
            IrView::Canonical => Vec::new(),
            IrView::FactGuided | IrView::Unconditional => vec!["core"],
            IrView::Clean { packs, .. } => packs.names().collect(),
        },
        "reg_names": query::register_names(input),
        "abi": {
            "name": input.abi_name,
            "stack_pointer": abi.stack_pointer.0,
            "stack_alignment_bytes": abi.stack_alignment,
            "call_return_stack_adjust_bytes": abi.call_return_stack_adjust,
            "call_stack_home_bytes": abi.call_stack_home,
            "pointer_width_bits": abi.pointer_width.bits(),
            "pointer_displacement": match abi.pointer_displacement {
                PointerDisplacement::Native => json!({"kind": "native"}),
                PointerDisplacement::SignExtended(word) => json!({"kind": "sign_extended", "word_bits": word.bits()}),
            },
            "argument_regs": regs(abi.args),
            "result_regs": regs(abi.results),
            "fp_argument_regs": regs(abi.fp_args),
            "fp_result_regs": regs(abi.fp_results),
            "argument_bank_layout": match abi.arg_banks {
                ArgBankLayout::Independent => "independent",
                ArgBankLayout::PositionalPaired => "positional_paired",
                ArgBankLayout::LeadingFpPrefix => "leading_fp_prefix",
            },
            "callee_saved_regs": regs(abi.callee_saved),
        },
        "contracts": {
            "aligned_dynamic_loads_assumed": input.supplements.assume_aligned_loads,
            "abi_entry_sp_alignment_seeded": matches!(input.view, IrView::Clean { .. })
                && input.frame == FrameContract::AbiPrivateLocals,
            "private_stack_mem2reg": matches!(input.view, IrView::Clean { private_stack: true, .. })
                .then_some(ir_analysis::view::PRIVATE_STACK_CONTRACT),
            "declared_callee_bodies": input.supplements.declared_contracts,
            "proved_receipt_bodies": input.supplements.proved_receipt_contracts,
            "frame": frame_contract(input.frame),
            "frame_isolation": match input.frame {
                FrameContract::AbiPrivateLocals => "ABI-conforming calls and unrelated ordinary stores cannot alias proved private allocated locals outside the call home area; no unmodeled call-accessible stack storage; conforming callees do not clobber the caller's prologue return-address or callee-saved spill slots through an unrelated lower-local pointer",
                FrameContract::StrictFlatMemory => "no private frame isolation assumed; only native-width affine stack addresses recovered",
            },
            "memory": match input.memory {
                MemoryContract::Normal => "normal",
                MemoryContract::PreciseFaults => "precise_faults",
            },
            "memory_fault_register_snapshot": input.memory == MemoryContract::PreciseFaults,
            "readonly": "caller-guaranteed immutable byte data, independent of decode admission",
            "static": "verified L1 under reported contracts; type and layout evidence are candidates, not source declarations",
            "observed": "individual witnesses only; not exhaustive and not a proof of unreachability",
            "unknown": "missing or unresolved evidence does not prove absence",
            "resolver_completeness": "at the resolver round only; not a claim about the stabilized whole transfer",
            "type_witness_cap_per_claim": ir_analysis::Witnesses::LIMIT,
        },
        "image": {
            "origin": input.image.origin,
            "digest": input.image.digest,
            "mappings": mappings.into_iter().map(|mapping| json!({
                "guest_start": address(mapping.guest),
                "guest_end_exclusive": hex(u128::from(mapping.guest.pc) + u128::from(mapping.len)),
                "file_offset": hex(mapping.file_offset),
                "file_end_exclusive": hex(u128::from(mapping.file_offset) + u128::from(mapping.len)),
                "byte_len": mapping.len,
            })).collect::<Vec<_>>(),
            "readonly_ranges": readonly.into_iter().map(|&(start, bytes)| json!({
                "start": hex(start),
                "end_exclusive": hex(u128::from(start) + bytes.len() as u128),
                "byte_len": bytes.len(),
            })).collect::<Vec<_>>(),
        },
        "limits": {
            "functions": input.limits.max_functions,
            "blocks_per_function": input.limits.max_blocks_per_function,
            "indirect_targets_per_exit": input.limits.max_indirect_targets,
        },
        "discovery_counts": {
            "functions": input.discovery.functions.len(),
            "edges": input.discovery.edges().len(),
            "diagnostics": input.discovery.diagnostics.len(),
        },
        "analyzed_functions": input.functions.len(),
        "supplements": {
            "l1_counts": input.supplements.saturation.is_some(),
            "sat_samples": input.supplements.sat.len(),
            "focus_requests": input.supplements.focus.len(),
            "hardware_mapper": input.supplements.hardware.is_some(),
        },
    }))
}

fn write_edge(out: &mut impl Write, input: &Input<'_>, edge: &DiscoveredEdge) -> io::Result<()> {
    // Static targets of a canonical computed call are independent callees, not local jumps.
    let computed_call = matches!(edge.analysis_site, Some(Site::Term(block)) if input.discovery.functions
        .get(&edge.function).and_then(|f| f.blocks.get(block.0 as usize))
        .is_some_and(|b| matches!(b.term, Term::Call { .. })));
    let (evidence, transfer, certainty, scope, exhaustive) = match edge.evidence {
        EdgeEvidence::Direct => ("direct", "call", "static_target", "original_transfer", None),
        EdgeEvidence::RomStatic { exhaustive } if computed_call => {
            ("rom_static", "computed_call", "static_candidate", "computed_call_site", Some(exhaustive))
        }
        EdgeEvidence::RomStatic { exhaustive } => {
            ("rom_static", "local_indirect_jump", "static_candidate", "resolver_round_residual", Some(exhaustive))
        }
        EdgeEvidence::SatExhaustive => {
            ("sat_exhaustive", "local_indirect_jump", "proved_projection_target", "resolver_round_residual", Some(true))
        }
        EdgeEvidence::ExternallyResolved { exhaustive } => {
            ("externally_resolved", "local_indirect_jump", "caller_resolver_candidate", "resolver_round_residual", Some(exhaustive))
        }
        EdgeEvidence::Dynamic(ObservedTargetKind::SameFunction) => {
            ("dynamic", "local_indirect_jump", "observed", "one_witness", None)
        }
        EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry) => {
            ("dynamic", "observed_function_entry", "observed", "one_witness", None)
        }
        EdgeEvidence::ObservedReturn => ("dynamic", "machine_return", "observed", "one_witness", None),
        EdgeEvidence::ProjectHint { origin, kind } => (
            "project_hint", crate::render::transfer(kind),
            crate::render::origin(origin), "non_exhaustive_candidate", Some(false),
        ),
    };
    write_row(out, &json!({
        "kind": "edge",
        "function": address(edge.function),
        "source": address(edge.source),
        "window": address(edge.window),
        "window_site": site(edge.site),
        "canonical_site": edge.analysis_site.map(|where_| {
            sited(input.discovery.provenance.get(&edge.function), where_)
        }),
        "target": address(edge.target),
        "target_is_discovered_function_entry": input.discovery.functions.contains_key(&edge.target),
        "transfer": transfer,
        "evidence": evidence,
        "certainty": certainty,
        "scope": scope,
        "residual_exhaustive": exhaustive,
        "witness": edge.evidence.is_observed().then(|| json!({
            "source": address(edge.source),
            "target": address(edge.target),
        })),
    }))
}

fn write_diagnostic(out: &mut impl Write, diagnostic: &Diagnostic) -> io::Result<()> {
    let (kind, message, certainty): (&str, Option<&str>, &str) = match &diagnostic.kind {
        DiagnosticKind::Unavailable => ("unavailable", None, "unknown"),
        DiagnosticKind::DecodeFailed(msg) => ("decode_failed", Some(msg), "unknown"),
        DiagnosticKind::InvalidLift(msg) => ("invalid_lift", Some(msg), "unknown"),
        DiagnosticKind::UnsupportedInstruction => ("unsupported_instruction", None, "unknown"),
        DiagnosticKind::MxcsrControlGuard => ("mxcsr_control_guard", Some("--assume-default-mxcsr omits the guard under the default-control precondition"), "modeled"),
        DiagnosticKind::InvalidTarget => ("invalid_target", None, "unknown"),
        DiagnosticKind::FunctionLimit => ("function_limit", None, "unknown"),
        DiagnosticKind::BlockLimit => ("block_limit", None, "unknown"),
        DiagnosticKind::IndirectLimit => ("indirect_limit", None, "unknown"),
        DiagnosticKind::IndirectAnalysisLimit => ("indirect_analysis_limit", None, "unknown"),
        DiagnosticKind::ReadOnlyBytesUnavailable => ("readonly_bytes_unavailable", None, "unknown"),
        DiagnosticKind::ValueAnalysisFailed(msg) => ("value_analysis_failed", Some(msg), "unknown"),
        DiagnosticKind::ResolverFailed(msg) => ("resolver_failed", Some(msg), "unknown"),
        DiagnosticKind::ResolverStopped(stop) => ("resolver_stopped", Some(stop.reason()), "unknown"),
        DiagnosticKind::MachineReturn => ("machine_return", None, "proved_under_abi"),
        DiagnosticKind::ResidualIndirect => ("residual_indirect", None, "unknown"),
        DiagnosticKind::ObservedGuard => ("observed_guard", None, "observed"),
        DiagnosticKind::ObservedExternalEntry => ("observed_external_entry", None, "observed"),
    };
    write_row(out, &json!({
        "kind": "diagnostic",
        "code": kind,
        "certainty": certainty,
        "scope": "discovery",
        "function": address(diagnostic.function),
        "source": address(diagnostic.source),
        "target": diagnostic.target.map(address),
        "message": message,
    }))
}

pub(crate) fn hex(value: impl std::fmt::LowerHex) -> String {
    format!("0x{value:x}")
}

pub(crate) fn address(address: Address) -> Value {
    json!({"context": address.context.0, "pc": hex(address.pc)})
}

fn site(site: Site) -> Value {
    match site {
        Site::Inst(block, inst) => json!({"kind": "inst", "block": block.0, "inst": inst}),
        Site::Term(block) => json!({"kind": "term", "block": block.0}),
    }
}

fn sited(provenance: Option<&Provenance>, where_: Site) -> Value {
    const PC_LIMIT: usize = 16;
    let bundle = provenance.and_then(|provenance| provenance.get(&where_))
        .filter(|bundle| !bundle.is_empty());
    let pcs = bundle.map(|bundle| {
        let last = bundle.len() - 1;
        let mut pcs: Vec<_> = bundle[..last.min(PC_LIMIT - 1)].iter().map(|source| address(source.address)).collect();
        pcs.push(address(bundle[last].address));
        pcs
    });
    json!({
        "site": site(where_),
        "pcs": pcs,
        "pcs_omitted": bundle.map(|bundle| bundle.len().saturating_sub(PC_LIMIT)),
    })
}

fn analyzed_site(input: &Input<'_>, function: Address, where_: Site) -> Value {
    sited(input.provenance.get(&function), where_)
}

fn regs<'a>(regs: impl IntoIterator<Item = &'a ir_core::ast::RegId>) -> Vec<u16> {
    regs.into_iter().map(|reg| reg.0).collect()
}

fn frame_contract(contract: FrameContract) -> &'static str {
    match contract {
        FrameContract::AbiPrivateLocals => "abi_private_locals",
        FrameContract::StrictFlatMemory => "strict_flat_memory",
    }
}
