//! `custom-ir n64`: inspect the big-endian boot payload under the explicitly
//! printed boot mapping. No execution, decompression, PIF boot simulation or
//! implicit ROM search.
use arch_common::Lifted;
use arch_common::registers::mips::MIPS;
use arch_common::abi::O32;
use ir_report::{brief, dossier::Image, dossier::ImageMapping, dossier::Input, dossier::query_focus};
use ir_analysis::{view::IrView, discover::{Discovery, Limits, discover}, frame::FrameContract, project::{CodeRange, Project}, view::prepare_module};
use ir_index::{AnalysisAssumptions, BootMemory, Header, ImageAdmission, ImagePlacement, Index, SemanticContract, driver::{self, DriverTiming, IndexOptions}, whole};
use ir_core::provenance::Address;
use ir_passes::saturate::RulePacks;
use std::{
    collections::BTreeMap, error::Error, ffi::OsString, fs,
    io::{self, Write},
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
    time::Instant,
};

use crate::format::Format;
use crate::inspect::{options::View, slice_view, specialize_view};

pub mod dossier;
pub mod fixture;
use ir_image::n64 as image;
pub(crate) mod learning;
mod report;

pub const USAGE: &str = "\
Inspect big-endian VR4300 code in an N64 boot payload without running the ROM.
Usage: custom-ir n64 (PATH | --n64 PATH | --fixture) [OPTIONS]
       custom-ir inspect --n64 PATH [OPTIONS]
Example: custom-ir n64 --fixture --format brief --root-only

Input and roots
  PATH | --n64 PATH            Put a bare path first. Accepts z64, v64 or n64 byte order
                               (64 MiB maximum). Maps up to 1 MiB from ROM offset 0x1000
                               at the CIC-adjusted header entry. No decompression or ROM scan.
  --fixture                    Use the built-in immutable example at 0x80001000.
  --entry HEX[/ctx0]           Start at a 4-byte-aligned guest PC within the mapping.
                               Use a 32-bit or sign-extended address, not a file offset.
                               Default: effective boot entry plus any project entries.
  --symbol NAME                Select one named --project entry instead of --entry.
  --max-functions N            Positive discovery limit (default 16; no default function
                               cap when indexing). Up to 4096 blocks per function.
  -h, --help                   Show this help (on stderr with dossier output).

Reports and files
  --format text|brief|pseudo|pseudo-json|dossier|ir-json|json|ir
       text (default) reports analysis; brief includes annotated L1 intermediate code.
       pseudo and pseudo-json show pseudocode; ir-json gives structured L1.
       --dossier is shorthand for --format dossier (newline-delimited JSON).
       Use json only for directional slices and ir only for specialization.
  --verbose                    Expand brief details or list all modeled callees in pseudocode.
  --summary-only               Brief: keep evidence and function headers, omit L1 blocks.
  --root-only                  Show only root bodies in brief, pseudo, pseudo-json or ir-json.
                               With --index, also skip lifting non-root bodies.
  --index FILE                 Add index evidence to those four formats. The ROM and boot
                               memory assumptions must match. With --root-only and no offline
                               query, --query-index also selects this index for a live image.
  --emit-ir                    Text: print L1 instead of inferring types. Dossier: add annotated
                               L1 records. Brief already includes L1.
  --export-ir FILE             Write the canonical entry as parseable ir-core text. Replaces
                               FILE unless patched. Omit --emit-ir and alignment or boot
                               immutability assumptions. Use the default text format.
  --patch FILE                 Apply a matching patch_set v1 JSON in memory and inspect from
                               --entry. No index joins, projects, immutable ranges, traces,
                               slices, --summary-only or specialization. Export to a new file.
  --overlay PATH               Show names and notes in brief or pseudocode (default: the
                               project's overlay.json if present).
  --allow-sha1-mismatch        Accept another image's overlay for display only. Names may be wrong.
  --trace FILE                 Show runtime observations from a matching trace in pseudocode.

Analysis and display
  --view canonical|guided|clean
       canonical (default) uses discovery L1. guided simplifies with inferred facts.
       clean uses ABI and target-specific rewrites.
  --mem2reg                    Promote private stack slots to values. Assumes nonfaulting RAM
                               with no other observers. Implies clean; not with --pseudo-strict.
  --assume-aligned-loads       Omit load alignment traps. Assumes naturally aligned loads.
  --pseudo-strict              Preserve L1 statements and control flow in pseudocode.
  --smt-prune                  Try to prove dead branches and constants in non-strict pseudocode.
                               Disabled with declared bodies. Skips functions over 256 blocks
                               or 4096 instructions.
  --around-pc HEX[/ctx0]       Focus --format pseudo on blocks near a PC, or use --blocks.
  --blocks bbN,bbM,...         Show specific decimal L1 block IDs (bb prefix optional).
  --radius-blocks N            Graph distance from PC or slice seeds (0 = seeds only).
                               Default: 2 for --around-pc, unrestricted for a slice.
  --limit-blocks N             Positive pseudo block cap. Alone, start at the entry block.
                               Pseudo slices default to 24 blocks if neither limit is set.
  --slice SEED                 Brief: mark dependencies at the root. Repeat for more seeds:
                               return, reg:NAME, reg:ID, site:bN:I or site:bN:term (also bbN).
                               Quote register names with a dollar sign, e.g. 'reg:$v0'.
  --slice-only                 Brief with --slice: show a non-executable excerpt. No matching
                               sites means no L1 blocks. Not with --summary-only.
  --slice-to SPEC              Trace backward to possible causes in one root.
  --slice-from SPEC            Trace forward to possible effects. Choose one direction and
                               text, json or pseudo. See inspect --help for SPEC syntax.
  --specialize [REG=VAL]       Propagate constants in one canonical root. Repeat for more
                               entry bindings, e.g. '$a0=3'. Use decimal or 0xHEX values.
                               Output: verified residual L1 in text, ir, pseudo or ir-json.
  --closed-image               Specialize assuming flat byte RAM, nonmutating inputs,
                               fault-free unobserved immutable reads and exact local calls.
                               Not with --project.
  --probe                      Prove word identities before replacing expressions.
  --saturate                   Apply algebraic rewrites and --probe during specialization.

Boot memory and indexing
  Boot RAM is mutable by default. Discovery allows 32 indirect targets per site,
  or 128 with an explicit boot immutability assumption.
  --immutable-boot-payload     Assume the entire mapped ROM payload never changes.
  --immutable-boot-rodata START..END
       Assume only these hex guest ranges are immutable (end excluded). Repeat for disjoint
       ranges within the mapping. Not with --immutable-boot-payload or project memory ranges.
  --project DIR                Load matching entries, code limits and contracts. The
                               immutable-boot-ranges contract makes listed immutable ranges
                               available for analysis. declared-callee-contracts replaces
                               analyzed bodies with project declarations.
  --index-all --index-out FILE Replace FILE with a canonical index of reachable boot code,
                               including project entries. Omit --format and report options.
  --index-seed-parameter-tables
       Add candidate roots from immutable tables used by the code. Requires a ROM index
       build and a project with explicit code and immutable-boot-ranges.";

/// The `custom-ir n64` usage. Shared indexing flags live in `custom-ir inspect --help`.
pub fn usage(out: &mut impl Write) -> io::Result<()> {
    writeln!(out, "{USAGE}\nFor shared indexing flags (--index-all, --project, ...), see `custom-ir inspect --help`.")
}

enum Boot {
    Fixture(Vec<u8>),
    Rom(image::Image),
}

struct Scan<'a> {
    image: Image<'a>,
    admission: ImageAdmission,
    project: Option<&'a Project>,
    rom: Option<&'a image::Image>,
    frame: FrameContract,
    index: Option<&'a brief::CalleeIndex>,
    overlay: Option<&'a ir_index::overlay::Overlay>,
    trace: Option<ir_report::pseudo::TracePresentation<'a>>,
}

const BOOT_DECODE_ONLY: &str = "n64_rom_normalized_z64_boot_decode_only";

fn discovery_limits(max_functions: Option<usize>, indexing: bool) -> Limits {
    // O32 alignment checks split a load or store across multiple blocks.
    Limits { max_functions: max_functions.unwrap_or(if indexing { usize::MAX } else { 16 }),
        max_indirect_targets: 32, ..Limits::default() }
}

pub(crate) fn check_index_contracts(indexed: ImagePlacement, live: ImagePlacement) -> Result<(), String> {
    ir_sdk::index::check_n64_index_contracts(indexed, live).map_err(|e| e.to_string())
}

fn mips_view(view: View) -> IrView {
    match view {
        View::Canonical => IrView::Canonical,
        View::Guided => IrView::FactGuided,
        View::Clean { private_stack } => IrView::Clean { private_stack, packs: RulePacks::for_mips() },
    }
}

fn apply_view_contract(view: &mut IrView, project: Option<&Project>, frame: FrameContract) -> Result<(), String> {
    if let IrView::Clean { packs, private_stack } = view {
        if *private_stack && frame != FrameContract::AbiPrivateLocals {
            return Err("--mem2reg requires the abi-private-locals project contract".into());
        }
        if let Some(selected) = project.and_then(|p| p.manifest.selected_rule_packs()) {
            *packs = selected;
        }
    }
    Ok(())
}

pub(crate) fn inspect_bound(
    out: &mut impl Write, rom: &image::Image, digest: &str, entry: Address,
    options: crate::inspect::options::Options, resources: crate::inspect::bound::Resources<'_>,
    audit: Option<crate::inspect::l3_audit::Audit<'_>>,
) -> Result<(), String> {
    let span = rom.kernel_range();
    if entry.context != MIPS || !entry.pc.is_multiple_of(4) || !span.contains(&entry.pc) {
        return Err(format!("entry {:#x}/ctx{} outside admitted boot code; use a 4-byte-aligned PC in {:#x}..{:#x} with context 0", entry.pc, entry.context.0, span.start, span.end));
    }
    if boot_subranges(resources.project, Some(rom))?.is_some() {
        return Err("bound N64 inspection does not support the immutable-boot-ranges contract".into());
    }
    let aligned = options.assume_aligned_loads;
    let mut view = mips_view(options.view);
    let frame = resources.project.and_then(|p| p.manifest.frame_contract()).unwrap_or_default();
    apply_view_contract(&mut view, resources.project, frame)?;
    let mapping = ImageMapping { guest: rom.entry, file_offset: image::BOOT_START as u64, len: span.end - span.start };
    let code = [CodeRange { context: MIPS.0, start: span.start, end: span.end }];
    let restricted = resources.project.filter(|project| !project.manifest.code.is_empty()).map(|project| project.intersect_code(&code));
    let code = restricted.as_deref().unwrap_or(&code);
    let max_functions = options.index.max_functions_explicit.then_some(options.limits.max_functions);
    let export_ir = options.export_ir;
    let pinned_export_ir = options
        .pinned_export_ir
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .take();
    inspect(out, &[entry], discovery_limits(max_functions, false), Output {
        format: options.format, view, emit_ir: options.emit_ir, export_ir, pinned_export_ir, export_exclusive: options.export_exclusive, verbose: options.verbose,
        strict: options.pseudo_strict, smt_prune: options.smt_prune, root_only: options.root_only, aligned,
        slices: Vec::new(), slice_only: false, summary_only: false,
        direction_slice: options.direction_slice, specialize: options.specialize,
        around_pc: options.around_pc, window_blocks: options.window_blocks,
        window_radius: options.window_radius, window_limit: options.window_limit,
    }, Scan {
        image: Image { origin: BOOT_DECODE_ONLY, digest: Some(digest), mappings: &[mapping], readonly: &[],
            readonly_contract: Default::default(),
            placement: ImagePlacement::MappedBoot { entry: rom.entry.pc, memory: BootMemory::Mutable } },
        admission: ImageAdmission::from_ranges(code, &[]),
        project: resources.project, rom: Some(rom),
        frame,
        index: resources.index, overlay: resources.overlay, trace: resources.trace,
    }, |at| {
        let Some(end) = code_end(code, at) else { return Ok(None) };
        rom.decode_with_contract(at, Some(end), aligned)
    }, audit).map_err(|e| e.to_string())
}

impl Scan<'_> {
    fn discover(
        &self,
        roots: &[Address],
        limits: Limits,
        decode: impl FnMut(Address) -> Result<Option<Lifted>, String>,
    ) -> Result<Discovery, String> {
        match self.project {
            Some(project) => project.discover(roots, &O32, self.image.readonly, limits, decode, None),
            None => discover(roots, &O32, self.image.readonly, limits, decode, None),
        }
    }
}

fn code_end(code: &[CodeRange], addr: Address) -> Option<u64> {
    if addr.context != MIPS || !addr.pc.is_multiple_of(4) {
        return None;
    }
    let word_end = addr.pc.checked_add(4)?;
    let end = code.partition_point(|range| (range.context, range.start) <= (addr.context.0, addr.pc));
    let range = code.get(end.checked_sub(1)?)?;
    (range.context == addr.context.0 && word_end <= range.end).then_some(range.end)
}

fn register_width(reg: ir_core::ast::RegId) -> Option<ir_core::ast::Width> {
    arch_common::Lifter::register(&arch_mips::Vr4300, reg).map(|described| described.width)
}

struct Output {
    format: Format,
    view: IrView,
    emit_ir: bool,
    export_ir: Option<PathBuf>,
    pinned_export_ir: Option<ir_core::io::PinnedOutput>,
    export_exclusive: bool,
    verbose: bool,
    strict: bool,
    smt_prune: bool,
    root_only: bool,
    aligned: bool,
    slices: Vec<String>,
    slice_only: bool,
    summary_only: bool,
    direction_slice: Option<slice_view::Query>,
    specialize: specialize_view::Query,
    around_pc: Option<ir_index::overlay::PcSelector>,
    window_blocks: Option<std::collections::BTreeSet<usize>>,
    window_radius: Option<usize>,
    window_limit: Option<usize>,
}

pub(super) fn address(s: &str) -> Result<ir_index::GuestCodePc, String> {
    let selector = ir_index::overlay::PcSelector::parse(s).ok_or_else(|| format!("invalid entry {s:?}; expected a hexadecimal N64 guest PC, optionally followed by /ctx0"))?;
    ir_index::GuestCodePc::resolve(&O32, selector)
}

// Manifest memory entries normally only *restrict* independently admitted bytes.
// Grant immutability to boot RAM only under the separate, image-bound opt-in.
type BootSpans<'a> = Vec<(u64, &'a [u8])>;
fn boot_subranges<'a>(project: Option<&Project>, rom: Option<&'a image::Image>) -> Result<Option<BootSpans<'a>>, String> {
    ir_sdk::index::n64_boot_subranges(project, rom).map_err(|e| e.to_string())
}

/// A qualified name must agree with the project at the selected PC. A bare
/// explicit symbol is never parsed as a PC, even if its spelling is aligned.
fn qualified_project_site(text: &str, project: Option<&Project>) -> Result<Option<ir_index::GuestSite>, String> {
    let Some((name, _)) = text.rsplit_once('@') else { return Ok(None) };
    let Some(pc) = ir_index::overlay::PcSelector::function(text)? else { return Ok(None) };
    let site = ir_index::GuestSite::resolve(&O32, pc)?;
    if project.and_then(|p| p.entries.get(&site.code().address())).map(String::as_str) != Some(name) {
        return Err(format!("no matching project entry at {text:?}"));
    }
    Ok(Some(site))
}

/// Only an automatic selector gives aligned PCs priority over bare project names.
pub(super) fn automatic<'a>(text: &'a str, project: Option<&Project>) -> Result<crate::check::ElfRoot<'a>, String> {
    use crate::check::ElfRoot;
    use ir_index::overlay::PcSelector;
    if let Some(site) = qualified_project_site(text, project)? {
        return Ok(ElfRoot::Entry(site));
    }
    let candidate = PcSelector::function(text)?.or_else(|| PcSelector::parse(text));
    let Some(pc) = candidate else { return Ok(ElfRoot::Symbol(text)) };
    if pc.context.is_none() && !pc.pc.is_multiple_of(4)
        && project.is_some_and(|p| p.entries.values().any(|name| name == text)) {
        ir_index::GuestDataAddr::resolve(&O32, pc.pc)?;
        return Ok(ElfRoot::Symbol(text));
    }
    Ok(ElfRoot::Entry(ir_index::GuestSite::resolve(&O32, pc)?))
}

pub(super) fn project_entry(name: &str, project: Option<&Project>) -> Result<ir_index::GuestCodePc, String> {
    let mut matching = project.into_iter().flat_map(|p| p.entries.iter())
        .filter_map(|(&address, text)| (text == name).then_some(address));
    if let Some(root) = matching.next() {
        if matching.next().is_some() { return Err(format!("ambiguous project entry {name:?}")); }
        return ir_index::GuestCodePc::resolve(&O32, ir_index::overlay::PcSelector { pc: root.pc, context: Some(root.context.0) });
    }
    if let Some(site) = qualified_project_site(name, project)? {
        return Ok(site.code());
    }
    Err(format!("no N64 project entry named {name:?}; select a mapped boot PC or a name from the matching project"))
}

fn inspect(
    out: &mut impl Write,
    roots: &[Address],
    limits: Limits,
    output: Output,
    scan: Scan<'_>,
    decode: impl FnMut(Address) -> Result<Option<Lifted>, String>,
    audit: Option<crate::inspect::l3_audit::Audit<'_>>,
) -> Result<(), Box<dyn Error>> {
    let entry = roots[0];
    let transform = output.direction_slice.is_some() || output.specialize.enabled();
    if output.specialize.closed_image && scan.project.is_some() {
        return Err("--closed-image cannot be combined with --project; omit --closed-image to keep the project assumptions".into());
    }
    let indexed_roots = output.root_only && scan.index.is_some() || transform;
    let limits = crate::inspect::root_limits(limits, roots, indexed_roots);
    let mut decode = decode;
    if output.format == Format::Text && !transform {
        writeln!(
            out,
            "Root {:#018x}; limits: {} functions, {} lifted blocks/function, {} indirect targets/site",
            entry.pc, limits.max_functions, limits.max_blocks_per_function, limits.max_indirect_targets
        )?;
    } else if output.format == Format::Brief && output.verbose {
        writeln!(out, "Root {:#018x}", entry.pc)?;
    }
    if output.export_ir.is_some() && scan.project.is_some_and(|p| p.contracts.contains_key(&entry)) {
        return Err("standalone IR export cannot encode a declared body assumption".into());
    }
    let mut declared_contracts = Vec::new();
    let bodies = driver::declared_bodies(scan.project.filter(|_| output.export_ir.is_none()), &O32,
        &register_width, &mut declared_contracts)?;
    let register_declarations = driver::declaration_identities(&bodies, &driver::declared_allocators(scan.project));
    let non_ram = slice_view::non_ram(scan.project, true);
    let frame = if let Some(query) = &output.direction_slice {
        query.frame(scan.frame, scan.project, matches!(output.view, IrView::Clean { private_stack: true, .. }))
    } else { scan.frame };
    let tails_enabled = output.direction_slice.is_none()
        || output.direction_slice.as_ref().is_some_and(|query| slice_view::generic_reason(non_ram, frame, query.memory()).is_none());
    let tails = ir_analysis::discover::Tails { contract: frame, enabled: tails_enabled, ..ir_analysis::discover::Tails::REFUSED };
    if let Some(audit) = audit {
        return Ok(audit.run(crate::inspect::l3_audit::Source {
            entry, abi: &O32, view: output.view, readonly: scan.image.readonly, project: scan.project,
            bodies: &bodies, limits, tails, resolve_indirect: false, restrict_support: false,
        }, |_, at| decode(at))?);
    }
    let executable = output.specialize.enabled() && !(output.format.is_pseudo_family() && !output.strict
        && frame == ir_analysis::frame::FrameContract::AbiPrivateLocals);
    let widths = if executable { crate::eval_lift::token_widths(&O32, &arch_mips::Vr4300) } else { vec![] };
    let observation = crate::eval_status::replay(crate::eval_status::layout(false, &widths));
    let mut scoped = |root, at| {
        if indexed_roots && !roots.contains(&root) { return Ok(None); }
        let mut unit = decode(at)?;
        if executable && let Some(unit) = &mut unit { crate::eval_lift::preserve_uses(unit, &widths)?; }
        Ok(unit)
    };
    let d = if let Some(project) = scan.project {
        if output.specialize.enabled() {
            project.discover_with_declared_observed(roots, &O32, scan.image.readonly, limits, &mut scoped, None, &bodies, tails, &observation)?
        } else {
            project.discover_with_declared(roots, &O32, scan.image.readonly, limits, &mut scoped, None, &bodies, tails)?
        }
    } else if output.specialize.enabled() {
        ir_analysis::discover::discover_scoped_observed(roots, &O32, scan.image.readonly, limits, &mut scoped, None, tails, &observation)?
    } else if indexed_roots {
        ir_analysis::discover::discover_scoped(roots, &O32, scan.image.readonly, limits, &mut scoped, None, tails)?
    } else { scan.discover(roots, limits, &mut decode)? };
    let view = output.view;
    let mut slice_window: Option<ir_report::pseudo::PseudoWindow> = None;
    let mut slice_memory: Option<ir_passes::MemoryContract> = None;
    if transform {
        let function = d.function(&entry).ok_or_else(|| format!("no lifted root function at {}; check the selected entry and mapped boot code", ir_analysis::Pc::from(entry)))?;
        let names = scan.project.map(|p| &p.entries);
        if let Some(query) = &output.direction_slice {
            if d.is_declared(entry) {
                return Err("directional slicing requires a lifted L1 body, not a declared replacement".into());
            }
            let source = d.source(&entry).ok_or("lifted root has no provenance map")?;
            let selected;
            let (function, source) = if view == IrView::Canonical { (function, source) } else {
                selected = ir_analysis::view::prepare(function, source, &O32, frame, view)?;
                (&selected.0, &selected.1)
            };
            let name = names.and_then(|m| m.get(&entry)).unwrap_or(&function.name);
            let report = slice_view::run(slice_view::Body {
                entry, name, function, source, discovery: &d, lifter: &arch_mips::Vr4300, abi: &O32,
                view, frame, memory: query.memory(), image_contract: scan.image.origin, aligned_loads: output.aligned,
                non_ram,
            }, query)?;
            if output.format != Format::Pseudo {
                return Ok(report.write(out, output.format == Format::Json)?);
            }
            slice_memory = Some(query.memory());
            slice_window = Some(report.pseudo_window(output.window_radius, output.window_limit));
        } else {
        return Ok(specialize_view::write(out, &output.specialize, output.format, specialize_view::Context {
            entry, observation: &observation, module: dossier::MODULE, image: scan.image, initial_data: &[], target: (dossier::ISA, O32.name),
            lifter: &arch_mips::Vr4300, abi: &O32, discovery: &d, names, reg_names: &dossier::reg_name,
            frame, limits, aligned_loads: output.aligned, verbose: output.verbose,
            assume_default_mxcsr: ir_index::MxcsrAssumption::Checked,
            strict: output.strict, smt_prune: output.smt_prune,
        }, &mut |_, _| None)?);
        }
    }
    let pseudo_window = if let Some(window) = slice_window {
        Some(window)
    } else if let Some(sel) = output.around_pc {
        let site = ir_index::GuestSite::resolve(&O32, sel)?;
        let resolved = site.selector();
        Some(ir_report::pseudo::PseudoWindow::AroundPc {
            pc: resolved.pc,
            context: resolved.context.map(ir_core::ast::ContextId),
            radius_blocks: output.window_radius.unwrap_or(2),
            limit_blocks: output.window_limit,
        })
    } else if let Some(blocks) = &output.window_blocks {
        Some(ir_report::pseudo::PseudoWindow::Blocks {
            blocks: blocks.clone(),
            limit_blocks: output.window_limit,
        })
    } else {
        output
            .window_limit
            .map(|limit| ir_report::pseudo::PseudoWindow::Head { limit_blocks: limit })
    };
    let mut prepared = prepare_module(&d, &O32, frame, view)?;
    if let Some(path) = &output.export_ir {
        return if let Some(pinned) = output.pinned_export_ir {
            Ok(crate::emit::export_pinned(pinned, entry, &prepared)?)
        } else if output.export_exclusive {
            Ok(crate::emit::export_exclusive(path, entry, &prepared)?)
        } else {
            Ok(crate::emit::export(path, entry, &prepared)?)
        };
    }
    let proofs = output.smt_prune.then(|| crate::inspect::smt_prune::prepare(&mut prepared, &O32, view, frame,
        scan.image.readonly, output.root_only.then_some(roots), !declared_contracts.is_empty()
            || d.bodies.keys().any(|&entry| d.is_declared(entry)), ir_index::MxcsrAssumption::Checked)).transpose()?;
    let supplements = ir_report::dossier::Supplements {
        names: scan.project.map(|p| &p.entries), project: scan.project, declared_contracts: &declared_contracts,
        index: scan.index, assume_aligned_loads: output.aligned, emit_ir: output.emit_ir,
        register_admission: Some(scan.admission),
        register_declarations: &register_declarations,
        report_roots: output.root_only.then_some(roots),
        trace: scan.trace,
        ..Default::default()
    };
    if output.emit_ir && output.format == Format::Text {
        writeln!(out, "// view={view:?}; {}; aligned_loads={}", scan.image.origin, output.aligned)?;
        return Ok(crate::emit::functions(out, &prepared, &d, &supplements)?);
    }
    let (analysis, types) = match prepared.analyze_for_report(&O32,100_000,frame,scan.image.readonly) {
        Err(reason) if output.emit_ir && !output.summary_only && output.slices.is_empty() => return Ok(crate::emit::without_analysis(out,&prepared,&d,&supplements,output.format,&reason)?),
        result => result?,
    };
    let type_notice = (!types.partial_regions.is_empty() || !types.widened_regions.is_empty()
        || !types.reduced_summaries.is_empty() || !types.withheld_summaries.is_empty()).then(|| format!(
        "type-analysis budget: partial types ({} functions in partial regions, {} widened; {} callee summaries reduced, {} withheld). Lifted IR and effects are retained.",
        types.partial_regions.len(), types.widened_regions.len(), types.reduced_summaries.len(), types.withheld_summaries.len(),
    ));
    let supplements = ir_report::dossier::Supplements { type_notice: type_notice.as_deref(), ..supplements };
    let base = dossier::input(&d, &analysis, limits, scan.image);
    let mut input = Input {
        functions:&prepared, provenance:&prepared, view, frame,
        memory: slice_memory.unwrap_or(base.memory),
        supplements: ir_report::dossier::Supplements { reg_names: base.supplements.reg_names, ..supplements },
        ..base
    };
    let compact;
    if output.format == Format::Brief && !output.verbose {
        compact = format!("{} root={:#018x} image={} contract={}", input.module, entry.pc, scan.image.digest.unwrap_or("none"), scan.image.origin);
        input.module = &compact;
    }
    match output.format {
        Format::Pseudo => crate::inspect::write_pseudo(out, &input, ir_report::pseudo::PseudoOptions {
            strict: output.strict, verbose: output.verbose, proofs: proofs.as_ref(),
            window: pseudo_window.as_ref(), window_root: pseudo_window.as_ref().map(|_| entry), ..Default::default()
        }, scan.overlay)?,
        Format::PseudoJson => crate::inspect::write_pseudo_json(out, &input, ir_report::pseudo::PseudoOptions {
            strict: output.strict, verbose: output.verbose, proofs: proofs.as_ref(), ..Default::default()
        }, scan.overlay)?,
        Format::Text => {
            report::show(out, &input)?;
            if output.emit_ir {
                brief::write_all_ir(out, &input)?;
            }
        }
        Format::Brief => {
            let mut focus = Vec::new();
            let mut unmatched = Vec::new();
                for seed in &output.slices {
                    let requests = query_focus(&input, &[entry], seed)?;
                    if requests.is_empty() { unmatched.push(seed); }
                    focus.extend(requests);
                }
            input.supplements.focus = &focus;
            input.supplements.slice_only = output.slice_only;
            input.supplements.summary_only = output.summary_only;
            brief::write_with_verbosity(out, &input, output.verbose)?;
            if let Some(overlay) = scan.overlay { crate::inspect::write_overlay_notes(out, &input, overlay)?; }
            for seed in unmatched {
                writeln!(out, "Focus {seed}: no matching site in the reported L1")?;
            }
        }
        Format::IrJson => ir_report::ir_json::write(out, &input)?,
        Format::Json | Format::Ir => unreachable!("analysis-only format handled before ordinary reports"),
        Format::Dossier => {
            let header = scan.rom.map(|rom| {
                (rom.order.name(), serde_json::json!({
                    "entry": { "context": rom.entry.context.0, "pc": format!("{:#x}", rom.entry.pc) },
                    "title": rom.title,
                    "media": rom.media,
                    "cart_id": rom.code,
                    "region": rom.region,
                    "crc1": format!("{:08x}", rom.crc1),
                    "crc2": format!("{:08x}", rom.crc2),
                }))
            });
            dossier::write(out, input, entry, header)?;
        }
    }
    Ok(())
}

/// Run `custom-ir n64` with its arguments (after the subcommand name). Help for
/// a machine-readable `--dossier` request goes to `err`, keeping stdout NDJSON.
pub fn run(
    args: impl IntoIterator<Item = OsString>,
    out: &mut impl Write,
    err: &mut impl Write,
) -> Result<(), Box<dyn Error>> {
    // Index option peeling must see a live image even with a positional
    // path, so --root-only --query-index becomes a presentation index.
    let mut args = args.into_iter().peekable();
    let positional = args.peek().is_some_and(|path| !path.is_empty() && !path.as_encoded_bytes().starts_with(b"-"));
    let image = positional.then(|| OsString::from("--n64"));
    let (index, args) = IndexOptions::peel_os(image.into_iter().chain(args))?;
    if index.query_index.is_some() {
        crate::query::inspect_index(&index, &Default::default(), None, out)?;
        return Ok(());
    }
    let has_inspection_args = !args.is_empty();
    let mut args = args.into_iter().peekable();
    let mut rom = None;
    let mut fixture = false;
    let mut unique = crate::inspect::options::UniqueOptions::default();
    let mut format = None;
    let mut emit_ir = false;
    let (mut symbol, mut index_file, mut export_ir) = (None, None, None);
    let (mut verbose, mut immutable) = (false, false);
    let mut rodata = Vec::new();
    let (mut strict, mut root_only) = (false, false);
    let mut smt_prune = false;
    let mut overlay = crate::overlay::Options::default();
    let mut trace_path = None;
    let mut patch_file: Option<PathBuf> = None;
    let mut seed_parameter_tables = false;
    let mut aligned = false;
    let mut slices = Vec::new();
    let mut direction_slice = None;
    let mut specialize = specialize_view::Query::default();
    let mut slice_only = false;
    let mut summary_only = false;
    let mut view = None;
    let mut mem2reg = false;
    let mut entry = None;
    let mut max_functions = None;
    let (mut around_pc, mut window_blocks, mut window_radius, mut window_limit) = (None, None, None, None);
    while let Some(a) = args.next() {
        if let Some(flag) = a.to_str() { unique.check(flag, false)?; }
        let mut value = || args.next_if(|v| !v.is_empty() && v != "-h" && !v.as_encoded_bytes().starts_with(b"--"));
        match a.to_str() {
            Some("--n64" | "--fixture") if fixture || rom.is_some() => return Err("specify only one PATH, --n64 or --fixture".into()),
            Some("--n64") => {
                let path = value().ok_or(crate::image_bytes::N64_PATH)?;
                rom = Some(PathBuf::from(path));
            }
            Some("--rom") => return Err(crate::image_bytes::N64_PATH.into()),
            Some("--fixture") => fixture = true,
            Some("--dossier") => format = Some(Format::Dossier),
            Some("--format") => {
                format = Some(value().as_deref().and_then(|value| value.to_str()).and_then(Format::parse)
                    .ok_or("--format needs text, brief, pseudo, pseudo-json, dossier, ir-json, json or ir")?);
            }
            Some("--emit-ir") => emit_ir = true,
            Some("--export-ir") => export_ir = Some(PathBuf::from(value().ok_or("--export-ir requires a path")?)),
            Some("--index") => index_file = Some(PathBuf::from(value().ok_or("--index requires a path")?)),
            Some("--verbose") => verbose = true,
            Some("--around-pc") => {
                let raw = value().and_then(|v| v.into_string().ok()).ok_or("--around-pc needs a hex PC")?;
                around_pc = Some(ir_index::overlay::PcSelector::parse(&raw)
                    .ok_or_else(|| format!("invalid hexadecimal --around-pc {raw:?}"))?);
            }
            Some("--blocks") => {
                let raw = value().and_then(|v| v.into_string().ok()).ok_or("--blocks needs bbN,bbM,...")?;
                window_blocks = Some(crate::inspect::options::parse_blocks(&raw)?);
            }
            Some("--radius-blocks") => {
                let raw = value().and_then(|v| v.into_string().ok()).ok_or("--radius-blocks needs a non-negative integer")?;
                window_radius = Some(crate::inspect::options::parse_window_radius(&raw)?);
            }
            Some("--limit-blocks") => {
                let raw = value().and_then(|v| v.into_string().ok()).ok_or("--limit-blocks needs a positive integer")?;
                window_limit = Some(crate::inspect::options::parse_window_limit(&raw)?);
            }
            Some("--pseudo-strict") => strict = true,
            Some("--smt-prune") => smt_prune = true,
            Some("--root-only") => root_only = true,
            Some("--overlay") => overlay.path = Some(value().ok_or("--overlay requires a path")?.into()),
            Some("--trace") => trace_path = Some(PathBuf::from(value().ok_or("--trace requires a path")?)),
            Some("--allow-sha1-mismatch") => overlay.allow_mismatch = true,
            Some("--immutable-boot-payload") => immutable = true,
            Some("--immutable-boot-rodata") => {
                let range = value().and_then(|s| s.into_string().ok()).ok_or("--immutable-boot-rodata needs START..END")?;
                let (lo, hi) = range.split_once("..").ok_or("--immutable-boot-rodata needs START..END")?;
                let parse = |s: &str| -> Result<u64, String> {
                    let pc = u64::from_str_radix(s.strip_prefix("0x").unwrap_or(s), 16)
                        .map_err(|_| format!("invalid boot address {s:?} in --immutable-boot-rodata; use hexadecimal START..END, excluding END"))?;
                    Ok(ir_index::GuestDataAddr::resolve(&O32, pc)?.get())
                };
                rodata.push((parse(lo)?, parse(hi)?));
            }
            Some("--index-seed-parameter-tables") => seed_parameter_tables = true,
            Some("--assume-aligned-loads") => aligned = true,
            Some("--symbol") => symbol = Some(value().and_then(|s| s.into_string().ok()).ok_or("--symbol needs a name")?),
            Some("--slice") => slices.push(value().and_then(|seed| seed.into_string().ok()).ok_or("--slice requires a selector")?),
            Some(flag @ ("--slice-to" | "--slice-from")) => {
                if direction_slice.is_some() { return Err("specify only one --slice-to or --slice-from".into()); }
                let direction = if flag == "--slice-to" { slice_view::Direction::Backward } else { slice_view::Direction::Forward };
                let spec = value().and_then(|v| v.into_string().ok()).ok_or_else(|| format!("{flag} requires a selector; see custom-ir inspect --help for SPEC syntax"))?;
                direction_slice = Some(slice_view::Query::new(direction, spec)?);
            }
            Some("--specialize") => {
                specialize.requested = true;
                if args.peek().is_some_and(|v| v.to_str().is_some_and(|s| !s.starts_with("--") && s.contains('='))) {
                    specialize.add(&args.next().and_then(|v| v.into_string().ok()).ok_or("expected REG=VAL")?)?;
                }
            }
            Some("--closed-image") => specialize.closed_image = true,
            Some("--probe") => specialize.probe = true,
            Some("--saturate") => specialize.saturate = true,
            Some("--include-initial-data") => return Err("--include-initial-data requires ELF or PE specialization".into()),
            Some("--slice-only") => slice_only = true,
            Some("--summary-only") => summary_only = true,
            Some("--view") => {
                view = Some(value().as_deref().and_then(|v| View::parse(v.to_str()?).ok())
                    .ok_or("--view needs canonical, guided or clean")?);
            }
            Some("--patch") => {
                patch_file = Some(PathBuf::from(value().ok_or("--patch requires a path")?));
            }
            Some("--mem2reg") => mem2reg = true,
            Some("--entry") => {
                entry = Some(address(value().as_deref().and_then(|v| v.to_str()).ok_or("--entry needs a hex PC")?)?.address())
            }
            Some("--max-functions") => {
                let n = value()
                    .and_then(|a| a.into_string().ok())
                    .ok_or("--max-functions needs a positive integer")?
                    .parse::<usize>()
                    .map_err(|e| format!("--max-functions needs a positive decimal integer: {e}"))?;
                if n == 0 {
                    return Err("--max-functions must be positive; omit it for the default discovery limit".into());
                }
                max_functions = Some(n);
            }
            Some("--help" | "-h") => {
                // Preserve --dossier's guarantee that stdout is not used for help.
                let mut machine = format == Some(Format::Dossier);
                while !machine && let Some(arg) = args.next() {
                    machine = arg == "--dossier"
                        || arg == "--format" && args.peek().is_some_and(|arg| arg == "dossier");
                }
                if machine { usage(err)?; } else { usage(out)?; }
                return Ok(());
            }
            _ => return Err(format!("unknown option {:?}", a.to_string_lossy()).into()),
        }
    }
    let patched_file = patch_file;
    if let Some(patch_path) = &patched_file {
        if rom.is_none() {
            return Err("--patch requires an N64 ROM path".into());
        }
        if index.index_out.is_some() {
            return Err("--patch cannot build a whole-image index (--index-out)".into());
        }
        if immutable || !rodata.is_empty() || index.project.is_some() {
            return Err("--patch cannot be combined with --project, --immutable-boot-payload, or --immutable-boot-rodata on N64".into());
        }
        if !slices.is_empty() || slice_only || summary_only || direction_slice.is_some() || specialize.enabled() || trace_path.is_some() {
            return Err("--patch does not support --slice, --slice-only, --summary-only, --slice-to/--slice-from, --specialize, or --trace on N64".into());
        }
        if entry.is_none() {
            return Err("n64 --patch requires --entry HEX".into());
        }
        let _ = patch_path;
    }
    let mut limits = discovery_limits(max_functions, index.index_out.is_some());
    let mut output = Output {
        format: format.unwrap_or(Format::Text),
        view: mips_view(View::resolve(view, mem2reg, strict)?),
        emit_ir,
        export_ir, pinned_export_ir: None, export_exclusive: false, verbose, aligned,
        strict, root_only, smt_prune,
        slices,
        slice_only,
        summary_only,
        direction_slice,
        specialize,
        around_pc,
        window_blocks,
        window_radius,
        window_limit,
    };
    let directional = output.direction_slice.is_some();
    let special = output.specialize.enabled();
    let transform = directional || special;
    crate::inspect::options::validate_analysis_formats(output.format, directional, &output.specialize, index.index_out.is_some(), strict)?;
    let has_window = output.around_pc.is_some() || output.window_blocks.is_some() || output.window_limit.is_some();
    if output.around_pc.is_some() && output.window_blocks.is_some() {
        return Err("--around-pc and --blocks are mutually exclusive".into());
    }
    if (has_window || output.window_radius.is_some())
        && output.format != Format::Pseudo
    {
        return Err("--around-pc, --blocks, --radius-blocks, and --limit-blocks require --format pseudo".into());
    }
    if has_window && (special || index.index_out.is_some()) {
        return Err("--around-pc, --blocks, and --limit-blocks cannot be combined with --specialize or indexing".into());
    }
    if (output.around_pc.is_some() || output.window_blocks.is_some()) && directional {
        return Err("--around-pc and --blocks cannot be combined with --slice-to/--slice-from".into());
    }
    if output.window_radius.is_some() && output.around_pc.is_none() && !directional {
        return Err("--radius-blocks requires --around-pc, --slice-to, or --slice-from".into());
    }
    if transform && (output.export_ir.is_some() || !output.slices.is_empty() || directional && smt_prune
        || trace_path.is_some() || overlay.path.is_some() || overlay.allow_mismatch || directional && (verbose || emit_ir)
        || special && (index_file.is_some() || output.view != IrView::Canonical))
    {
        return Err("directional slicing and specialization require a separate inspection: omit --export-ir, --slice, --trace and overlay flags; for slices also omit --verbose, --emit-ir and --smt-prune; for specialization use canonical L1 without --index".into());
    }
    if immutable && fixture { return Err("--immutable-boot-payload requires --n64 (fixture image already immutable)".into()); }
    if seed_parameter_tables && (index.index_out.is_none() || rom.is_none() || index.project.is_none() || immutable) {
        return Err("--index-seed-parameter-tables requires --index-all, --n64 and a project with code and immutable-boot-ranges".into());
    }
    if symbol.is_some() && (entry.is_some() || index.project.is_none()) { return Err("--symbol needs --project and cannot accompany --entry".into()); }
    if verbose && !(output.format == Format::Brief || output.format.is_pseudo_family()) {
        return Err("--verbose requires --format brief, pseudo or pseudo-json".into());
    }
    if (root_only || index_file.is_some()) && !directional && !(output.format == Format::Brief || output.format.is_pseudo_family() || output.format == Format::IrJson)
        && !(root_only && special) {
        return Err("--root-only and --index require --format brief, pseudo, pseudo-json or ir-json".into());
    }
    if trace_path.is_some() && !output.format.is_pseudo_family() {
        return Err("--trace requires --format pseudo or pseudo-json".into());
    }
    if strict && !output.format.is_pseudo_family() {
        return Err("--pseudo-strict requires --format pseudo or pseudo-json".into());
    }
    if smt_prune && (!output.format.is_pseudo_family() || strict || index.index_out.is_some()) {
        return Err("--smt-prune requires --format pseudo or pseudo-json without --pseudo-strict or indexing".into());
    }
    if output.format == Format::IrJson && (emit_ir || !output.slices.is_empty()) {
        return Err("--format ir-json does not take --emit-ir or --slice".into());
    }
    if output.format.is_pseudo_family() && emit_ir {
        return Err("--format pseudo/pseudo-json does not take --emit-ir".into());
    }
    if output.export_ir.is_some() && output.view != IrView::Canonical {
        return Err("--export-ir requires --view canonical; standalone IR cannot encode view assumptions".into());
    }
    if (aligned || immutable) && output.export_ir.is_some() { return Err("--export-ir cannot encode --assume-aligned-loads or --immutable-boot-payload; omit these assumptions to export standalone IR".into()); }
    if overlay.allow_mismatch && (index.index_out.is_some() || output.export_ir.is_some()) {
        return Err("--allow-sha1-mismatch is for presentation only; omit it when building an index or exporting IR".into());
    }
    if output.export_ir.is_some() && (output.format != Format::Text || emit_ir || index.index_out.is_some()) {
        return Err("--export-ir requires a separate text inspection; omit --emit-ir, index building and non-text formats".into());
    }
    {
        use ir_core::io::WritePolicy;
        enum Slot { ExportIr, IndexOut, ProfileOut }
        let mut slots = Vec::new();
        let mut outputs: Vec<(&str, &std::path::Path, WritePolicy)> = Vec::new();
        if let Some(p) = output.export_ir.as_deref() {
            let policy = if output.export_exclusive || patched_file.is_some() {
                WritePolicy::CreateNew
            } else {
                WritePolicy::Replace
            };
            slots.push(Slot::ExportIr);
            outputs.push(("--export-ir", p, policy));
        }
        if let Some(p) = index.index_out.as_deref() {
            slots.push(Slot::IndexOut);
            outputs.push(("--index-out", p, WritePolicy::Replace));
        }
        if let Some(p) = index.profile_out.as_deref() {
            slots.push(Slot::ProfileOut);
            outputs.push(("--profile-out", p, WritePolicy::Replace));
        }
        if !outputs.is_empty() {
            let mut inputs: Vec<(&str, &std::path::Path)> = Vec::new();
            if let Some(rom_path) = rom.as_deref() {
                inputs.push(("input N64 ROM", rom_path));
            }
            if let Some(p) = index_file.as_deref() {
                inputs.push(("--index", p));
            }
            if let Some(p) = patched_file.as_deref() {
                inputs.push(("--patch", p));
            }
            if let Some(p) = overlay.path.as_deref() {
                inputs.push(("--overlay", p));
            }
            if let Some(p) = trace_path.as_deref() {
                inputs.push(("--trace", p));
            }
            let pinned = ir_core::io::prepare_outputs(&outputs, &inputs)?;
            for (slot, pin) in slots.into_iter().zip(pinned) {
                match slot {
                    Slot::ExportIr => output.pinned_export_ir = Some(pin),
                    Slot::IndexOut => *index.pinned_index_out.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = Some(pin),
                    Slot::ProfileOut => *index.pinned_profile_out.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = Some(pin),
                }
            }
        }
    }
    if index.index_out.is_some() && (format.is_some() || emit_ir || aligned || output.view != IrView::Canonical
        || !output.slices.is_empty() || output.slice_only || output.summary_only) {
        return Err("--index-all uses the canonical L1 view and cannot emit inspection formats, IR or slices".into());
    }
    if output.slice_only && (output.format != Format::Brief || output.slices.is_empty()) {
        return Err("--slice-only requires --format brief and an explicit --slice".into());
    }
    if output.summary_only && output.slice_only {
        return Err("--summary-only and --slice-only are mutually exclusive".into());
    }
    if output.summary_only && output.format != Format::Brief {
        return Err("--summary-only requires --format brief".into());
    }
    if !output.slices.is_empty() && output.format != Format::Brief {
        return Err("--slice is supported only with --format brief".into());
    }
    if let Some(patch_path) = patched_file {
        let rom_path = rom.as_deref().ok_or("--patch requires an N64 ROM path")?;
        let target_entry = entry.ok_or("n64 --patch requires --entry HEX")?;
        let raw = crate::patch::load_raw_image(None, None, Some(rom_path), None, None, None, None)?;
        let site = ir_index::GuestSite::resolve(
            &O32,
            ir_index::overlay::PcSelector { pc: target_entry.pc, context: Some(target_entry.context.0) },
        )?;
        let mut opts = crate::inspect::options::Options::default();
        opts.format = output.format;
        opts.view = View::resolve(view, mem2reg, strict)?;
        opts.pseudo_strict = output.strict;
        opts.smt_prune = output.smt_prune;
        opts.assume_aligned_loads = output.aligned;
        opts.emit_ir = output.emit_ir;
        opts.export_ir = output.export_ir;
        *opts.pinned_export_ir.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = output.pinned_export_ir;
        opts.verbose = output.verbose;
        opts.root_only = output.root_only;
        opts.entries = vec![site];
        opts.index_file = index_file;
        opts.limits.max_functions = limits.max_functions;
        opts.index.max_functions_explicit = max_functions.is_some();
        opts.overlay = overlay;
        opts.around_pc = output.around_pc;
        opts.window_blocks = output.window_blocks;
        opts.window_radius = output.window_radius;
        opts.window_limit = output.window_limit;
        crate::inspect::render_patched(out, raw.image, &mut opts, None, &patch_path)?;
        return Ok(());
    }
    let load_started = index.profile_out.as_ref().map(|_| Instant::now());
    let boot = if fixture {
        Boot::Fixture(fixture::image())
    } else if let Some(path) = rom {
        Boot::Rom(image::Image::read(&path)?)
    } else {
        if has_inspection_args || index.project.is_some() || index.index_out.is_some() {
            return Err(format!("missing N64 input; use --n64 PATH or --fixture\n{USAGE}").into());
        }
        return Err("missing N64 input; use --n64 PATH or --fixture".into());
    };
    let fixture_readonly;
    let fixture_code = fixture::TEXT.map(|range| CodeRange {
        context: MIPS.0, start: range.start, end: range.end,
    });
    let rom_code;
    let (rom, mapping, code, base_readonly, origin, digest) = match &boot {
        Boot::Fixture(bytes) => {
            fixture_readonly = [(fixture::CODE, bytes.as_slice())];
            let digest = (output.format != Format::Text || index.project.is_some() || index.index_out.is_some())
                .then(|| dossier::sha1_hex(arch_common::image_sha1(bytes)));
            (None, ImageMapping { guest: fixture::ENTRY, file_offset: 0, len: bytes.len() as u64 },
             fixture_code.as_slice(), fixture_readonly.as_slice(), "n64_linked_fixture_image", digest)
        }
        Boot::Rom(rom) => {
            let span = rom.kernel_range();
            fixture_readonly = [(span.start, rom.payload())];
            rom_code = [CodeRange { context: MIPS.0, start: span.start, end: span.end }];
            (Some(rom), ImageMapping {
                guest: rom.entry, file_offset: image::BOOT_START as u64, len: span.end - span.start,
            }, rom_code.as_slice(), if immutable { fixture_readonly.as_slice() } else { &[][..] },
             if immutable { "immutable_boot_payload" } else { BOOT_DECODE_ONLY }, Some(dossier::sha1_hex(rom.sha1)))
        }
    };
    let identity = digest.as_deref().map(|sha1| ir_workbench::workspace::Identity::target(sha1,
        arch_common::MachineTarget::MIPS_O32, ImagePlacement::MappedBoot { entry: mapping.guest.pc, memory: BootMemory::Mutable }));
    let mut project = index
        .project
        .as_deref()
        .map(|dir| {
            let id = identity.ok_or("missing project image digest")?;
            if index.index_out.is_some() {
                id.load_static_project(dir)
            } else {
                id.load_project(dir)
            }
        })
        .transpose()?;
    if let Some(name) = symbol {
        let p = project.as_ref().ok_or("--symbol requires --project")?;
        let mut matches = p.entries.keys().copied().filter(|&at| p.function_name(at) == Some(&name));
        entry = Some(matches.next().ok_or_else(|| format!("unknown project entry {name:?}"))?);
        if matches.next().is_some() { return Err(format!("ambiguous project entry {name:?}").into()); }
    }
    let root = entry.unwrap_or(mapping.guest);
    if code_end(code, root).is_none() {
        let scope = if fixture { "the linked fixture text" } else { "the mapped boot payload" };
        return Err(format!("entry {:#x} outside {scope}; choose a mapped instruction address or omit --entry to start at {:#x}", root.pc, mapping.guest.pc).into());
    }
    let declared_code = project.as_ref().filter(|p| !p.manifest.code.is_empty())
        .map(|p| p.intersect_code(code));
    let code = declared_code.as_deref().unwrap_or(code);
    if declared_code.is_some() && code_end(code, root).is_none() {
        return Err(format!("entry {:#x} excluded by project code ranges; select an --entry or --symbol within the project's mapped code", root.pc).into());
    }
    if let Some(project) = &mut project {
        for (addr, _) in project.entries.extract_if(.., |&addr, _| code_end(code, addr).is_none()) {
            writeln!(err, "Ignoring project entry {:#x}/ctx{} outside admitted executable code",
                addr.pc, addr.context.0)?;
        }
        for hint in project.targets.extract_if(.., |hint|
            code_end(code, hint.source).is_none() || code_end(code, hint.target).is_none())
        {
            writeln!(err, "Ignoring project target {:#x}/ctx{} -> {:#x}/ctx{} outside admitted executable code",
                hint.source.pc, hint.source.context.0, hint.target.pc, hint.target.context.0)?;
        }
    }
    let project = project.as_ref();
    let frame = project.and_then(|p| p.manifest.frame_contract()).unwrap_or_default();
    apply_view_contract(&mut output.view, project, frame)?;
    let readonly = project.filter(|p| !base_readonly.is_empty() && !p.manifest.memory.is_empty())
        .map(|p| p.readonly(base_readonly));
    let mut subranges = boot_subranges(project, rom)?;
    if !rodata.is_empty() {
        let rom = rom.ok_or("--immutable-boot-rodata requires --n64")?;
        if immutable || subranges.is_some() || project.is_some_and(|p| !p.manifest.memory.is_empty()) {
            return Err("--immutable-boot-rodata conflicts with --immutable-boot-payload or project memory ranges; choose one source of boot memory assumptions".into());
        }
        let span = rom.kernel_range();
        rodata.sort_unstable();
        let mut last = span.start;
        let mut selected = Vec::with_capacity(rodata.len());
        for (lo, hi) in rodata {
            let bytes = rom.payload_slice(lo..hi).filter(|_| lo >= last)
                .ok_or_else(|| format!("invalid --immutable-boot-rodata {lo:#x}..{hi:#x}; use nonempty, disjoint ranges inside {:#x}..{:#x} (end excluded)", span.start, span.end))?;
            selected.push((lo, bytes));
            last = hi;
        }
        subranges = Some(selected);
    }
    if subranges.is_some() || immutable {
        limits.max_indirect_targets = ir_analysis::discover::DEFAULT_INDIRECT_TARGETS;
    }
    if seed_parameter_tables && (declared_code.is_none() || subranges.is_none()) {
        return Err("--index-seed-parameter-tables requires explicit project code and immutable-boot-ranges".into());
    }
    if subranges.is_some() && output.export_ir.is_some() {
        return Err("--export-ir cannot encode boot-range assumptions from --immutable-boot-rodata or immutable-boot-ranges".into());
    }
    if immutable && subranges.is_some() {
        return Err("--immutable-boot-payload conflicts with the project's immutable-boot-ranges contract".into());
    }
    let effective_readonly = subranges.as_deref().or(readonly.as_deref()).unwrap_or(base_readonly);
    let full_payload = immutable && effective_readonly == base_readonly;
    let restricted_boot = !effective_readonly.is_empty() && !full_payload;
    let range_key = (rom.is_some() && restricted_boot).then(|| {
        use std::fmt::Write as _;
        let mut key = String::from("immutable_boot_ranges:");
        for &(start, bytes) in effective_readonly {
            write!(key, "[{start:#x},{:#x})", start + bytes.len() as u64).expect("String write");
        }
        key
    });
    let origin = range_key.as_deref().unwrap_or(origin);
    let origin = if immutable && effective_readonly.is_empty() { BOOT_DECODE_ONLY } else { origin };
    let boot_memory = if restricted_boot {
        let geometry: Vec<_> = effective_readonly.iter().flat_map(|&(start, bytes)| {
            start.to_le_bytes().into_iter().chain((bytes.len() as u64).to_le_bytes())
        }).collect();
        BootMemory::ImmutableRanges { ranges_sha1: arch_common::image_sha1(&geometry) }
    } else if full_payload { BootMemory::ImmutablePayload } else { BootMemory::Mutable };
    let placement = ImagePlacement::MappedBoot { entry: mapping.guest.pc, memory: boot_memory };
    let image = Image {
        origin,
        digest: digest.as_deref(),
        mappings: std::slice::from_ref(&mapping),
        readonly_contract: Default::default(),
        placement,
        readonly: effective_readonly,
    };
    let admission = ImageAdmission::from_ranges(code, effective_readonly);
    let matched = index_file.map(|path| -> Result<_, Box<dyn Error>> {
        Ok(brief::CalleeIndex::read(std::io::BufReader::new(fs::File::open(&path)
            .map_err(|e| format!("cannot open --index {}: {e}", path.display()))?),
            image.digest.ok_or("index requires image digest")?, "mips", "o32")?)
    }).transpose()?;
    if let Some(snapshot) = &matched {
        check_index_contracts(snapshot.contract().placement, image.placement)?;
    }
    let overlay = overlay.load(index.project.as_deref(), identity)?;
    let trace = trace_path.as_deref().map(|path| identity.ok_or("--trace requires image digest")?.trace(path, None)).transpose()?;
    let classes = BTreeMap::new();
    let scan = Scan { image, admission, project, rom, frame,
        index: matched.as_ref(), overlay: overlay.as_ref(),
        trace: trace.as_ref().map(|trace| ir_report::pseudo::TracePresentation { trace, classes: &classes }) };
    let mut roots = vec![root];
    if let Some(project) = project && (entry.is_none() || index.index_out.is_some()) {
        roots.extend(project.entries.keys().copied().filter(|&addr| addr != root));
    }
    if transform && roots.len() != 1 {
        return Err("directional slicing and specialization require exactly one root; select --entry HEX or --symbol NAME from the project".into());
    }
    let decode = |addr| {
        let ceiling = if declared_code.is_some() {
            let Some(end) = code_end(code, addr) else { return Ok(None) };
            Some(end)
        } else {
            None
        };
        match &boot {
            Boot::Fixture(bytes) => fixture::decode_with_contract(bytes, addr, ceiling, aligned),
            Boot::Rom(rom) => rom.decode_with_contract(addr, ceiling, aligned),
        }
    };
    if index.index_out.is_some() {
        if fixture && entry.is_none() && code_end(code, fixture::HELPER).is_some()
            && !project.is_some_and(|p| p.entries.contains_key(&fixture::HELPER))
        {
            roots.push(fixture::HELPER);
        }
        let entries = roots.into_iter()
            .map(|addr| {
                let name = project.and_then(|p| p.annotations.function_name(addr)
                    .or_else(|| p.entries.get(&addr).map(String::as_str)));
                let name = name.or(match (fixture, addr) {
                    (true, fixture::ENTRY) => Some("entry"),
                    (true, fixture::HELPER) => Some("helper"),
                    _ => None,
                }).map_or_else(|| format!("{:#x}", addr.pc), str::to_owned);
                (addr, name)
            }).collect::<BTreeMap<_, _>>();
        let frame_name = match frame {
            FrameContract::AbiPrivateLocals => "abi-private-locals",
            FrameContract::StrictFlatMemory => "strict-flat-memory",
        };
        let mut contracts = vec!["normal".to_owned(), frame_name.to_owned(), origin.to_owned(),
            ir_index::CALL_FACT_SCOPE.to_owned()];
        if rom.is_some() {
            contracts.push("reachable_mapped_boot_only_no_rom_scan".to_owned());
        }
        if let Some(project) = project {
            contracts.extend(project.manifest.contracts.iter().map(|name| format!("project:{name}")));
        }
        if seed_parameter_tables {
            contracts.push("parameter_table_candidate_roots".to_owned());
        }
        let micros = |d: std::time::Duration| u64::try_from(d.as_micros()).unwrap_or(u64::MAX);
        let mut timing = DriverTiming {
            load_us: load_started.map_or(0, |started| micros(started.elapsed())),
            ..DriverTiming::default()
        };
        let single = Limits { max_functions: 1, ..limits };
        let mut build = index.build_options(frame, &mut contracts)?;
        // The payload is mapped whether or not its bytes are immutable. The
        // executable map, when more precise than the payload, separates data.
        let mut data_ranges = Vec::new();
        let mut start = mapping.guest.pc;
        let end = start + mapping.len;
        let data_partitions = declared_code.as_deref().unwrap_or(if fixture { &fixture_code } else { &[] });
        for range in data_partitions {
            if start < range.start { data_ranges.push((start, range.start.min(end))); }
            start = start.max(range.end);
        }
        if start < end { data_ranges.push((start, end)); }
        build.data_ranges = &data_ranges;
        let static_project = project.map(ir_workbench::workspace::static_project);
        let project = static_project.as_ref();
        let declared = driver::declared_bodies(project, &O32, &register_width, &mut contracts)?;
        let mut semantic = SemanticContract::new(digest.as_deref().ok_or("missing index image digest")?, "mips", "o32", placement);
        semantic.admission = admission;
        semantic.memory_regions = vec![ir_index::GlobalRegion { start: mapping.guest.pc, end }];
        semantic.code_ranges = data_partitions.iter().map(|r| (r.start, r.end)).collect();
        semantic.boot_rodata = effective_readonly.iter().map(|&(start, bytes)| (start, start + bytes.len() as u64)).collect();
        semantic.assumptions = AnalysisAssumptions {
            frame, assume_aligned_loads: aligned, private_stack_values: build.private_stack_values,
            seed_parameter_tables, ..Default::default()
        };
        let allocators = driver::declared_allocators(project);
        semantic.declared = driver::declaration_identities(&declared, &allocators);
        let header = Header { semantic_contract: semantic, contracts };
        driver::header_preflight(&header, project)?;
        let reuse = index.reuse(&header)?;
        build.reusable = reuse.fingerprint.as_deref();
        build.replay_input = reuse.old.as_ref();
        build.declared = (!declared.is_empty()).then_some(&declared);
        build.declared_allocators = (!allocators.is_empty()).then_some(&allocators);
        // One root's canonical discovery. Decoding reads only the immutable
        // boot payload, so threads may share it.
        let (decode_us, canonical_us) = (AtomicU64::new(0), AtomicU64::new(0));
        let discover = |root| {
            let decoder = |addr| {
                let started = load_started.map(|_| Instant::now());
                let result = decode(addr);
                decode_us.fetch_add(started.map_or(0, |t| micros(t.elapsed())), Ordering::Relaxed);
                result
            };
            let d = if let Some(project) = project {
                project.discover_scoped(&[root], &O32, image.readonly, single, |_, a| decoder(a),
                    None, ir_analysis::discover::Tails { contract: frame, ..ir_analysis::discover::Tails::REFUSED })?
            } else {
                scan.discover(&[root], single, decoder)?
            };
            canonical_us.fetch_add(micros(d.graph.canonical_time), Ordering::Relaxed);
            Ok(d)
        };
        build.discover = (index.jobs() > 1).then_some(whole::Discoverer(&discover));
        let in_code = |target| code_end(code, target).is_some();
        let seeds = seed_parameter_tables.then_some(&in_code as &dyn Fn(Address) -> bool);
        build.memory_regions = &header.semantic_contract.memory_regions;
        build.boot_memory = (rom.is_some() && boot_memory != BootMemory::Mutable).then_some(boot_memory);
        let (functions, profile, products) = whole::build_products(&entries, &O32, image.readonly, limits, build, seeds, discover)?;
        timing.decode_us = decode_us.into_inner();
        timing.canonical_us = canonical_us.into_inner();
        let snapshot = Index {
            header,
            functions,
            objects: Vec::new(),
            annotations: driver::annotations(project),
            version: 0,
            function_aliases: Vec::new(),
            exports: None,
            linked_dispatch: Vec::new(),
            linked_dispatch_entries: Vec::new(),
            reuse: reuse.fingerprint.map(|fingerprint| ir_index::ReuseTable { fingerprint, schedule: products.schedule, evicted: products.evicted,
                evaluations_refused: products.evaluations_refused, components: products.components, leaf: None }),
        };
        index.publish(&snapshot, &profile, timing, out)?;
        return Ok(());
    }
    if !transform && (output.format == Format::Text || output.format == Format::Brief && verbose) && output.export_ir.is_none() {
        if let Some(rom) = rom {
            let digest = image.digest.ok_or("missing ROM digest")?;
            writeln!(out, "ROM order: {}; normalized .z64 SHA-1: {digest}", rom.order)?;
            writeln!(
                out,
                "Title: {:?}; media: {:#04x}; cart ID: {:?}; region: {:#04x}; CRC1={:08x} CRC2={:08x}",
                rom.title, rom.media, rom.code, rom.region, rom.crc1, rom.crc2
            )?;
            if rom.entry.pc != rom.header_entry.pc {
                writeln!(
                    out,
                    "Header entry: {:#018x}; effective entry: {:#018x}; boot payload [0x1000..{:#x}) mapped at [{:#018x}..{:#018x})",
                    rom.header_entry.pc, rom.entry.pc, mapping.file_offset + mapping.len, rom.entry.pc, rom.entry.pc + mapping.len
                )?;
            } else {
                writeln!(
                    out,
                    "Header entry: {:#018x}; boot payload [0x1000..{:#x}) mapped at [{:#018x}..{:#018x})",
                    rom.header_entry.pc, mapping.file_offset + mapping.len, rom.entry.pc, rom.entry.pc + mapping.len
                )?;
            }
            if full_payload {
                writeln!(out, "Contract: immutable mapped boot payload (explicit); no DMA overlays or TLB aliases.")?;
            } else if let Some(key) = &range_key {
                writeln!(out, "Contract: {key}; all other boot RAM remains mutable.")?;
            } else if matches!(output.view, IrView::Clean { .. }) && frame == FrameContract::AbiPrivateLocals {
                writeln!(
                    out,
                    "Boot analysis; ABI entry SP alignment is an analysis precondition, not boot evidence. No immutable RDRAM, initial register values, DMA overlays or TLB aliases."
                )?;
            } else {
                writeln!(
                    out,
                    "Boot analysis does not assume immutable RDRAM, initial register values, DMA overlays or TLB aliases."
                )?;
            }
        } else {
            writeln!(
                out,
                "Offline VR4300 O32 fixture; entry={:#018x}, helper={:#018x}, switch table={:#018x}",
                fixture::ENTRY.pc, fixture::HELPER.pc, fixture::TABLE
            )?;
            writeln!(
                out,
                "RAM={:#018x}; return sentinel={:#018x}; only the linked fixture image is immutable",
                fixture::RAM, fixture::STOP
            )?;
        }
    }
    inspect(out, &roots, limits, output, scan, decode, None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::Value;

    fn cli(args: &[&str]) -> Result<(String, String), Box<dyn Error>> {
        let mut out = Vec::new();
        let mut err = Vec::new();
        run(args.iter().copied().map(OsString::from), &mut out, &mut err)?;
        Ok((String::from_utf8(out)?, String::from_utf8(err)?))
    }

    #[test]
    fn help_and_short_alias_cover_boot_and_query_selectors() -> Result<(), Box<dyn Error>> {
        let (text, _) = cli(&["--help"])?;
        assert_eq!(cli(&["-h"])?.0, text);
        for token in ["--n64", "--entry", "--fixture", "--format", "--dossier", "--emit-ir",
            "--view", "--mem2reg", "--slice", "--slice-only", "--max-functions",
            "--index-seed-parameter-tables", "--project", "--index-all",
            "START..END", "NAME", "--summary-only", "custom-ir inspect --help",
        ] {
            assert!(text.contains(token), "missing {token}: {text}");
        }
        assert!(!text.contains("--index-private-stack-values"), "duplicated driver::USAGE should be removed: {text}");
        Ok(())
    }

    struct Scratch(PathBuf);

    impl Scratch {
        fn new() -> io::Result<Self> {
            use std::sync::atomic::{AtomicU64, Ordering};
            static NEXT: AtomicU64 = AtomicU64::new(0);
            let path = std::env::temp_dir().join(format!(
                "custom-ir-inspect-n64-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed),
            ));
            fs::create_dir(&path)?;
            Ok(Self(path))
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn rejects_oversized_rom_before_parsing() -> Result<(), Box<dyn Error>> {
        let scratch = Scratch::new()?;
        let path = scratch.0.join("oversized.n64");
        fs::File::create(&path)?.set_len(64 * 1024 * 1024 + 4)?;
        let path = path.to_str().ok_or("non-UTF8 scratch path")?;
        let err = cli(&["--n64", path]).expect_err("oversized ROM must be rejected").to_string();
        assert!(err.contains("oversized.n64") && err.contains("byte limit"), "{err}");
        let err = crate::check::run_to(&["--n64", path, "--entry", "80000400", "--reach", "bb0"], &mut Vec::new())
            .expect_err("oversized check ROM must be rejected");
        assert!(err.contains("oversized.n64") && err.contains("byte limit"), "{err}");
        Ok(())
    }

    #[test]
    fn fixture_index_roundtrips_and_queries_without_rom() -> Result<(), Box<dyn Error>> {
        let scratch = Scratch::new()?;
        let path = scratch.0.join("fixture.index");
        let profile = scratch.0.join("profile.json");
        let index_file = path.to_str().ok_or("non-UTF8 scratch path")?;
        let profile_file = profile.to_str().ok_or("non-UTF8 profile path")?;
        let build = ["--fixture", "--index-all", "--index-out", index_file];
        let (_, err) = cli(&[build.as_slice(), &["--profile-out", profile_file]].concat())?;
        assert!(err.is_empty());
        let first = fs::read(&path)?;
        let stats = serde_json::from_slice::<Value>(&fs::read(profile)?)?;
        assert!(stats["driver"]["decode_us"].is_u64() && stats["serialization_us"].is_u64());
        cli(&build)?;
        assert_eq!(first, fs::read(&path)?);
        let snapshot = Index::read(first.as_slice())?;
        assert_eq!((snapshot.header.semantic_contract.isa.as_str(), snapshot.header.semantic_contract.abi.as_str()), ("mips", "o32"));
        assert!(matches!(snapshot.header.semantic_contract.placement,
            ImagePlacement::MappedBoot { memory: BootMemory::ImmutableRanges { .. }, .. }));
        assert!(snapshot.header.semantic_contract.admission.readonly_sha256.is_some());
        let mut contradictory = snapshot.clone();
        contradictory.header.semantic_contract.admission.readonly_sha256 = None;
        assert!(contradictory.write(Vec::new()).expect_err("missing readonly admission")
            .contains("boot memory policy disagrees"));
        assert_eq!(snapshot.functions.len(), 2);
        assert!(snapshot.functions.iter().all(|f| f.failure().is_none()));
        let (out, err) = cli(&[
            "--query-index", index_file, "--stats", "--callers", "0x80001100", "--callees", "entry",
            "--who-touches", "0x80001200", "--global-struct", "0x80001200", "--top-globals", "2",
        ])?;
        assert!(err.is_empty());
        assert!(out.contains("functions: 2"), "{out}");
        assert!(out.contains("entry@0xffffffff80001000/ctx0"), "{out}");
        assert!(out.contains("helper@0xffffffff80001100/ctx0"), "{out}");
        assert!(out.contains("0xffffffff80001014/ctx0"), "{out}");
        assert!(cli(&["--query-index", index_file, "--fixture", "--stats"]).is_err());
        Ok(())
    }

    #[test]
    fn immutable_boot_table_is_conditional_and_has_distinct_reuse_identity() -> Result<(), Box<dyn Error>> {
        let scratch = Scratch::new()?;
        let root = fixture::CODE;
        let mut rom = vec![0; image::BOOT_START];
        rom[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
        rom[8..12].copy_from_slice(&(root as u32).to_be_bytes());
        let words = [0x2c81_0002, 0x1020_0007, 0, 0x0004_5080, 0x3c01_8000, 0x002a_0821,
            0x8c2a_103c, 0x0140_0008, 0, 0x03e0_0008, 0, 0x03e0_0008, 0, 0x03e0_0008, 0,
            (root + 44) as u32, (root + 52) as u32];
        rom.extend(words.into_iter().flat_map(u32::to_be_bytes));
        let path = scratch.0.join("switch.z64");
        let out = scratch.0.join("switch.index");
        fs::write(&path, rom)?;
        let args = ["--n64", path.to_str().ok_or("ROM path")?, "--index-all", "--index-reusable", "--index-out", out.to_str().ok_or("index path")?];
        let build = |extra: &[&str]| -> Result<Index, Box<dyn Error>> {
            cli(&[args.as_slice(), extra].concat())?;
            Ok(Index::read(fs::read(&out)?.as_slice())?)
        };
        let mutable = build(&[])?;
        let live = [args[1], "--root-only", "--query-index", args[5], "--format", "brief"];
        assert_eq!(cli(&live)?.0, cli(&[&["--n64"][..], &live].concat())?.0);
        let assumed = build(&["--immutable-boot-rodata", "8000103c..80001044"])?;
        assert_ne!(mutable.reuse.as_ref().ok_or("mutable reuse")?.fingerprint, assumed.reuse.as_ref().ok_or("immutable reuse")?.fingerprint);
        let placement = mutable.header.semantic_contract.placement;
        let numeric = |index: &Index, placement| ir_index::AdmissionCapabilities::numeric(index,
            placement, false, ir_index::MxcsrAssumption::Checked, || Ok(index.header.semantic_contract.admission)).token().is_some();
        assert!(numeric(&mutable,placement));
        assert!(!numeric(&mutable,ir_index::ImagePlacement::Unmapped));
        assert!(!numeric(&assumed,placement));
        assert!(mutable.header.semantic_contract.boot_rodata.is_empty());
        assert_eq!(assumed.header.semantic_contract.boot_rodata, [(root + 60, root + 68)]);
        let raw = &mutable.functions[0].joined().indirect_sites.as_ref().ok_or("mutable jump")?[0];
        assert!(raw.targets.is_empty() && raw.evidence.boot_memory.is_none());
        let jump = &assumed.functions[0].joined().indirect_sites.as_ref().ok_or("immutable jump")?[0];
        assert_eq!(jump.targets.iter().map(|pc| pc.1).collect::<Vec<_>>(), [root + 44, root + 52], "{jump:?}");
        assert_eq!(jump.completeness, ir_index::Completeness::Corroborated);
        assert!(jump.evidence.boot_memory.is_some());
        assert!(build(&["--immutable-boot-rodata", "8000103c..80001048"]).is_err());
        for (shift, transfer) in [(0x0004_50c0, 0x0140_0008), (0x0004_5080, 0x0140_f809), (0x0004_50c0, 0x0140_f809)] {
            let mut rom = fs::read(&path)?;
            rom.truncate(image::BOOT_START);
            let mut data = words.to_vec();
            data[3] = shift;
            data[7] = transfer;
            if shift == 0x0004_50c0 { data.insert(16, 0); }
            data.push(0x8000_2000);
            rom.extend(data.into_iter().flat_map(u32::to_be_bytes));
            fs::write(&path, rom)?;
            let idx = build(&["--immutable-boot-rodata", "8000103c..80001048"])?;
            let s = idx.functions[0].joined().indirect_sites.iter().flatten().find(|s| s.source == Some(ir_analysis::Pc(0, root + 28))).ok_or("computed site")?;
            assert_eq!(s.targets.len(), 2, "{s:?}");
            assert_eq!(s.completeness, ir_index::Completeness::Corroborated, "{s:?}");
            assert_eq!(s.evidence.load_source, Some(ir_analysis::Pc(0, root + 24)));
            assert!(s.evidence.boot_memory.is_some(), "{s:?}");
        }
        for transfer in [0x0140_0008, 0x0140_f809] {
            // Folding the load leaves an indexed expression, not an immediate.
            // The evaluator itself no longer observes a single image byte.
            let mut rom = fs::read(&path)?;
            rom.truncate(image::BOOT_START);
            let mut data = words;
            data[..9].copy_from_slice(&[0x3c01_8000, 0x8c2a_103c, 0x308b_0001, 0x000b_58c0,
                0x014b_5021, transfer, 0, 0x03e0_0008, 0]);
            rom.extend(data.into_iter().flat_map(u32::to_be_bytes));
            fs::write(&path, rom)?;
            let idx = build(&["--immutable-boot-rodata", "8000103c..80001044"])?;
            let site = idx.functions[0].joined().indirect_sites.iter().flatten().find(|s| s.source == Some(ir_analysis::Pc(0, root + 20))).ok_or("partial fold")?;
            assert_eq!(site.targets.iter().map(|t| t.1).collect::<Vec<_>>(), [root + 44, root + 52], "{site:?}");
            assert_eq!(site.completeness, ir_index::Completeness::Corroborated);
            assert!(site.evidence.boot_memory.is_some());
        }
        // A boot word controls a diamond, not the operands of either assignment.
        // Both constants meet at the same jalr after the delay slots.
        for (flag, offset) in [(0, 60), (1, 52)] {
            let mut rom = fs::read(&path)?;
            rom.truncate(image::BOOT_START);
            let code = [0x3c01_8000, 0x8c2b_1044, 0x1160_0004, 0, 0x242a_1034, 0x1000_0003, 0,
                0x242a_103c, 0, 0x0140_f809, 0, 0x03e0_0008, 0, 0x03e0_0008, 0, 0x03e0_0008, 0, flag];
            rom.extend(code.into_iter().flat_map(u32::to_be_bytes));
            fs::write(&path, rom)?;
            let idx = build(&["--immutable-boot-rodata", "80001044..80001048"])?;
            let site = idx.functions[0].joined().indirect_sites.iter().flatten().find(|s| s.source == Some(ir_analysis::Pc(0, root + 36)))
                .ok_or("diamond transfer")?;
            assert_eq!(site.targets, [ir_analysis::Pc(0, root + offset)], "{site:?}");
            assert_eq!(site.completeness, ir_index::Completeness::Corroborated, "{site:?}");
            assert!(site.evidence.boot_memory.is_some());
        }
        for (op, dependent) in [(0x8c2a_103c, true), (0x242a_102c, false)] {
            let mut rom = fs::read(&path)?;
            rom.truncate(image::BOOT_START);
            let mut data = words;
            data[..6].copy_from_slice(&[0x3c01_8000, op, 0x0140_f809, 0, 0x03e0_0008, 0]);
            rom.extend(data.into_iter().flat_map(u32::to_be_bytes));
            fs::write(&path, rom)?;
            let idx = build(&["--immutable-boot-rodata", "8000103c..80001044"])?;
            let s = idx.functions[0].joined().indirect_sites.iter().flatten().find(|s| s.source == Some(ir_analysis::Pc(0, root + 8))).ok_or("folded site")?;
            assert_eq!(s.evidence.boot_memory.is_some(), dependent, "{s:?}");
            assert_eq!(s.completeness == ir_index::Completeness::Corroborated, dependent, "{s:?}");
        }
        Ok(())
    }

    #[test]
    fn check_symbol_beats_an_aligned_pc_but_auto_selects_the_pc() -> Result<(), Box<dyn Error>> {
        use crate::{check::{BoundOptions, BoundRoot}, image_bytes::Image};
        use ir_core::observation::CommitPoint;

        let scratch = Scratch::new()?;
        let rom_path = scratch.0.join("named.z64");
        let root = fixture::ENTRY.pc;
        let mut rom = vec![0; image::BOOT_START];
        rom[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
        rom[8..12].copy_from_slice(&(root as u32).to_be_bytes());
        // jr ra; li v0,7 and jr ra; li v0,9.
        rom.extend([0x03e0_0008, 0x2402_0007, 0x03e0_0008, 0x2402_0009].into_iter().flat_map(u32::to_be_bytes));
        fs::write(&rom_path, &rom)?;
        fs::write(scratch.0.join("manifest.json"), serde_json::to_vec(&serde_json::json!({
            "version": 1, "sha1": dossier::sha1_hex(arch_common::image_sha1(&rom)), "isa": "mips", "abi": "o32",
        }))?)?;
        let name = "0x80001000";
        fs::create_dir(scratch.0.join("facts"))?;
        fs::write(scratch.0.join("facts/entries.jsonl"), serde_json::to_vec(&serde_json::json!({
            "address": [MIPS.0, root + 8], "name": name,
        }))?)?;
        let mut out = Vec::new();
        crate::check::run_to(&[
            "--n64", rom_path.to_str().ok_or("ROM path")?, "--project", scratch.0.to_str().ok_or("project path")?,
            "--symbol", name, "--assert", "return:reg2==9", "--format", "json",
        ], &mut out)?;
        let report: Value = serde_json::from_slice(&out)?;
        assert_eq!(report["subject"]["entry"], name);
        assert_eq!(report["subject"]["entry_address"], serde_json::json!([MIPS.0, root + 8]));
        assert_eq!(report["verdict"], "holds", "{report}");

        let image = Image::admit(&rom_path, ir_image::ImageSource::N64(rom), None)?;
        let auto = crate::guest::with_image(&image, None, Some(&scratch.0), |bound| {
            bound.with_subject(BoundRoot::Auto(name), BoundOptions::default(), CommitPoint::Terminator,
                |subject, _, _| Ok(subject.entry))
        })?;
        assert_eq!(auto, Some(fixture::ENTRY));
        Ok(())
    }

    #[test]
    fn rom_project_roots_and_hints_are_bounded_by_boot_mapping() -> Result<(), Box<dyn Error>> {
        let scratch = Scratch::new()?;
        let mut rom = vec![0; image::BOOT_START];
        let root = fixture::ENTRY.pc;
        rom[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
        rom[8..12].copy_from_slice(&(root as u32).to_be_bytes());
        let words = [
            // A `jr` keeps both hint kinds at one indirect jump (a `jalr ra` is a call,
            // where branch hints do not apply).
            0x3c09_8000, 0x8d39_1028, 0x0320_0008, 0, // load t9 from root+40, jr t9; nop
            0x0000_000d, 0, // +16: human local-target hint
            0x03e0_0008, 0, // +24: reported callback hint
            0x03e0_0008, 0, // +32: independent project entry
            (root + 48) as u32, 0, // +40: decode-only bytes, not immutable runtime memory
            0x03e0_0008, 0, // +48: mapped but must not be discovered by scanning/folding
        ];
        rom.extend(words.into_iter().flat_map(u32::to_be_bytes));
        let digest = dossier::sha1_hex(arch_common::image_sha1(&rom));
        let rom_path = scratch.0.join("synthetic.z64");
        let index_path = scratch.0.join("boot.index");
        let facts = scratch.0.join("facts");
        fs::create_dir(&facts)?;
        fs::write(&rom_path, rom)?;
        fs::write(scratch.0.join("manifest.json"), serde_json::to_vec(&serde_json::json!({
            "version": 1, "sha1": digest, "isa": "mips", "abi": "o32",
            "code": [{"context": MIPS.0, "start": root, "end": root + 64}],
            "memory": [{"kind": "immutable", "start": root, "end": root + 64}],
        }))?)?;
        fs::write(facts.join("entries.jsonl"), format!(
            "{{\"address\":[0,{}],\"name\":\"extra\"}}\n\
             {{\"address\":[0,{}],\"name\":\"outside\"}}\n", root + 32, root + 56,
        ))?;
        fs::write(facts.join("targets.jsonl"), format!(
            "{{\"source\":[0,{}],\"target\":[0,{}],\"origin\":\"human\",\"kind\":\"branch\"}}\n\
             {{\"source\":[0,{}],\"target\":[0,{}],\"origin\":\"observed\",\"kind\":\"call\",\"evidence\":\"sample-1\"}}\n\
             {{\"source\":[0,{}],\"target\":[0,{}],\"origin\":\"human\",\"kind\":\"entry\"}}\n",
            root + 8, root + 16, root + 8, root + 24, root + 8, root + 56,
        ))?;
        fs::write(facts.join("annotations.jsonl"), format!(
            "{{\"type\":\"fn\",\"address\":[0,{}],\"name\":\"ExtraNamed\"}}\n", root + 32,
        ))?;
        let (_, err) = cli(&[
            "--n64", rom_path.to_str().ok_or("non-UTF8 ROM path")?,
            "--project", scratch.0.to_str().ok_or("non-UTF8 project path")?,
            "--index-all", "--index-out", index_path.to_str().ok_or("non-UTF8 index path")?,
        ])?;
        assert!(err.contains("Ignoring project entry") && err.contains("Ignoring project target"), "{err}");
        let snapshot = Index::read(fs::read(&index_path)?.as_slice())?;
        assert!(snapshot.header.contracts.iter().any(|c| c == "reachable_mapped_boot_only_no_rom_scan"));
        let boot = snapshot.functions.iter().find(|f| f.entry.1 == root).ok_or("missing boot root")?;
        assert!(boot.machine().local_unresolved, "project evidence cannot prove the unresolved transfer");
        for (target, kind) in [(root + 16, ir_index::EdgeKind::HumanBranch), (root + 24, ir_index::EdgeKind::TraceProjectCall)] {
            assert!(boot.joined().calls.iter().any(|edge| edge.source.1 == root + 8
                && edge.target.1 == target && edge.kind == kind));
        }
        assert!(!boot.joined().calls.iter().any(|edge| edge.target.1 >= root + 48));
        assert!(snapshot.functions.iter().any(|f| f.entry.1 == root + 24));
        assert!(snapshot.functions.iter().any(|f| f.entry.1 == root + 32 && f.name == "ExtraNamed"));
        assert!(!snapshot.functions.iter().any(|f| f.entry.1 >= root + 48));
        let (query, _) = cli(&["--query-index", index_path.to_str().ok_or("non-UTF8 index path")?,
            "--callees", "ExtraNamed"])?;
        assert!(query.contains(&format!("ExtraNamed@{:#x}/ctx0 [human]", root + 32)), "{query}");
        let manifest = scratch.0.join("manifest.json");
        let mut settings: Value = serde_json::from_slice(&fs::read(&manifest)?)?;
        settings["contracts"] = serde_json::json!(["immutable-boot-ranges"]);
        let mapped = image::Image::parse(fs::read(&rom_path)?)?;
        let load = |settings: &Value| -> Result<Project, Box<dyn Error>> {
            fs::write(&manifest, serde_json::to_vec(settings)?)?;
            Ok(Project::load(&scratch.0)?)
        };
        assert!(boot_subranges(Some(&load(&settings)?), Some(&mapped)).is_err(), "whole interval extends beyond the mapping");
        settings["memory"] = serde_json::json!([{"kind":"immutable","start":root+40,"end":root+44}]);
        let selected = boot_subranges(Some(&load(&settings)?), Some(&mapped))?.ok_or("missing range")?;
        assert_eq!(selected, [(root+40, &((root+48) as u32).to_be_bytes()[..])]);
        let paths = ["--n64", rom_path.to_str().ok_or("ROM path")?, "--project", scratch.0.to_str().ok_or("project path")?];
        let standalone = scratch.0.join("root.ir");
        assert!(cli(&[paths.as_slice(), &["--export-ir", standalone.to_str().ok_or("IR path")?]].concat()).is_err());
        assert!(!standalone.exists());
        let (dossier, _) = cli(&[paths.as_slice(), &["--dossier"]].concat())?;
        assert!(dossier.lines().filter_map(|s| serde_json::from_str::<Value>(s).ok()).any(|row|
            row["kind"] == "n64_boot" && row["readonly_contract"].as_str().is_some_and(|s| s.starts_with("immutable_boot_ranges:"))));
        cli(&[paths.as_slice(), &["--index-all", "--index-out", index_path.to_str().ok_or("index path")?]].concat())?;
        let selected_index = Index::read(fs::read(&index_path)?.as_slice())?;
        assert!(selected_index.header.contracts.iter().any(|c| c.contains(&format!("[{:#x},{:#x})", root+40, root+44))));
        settings["contracts"] = serde_json::json!([]);
        settings["code"][0]["end"] = serde_json::json!(root + 32);
        fs::write(&manifest, serde_json::to_vec(&settings)?)?;
        cli(&[paths.as_slice(), &["--immutable-boot-payload", "--index-all", "--index-out",
            index_path.to_str().ok_or("index path")?]].concat())?;
        let clipped = Index::read(fs::read(&index_path)?.as_slice())?.header.semantic_contract;
        assert!(matches!(clipped.placement, ImagePlacement::MappedBoot { memory: BootMemory::ImmutableRanges { .. }, .. }));
        let code = [CodeRange { context: MIPS.0, start: root, end: root + 32 }];
        assert_eq!(clipped.admission, ImageAdmission::from_ranges(&code, &selected));
        assert_ne!(clipped.admission.code_sha256, selected_index.header.semantic_contract.admission.code_sha256);
        Ok(())
    }

    #[test]
    fn caller_parameter_tables_only_seed_consumed_immutable_code_candidates() -> Result<(), Box<dyn Error>> {
        let scratch = Scratch::new()?;
        let root = fixture::ENTRY.pc;
        let dispatcher = root + 0x40;
        let (first, second, unrelated, denied) = (root + 0x80, root + 0x88, root + 0x90, root + 0x98);
        let (table_a, table_b, unused) = (root + 0xc0, root + 0xd0, root + 0xd8);
        let mut words = [0; 0xe0 / 4];
        let jal = 0x0c00_0000 | ((dispatcher as u32 >> 2) & 0x03ff_ffff);
        for (at, table) in [(0, table_a), (0x20, table_b)] {
            words[at / 4..][..6].copy_from_slice(&[
                0x3c04_8000, // lui a0, 0x8000
                0x3c06_8000, 0x24c6_10d8, // a2 = unused, not the table operand
                jal, 0x2484_0000 | (table as u32 & 0xffff), // a0 set in the JAL delay slot
                0x0000_000d, // break
            ]);
        }
        words[0x40 / 4..][..12].copy_from_slice(&[
            0x27bd_ffe0, 0xafbf_001c, // save ra above the O32 outgoing argument area
            0x0005_4080, 0x0104_4021, 0x8d19_0000, // t9 = lw(a0 + a1 * 4)
            0xafb9_0018, 0x8fb9_0018, // private spill and reload
            0x0320_f809, 0, // jalr t9; nop
            0x8fbf_001c, 0x03e0_0008, 0x27bd_0020, // restore, return
        ]);
        for entry in [first, second, unrelated, denied] {
            words[((entry - root) / 4) as usize] = 0x03e0_0008; // jr ra
        }
        words[0xc0 / 4..][..2].copy_from_slice(&[first as u32, denied as u32]);
        words[0xd0 / 4..][..3].copy_from_slice(&[second as u32, unrelated as u32, unrelated as u32]);
        let mut rom = vec![0; image::BOOT_START];
        rom[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
        rom[8..12].copy_from_slice(&(root as u32).to_be_bytes());
        rom.extend(words.into_iter().flat_map(u32::to_be_bytes));

        let rom_path = scratch.0.join("parameter.z64");
        let index_path = scratch.0.join("parameter.index");
        let manifest = scratch.0.join("manifest.json");
        let facts = scratch.0.join("facts");
        fs::create_dir(&facts)?;
        fs::write(&rom_path, &rom)?;
        let mut project = serde_json::json!({
            "version": 1, "sha1": dossier::sha1_hex(arch_common::image_sha1(&rom)), "isa": "mips", "abi": "o32",
            "code": [{"context": MIPS.0, "start": root, "end": denied}],
            "contracts": ["immutable-boot-ranges"],
            "memory": [
                {"kind":"immutable","start":table_a,"end":table_a + 8},
                {"kind":"immutable","start":table_b,"end":table_b + 4},
                {"kind":"immutable","start":unused,"end":unused + 4},
            ],
        });
        fs::write(&manifest, serde_json::to_vec(&project)?)?;
        let entries = facts.join("entries.jsonl");
        let caller = format!("{{\"address\":[0,{}],\"name\":\"other\"}}\n", root + 0x20);
        fs::write(&entries, &caller)?;
        let args = ["--n64", rom_path.to_str().ok_or("ROM path")?, "--project", scratch.0.to_str().ok_or("project path")?,
            "--index-all", "--index-out", index_path.to_str().ok_or("index path")?];
        let build = |extra: &[&str]| -> Result<Index, Box<dyn Error>> {
            cli(&[args.as_slice(), extra].concat())?;
            Ok(Index::read(fs::read(&index_path)?.as_slice())?)
        };
        let check = |index: &Index, completeness, expected: &[u64]| {
            let f = index.functions.iter().find(|f| f.entry.1 == dispatcher).expect("dispatcher");
            let site = f.joined().indirect_sites.iter().flatten().find(|s| s.evidence.parameter_table.is_some())
                .unwrap_or_else(|| panic!("missing parameter site: {f:?}"));
            assert!(f.machine().local_unresolved, "candidate roots cannot close its computed call");
            assert!(site.evidence.conditions.stack_frame, "reloaded target relies on the frame contract");
            assert_eq!(site.completeness, completeness, "{site:?}");
            assert_eq!(site.targets.iter().map(|pc| pc.1).collect::<Vec<_>>(), expected, "{site:?}");
        };
        let has = |index: &Index, entry| index.functions.iter().any(|f| f.entry.1 == entry && f.failure().is_none());
        let baseline = build(&[])?;
        check(&baseline, ir_index::Completeness::Open, &[]);
        assert!(!has(&baseline, first) && !has(&baseline, second));
        let flag = "--index-seed-parameter-tables";
        let seeded = build(&[flag])?;
        check(&seeded, ir_index::Completeness::Corroborated, &[first, second]);
        assert!(seeded.header.contracts.iter().any(|c| c == "parameter_table_candidate_roots"));
        assert!(has(&seeded, first) && has(&seeded, second));
        assert!(!seeded.functions.iter().any(|f| [unrelated, denied].contains(&f.entry.1)));
        assert!(seeded.functions.iter().filter(|f| [first, second].contains(&f.entry.1)).all(|f|
            f.diagnostics().iter().any(|note| note.contains("parameter-table candidate: caller") && note.contains("immutable word"))));
        check(&build(&[flag, "--max-functions", "3"])?, ir_index::Completeness::Open, &[]);

        // Pre-admission by project facts gives the same corroboration without seeding.
        fs::write(&entries, format!("{caller}{{\"address\":[0,{first}],\"name\":\"one\"}}\n\
            {{\"address\":[0,{second}],\"name\":\"two\"}}\n"))?;
        check(&build(&[])?, ir_index::Completeness::Corroborated, &[first, second]);
        project["contracts"] = serde_json::json!([]);
        fs::write(&manifest, serde_json::to_vec(&project)?)?;
        check(&build(&[])?, ir_index::Completeness::Open, &[]);
        assert!(build(&[flag]).expect_err("seeding without an immutable contract").to_string().contains("immutable-boot-ranges"));
        Ok(())
    }

    #[test]
    fn fixture_brief_has_deterministic_witnessed_o32_ir() -> Result<(), Box<dyn Error>> {
        let args = [
            "--fixture", "--entry", "80001000", "--max-functions", "2", "--format", "brief",
        ];
        let (brief, err) = cli(&args)?;
        assert!(err.is_empty());
        assert_eq!(brief, cli(&args)?.0);
        assert!(brief.contains("read_reg[$sp"));
        assert!(brief.contains("$ra"));
        assert!(brief.contains("@0xffffffff80001014")); // Actual JAL.
        assert!(brief.lines().any(|line| {
            line.contains("read_mem[") && line.contains("@0xffffffff80001104")
        }));
        assert!(brief.contains("machine-return (proved under ABI)"));
        Ok(())
    }

    #[test]
    fn fixture_explicit_slice_marks_the_seed_and_limits_only_the_l1() -> Result<(), Box<dyn Error>> {
        let args = ["--fixture", "--max-functions", "2", "--format", "brief", "--slice", "site:b0:term"];
        let (full, _) = cli(&args)?;
        let (only, _) = cli(&[args.as_slice(), &["--slice-only"]].concat())?;
        for text in [&full, &only] {
            assert!(text.contains("backward \"queried L1 site\""), "{text}");
            assert!(text.lines().any(|line| line.starts_with("    ") && line.contains("in-slice bb0.term")), "{text}");
        }
        assert!(only.contains("not executable IR"), "{only}");
        let helper_load = |text: &str| text.lines().any(|line| {
            line.contains("read_mem[") && line.contains("@0xffffffff80001104")
        });
        assert!(helper_load(&full) && !helper_load(&only));
        assert!(only.contains("0xffffffff80001100"), "the helper remains in discovery evidence");

        let (unmatched, _) = cli(&["--fixture", "--format", "brief", "--slice-only", "--slice", "reg:65535"])?;
        assert!(unmatched.contains("Focus reg:65535: no matching site"), "{unmatched}");
        assert!(unmatched.contains("L1 blocks omitted (no available slice)") && !helper_load(&unmatched), "{unmatched}");
        assert!(!unmatched.contains("  bb0:"), "an empty slice-only selection lists no L1 block: {unmatched}");
        assert!(unmatched.contains("L1 @"), "function headers and summaries remain: {unmatched}");
        Ok(())
    }

    #[test]
    fn slice_flags_reject_incompatible_formats_and_index_modes() {
        for (args, reason) in [
            (&["--fixture", "--format", "brief", "--slice-only"][..], "explicit --slice"),
            (&["--fixture", "--dossier", "--slice", "return"], "only with --format brief"),
            (&["--fixture", "--slice", "--format", "brief"], "requires a selector"),
            (&["--fixture", "--index-all", "--index-out", "unused", "--slice", "return"], "cannot emit inspection formats, IR or slices"),
            (&["--query-index", "unused", "--slice-only"], "takes no lifting, indexing or display option (--slice-only)"),
            (&["--query-index", "unused", "--overlay", "notes.json"], "takes no lifting, indexing or display option (--overlay)"),
            (&["--query-index", "unused", "--trace", "trace.json"], "takes no lifting, indexing or display option (--trace)"),
            (&["--query-index", "unused", "--allow-sha1-mismatch"], "takes no lifting, indexing or display option (--allow-sha1-mismatch)"),
        ] {
            assert!(cli(args).expect_err("incompatible slice flags").to_string().contains(reason), "{args:?}");
        }
    }

    #[test]
    fn fixture_text_is_default_and_ir_is_opt_in() -> Result<(), Box<dyn Error>> {
        let (text, err) = cli(&["--fixture"])?;
        assert!(err.is_empty());
        assert_eq!(text, cli(&["--fixture", "--format", "text"])?.0);
        assert!(text.contains("Call graph: 2 discovered functions"));
        assert!(text.contains("Discovery diagnostics:"));
        assert!(text.contains("$ra") && !text.contains("$$ra"));
        assert!(!text.contains("read_reg[$sp"));
        let (with_ir, _) = cli(&["--fixture", "--emit-ir"])?;
        assert!(with_ir.contains("read_reg[29,") && !with_ir.contains("read_reg[$sp"));
        assert!(!with_ir.contains("Call graph:"), "IR-only output does not request type inference");
        Ok(())
    }

    #[test]
    fn dossier_alias_keeps_stdout_ndjson_with_optional_ir() -> Result<(), Box<dyn Error>> {
        let args = ["--fixture", "--entry", "0x80001100", "--max-functions", "1"];
        let (dossier, err) = cli(&[args.as_slice(), &["--format", "dossier"]].concat())?;
        assert!(err.is_empty());
        assert_eq!(dossier, cli(&[args.as_slice(), &["--dossier"]].concat())?.0);
        let (with_ir, err) = cli(&[args.as_slice(), &["--dossier", "--emit-ir"]].concat())?;
        assert!(err.is_empty());
        let parse = |text: &str| {
            text.lines().map(serde_json::from_str::<Value>).collect::<Result<Vec<_>, _>>()
        };
        let plain_rows = parse(&dossier)?;
        let mut rows = parse(&with_ir)?;
        assert_eq!(rows[0]["reg_names"]["29"], "$sp");
        assert_eq!(rows[0]["reg_names"]["31"], "$ra");
        assert_eq!(rows[0]["limits"]["functions"], 1);
        let at = rows
            .iter()
            .position(|row| row["kind"] == "annotated_l1")
            .expect("annotated IR row");
        let row = rows.remove(at);
        assert_eq!(row["function"]["pc"], "0xffffffff80001100");
        let ir = row["ir"].as_str().expect("L1 text");
        assert!(ir.contains("read_reg[$ra"));
        assert!(ir.contains("@0xffffffff80001104"));
        assert_eq!(rows, plain_rows);
        assert_eq!(
            cli(&["--help", "--format", "dossier"])?,
            (String::new(), format!("{USAGE}\nFor shared indexing flags (--index-all, --project, ...), see `custom-ir inspect --help`.\n")),
        );
        Ok(())
    }

    #[test]
    fn fixture_analysis_views_keep_discovery_and_source_pcs() -> Result<(), Box<dyn Error>> {
        let args = ["--fixture", "--max-functions", "2", "--dossier", "--emit-ir"];
        let run = |selection: &[&str]| cli(&[args.as_slice(), selection].concat());
        let render = |selection: &[&str]| -> Result<Vec<Value>, Box<dyn Error>> {
            let (out, err) = run(selection)?;
            assert!(err.is_empty());
            Ok(out.lines().map(serde_json::from_str).collect::<Result<_, _>>()?)
        };
        assert_eq!(run(&[])?, run(&["--view", "canonical"])?);
        assert_eq!(run(&["--mem2reg"])?, run(&["--mem2reg", "--view", "clean"])?);
        let canonical = render(&[])?;
        let discovery = |items: &[Value]| {
            items.iter().filter(|row| row["kind"] == "edge" || row["kind"] == "diagnostic")
                .cloned().collect::<Vec<_>>()
        };
        assert!(discovery(&canonical).iter().any(|row| row["kind"] == "edge"));
        for (flags, name, seeded, promoted) in [
            (&["--view", "guided"][..], "fact_guided_l1", false, false),
            (&["--view", "clean"], "clean_l1", true, false),
            (&["--mem2reg"], "clean_private_stack_l1", true, true),
        ] {
            let rows = render(flags)?;
            assert_eq!(rows[0]["analyzed_ir"], name);
            assert_eq!(rows[0]["contracts"]["abi_entry_sp_alignment_seeded"], seeded);
            assert_eq!(rows[0]["contracts"]["private_stack_mem2reg"].is_string(), promoted);
            assert_eq!(discovery(&rows), discovery(&canonical));
            let function = rows.iter().find(|row| row["kind"] == "function").ok_or("missing function")?;
            let count = &function["l1_ops"];
            if seeded {
                assert!(count["analyzed"].is_u64() && count["guided"].is_null());
            } else {
                assert!(count["guided"].is_u64());
            }
            let helper = rows.iter().find(|row| {
                row["kind"] == "annotated_l1" && row["function"]["pc"] == "0xffffffff80001100"
            }).ok_or("missing helper IR")?;
            let ir = helper["ir"].as_str().ok_or("missing IR text")?;
            assert!(ir.lines().any(|line| line.contains("read_mem[") && line.contains("@0xffffffff80001104")));
        }
        let text = cli(&["--fixture", "--max-functions", "1", "--mem2reg"])?.0;
        assert!(text.contains("ABI entry SP alignment seeded: true"));
        assert!(text.contains("Private-stack mem2reg: private stack bytes are mapped, nonfaulting, plain RAM"));
        Ok(())
    }

    #[test]
    fn rejects_invalid_analysis_views() {
        for (flags, message) in [
            (&["--view", "fast"][..], "--view needs canonical, guided or clean"),
            (&["--view", "clean", "--view", "clean"], "specify --view only once"),
            (&["--mem2reg", "--view", "canonical"], "requires --view clean"),
            (&["--view", "guided", "--mem2reg"], "requires --view clean"),
        ] {
            let args = [&["--fixture"][..], flags].concat();
            assert!(cli(&args).expect_err("invalid or ambiguous request").to_string().contains(message));
        }
        assert!(cli(&["--view", "clean"]).is_err());
        assert!(cli(&["--mem2reg"]).is_err());
    }

    #[test]
    fn project_entry_prefers_exact_label_over_qualified_syntax() -> Result<(), Box<dyn Error>> {
        let scratch = Scratch::new()?;
        let facts = scratch.0.join("facts");
        fs::create_dir(&facts)?;
        let target = Address { context: MIPS, pc: 0xffff_ffff_8000_1000 };
        let literal = Address { context: MIPS, pc: 0xffff_ffff_8000_1200 };
        fs::write(scratch.0.join("manifest.json"), serde_json::to_vec(&serde_json::json!({
            "version": 1, "sha1": "0".repeat(40), "isa": "mips", "abi": "o32",
        }))?)?;
        fs::write(facts.join("entries.jsonl"), format!(
            "{{\"address\":[0,{}],\"name\":\"handler\"}}\n\
             {{\"address\":[0,{}],\"name\":\"handler@0x80001000\"}}\n",
            target.pc, literal.pc,
        ))?;
        let project = Project::load(&scratch.0)?;
        assert_eq!(project_entry("handler@0x80001000", Some(&project))?.address(), literal);
        assert!(project_entry("handler@0x80001200", Some(&project)).is_err());
        assert_eq!(project_entry("handler@0x80001000@0x80001200", Some(&project))?.address(), literal);
        Ok(())
    }
}
