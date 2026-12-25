use super::Options;
use arch_common::MachineTarget;
use arch_common::{Abi, Lifted};
use ir_analysis::{discover::{IndirectResolver, Limits, discover_scoped}, effects::{ExportSummary, Placement}, frame::FrameContract};
use ir_report::dossier::Image;
use ir_index::{AnalysisAssumptions, DispatchTable, Export, ExportTable, Header, Index, ObjectName, ReuseTable, SemanticContract, driver::DriverTiming, whole::{self, LinkedLibrary}};
use ir_core::provenance::Address;
use ir_workbench::workspace::Identity;
use ir_sat::{path, resolve::PathSatResolver};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Write,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant},
};

pub(super) struct Input<'a> {
    pub target: MachineTarget,
    pub abi: &'a Abi<'a>,
    pub image: Image<'a>,
    pub decode_admission: super::DecodeAdmission<'a>,
    pub roots: BTreeMap<Address, String>,
    pub entry_coverage: bool,
    pub verified_entry: &'a (dyn Fn(Address) -> bool + Sync),
    pub names: &'a BTreeMap<Address, String>,
    pub objects: Vec<ObjectName>,
    pub start: Instant,
    /// The image's own addresses `[start, end)`.
    pub extent: (u64, u64),
    /// Genuine loader exports; only `--index-exports` requests summary analysis.
    pub exports: Vec<Export>,
    /// Its imports (`--link`).
    pub imports: Vec<ImportRef>,
    pub dispatch_data: &'a [(u64, u64)],
    pub data_ranges: &'a [(u64, u64)],
    pub initial_data: &'a [(u64, &'a [u8])],
    pub leaf_vtables: Option<(whole::LeafVtables<'a>, bool)>,
    pub rtti_truncated: bool,
    pub local_tables: Option<ir_analysis::discover::LocalTables<'a>>,
}

/// One import: the address its calls are bound to, the library that must
/// define it (a PE DLL; none in an ELF's flat namespace), and the symbol.
pub(super) struct ImportRef {
    pub at: Address,
    pub library: Option<String>,
    pub name: Option<String>,
    pub ordinal: Option<u32>,
}

/// Where linked libraries' own addresses go: windows of `WINDOW` bytes
/// from `WINDOWS` up, one per library, clear of any image this CLI loads.
const WINDOWS: u64 = 0x7e00_0000_0000;
const WINDOW: u64 = 1 << 36;
const MAX_WINDOWS: u64 = (0x8000_0000_0000 - WINDOWS) / WINDOW;

/// Calls bound to linked libraries' exports, the header lines naming the
/// libraries, and labels for their windows.
#[derive(Default)]
struct Linking {
    imports: BTreeMap<Address, (ExportSummary, Vec<Placement>)>,
    sources: BTreeMap<Address, String>,
    entries: BTreeMap<Address, Address>,
    methods: Vec<(Address, ExportSummary)>,
    libraries: Vec<LinkedLibrary>,
    tables: BTreeMap<u64, DispatchTable>,
    code_entries: BTreeSet<ir_analysis::Pc>,
}

impl Linking {
    fn prune_overlaps(&mut self, mut conflicting: BTreeSet<u64>) {
        // Both records are suspect if independently published prefixes overlap.
        let mut extent: Option<(u64, u64)> = None;
        for table in self.tables.values() {
            let end = table.base + u64::from(table.bits / 8) * table.targets.len() as u64;
            if let Some((base, past)) = extent && table.base < past {
                conflicting.extend([base, table.base]);
                if end <= past { continue; }
            }
            extent = Some((table.base, end));
        }
        self.tables.retain(|base, _| !conflicting.contains(base));
    }

    fn admit_factories(&mut self, semantic: &mut SemanticContract, abi: &Abi<'_>) {
        for (&binding, (summary, places)) in &mut self.imports {
            let Some(flow) = &summary.flow else { continue };
            if flow.installed.is_some() {
                if let Some(p) = ir_index::InstalledProducer::place(binding.into(), flow, places[0], &self.tables, abi) {
                    semantic.linked_installations.push((binding.into(),p));
                } else { summary.flow = None; }
                continue;
            }
            if flow.fresh.is_none() { continue; }
            // All preserved slots belong to a single certificate. If conflicting
            // prefixes removed any of them, retain the semantic import only.
            let before = semantic.linked_factories.len();
            for &stamp in &flow.stamps {
                let Some((link, ir_index::ExportLane::Fresh(origin))) =
                    ir_index::LinkedStamp::place(binding.into(), flow, stamp, places[0], &self.tables, abi) else {
                    semantic.linked_factories.truncate(before);
                    summary.flow = None;
                    break;
                };
                semantic.linked_factories.push((link, origin));
            }
        }
        // Populate after `summary.flow` pruning above so the replay contract
        // matches `Transport::bind` identically.
        for (&binding, (summary, places)) in &self.imports {
            if self.sources.contains_key(&binding)
                && let Some(p) = places.first()
                && let Some(entry) = self.entries.get(&binding).copied()
                    .or_else(|| summary.flow.as_ref().map(|f| f.entry.into()))
                && (p.start..p.end).contains(&entry.pc)
                && let Some(pc) = p.window.checked_add(entry.pc - p.start)
                && summary.captured_helper_eligible(abi, places)
            {
                semantic.linked_captured_helpers.push(ir_index::LinkedCapturedHelper {
                    binding: binding.into(),
                    entry: Address { pc, ..entry }.into(),
                });
            }
        }
        semantic.linked_captured_helpers.sort_unstable();
    }
}

fn read_index(path: &Path, jobs: usize) -> Result<Index, String> {
    let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    Index::read_with_jobs(std::io::BufReader::new(file), jobs).map_err(|e| format!("{}: {e}", path.display()))
}

/// Bind `imports` to the exports of the linked indexes (`--link`, then the
/// project's). A library must be indexed for the same ISA and ABI under the
/// same MXCSR and private-stack contracts, with an export table; a PE import
/// binds only in the DLL it names, an ELF import in exactly one library (two
/// that define it refuse). An export with no summary leaves its import unbound.
fn link(links: &[(String, PathBuf)], semantic: &SemanticContract, extent: (u64, u64), imports: &[ImportRef], jobs: usize) -> Result<Linking, String> {
    if links.is_empty() { return Ok(Linking::default()); }
    if extent.1 > WINDOWS || extent.0 >= extent.1 {
        return Err(format!("cannot link this image: --link requires an ELF or PE address range below {WINDOWS:#x}, where library mappings begin"));
    }
    let (sha1, isa, abi) = (&semantic.sha1, semantic.isa.as_str(), semantic.abi.as_str());
    let assumptions = semantic.assumptions;
    // Establish eligibility for the whole input set before identity,
    // placement or name collisions can obscure a names-only archive.
    let mut inputs = Vec::with_capacity(links.len());
    for (name, path) in links {
        let index = read_index(path, jobs)?;
        if !index.exports.as_ref().is_some_and(|table| table.summaries_included) {
            return Err(format!("linked library {name}={}: --link requires export summaries; rebuild the library index with --index-exports", path.display()));
        }
        inputs.push(index);
    }
    let mut libraries: Vec<(LinkedLibrary, Index)> = Vec::with_capacity(links.len());
    for ((name, path), index) in links.iter().zip(inputs) {
        let header = &index.header.semantic_contract;
        let what = format!("linked library {name}={}", path.display());
        let table = index.exports.as_ref().expect("preflighted export table");
        if (header.isa.as_str(), header.abi.as_str()) != (isa, abi) {
            return Err(format!("{what}: indexed for {}/{}, not {isa}/{abi}", header.isa, header.abi));
        }
        let library = header.assumptions;
        if library.memory_bus != assumptions.memory_bus {
            return Err(format!("{what}: built under a different memory bus policy than this index"));
        }
        if library.frame != assumptions.frame || library.memory != assumptions.memory
            || library.private_stack_values != assumptions.private_stack_values
            || library.assume_default_mxcsr != assumptions.assume_default_mxcsr
            || library.assume_aligned_loads != assumptions.assume_aligned_loads
            || header.view != semantic.view || header.execution_mode != semantic.execution_mode
        {
            return Err(format!("{what}: built under other frame, private-stack or MXCSR contracts than this index"));
        }
        if libraries.iter().any(|(held, _)| held.name.eq_ignore_ascii_case(name) || held.sha1.eq_ignore_ascii_case(&header.sha1)) {
            return Err(format!("{what}: the library is linked twice"));
        }
        // This image's own addresses never move to a window.
        if header.sha1.eq_ignore_ascii_case(sha1) || header.linked_exports.iter().any(|nested| nested.sha1.eq_ignore_ascii_case(sha1))
        {
            return Err(format!("{what}: the library is this image, or links it"));
        }
        let (start, end) = table.image;
        let window = WINDOWS + libraries.len() as u64 * WINDOW;
        if end > WINDOWS || end - start > WINDOW || libraries.len() as u64 >= MAX_WINDOWS {
            return Err(format!("{what}: no address window fits the library; each of {MAX_WINDOWS} slots holds up to 64 GiB and the original image must end at or below {WINDOWS:#x}"));
        }
        let library = LinkedLibrary {
            name: name.clone(), sha1: header.sha1.clone(), exports_sha256: table.fingerprint()?,
            bound: 0, declared: false, placement: Placement { start, end, window },
        };
        libraries.push((library, index));
    }
    // A library's own linked libraries keep their windows' contents: each
    // moves to the window that library has here, or to one of its own.
    let mut extra = Vec::new();
    let mut placements: Vec<Vec<Placement>> = Vec::new();
    for (library, index) in &libraries {
        let name = &library.name;
        let mut ranges = vec![library.placement];
        for nested in &index.header.semantic_contract.linked_exports {
            let size = nested.placement.end - nested.placement.start;
            // Windows this tool assigns: one per library, each its own slot.
            let slot = nested.placement.window.checked_sub(WINDOWS).filter(|offset| offset % WINDOW == 0).map(|offset| offset / WINDOW);
            if size > WINDOW || slot.is_none_or(|slot| slot >= MAX_WINDOWS) {
                return Err(format!("linked library {name}: dependency {} uses an incompatible address window; rebuild the linked indexes together", nested.name));
            }
            // A shared image gets one window only if both paths import its
            // same exports at the same source addresses. The old destination
            // window belongs to each importer and need not agree.
            let held = libraries.iter().map(|(library, _)| library).chain(&extra)
                .find(|other| other.sha1.eq_ignore_ascii_case(&nested.sha1));
            let window = match held {
                Some(held) => {
                    let conflict = if (held.placement.start, held.placement.end) != (nested.placement.start, nested.placement.end) {
                        Some("source address ranges")
                    } else if !held.exports_sha256.eq_ignore_ascii_case(&nested.exports_sha256) {
                        Some("export fingerprints")
                    } else {
                        None
                    };
                    if let Some(conflict) = conflict {
                        return Err(format!("linked library {name}: dependency {} conflicts with {} for image SHA-1 {}: different {conflict}",
                            nested.name, held.name, nested.sha1));
                    }
                    held.placement.window
                }
                None => {
                    let slot = libraries.len() + extra.len();
                    let window = WINDOWS + slot as u64 * WINDOW;
                    if slot as u64 >= MAX_WINDOWS { return Err(format!("cannot place dependency {} of {name}: all {MAX_WINDOWS} library address windows are in use", nested.name)); }
                    extra.push(LinkedLibrary { bound: 0, placement: Placement { window, ..nested.placement }, ..nested.clone() });
                    window
                }
            };
            ranges.push(Placement { start: nested.placement.window, end: nested.placement.window + size, window });
        }
        placements.push(ranges);
    }
    let mut linking = Linking::default();
    let mut conflicting = BTreeSet::new();
    for ((library, index), ranges) in libraries.iter().zip(&placements) {
        let tables = &index.exports.as_ref().expect("checked export table").tables;
        if tables.is_empty() { continue; }
        // Transport only the dependency function entries that a published
        // table uses, including evidence retained for a transitive re-export.
        let needed: BTreeSet<_> = tables.iter().flat_map(|table| table.targets.iter().copied()).collect();
        let entries = index.functions.iter().filter(|row| row.failure().is_none()).map(|row| row.entry)
            .chain(index.linked_dispatch_entries.iter().copied());
        for entry in entries.filter(|entry| needed.contains(entry)) {
            if let Some(range) = ranges.iter().find(|range| (range.start..range.end).contains(&entry.1)) {
                linking.code_entries.insert(ir_analysis::Pc(entry.0, range.window + (entry.1 - range.start)));
            }
        }
        for table in tables {
            let placed = ranges.iter().find_map(|&range| table.placed(range))
                .ok_or_else(|| format!("linked library {}: dispatch table at {:#x} has no placement", library.name, table.base))?;
            if conflicting.contains(&placed.base) { continue; }
            match linking.tables.entry(placed.base) {
                std::collections::btree_map::Entry::Vacant(slot) => { slot.insert(placed); }
                std::collections::btree_map::Entry::Occupied(mut slot) => {
                    let previous = slot.get();
                    let count = previous.targets.len().min(placed.targets.len());
                    if (previous.bits, previous.big_endian) != (placed.bits, placed.big_endian)
                        || previous.targets[..count] != placed.targets[..count]
                    {
                        conflicting.insert(placed.base);
                        slot.remove();
                    } else {
                        slot.get_mut().targets.truncate(count);
                    }
                }
            }
        }
    }
    linking.prune_overlaps(conflicting);
    for import in imports {
        let mut found = None;
        for (n, (library, index)) in libraries.iter().enumerate() {
            if import.library.as_ref().is_some_and(|name| !name.eq_ignore_ascii_case(&library.name)) { continue; }
            let table = index.exports.as_ref().expect("checked export table");
            let export = table.symbols.iter().find(|export| match (&import.name, import.ordinal) {
                (Some(wanted), _) => export.name.as_ref() == Some(wanted),
                (None, Some(ordinal)) => export.ordinal == Some(ordinal),
                (None, None) => false,
            });
            if let Some(export) = export && found.replace((n, export)).is_some() {
                return Err(format!("import {:?} is defined by more than one linked library", import.name));
            }
        }
        if let Some((n, Export { summary: Some(summary), entry, .. })) = found {
            linking.imports.insert(import.at, (summary.clone(), placements[n].clone()));
            if let Some(entry) = entry { linking.entries.insert(import.at, (*entry).into()); }
            let uses_declared = summary.uses_declared_contract();
            let (library, _) = &mut libraries[n];
            linking.sources.insert(import.at, library.sha1.clone());
            library.declared |= uses_declared;
            library.bound += 1;
        }
    }
    // A table word may name a method the consumer never imports. Resolve
    // against all verified exports in the placed windows, including aliases
    // and targets of tables re-exported by a different linked image.
    let methods: BTreeSet<_> = linking.tables.values().flat_map(|t| t.targets.iter().copied()).collect();
    if !methods.is_empty() {
        for (library, index) in &mut libraries {
            let p = library.placement;
            let exports = index.exports.take().expect("checked export table");
            for export in exports.symbols {
                let (Some(entry), Some(summary)) = (export.entry, export.summary) else { continue };
                if !(p.start..p.end).contains(&entry.1) { continue; }
                let placed = ir_analysis::Pc(entry.0, p.window + (entry.1 - p.start));
                if methods.contains(&placed) { linking.methods.push((placed.into(), summary)); }
            }
        }
    }
    linking.libraries = libraries.into_iter().map(|(library, _)| library).chain(extra).collect();
    Ok(linking)
}

/// `concurrent`: whether discoveries of different roots may run at once
/// (`lift` keeps no per-root state).
pub(super) fn build(
    out: &mut impl Write,
    options: &Options,
    input: Input<'_>,
    concurrent: bool,
    lift: impl Fn(Address, Address) -> Result<Option<Lifted>, String> + Sync,
) -> Result<(), String> {
    let Input {
        target,
        abi,
        image,
        decode_admission,
        mut roots,
        entry_coverage,
        verified_entry,
        names,
        mut objects,
        start,
        extent,
        exports,
        imports,
        dispatch_data,
        data_ranges,
        initial_data,
        leaf_vtables,
        rtti_truncated,
        local_tables,
    } = input;
    let loaded_project_buf = options.loaded_project_path();
    let loaded_project_path = loaded_project_buf.as_deref();
    let initial_project_sha256 = crate::workspace::project_semantic_digest(loaded_project_path)?;
    let layout_loader = leaf_vtables.map(|(loader, _)| loader);
    let leaf_vtables = leaf_vtables.and_then(|(loader, discover)| discover.then_some(loader));
    let sha1 = image.digest.ok_or("index requires an image digest")?;
    let (isa, abi_name) = target.identity();
    let static_project = options.project.as_ref().map(ir_workbench::workspace::static_project);
    let project = static_project.as_ref();
    let binding = Identity::target(sha1, target, image.placement).bind(project)?;
    let frame = binding.frame(FrameContract::AbiPrivateLocals);
    let clipped = binding.readonly(image.readonly);
    let readonly = clipped.as_ref();
    if let Some(p) = project {
        roots.extend(p.entries.iter().map(|(&at, name)| (at, name.clone())));
    }
    if roots.is_empty() {
        return Err("no admitted function roots for index; select an executable --entry HEX or supply a matching project with code entries".into());
    }
    let mut limits = options.limits;
    if !options.index.max_functions_explicit {
        limits.max_functions = usize::MAX;
    }
    let one = Limits {
        max_functions: 1,
        ..limits
    };
    let mut contracts=vec![image.origin.to_owned(),format!("frame={frame:?}; memory=Normal; discovery machine-return recognition is ABI-conditional"),
        "tail calls: a constant transfer to another root or to an address the decoder refuses, with the entry stack pointer and return address in place (the same frame contract), is a call whose continuation returns".into(),
        "canonical L1 outside explicitly listed body replacements; no egglog packs, entry-SP specialization or private-stack promotion; indirect closure only where statically established".into(),
        ir_index::CALL_FACT_SCOPE.into()];
    if rtti_truncated {
        contracts.push(whole::rtti::TRUNCATED_NOTE.into());
    }
    if leaf_vtables.is_some() {
        contracts.push("PE leaf-vtable rows: bounded Win64 bodies at receiver-corroborated relocated entries; structural roots are analyzed separately and receiver matches are not exhaustive".into());
    }
    if options.observed_vptr_stability {
        contracts.push(ir_index::InstalledLoad::PREMISE.into());
    }
    if options.index_sat_indirect {
        contracts.push("sat_local: bounded exhaustive SAT projection of unresolved local transfers; targets may overapproximate execution".into());
    }
    if let Some(p) = project {
        contracts.extend(
            p.manifest
                .contracts
                .iter()
                .map(|c| format!("project declaration: {c}")),
        );
    }
    let mut build = options.index.build_options(frame, &mut contracts)?;
    let unrestricted_project = project.is_none_or(|p| p.manifest.code.is_empty() && p.manifest.memory.is_empty());
    build.unrestricted_catalog = target.profile().isa() != arch_common::Isa::Gba && !rtti_truncated
        && options.entries.is_empty() && options.symbols.is_empty() && !options.index.max_functions_explicit && unrestricted_project;
    build.all_image_roots = all_image_roots_allowed(target.profile().isa(), entry_coverage, build.unrestricted_catalog, project);
    let declared = ir_index::driver::declared_bodies(project, abi, &|reg| target.bank().register(reg).map(|r| r.width), &mut contracts)?;
    let allocators = ir_index::driver::declared_allocators(project);
    let links: Vec<_> = options.links.iter().chain(project.iter().flat_map(|p| &p.linked_libraries)).cloned().collect();
    // The addresses imports are bound to are this image's own too: a value
    // naming one moves, and so is dropped, with the image.
    let low = imports.iter().map(|import| import.at.pc).min().unwrap_or(u64::MAX);
    let high = imports.iter().map(|import| import.at.pc.saturating_add(1)).max().unwrap_or(0);
    let extent = (extent.0.min(low), extent.1.max(high));
    let mut semantic = SemanticContract::new(sha1, isa, abi_name, image.placement);
    semantic.admission = decode_admission.capture(readonly, &binding.code(decode_admission.ranges));
    semantic.code_ranges = decode_admission.ranges.iter().map(|r| (r.start, r.end)).collect();
    semantic.code_ranges.sort_unstable();
    // ARM and Thumb can admit the same bytes. This union is only for
    // classifying pointer values, not for admitting instruction fetches.
    semantic.code_ranges.dedup_by(|next, prior| {
        if next.0 > prior.1 { return false; }
        prior.1 = prior.1.max(next.1);
        true
    });
    semantic.memory_regions = if target.profile().isa() == arch_common::Isa::Gba {
        ir_index::GlobalRegion::gba().to_vec()
    } else {
        data_ranges.iter().map(|&(start, end)| ir_index::GlobalRegion { start, end }).collect()
    };
    semantic.assumptions = AnalysisAssumptions {
        frame, assume_aligned_loads: options.assume_aligned_loads && (target.profile().isa() == arch_common::Isa::Gba),
        assume_default_mxcsr: super::executable::mxcsr(options.assume_default_mxcsr), private_stack_values: build.private_stack_values,
        sat_indirect: options.index_sat_indirect, leaf_vtables: leaf_vtables.is_some(),
        observed_vptr_stability: options.observed_vptr_stability,
        rtti_catalog_truncated: rtti_truncated, ..Default::default()
    };
    semantic.declared = ir_index::driver::declaration_identities(&declared, &allocators);
    semantic.allocators = allocators.iter().map(|(&entry, &op)| (entry.into(), op)).collect();
    let mut linking = link(&links, &semantic, extent, &imports, build.jobs)?;
    if declared.is_empty() && linking.libraries.iter().any(|library| library.declared) {
        contracts.push(whole::DECLARED_BODY_CONTRACT.into());
    }
    if !linking.libraries.is_empty() {
        contracts.push(whole::LINKED_LIBRARY_CONTRACT.into());
        contracts.extend(linking.libraries.iter().map(|library| format!("{}{}", whole::LINKED_LIBRARY_PREFIX, library.line())));
        // A window's addresses read as the library's own, from its start.
        objects.extend(linking.libraries.iter().map(|library| ObjectName {
            base: library.placement.window, size: library.placement.end - library.placement.start, name: library.name.clone(),
            provenance: Some(ir_index::ObjectProvenance::Export),
        }));
    }
    linking.admit_factories(&mut semantic, abi);
    semantic.linked_exports = linking.libraries;
    let header = Header { semantic_contract: semantic, contracts };
    ir_index::driver::header_preflight(&header, project)?;
    let reuse = options.index.reuse(&header)?;
    build.reusable = reuse.fingerprint.as_deref();
    build.replay_input = reuse.old.as_ref();
    build.declared = (!declared.is_empty()).then_some(&declared);
    build.declared_allocators = (!allocators.is_empty()).then_some(&allocators);
    build.linked = (!linking.imports.is_empty()).then_some(&linking.imports);
    build.linked_sources = Some(&linking.sources);
    build.linked_entries = Some(&linking.entries);
    build.linked_methods = &linking.methods;
    build.linked_tables = Some(&linking.tables);
    let import_bindings = options.observed_vptr_stability.then(|| imports.iter().map(|i| i.at).collect());
    build.observed_vptr_stability = import_bindings.as_ref();
    use ir_image::LoadedExecutable;
    let pe_calls = match decode_admission.executable {
        Some(LoadedExecutable::Elf(elf)) => { build.elf_imports = Some(&elf.import_words); None }
        Some(LoadedExecutable::Pe(pe)) if !pe.import_table().is_empty() => Some((pe, ir_passes::ReadOnlyImage::new(readonly)?)),
        _ => None,
    };
    build.guard_dispatch = decode_admission.guard_dispatch;
    build.initial_thunk = decode_admission.initial_thunk;
    build.dispatch_data = dispatch_data;
    build.numeric_readonly = decode_admission.numeric_readonly;
    if let ir_index::ImagePlacement::Pe32Plus { loader, .. } = image.placement { build.pe_loader = Some(loader); }
    let object_bases: BTreeSet<_> = objects.iter().map(|o| o.base).filter(|&addr| {
        // A cartridge ELF can name layout-only offsets. Preserve those names
        // for inspection, but do not use them to promote integers to addresses.
        target.profile().isa() != arch_common::Isa::Gba || data_ranges.partition_point(|&(start, _)| start <= addr)
            .checked_sub(1).is_some_and(|i| addr < data_ranges[i].1)
    }).collect();
    build.object_bases = Some(&object_bases);
    build.data_ranges = data_ranges;
    build.memory_regions = &header.semantic_contract.memory_regions;
    build.initial_data = initial_data;
    build.leaf_vtables = leaf_vtables;
    build.layout_loader = layout_loader;
    let exported_entries = options.index_exports.then(|| exports.iter().filter_map(|export| export.entry.map(Address::from)).collect());
    build.exports = exported_entries.as_ref();
    let load_us = start.elapsed().as_micros() as u64;
    let nanos = |d: Duration| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX);
    let decode_time = AtomicU64::new(0);
    let canonical_time = AtomicU64::new(0);
    let sat_limits = path::Limits {
        max_blocks: 48,
        max_ops: 384,
        max_gates: 25_000,
        max_calls: 160,
        max_ticks: 2_000_000,
        max_table_cells: 4096,
    };
    // One root's canonical discovery. Every call is independent (the SAT
    // resolver keeps no state between resolutions), so threads may share it.
    let sat_indirect = options.index_sat_indirect;
    let modeled = |target: Address| linking.imports.contains_key(&target) || declared.contains_key(&target);
    let hinted = |at| project.is_some_and(|p| p.targets.binary_search_by_key(&at, |hint| hint.source).is_ok());
    let discover_scoped_root = |root: Address, leaf_end: Option<u64>| {
        let mut decoder = |scope, at: Address| {
            if leaf_end.is_some_and(|end| at.context != root.context || !(root.pc..end).contains(&at.pc)) {
                return Ok(None);
            }
            let start = Instant::now();
            let mut unit = lift(scope, at);
            if let Some((pe, dispatch)) = &pe_calls && let Ok(Some(unit)) = &mut unit
                && matches!(unit.exits.transfer, arch_common::Transfer::ComputedCall(_)) && !hinted(at) {
                ir_analysis::discover::bind_external_call(unit, abi, dispatch, |slot, pc|
                    pe.eager_binding(slot) == Some(pc) && !modeled(Address { context: arch_common::registers::x86::LONG, pc }));
            }
            decode_time.fetch_add(nanos(start.elapsed()), Ordering::Relaxed);
            unit
        };
        let mut resolver = sat_indirect.then(|| PathSatResolver::new(sat_limits).with_discovery_projection());
        let resolver = resolver.as_mut().map(|resolver| resolver as &mut dyn IndirectResolver);
        let scopes = decode_admission.scopes;
        let same_function_check = |entry: Address, target: Address| super::scopes_contain(scopes, entry, target);
        let same_function = (!scopes.is_empty()).then_some(&same_function_check as &(dyn Fn(Address, Address) -> bool + Sync));
        let tails = ir_analysis::discover::Tails { starts: verified_entry, contract: frame, local_tables,
            numeric_readonly: decode_admission.numeric_readonly, same_function, ..ir_analysis::discover::Tails::REFUSED };
        let mut d = if let Some(p) = project {
            p.discover_scoped(&[root], abi, readonly, one, &mut decoder, resolver, tails)?
        } else {
            discover_scoped(&[root], abi, readonly, one, &mut decoder, resolver, tails)?
        };
        // Inspect canonical calls, not just decoder redirects. A literal,
        // propagated operand or project resolution can also name a synthetic
        // binding and thereby import a modeled transfer.
        if !d.graph.static_only_reads && let Some((pe, _)) = &pe_calls && let Some(body) = d.function(&root) {
            d.graph.static_only_reads = body.blocks.iter().filter_map(|b| ir_analysis::extract::destination(&b.term))
                .any(|target| pe.synthetic_import(target.pc) && modeled(target));
        }
        canonical_time.fetch_add(nanos(d.graph.canonical_time), Ordering::Relaxed);
        Ok(d)
    };
    let discover = |root| discover_scoped_root(root, None);
    build.discover = concurrent.then_some(whole::Discoverer(&discover));
    let (mut functions, mut profile, mut products) = whole::build_exporting(&roots, abi, readonly, limits, build, &discover)?;
    for f in &mut functions {
        if let Some(LoadedExecutable::Elf(elf)) = decode_admission.executable {
            f.set_linkage_stub(elf.linkage_stub(f.entry.1));
        }
        if let Some(name) = roots
            .get(&f.entry.into())
            .or_else(|| names.get(&f.entry.into()))
        {
            f.set_name(name);
        }
    }
    let mut leaf_reuse = None;
    if !products.leaf_vtables.is_empty() {
        let leaves = &products.leaf_vtables;
        let entries = leaves.keys().map(|&at| (at, format!("{:#x}", at.pc))).collect::<BTreeMap<_, _>>();
        // Structural roots are a separate SCC partition. A tail into the
        // primary catalog must inherit its numeric restrictions even though
        // this pass treats the target's body as external.
        let static_targets: BTreeSet<_> = functions.iter().filter(|row| row.authority().is_restricted())
            .map(|row| Address::from(row.entry)).collect();
        let discover = |root| {
            let mut found = discover_scoped_root(root, Some(leaves[&root].end))?;
            found.graph.static_only_reads |= !static_targets.is_empty() && found.function(&root).is_some_and(|body|
                body.blocks.iter().filter_map(|b| ir_analysis::extract::destination(&b.term)).any(|a| static_targets.contains(&a)));
            Ok(found)
        };
        // These roots are not fed back into the original catalog, effect
        // summaries, immutable loads or export table. Their window is validated
        // independently and their rows state why the entry was analyzed.
        let options = whole::BuildOptions {
            frame_contract: frame,
            all_image_roots: Some(false),
            numeric_readonly: build.numeric_readonly,
            pe_loader: build.pe_loader,
            guard_dispatch: build.guard_dispatch,
            initial_thunk: build.initial_thunk,
            initial_data,
            jobs: build.jobs,
            data_ranges,
            memory_regions: build.memory_regions,
            object_bases: Some(&object_bases),
            layout_loader,
            discover: concurrent.then_some(whole::Discoverer(&discover)),
            reusable: build.reusable,
            reuse: reuse.old.as_ref().map(|input| input.load(build.jobs)).transpose()?.and_then(|table| table.leaf.as_deref().or_else(|| {
                (Some(table.fingerprint.as_str()) != build.reusable).then_some(table)
            })),
            ..Default::default()
        };
        let leaf_limits = Limits { max_functions: entries.len(), ..limits };
        let (mut rows, leaf_profile, leaf_products) = whole::build_exporting(&entries, abi, readonly, leaf_limits, options, &discover)?;
        leaf_reuse = build.reusable.map(|fingerprint| Box::new(ReuseTable {
            fingerprint: fingerprint.to_owned(), schedule: leaf_products.schedule, evicted: leaf_products.evicted,
            evaluations_refused: leaf_products.evaluations_refused, components: leaf_products.components, leaf: None,
        }));
        let leaves = &mut products.leaf_vtables;
        for row in &mut rows {
            let leaf = leaves.get_mut(&Address::from(row.entry)).expect("structural leaf");
            if row.failure().is_none() {
                row.merge_method_slots(&mut leaf.method_slots, leaf.method_slots_truncated);
            }
            let writer = leaf.writer.source.expect("structural entry has a sourced store");
            let (kind, store) = if leaf.writer.parameter.is_some() { ("callback", "copy-store") } else { ("vtable", "vptr-store") };
            row.add_publication_note(format!("pe-leaf-{kind}: table={:#x} slot={:#x} {store}={:#x} body-end={:#x}",
                leaf.table, leaf.writer.base, writer.1, leaf.end));
        }
        if !products.dispatch_tables.is_empty() {
            let successful: BTreeSet<_> = rows.iter().filter(|row| row.failure().is_none()).map(|row| row.entry).collect();
            reconcile_leaves(&mut products.dispatch_tables, products.exports.values_mut().filter_map(|s| s.flow.as_deref_mut()),
                |pc| !leaves.contains_key(&Address::from(pc)) || successful.contains(&pc));
            for summary in products.exports.values_mut() {
                if summary.flow.as_ref().is_some_and(|f| f.stamps.is_empty() && f.extents.is_empty()) { summary.flow = None; }
            }
        }
        whole::append_partition(&mut functions, rows, abi);
        profile.absorb_leaf_pass(leaf_profile);
    }
    for f in &mut profile.functions {
        if let Some(name) = roots
            .get(&f.entry.into())
            .or_else(|| names.get(&f.entry.into()))
        {
            f.name.clone_from(name);
        }
    }
    for row in &mut functions {
        if let Some(flow) = products.exports.get(&Address::from(row.entry)).and_then(|s| s.flow.as_deref())
            && flow.installed.is_some() {
            row.bind_installed_prefix(flow, &products.dispatch_tables);
        }
    }
    let function_aliases = match decode_admission.executable {
        Some(LoadedExecutable::Elf(elf)) => elf.function_aliases.iter()
            .filter(|(name, at)| elf.exports.get(name) != Some(&Some(at.pc)))
            .map(|(name, at)| (name.clone(), (*at).into())).collect(),
        Some(LoadedExecutable::Pe(_)) | None => Vec::new(),
    };
    let exports = (options.index_exports || !exports.is_empty()).then(|| {
        let mut symbols = exports;
        if options.index_exports {
            for symbol in &mut symbols {
                symbol.summary = symbol.entry.and_then(|entry| products.exports.get(&Address::from(entry)).cloned());
            }
        }
        symbols.sort_unstable_by(|a, b| (&a.name, a.ordinal).cmp(&(&b.name, b.ordinal)));
        symbols.dedup_by(|a, b| (&a.name, a.ordinal) == (&b.name, b.ordinal));
        ExportTable { image: extent, summaries_included: options.index_exports, symbols, tables: products.dispatch_tables }
    });
    let linked_bases: BTreeSet<_> = functions.iter().flat_map(|row| row.joined().indirect_sites.iter().flatten())
        .flat_map(|site| site.evidence.linked_table.into_iter().chain(site.evidence.linked_exports.iter().map(|e| e.stamp.table)))
        .chain(exports.iter().flat_map(|exports| exports.tables.iter()).map(|table| table.base))
        .chain(header.semantic_contract.linked_installations.iter().flat_map(|(_,p)| p.stamps.iter().map(|s| s.table)))
        .collect();
    let linked_dispatch: Vec<_> = linking.tables.into_values().filter(|table| linked_bases.contains(&table.base)).collect();
    let needed: BTreeSet<_> = linked_dispatch.iter().flat_map(|table| table.targets.iter().copied()).collect();
    let linked_dispatch_entries = linking.code_entries.into_iter().filter(|entry| needed.contains(entry)).collect();
    let index = Index {
        header,
        functions,
        objects,
        annotations: ir_index::driver::annotations(project),
        version: 0,
        function_aliases,
        exports,
        linked_dispatch,
        linked_dispatch_entries,
        reuse: reuse.fingerprint.map(|fingerprint| ReuseTable { fingerprint, schedule: products.schedule, evicted: products.evicted,
            evaluations_refused: products.evaluations_refused, components: products.components, leaf: leaf_reuse }),
    };
    let timing = DriverTiming {
        load_us,
        decode_us: decode_time.load(Ordering::Relaxed) / 1000,
        canonical_us: canonical_time.load(Ordering::Relaxed) / 1000,
    };
    let index_out = options.index.index_out.as_deref().ok_or("missing index destination")?;
    let pinned_index = options
        .index
        .pinned_index_out
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .take();
    let pinned_parent_buf = pinned_index.as_ref().map(|p| p.pinned_parent());
    let parent = pinned_parent_buf
        .as_deref()
        .or_else(|| index_out.parent().filter(|p| !p.as_os_str().is_empty()))
        .unwrap_or_else(|| std::path::Path::new("."));
    let pinned_index_target = match &pinned_index {
        Some(pin) => parent.join(pin.leaf()),
        None => index_out.to_path_buf(),
    };
    let managed = std::fs::symlink_metadata(parent.join(ir_workbench::workspace::refresh::BUILD_PROVENANCE_FILE)).is_ok()
        || std::fs::symlink_metadata(parent.join(ir_workbench::workspace::refresh::ACCEPTED_PREMISES_FILE)).is_ok();
    if !managed {
        if let Some(pin) = pinned_index {
            *options
                .index
                .pinned_index_out
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner) = Some(pin);
        }
        return options.index.publish(&index, &profile, timing, out);
    }
    let pinned_profile = options
        .index
        .pinned_profile_out
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .take();
    let mut profile_target_check: Option<(PathBuf, PathBuf)> = None;
    if let Some(other) = options.index.profile_out.as_deref() {
        let profile_target = match &pinned_profile {
            Some(pin) => pin.pinned_parent().join(pin.leaf()),
            None => other.to_path_buf(),
        };
        let profile_parent = profile_target
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf();
        profile_target_check = Some((profile_parent.clone(), profile_target.clone()));
        let same_leaf_ci = |a: &std::ffi::OsStr, b: &std::ffi::OsStr| {
            a.as_encoded_bytes().eq_ignore_ascii_case(b.as_encoded_bytes())
        };
        ir_workbench::workspace::refresh::ensure_no_reserved_alias(
            &profile_parent,
            &profile_target,
            "--profile-out",
        )?;
        ir_workbench::workspace::refresh::ensure_no_reserved_alias(parent, &profile_target, "--profile-out")?;
        let (prof_key_dir, prof_key_name) = ir_workbench::workspace::refresh::target_key(&profile_target)?;
        let (idx_key_dir, idx_key_name) = ir_workbench::workspace::refresh::target_key(&pinned_index_target)?;
        if prof_key_dir == idx_key_dir && same_leaf_ci(prof_key_name.as_os_str(), idx_key_name.as_os_str()) {
            return Err("profile and index must have different output paths".into());
        }
        if let Some(project_path) = loaded_project_path {
            let display_project = options.index.project.as_deref().unwrap_or(project_path);
            let reject_profile = || {
                Err(format!(
                    "--profile-out {} cannot target project input metadata under {}",
                    other.display(),
                    display_project.display()
                ))
            };
            #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
            let checked_by_fd = if let (Some((proj_dir_fd, _is_dir, manifest_name)), Some(prof_pin)) =
                (options.project_loaded_dir.as_ref(), pinned_profile.as_ref())
            {
                use std::os::fd::AsRawFd;
                use std::os::unix::fs::MetadataExt;
                let dir_id = |m: &std::fs::Metadata| (m.dev(), m.ino());
                let proj_id = dir_id(
                    &proj_dir_fd
                        .metadata()
                        .map_err(|e| format!("cannot stat loaded project directory: {e}"))?,
                );
                let prof_parent_path = prof_pin.pinned_parent();
                let prof_name = prof_pin.leaf();
                let prof_entry_path = prof_parent_path.join(prof_name);
                let prof_entry_id = std::fs::symlink_metadata(&prof_entry_path)
                    .ok()
                    .map(|m| dir_id(&m));
                let aliases_entry = |p: &Path| {
                    prof_entry_id.is_some_and(|id| std::fs::symlink_metadata(p).is_ok_and(|m| dir_id(&m) == id))
                };
                let mut cur = prof_parent_path;
                let prof_id = dir_id(
                    &std::fs::metadata(&cur)
                        .map_err(|e| format!("{}: {e}", other.display()))?,
                );
                let mut ancestors = BTreeSet::new();
                let mut prev = prof_id;
                ancestors.insert(prev);
                for step in 0..256 {
                    cur.push("..");
                    let next = dir_id(
                        &std::fs::metadata(&cur)
                            .map_err(|e| format!("{}: {e}", other.display()))?,
                    );
                    if next == prev {
                        break;
                    }
                    if step == 255 {
                        return Err(format!("{}: directory ancestry exceeds 256 levels", other.display()));
                    }
                    ancestors.insert(next);
                    prev = next;
                }
                let proj_fd_dir = PathBuf::from(format!("/proc/self/fd/{}", proj_dir_fd.as_raw_fd()));
                let proj_casefold =
                    ir_workbench::workspace::refresh::dir_is_casefold(&proj_fd_dir, Some(manifest_name.as_os_str()))
                        != Some(false);
                let non_ascii_in_casefold = proj_casefold && !prof_name.as_encoded_bytes().is_ascii();
                let hits_manifest = (prof_id == proj_id
                    && (same_leaf_ci(prof_name, manifest_name.as_os_str()) || non_ascii_in_casefold))
                    || aliases_entry(&proj_fd_dir.join(manifest_name));
                let hits_facts = (prof_id == proj_id
                    && (same_leaf_ci(prof_name, std::ffi::OsStr::new("facts")) || non_ascii_in_casefold))
                    || aliases_entry(&proj_fd_dir.join("facts"))
                    || std::fs::symlink_metadata(proj_fd_dir.join("facts"))
                        .is_ok_and(|m| m.is_dir() && ancestors.contains(&dir_id(&m)));
                let hits_receipts = if let Some(ir_analysis::project::ReceiptPackage::V5 { path: rel }) =
                    options.project.as_ref().and_then(|p| p.manifest.receipt_package.as_ref())
                {
                    let comps: Vec<_> = Path::new(rel)
                        .components()
                        .filter_map(|c| match c {
                            std::path::Component::Normal(seg) => Some(seg),
                            std::path::Component::Prefix(_)
                            | std::path::Component::RootDir
                            | std::path::Component::CurDir
                            | std::path::Component::ParentDir => None,
                        })
                        .collect();
                    let mut walk = proj_fd_dir.clone();
                    let mut walk_parent_id = proj_id;
                    let mut hit = false;
                    for (idx, seg) in comps.iter().enumerate() {
                        walk.push(seg);
                        let is_last = idx + 1 == comps.len();
                        match std::fs::symlink_metadata(&walk) {
                            Ok(m) if m.file_type().is_symlink() => break,
                            Ok(m) if is_last => {
                                if (prof_id == walk_parent_id && same_leaf_ci(prof_name, seg))
                                    || aliases_entry(&walk)
                                    || (m.is_dir() && ancestors.contains(&dir_id(&m)))
                                {
                                    hit = true;
                                }
                            }
                            Ok(m) if m.is_dir() => {
                                walk_parent_id = dir_id(&m);
                            }
                            Err(e) if is_last && e.kind() == std::io::ErrorKind::NotFound => {
                                if prof_id == walk_parent_id
                                    && (same_leaf_ci(prof_name, seg) || non_ascii_in_casefold)
                                {
                                    hit = true;
                                }
                            }
                            _ => break,
                        }
                    }
                    hit
                } else {
                    false
                };
                if hits_manifest || hits_facts || hits_receipts {
                    return reject_profile();
                }
                true
            } else {
                false
            };
            #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))))]
            let checked_by_fd = false;
            if !checked_by_fd {
                let (prof_dir, prof_name) = ir_workbench::workspace::refresh::target_key(&profile_target)?;
                let (proj_root, manifest_path) = if project_path.is_dir() {
                    (project_path, project_path.join("manifest.json"))
                } else {
                    (
                        project_path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new(".")),
                        project_path.to_path_buf(),
                    )
                };
                let targets_dir_or_child = |target: &Path| {
                    let matches_path = |base: &Path| {
                        let same_entry = base.file_name().is_some_and(|n| same_leaf_ci(n, prof_name.as_os_str()))
                            && base.parent().is_some_and(|p| p == prof_dir.as_path());
                        same_entry || prof_dir == base || prof_dir.starts_with(base)
                    };
                    if matches_path(target) {
                        return true;
                    }
                    std::fs::canonicalize(target).is_ok_and(|canon| matches_path(&canon))
                };
                if let Ok(proj_canon) = std::fs::canonicalize(proj_root) {
                    let manifest_name = manifest_path.file_name();
                    let hits_manifest = manifest_name.is_some_and(|n| prof_dir == proj_canon && same_leaf_ci(prof_name.as_os_str(), n));
                    let hits_facts = targets_dir_or_child(&proj_canon.join("facts"));
                    let hits_receipts = options
                        .project
                        .as_ref()
                        .and_then(|p| p.manifest.receipt_package.as_ref())
                        .is_some_and(|ir_analysis::project::ReceiptPackage::V5 { path: rel }| {
                            targets_dir_or_child(&proj_canon.join(rel))
                        });
                    if hits_manifest || hits_facts || hits_receipts {
                        return reject_profile();
                    }
                }
                if ir_core::io::paths_alias(&profile_target, &manifest_path) {
                    return Err(format!(
                        "--profile-out {} cannot alias project manifest {}",
                        other.display(),
                        manifest_path.display()
                    ));
                }
            }
        }
    }
    let ext = if index_out.extension().is_some_and(|e| e == "jsonl") { "jsonl" } else { "gz" };
    let archive_name = format!("archive.{ext}");
    // Create a private owned staging directory and retain its descriptor on Linux so
    // staging reads and cleanup stay bound to the directory this build created.
    let stage_dir = {
        use std::sync::atomic::AtomicU64;
        static STAGE_ID: AtomicU64 = AtomicU64::new(1);
        let nonce = STAGE_ID.fetch_add(1, Ordering::Relaxed);
        parent.join(format!(".stage-index-{}-{nonce}", std::process::id()))
    };
    {
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder
            .create(&stage_dir)
            .map_err(|e| format!("cannot create staging directory {}: {e}", stage_dir.display()))?;
    }
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
    struct StageDirGuard {
        dir_path: PathBuf,
        stage_fd: std::fs::File,
        stage_meta: std::fs::Metadata,
        proc_uid: u32,
        created_files: Vec<std::ffi::OsString>,
    }
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
    impl Drop for StageDirGuard {
        fn drop(&mut self) {
            use std::os::fd::AsRawFd;
            use std::os::unix::fs::MetadataExt;
            let fd_dir = PathBuf::from(format!("/proc/self/fd/{}", self.stage_fd.as_raw_fd()));
            // Unlink only filenames this invocation reserved with `CreateNew`, never
            // arbitrary entries from a directory that might have been substituted.
            for name in &self.created_files {
                let _ = std::fs::remove_file(fd_dir.join(name));
            }
            let same_dir = std::fs::symlink_metadata(&self.dir_path).is_ok_and(|meta| {
                meta.is_dir()
                    && meta.dev() == self.stage_meta.dev()
                    && meta.ino() == self.stage_meta.ino()
                    && meta.uid() == self.proc_uid
                    && (meta.mode() & 0o777) == 0o700
            });
            let is_empty = std::fs::read_dir(&fd_dir).is_ok_and(|mut it| it.next().is_none());
            if same_dir && is_empty {
                let _ = std::fs::remove_dir(&self.dir_path);
            }
        }
    }
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))))]
    struct StageDirGuard {
        dir_path: PathBuf,
        created_files: Vec<std::ffi::OsString>,
    }
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))))]
    impl Drop for StageDirGuard {
        fn drop(&mut self) {
            for name in &self.created_files {
                let _ = std::fs::remove_file(self.dir_path.join(name));
            }
            let _ = std::fs::remove_dir(&self.dir_path);
        }
    }
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
    let (stage_base, mut _stage_guard) = {
        use std::os::fd::AsRawFd;
        use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
        #[cfg(any(target_arch = "x86_64", target_arch = "x86"))]
        const O_DIRECTORY_NOFOLLOW_CLOEXEC: i32 = 0o200000 | 0o400000 | 0o2000000;
        #[cfg(target_arch = "aarch64")]
        const O_DIRECTORY_NOFOLLOW_CLOEXEC: i32 = 0o40000 | 0o100000 | 0o2000000;
        let proc_uid = std::fs::metadata("/proc/self")
            .map_err(|e| format!("cannot inspect /proc/self: {e}"))?
            .uid();
        let stage_fd = std::fs::OpenOptions::new()
            .read(true)
            .custom_flags(O_DIRECTORY_NOFOLLOW_CLOEXEC)
            .open(&stage_dir)
            .map_err(|e| format!("staging directory {} unexpectedly replaced: {e}", stage_dir.display()))?;
        let stage_meta = stage_fd
            .metadata()
            .map_err(|e| format!("cannot stat staging directory {}: {e}", stage_dir.display()))?;
        if !stage_meta.is_dir() || (stage_meta.mode() & 0o777) != 0o700 || stage_meta.uid() != proc_uid {
            return Err(format!(
                "staging directory {} ownership or permissions unexpectedly changed",
                stage_dir.display()
            ));
        }
        let base = PathBuf::from(format!("/proc/self/fd/{}", stage_fd.as_raw_fd()));
        (base, StageDirGuard { dir_path: stage_dir.clone(), stage_fd, stage_meta, proc_uid, created_files: Vec::new() })
    };
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))))]
    let (stage_base, mut _stage_guard) = (
        stage_dir.clone(),
        StageDirGuard { dir_path: stage_dir.clone(), created_files: Vec::new() },
    );
    let stage_path = stage_base.join(&archive_name);
    let profile_stage = options.index.profile_out.as_ref().map(|_| stage_base.join("profile.json"));
    let mut staged_opts = options.index.clone();
    staged_opts.index_out = Some(stage_path.clone());
    // Pin staged writers directly to the retained stage directory descriptor on Linux
    // so `publish` cannot reopen a replaced staging directory by path.
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
    let staged_index_pin = ir_core::io::PinnedOutput::from_dir_fd(
        _stage_guard
            .stage_fd
            .try_clone()
            .map_err(|e| format!("cannot clone staging directory descriptor: {e}"))?,
        std::ffi::OsString::from(&archive_name),
        stage_path.clone(),
        ir_core::io::WritePolicy::CreateNew,
    )?;
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))))]
    let staged_index_pin = ir_core::io::PinnedOutput::prepare(&stage_path, ir_core::io::WritePolicy::CreateNew)?;
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
    let staged_profile_pin = profile_stage
        .as_ref()
        .map(|p| {
            let fd = _stage_guard
                .stage_fd
                .try_clone()
                .map_err(|e| format!("cannot clone staging directory descriptor: {e}"))?;
            ir_core::io::PinnedOutput::from_dir_fd(
                fd,
                std::ffi::OsString::from("profile.json"),
                p.clone(),
                ir_core::io::WritePolicy::CreateNew,
            )
        })
        .transpose()?;
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))))]
    let staged_profile_pin = profile_stage
        .as_deref()
        .map(|p| ir_core::io::PinnedOutput::prepare(p, ir_core::io::WritePolicy::CreateNew))
        .transpose()?;
    staged_opts.pinned_index_out = std::sync::Arc::new(std::sync::Mutex::new(Some(staged_index_pin)));
    staged_opts.pinned_profile_out = std::sync::Arc::new(std::sync::Mutex::new(staged_profile_pin));
    staged_opts.profile_out = profile_stage.clone();
    let mut publish_msg = Vec::new();
    let (mut wrote_index, mut wrote_profile) = (false, false);
    let publish_res = staged_opts.publish_tracking(
        &index,
        &profile,
        timing,
        &mut publish_msg,
        &mut wrote_index,
        &mut wrote_profile,
    );
    // Record each staged name immediately after its atomic write succeeded so partial
    // failures clean up what we wrote without unlinking files on a `CreateNew` collision.
    if wrote_index {
        _stage_guard.created_files.push(std::ffi::OsString::from(&archive_name));
    }
    if wrote_profile {
        _stage_guard.created_files.push(std::ffi::OsString::from("profile.json"));
    }
    publish_res?;
    let archive_bytes = {
        const MAX_ARCHIVE_BYTES: u64 = 512 << 20;
        let mut f = ir_index::overlay::stores::open_regular_nofollow(&stage_path)
            .map_err(|e| format!("cannot open staged index {}: {e}", stage_path.display()))?;
        let mut buf = Vec::new();
        std::io::Read::read_to_end(&mut std::io::Read::take(&mut f, MAX_ARCHIVE_BYTES + 1), &mut buf)
            .map_err(|e| format!("cannot read staged index {}: {e}", stage_path.display()))?;
        if buf.len() as u64 > MAX_ARCHIVE_BYTES {
            return Err(format!("{}: staged archive exceeds 512 MiB limit", stage_path.display()));
        }
        buf
    };
    let profile_bytes = if let Some(p) = &profile_stage {
        const MAX_PROFILE_BYTES: u64 = 64 << 20;
        let mut f = ir_index::overlay::stores::open_regular_nofollow(p)
            .map_err(|e| format!("cannot open staged profile {}: {e}", p.display()))?;
        let mut buf = Vec::new();
        std::io::Read::read_to_end(&mut std::io::Read::take(&mut f, MAX_PROFILE_BYTES + 1), &mut buf)
            .map_err(|e| format!("cannot read staged profile {}: {e}", p.display()))?;
        if buf.len() as u64 > MAX_PROFILE_BYTES {
            return Err(format!("{}: staged profile exceeds 64 MiB limit", p.display()));
        }
        Some(buf)
    } else {
        None
    };
    // Reuse the single premises snapshot captured at build start so mid-build
    // premise accept/revoke is caught by `stage_and_publish_archive`.
    let accepted_premises = match &options.workspace_premises {
        Some(snapshot) => snapshot.clone(),
        None => ir_workbench::workspace::refresh::read_accepted_premises(parent)?,
    };
    let pres_rev = options.overlay.path.as_deref()
        .map(|p| ir_workbench::workspace::tx::status(p).map(|s| s.revision.get()))
        .transpose()?
        .unwrap_or(0);
    let project_semantic_sha256 = crate::workspace::project_semantic_digest(loaded_project_path)?;
    if project_semantic_sha256 != initial_project_sha256 {
        return Err("project semantic inputs changed during build; refusing to publish stale provenance. Rebuild the index after project edits stop".into());
    }
    let placement_json = serde_json::to_vec(&index.header.semantic_contract.placement).map_err(|e| e.to_string())?;
    let placement_digest = arch_common::sha256::digest(&placement_json).iter().map(|b| format!("{b:02x}")).collect::<String>();
    let inputs = ir_workbench::workspace::refresh::SemanticInputs {
        image_sha1: index.header.semantic_contract.sha1.clone(),
        placement_digest,
        project_semantic_sha256,
        accepted_premises,
        schema_version: ir_index::CURRENT_SCHEMA_VERSION,
        qidx_version: ir_index::QIDX_VERSION,
    };
    ir_workbench::workspace::refresh::stage_and_publish_archive(
        parent,
        &pinned_index_target,
        &archive_bytes,
        None,
        &inputs,
        pres_rev,
        false,
    )?;
    if let (Some(profile_out), Some(bytes)) = (options.index.profile_out.as_deref(), profile_bytes.as_deref()) {
        // Re-check inode aliasing after the archive and workspace metadata exist so
        // non-ASCII casefold collisions cannot overwrite committed files or another
        // workspace's reserved metadata.
        if let Some((prof_parent, prof_target)) = profile_target_check.as_ref() {
            if ir_core::io::paths_alias(prof_target, &pinned_index_target) {
                return Err("profile and index resolve to the same file; refusing to overwrite committed archive".into());
            }
            ir_workbench::workspace::refresh::ensure_no_reserved_alias(prof_parent, prof_target, "--profile-out")?;
            ir_workbench::workspace::refresh::ensure_no_reserved_alias(parent, prof_target, "--profile-out")?;
        }
        let _ = profile_out;
        match pinned_profile {
            Some(pin) => pin.write_atomic_with(|w| w.write_all(bytes))?,
            None => ir_core::io::PinnedOutput::prepare(profile_out, ir_core::io::WritePolicy::Replace)?
                .write_atomic_with(|w| w.write_all(bytes))?,
        }
    }
    let stage_label = stage_path.display().to_string();
    let final_label = index_out.display().to_string();
    let msg = String::from_utf8_lossy(&publish_msg).replacen(&stage_label, &final_label, 1);
    out.write_all(msg.as_bytes()).map_err(|e| e.to_string())?;
    Ok(())
}

// Structural roots are tentative until the separate leaf pass succeeds.
// Truncate rather than compact: every later slot has a fixed byte offset.
fn reconcile_leaves<'a>(tables: &mut Vec<DispatchTable>,
    flows: impl Iterator<Item = &'a mut ir_analysis::codeptr::flow::ExportFlow>,
    admitted: impl Fn(ir_analysis::Pc) -> bool) {
    tables.retain_mut(|table| {
        if let Some(i) = table.targets.iter().position(|&pc| !admitted(pc)) { table.targets.truncate(i); }
        !table.targets.is_empty()
    });
    for flow in flows {
        flow.stamps.retain(|stamp| tables.binary_search_by_key(&stamp.table, |t| t.base).is_ok());
        if flow.stamps.is_empty() { flow.installed = None; }
        flow.sync_preserved_slots();
    }
}

#[test]
fn failed_leaf_truncates_slots_and_invalidates_empty_stamps() {
    use ir_analysis::{Pc, codeptr::flow::{ExportFlow, Stamp}};
    let (first, failed, later) = (Pc(0, 1), Pc(0, 2), Pc(0, 3));
    let layout = |base, targets| DispatchTable { base, targets, bits: 64, big_endian: false };
    let mut tables = vec![layout(0x1000, vec![first, failed, later]), layout(0x2000, vec![failed, later])];
    let stamp = |table| Stamp { register: 0, returned: true, offset: 0, writer: first, store: first, table,
        stack_frame: false, open_call_preservation: false };
    let mut flow = ExportFlow { entry: first, stamps: vec![stamp(0x1000), stamp(0x2000)], extents: vec![], fresh: None, installed: None };
    reconcile_leaves(&mut tables, [&mut flow].into_iter(), |pc| pc != failed);
    assert_eq!(tables, [layout(0x1000, vec![first])]);
    assert_eq!(flow.stamps, [stamp(0x1000)]);
}

#[test]
fn conflicting_prefix_drops_whole_factory_but_preserves_the_import() {
    use ir_analysis::{Pc, codeptr::flow::{ExportFlow, Stamp}, memory::Freshness};
    let abi = &arch_common::abi::WIN64;
    let mut linking = Linking::default();
    let mut semantic = SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default());
    let place = Placement { start: 0, end: 0x1000, window: 0x2000 };
    let entry = Pc(0, 0x80);
    let good = Stamp { returned: true, register: 0, writer: entry, store: entry, table: 0x200, offset: 0,
        stack_frame: false, open_call_preservation: false };
    for (base, count) in [(0x2200, 1), (0x2300, 2), (0x2308, 1)] {
        linking.tables.insert(base, DispatchTable { base, bits: 64, big_endian: false, targets: vec![Pc(0, 0x2500); count] });
    }
    let (partial, valid) = (Pc(0, 0x100), Pc(0, 0x110));
    for binding in [partial, valid] {
        let mut stamps = vec![good];
        if binding == partial { stamps.push(Stamp { offset: 8, table: 0x300, ..good }); }
        let mut summary = ExportSummary::opaque_declared(abi);
        summary.flow = Some(Box::new(ExportFlow { entry, stamps, extents: vec![], installed: None, fresh: Some(Freshness {
            allocator: Pc(0, 0x40), bits: 64, register: 0, min_bytes: 32, depth: 1, aliases: 0,
            nullable: false, fresh_unaliased: true, fresh_except_escaped_to: None,
        }) }));
        linking.imports.insert(binding.into(), (summary, vec![place]));
    }
    linking.prune_overlaps(BTreeSet::new());
    linking.admit_factories(&mut semantic, abi);
    assert_eq!(linking.imports[&Address::from(partial)].0, ExportSummary::opaque_declared(abi));
    assert!(linking.imports[&Address::from(valid)].0.flow.as_ref().is_some_and(|f| f.fresh.is_some()));
    assert!(matches!(semantic.linked_factories.as_slice(), [(link, _)] if link.binding == valid && link.stamp.table == 0x2200));
}

pub(crate) fn all_image_roots_allowed(
    isa: arch_common::Isa,
    entry_coverage: bool,
    unrestricted_catalog: bool,
    project: Option<&ir_analysis::project::Project>,
) -> Option<bool> {
    if isa == arch_common::Isa::Gba {
        return None;
    }
    let unrestricted_roots = project.is_none_or(|p| {
        p.manifest.code.is_empty()
            && p.manifest.memory.is_empty()
            && p.entries.is_empty()
            && p.targets.is_empty()
            && p.contracts.is_empty()
            && p.linked_libraries.is_empty()
            && p.manifest.contracts.is_empty()
    });
    Some(entry_coverage && unrestricted_catalog && unrestricted_roots)
}

#[test]
fn trap_a_all_image_roots_separates_annotations_from_restrictions() {
    use arch_common::Isa;
    use ir_analysis::project::{CodeRange, Project};
    let dir = std::env::temp_dir().join(format!("ir-cli-trap-a-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("facts")).expect("facts dir");
    let sha = "a".repeat(40);
    std::fs::write(
        dir.join("manifest.json"),
        serde_json::json!({"version": 1, "sha1": sha, "isa": "x86", "abi": "sysv", "load_base": 0}).to_string(),
    ).expect("manifest");
    std::fs::write(
        dir.join("facts/annotations.jsonl"),
        serde_json::json!({"type": "global", "base": 0x402000, "name": "g_demo"}).to_string() + "\n",
    ).expect("annotations");
    let ann_project = Project::load(&dir).expect("load project");
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(all_image_roots_allowed(Isa::X86_64, true, true, None), Some(true));
    assert_eq!(all_image_roots_allowed(Isa::X86_64, true, true, Some(&ann_project)), Some(true));
    assert_eq!(all_image_roots_allowed(Isa::Gba, true, true, Some(&ann_project)), None);
    assert_eq!(all_image_roots_allowed(Isa::X86_64, false, true, Some(&ann_project)), Some(false));
    let mut restricted = ann_project.clone();
    restricted.manifest.code.push(CodeRange { context: 0, start: 0x401000, end: 0x401010 });
    assert_eq!(all_image_roots_allowed(Isa::X86_64, true, true, Some(&restricted)), Some(false));
    let mut contracted = ann_project.clone();
    contracted.manifest.contracts.push("strict-flat-memory".into());
    assert_eq!(all_image_roots_allowed(Isa::X86_64, true, true, Some(&contracted)), Some(false));
    let mut entry_scoped = ann_project;
    entry_scoped.entries.insert(ir_core::provenance::Address { context: ir_core::ast::ContextId(0), pc: 0x401000 }, "f".into());
    assert_eq!(all_image_roots_allowed(Isa::X86_64, true, true, Some(&entry_scoped)), Some(false));
}
