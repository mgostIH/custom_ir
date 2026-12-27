//! Shared linked-library index resolution, address-window placement, dispatch-table
//! merging, and factory admission reused by both `ir-cli` and `ir-sdk`.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

use arch_common::Abi;
use ir_analysis::{
    Pc,
    effects::{ExportSummary, Placement},
};
use ir_core::provenance::Address;

use crate::{DispatchTable, Export, Index, SemanticContract, whole::LinkedLibrary};

/// One import binding: the address its calls target, the library that must
/// define it (a PE DLL; `None` in an ELF's flat namespace), and the symbol.
#[derive(Clone, Debug)]
pub struct ImportRef {
    pub at: Address,
    pub library: Option<String>,
    pub name: Option<String>,
    pub ordinal: Option<u32>,
}

/// Where linked libraries' own addresses go: windows of `WINDOW` bytes
/// from `WINDOWS` up, one per library, clear of any image this tool loads.
pub const WINDOWS: u64 = 0x7e00_0000_0000;
pub const WINDOW: u64 = 1 << 36;
pub const MAX_WINDOWS: u64 = (0x8000_0000_0000 - WINDOWS) / WINDOW;

/// Calls bound to linked libraries' exports, the header lines naming the
/// libraries, and labels for their windows.
#[derive(Default)]
pub struct Linking {
    pub imports: BTreeMap<Address, (ExportSummary, Vec<Placement>)>,
    pub sources: BTreeMap<Address, String>,
    pub entries: BTreeMap<Address, Address>,
    /// Every import matched by a linked library export, including forwarders
    /// and exports without summaries.
    pub linked_overrides: BTreeSet<Address>,
    pub methods: Vec<(Address, ExportSummary)>,
    pub libraries: Vec<LinkedLibrary>,
    pub tables: BTreeMap<u64, DispatchTable>,
    pub code_entries: BTreeSet<Pc>,
}

impl Linking {
    /// Drop overlapping or conflicting dispatch-table prefixes published by
    /// independent linked libraries.
    pub fn prune_overlaps(&mut self, mut conflicting: BTreeSet<u64>) {
        // Both records are suspect if independently published prefixes overlap.
        let mut extent: Option<(u64, u64)> = None;
        for table in self.tables.values() {
            let end = table.base + u64::from(table.bits / 8) * table.targets.len() as u64;
            if let Some((base, past)) = extent
                && table.base < past
            {
                conflicting.extend([base, table.base]);
                if end <= past {
                    continue;
                }
            }
            extent = Some((table.base, end));
        }
        self.tables.retain(|base, _| !conflicting.contains(base));
    }

    /// Populate linked installation, factory, and captured-helper records on
    /// `semantic` after overlapping dispatch tables have been pruned.
    pub fn admit_factories(&mut self, semantic: &mut SemanticContract, abi: &Abi<'_>) {
        for (&binding, (summary, places)) in &mut self.imports {
            let Some(flow) = &summary.flow else { continue };
            if flow.installed.is_some() {
                if let Some(p) =
                    crate::InstalledProducer::place(binding.into(), flow, places[0], &self.tables, abi)
                {
                    semantic.linked_installations.push((binding.into(), p));
                } else {
                    summary.flow = None;
                }
                continue;
            }
            if flow.fresh.is_none() {
                continue;
            }
            // All preserved slots belong to a single certificate. If conflicting
            // prefixes removed any of them, retain the semantic import only.
            let before = semantic.linked_factories.len();
            for &stamp in &flow.stamps {
                let Some((link, crate::ExportLane::Fresh(origin))) =
                    crate::LinkedStamp::place(binding.into(), flow, stamp, places[0], &self.tables, abi)
                else {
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
                && let Some(entry) = self
                    .entries
                    .get(&binding)
                    .copied()
                    .or_else(|| summary.flow.as_ref().map(|f| f.entry.into()))
                && (p.start..p.end).contains(&entry.pc)
                && let Some(pc) = p.window.checked_add(entry.pc - p.start)
                && summary.captured_helper_eligible(abi, places)
            {
                semantic.linked_captured_helpers.push(crate::LinkedCapturedHelper {
                    binding: binding.into(),
                    entry: Address { pc, ..entry }.into(),
                });
            }
        }
        semantic.linked_captured_helpers.sort_unstable();
    }
}

/// Read an archival [`Index`] from `path` using up to `jobs` reader threads.
pub fn read_index(path: &Path, jobs: usize) -> Result<Index, String> {
    let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    Index::read_with_jobs(std::io::BufReader::new(file), jobs)
        .map_err(|e| format!("{}: {e}", path.display()))
}

/// Bind `imports` to the exports of the linked indexes (`--link`, then the
/// project's). A library must be indexed for the same ISA and ABI under the
/// same MXCSR and private-stack contracts, with an export table; a PE import
/// binds only in the DLL it names, an ELF import in exactly one library (two
/// that define it refuse). An export with no summary leaves its import unbound.
pub fn link(
    links: &[(String, PathBuf)],
    semantic: &SemanticContract,
    extent: (u64, u64),
    imports: &[ImportRef],
    jobs: usize,
) -> Result<Linking, String> {
    if links.is_empty() {
        return Ok(Linking::default());
    }
    if extent.1 > WINDOWS || extent.0 >= extent.1 {
        return Err(format!(
            "cannot link this image: --link requires an ELF or PE address range below {WINDOWS:#x}, where library mappings begin"
        ));
    }
    // Establish eligibility for the whole input set before identity,
    // placement or name collisions can obscure a names-only archive.
    let mut loaded = Vec::with_capacity(links.len());
    for (name, path) in links {
        let index = read_index(path, jobs)?;
        if !index.exports.as_ref().is_some_and(|table| table.summaries_included) {
            return Err(format!(
                "linked library {name}={}: --link requires export summaries; rebuild the library index with --index-exports",
                path.display()
            ));
        }
        loaded.push((name.clone(), path.display().to_string(), index));
    }
    link_indexes(loaded, semantic, extent, imports)
}

/// Bind `imports` to already loaded `(name, label, Index)` archives using the
/// exact same contract, placement, overlap, and export checks as [`link`].
pub fn link_indexes(
    inputs: Vec<(String, String, Index)>,
    semantic: &SemanticContract,
    extent: (u64, u64),
    imports: &[ImportRef],
) -> Result<Linking, String> {
    if inputs.is_empty() {
        return Ok(Linking::default());
    }
    if extent.1 > WINDOWS || extent.0 >= extent.1 {
        return Err(format!(
            "cannot link this image: --link requires an ELF or PE address range below {WINDOWS:#x}, where library mappings begin"
        ));
    }
    for (name, label, index) in &inputs {
        if !index.exports.as_ref().is_some_and(|table| table.summaries_included) {
            return Err(format!(
                "linked library {name}={label}: --link requires export summaries; rebuild the library index with --index-exports"
            ));
        }
    }
    let (sha1, isa, abi) = (&semantic.sha1, semantic.isa.as_str(), semantic.abi.as_str());
    let assumptions = semantic.assumptions;
    let mut libraries: Vec<(LinkedLibrary, Index)> = Vec::with_capacity(inputs.len());
    for (name, label, index) in inputs {
        let header = &index.header.semantic_contract;
        let what = format!("linked library {name}={label}");
        header.validate(&index.objects).map_err(|e| format!("{what}: invalid semantic contract: {e}"))?;
        let table = index.exports.as_ref().expect("preflighted export table");
        if (header.isa.as_str(), header.abi.as_str()) != (isa, abi) {
            return Err(format!(
                "{what}: indexed for {}/{}, not {isa}/{abi}",
                header.isa, header.abi
            ));
        }
        let library = header.assumptions;
        if library.memory_bus != assumptions.memory_bus {
            return Err(format!(
                "{what}: built under a different memory bus policy than this index"
            ));
        }
        if library.frame != assumptions.frame
            || library.memory != assumptions.memory
            || library.private_stack_values != assumptions.private_stack_values
            || library.assume_default_mxcsr != assumptions.assume_default_mxcsr
            || library.assume_aligned_loads != assumptions.assume_aligned_loads
            || header.view != semantic.view
            || header.execution_mode != semantic.execution_mode
        {
            return Err(format!(
                "{what}: built under other frame, private-stack or MXCSR contracts than this index"
            ));
        }
        if libraries
            .iter()
            .any(|(held, _)| held.name.eq_ignore_ascii_case(&name) || held.sha1.eq_ignore_ascii_case(&header.sha1))
        {
            return Err(format!("{what}: the library is linked twice"));
        }
        // This image's own addresses never move to a window.
        if header.sha1.eq_ignore_ascii_case(sha1)
            || header
                .linked_exports
                .iter()
                .any(|nested| nested.sha1.eq_ignore_ascii_case(sha1))
        {
            return Err(format!("{what}: the library is this image, or links it"));
        }
        let (start, end) = table.image;
        let window = WINDOWS + libraries.len() as u64 * WINDOW;
        if start > end || end > WINDOWS || end - start > WINDOW || libraries.len() as u64 >= MAX_WINDOWS {
            return Err(format!(
                "{what}: no address window fits the library; each of {MAX_WINDOWS} slots holds up to 64 GiB and the original image must end at or below {WINDOWS:#x}"
            ));
        }
        let library = LinkedLibrary {
            name,
            sha1: header.sha1.clone(),
            exports_sha256: table.fingerprint()?,
            bound: 0,
            declared: false,
            placement: Placement { start, end, window },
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
            if nested.placement.start > nested.placement.end {
                return Err(format!("{name}: nested library {} has inverted placement bounds", nested.name));
            }
            let size = nested.placement.end - nested.placement.start;
            // Windows this tool assigns: one per library, each its own slot.
            let slot = nested
                .placement
                .window
                .checked_sub(WINDOWS)
                .filter(|offset| offset % WINDOW == 0)
                .map(|offset| offset / WINDOW);
            if size > WINDOW || slot.is_none_or(|slot| slot >= MAX_WINDOWS) {
                return Err(format!(
                    "linked library {name}: dependency {} uses an incompatible address window; rebuild the linked indexes together",
                    nested.name
                ));
            }
            // A shared image gets one window only if both paths import its
            // same exports at the same source addresses. The old destination
            // window belongs to each importer and need not agree.
            let held = libraries
                .iter()
                .map(|(library, _)| library)
                .chain(&extra)
                .find(|other| other.sha1.eq_ignore_ascii_case(&nested.sha1));
            let window = match held {
                Some(held) => {
                    let conflict = if (held.placement.start, held.placement.end)
                        != (nested.placement.start, nested.placement.end)
                    {
                        Some("source address ranges")
                    } else if !held.exports_sha256.eq_ignore_ascii_case(&nested.exports_sha256) {
                        Some("export fingerprints")
                    } else {
                        None
                    };
                    if let Some(conflict) = conflict {
                        return Err(format!(
                            "linked library {name}: dependency {} conflicts with {} for image SHA-1 {}: different {conflict}",
                            nested.name, held.name, nested.sha1
                        ));
                    }
                    held.placement.window
                }
                None => {
                    let slot = libraries.len() + extra.len();
                    let window = WINDOWS + slot as u64 * WINDOW;
                    if slot as u64 >= MAX_WINDOWS {
                        return Err(format!(
                            "cannot place dependency {} of {name}: all {MAX_WINDOWS} library address windows are in use",
                            nested.name
                        ));
                    }
                    extra.push(LinkedLibrary {
                        bound: 0,
                        placement: Placement { window, ..nested.placement },
                        ..nested.clone()
                    });
                    window
                }
            };
            ranges.push(Placement {
                start: nested.placement.window,
                end: nested.placement.window + size,
                window,
            });
        }
        placements.push(ranges);
    }
    let mut linking = Linking::default();
    let mut conflicting = BTreeSet::new();
    for ((library, index), ranges) in libraries.iter().zip(&placements) {
        let tables = &index.exports.as_ref().expect("checked export table").tables;
        if tables.is_empty() {
            continue;
        }
        // Transport only the dependency function entries that a published
        // table uses, including evidence retained for a transitive re-export.
        let needed: BTreeSet<_> = tables
            .iter()
            .flat_map(|table| table.targets.iter().copied())
            .collect();
        let entries = index
            .functions
            .iter()
            .filter(|row| row.failure().is_none())
            .map(|row| row.entry)
            .chain(index.linked_dispatch_entries.iter().copied());
        for entry in entries.filter(|entry| needed.contains(entry)) {
            if let Some(range) = ranges.iter().find(|range| (range.start..range.end).contains(&entry.1)) {
                linking
                    .code_entries
                    .insert(Pc(entry.0, range.window + (entry.1 - range.start)));
            }
        }
        for table in tables {
            let placed = ranges
                .iter()
                .find_map(|&range| table.placed(range))
                .ok_or_else(|| {
                    format!(
                        "linked library {}: dispatch table at {:#x} has no placement",
                        library.name, table.base
                    )
                })?;
            if conflicting.contains(&placed.base) {
                continue;
            }
            match linking.tables.entry(placed.base) {
                std::collections::btree_map::Entry::Vacant(slot) => {
                    slot.insert(placed);
                }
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
            if import
                .library
                .as_ref()
                .is_some_and(|name| !name.eq_ignore_ascii_case(&library.name))
            {
                continue;
            }
            let table = index.exports.as_ref().expect("checked export table");
            let export = table.symbols.iter().find(|export| match (&import.name, import.ordinal) {
                (Some(wanted), _) => export.name.as_ref() == Some(wanted),
                (None, Some(ordinal)) => export.ordinal == Some(ordinal),
                (None, None) => false,
            });
            if let Some(export) = export
                && found.replace((n, export)).is_some()
            {
                return Err(format!(
                    "import {:?} is defined by more than one linked library",
                    import.name
                ));
            }
        }
        if let Some((n, export)) = found {
            linking.linked_overrides.insert(import.at);
            if let Export {
                summary: Some(summary),
                entry,
                ..
            } = export
            {
                linking
                    .imports
                    .insert(import.at, (summary.clone(), placements[n].clone()));
                if let Some(entry) = entry {
                    linking.entries.insert(import.at, (*entry).into());
                }
                let uses_declared = summary.uses_declared_contract();
                let (library, _) = &mut libraries[n];
                linking.sources.insert(import.at, library.sha1.clone());
                library.declared |= uses_declared;
                library.bound += 1;
            }
        }
    }
    // A table word may name a method the consumer never imports. Resolve
    // against all verified exports in the placed windows, including aliases
    // and targets of tables re-exported by a different linked image.
    let methods: BTreeSet<_> = linking
        .tables
        .values()
        .flat_map(|t| t.targets.iter().copied())
        .collect();
    if !methods.is_empty() {
        for (library, index) in &mut libraries {
            let p = library.placement;
            let exports = index.exports.take().expect("checked export table");
            for export in exports.symbols {
                let (Some(entry), Some(summary)) = (export.entry, export.summary) else {
                    continue;
                };
                if !(p.start..p.end).contains(&entry.1) {
                    continue;
                }
                let placed = Pc(entry.0, p.window + (entry.1 - p.start));
                if methods.contains(&placed) {
                    linking.methods.push((placed.into(), summary));
                }
            }
        }
    }
    linking.libraries = libraries
        .into_iter()
        .map(|(library, _)| library)
        .chain(extra)
        .collect();
    Ok(linking)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn conflicting_prefix_drops_whole_factory_but_preserves_the_import() {
        use ir_analysis::{
            codeptr::flow::{ExportFlow, Stamp},
            memory::Freshness,
        };
        let abi = &arch_common::abi::WIN64;
        let mut linking = Linking::default();
        let mut semantic = SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default());
        let place = Placement { start: 0, end: 0x1000, window: 0x2000 };
        let entry = Pc(0, 0x80);
        let good = Stamp {
            returned: true,
            register: 0,
            writer: entry,
            store: entry,
            table: 0x200,
            offset: 0,
            stack_frame: false,
            open_call_preservation: false,
        };
        for (base, count) in [(0x2200, 1), (0x2300, 2), (0x2308, 1)] {
            linking.tables.insert(
                base,
                DispatchTable {
                    base,
                    bits: 64,
                    big_endian: false,
                    targets: vec![Pc(0, 0x2500); count],
                },
            );
        }
        let (partial, valid) = (Pc(0, 0x100), Pc(0, 0x110));
        for binding in [partial, valid] {
            let mut stamps = vec![good];
            if binding == partial {
                stamps.push(Stamp { offset: 8, table: 0x300, ..good });
            }
            let mut summary = ExportSummary::opaque_declared(abi);
            summary.flow = Some(Box::new(ExportFlow {
                entry,
                stamps,
                extents: vec![],
                installed: None,
                fresh: Some(Freshness {
                    allocator: Pc(0, 0x40),
                    bits: 64,
                    register: 0,
                    min_bytes: 32,
                    depth: 1,
                    aliases: 0,
                    nullable: false,
                    fresh_unaliased: true,
                    fresh_except_escaped_to: None,
                }),
            }));
            linking.imports.insert(binding.into(), (summary, vec![place]));
        }
        linking.prune_overlaps(BTreeSet::new());
        linking.admit_factories(&mut semantic, abi);
        assert_eq!(linking.imports[&Address::from(partial)].0, ExportSummary::opaque_declared(abi));
        assert!(linking.imports[&Address::from(valid)].0.flow.as_ref().is_some_and(|f| f.fresh.is_some()));
        assert!(matches!(
            semantic.linked_factories.as_slice(),
            [(link, _)] if link.binding == valid && link.stamp.table == 0x2200
        ));
    }
}
