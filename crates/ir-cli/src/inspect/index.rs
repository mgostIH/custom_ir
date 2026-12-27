mod discovery;

use super::Options;
use arch_common::MachineTarget;
use arch_common::{Abi, Lifted};
use ir_analysis::{discover::Limits, frame::FrameContract};
use ir_report::dossier::Image;
use ir_index::{
    AnalysisAssumptions, DispatchTable, Export, ExportTable, Header, Index, ObjectName, ReuseTable,
    SemanticContract, driver::DriverTiming, link, whole,
};
pub(super) use ir_index::link::ImportRef;
use ir_core::provenance::Address;
use ir_workbench::workspace::Identity;
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Write,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
    time::Instant,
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
    discovery::append_rtti_note(&mut contracts, rtti_truncated);
    if leaf_vtables.is_some() {
        contracts.push("PE leaf-vtable rows: bounded Win64 bodies at receiver-corroborated relocated entries; structural roots are analyzed separately and receiver matches are not exhaustive".into());
    }
    if options.index_import_callbacks {
        contracts.push(whole::registrations::CONTRACT.into());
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
    let mut linking = link::link(&links, &semantic, extent, &imports, build.jobs)?;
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
    let mut header = Header { semantic_contract: semantic, contracts };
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
    let prepared_callbacks = options
        .index_import_callbacks
        .then(|| -> Result<_, String> {
            let max_roots = if options.index.max_functions_explicit {
                limits.max_functions.min(whole::registrations::MAX_CALLBACK_ROOTS)
            } else {
                whole::registrations::MAX_CALLBACK_ROOTS
            };
            let raw_path = options
                .image_path
                .as_deref()
                .ok_or("missing executable path for --index-import-callbacks")?;
            let raw_bytes = ir_core::io::read_file(raw_path, ir_core::io::MAX_EXECUTABLE_BYTES)
                .map_err(|e| format!("{}: {e}", raw_path.display()))?;
            let actual_sha1: String = arch_common::image_sha1(&raw_bytes)
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect();
            if !actual_sha1.eq_ignore_ascii_case(sha1) {
                return Err(format!(
                    "{}: image bytes changed during build; refusing import-callback discovery",
                    raw_path.display()
                ));
            }
            let mut linked_overrides = linking.linked_overrides.clone();
            linked_overrides.extend(linking.imports.keys().copied());
            linked_overrides.extend(linking.entries.keys().copied());
            linked_overrides.extend(linking.sources.keys().copied());
            discovery::prepare_import_callbacks(
                decode_admission.executable,
                &raw_bytes,
                abi,
                readonly,
                &declared,
                &linked_overrides,
                max_roots,
            )
        })
        .transpose()?;
    build.import_callbacks = prepared_callbacks.as_ref().map(|p| &p.replay_input);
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
    let discovery_ctx = discovery::DiscoveryContext {
        abi,
        readonly,
        decode_admission,
        project,
        verified_entry,
        local_tables,
        frame,
        one,
        sat_indirect: options.index_sat_indirect,
        pe_calls,
        linking_imports: &linking.imports,
        declared: &declared,
        decode_time: AtomicU64::new(0),
        canonical_time: AtomicU64::new(0),
        lift,
    };
    let discover = |root| discovery_ctx.discover_scoped_root(root, None);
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
    let primary_len = functions.len();
    let partition_args = discovery::PartitionArgs {
        limits,
        max_functions_explicit: options.index.max_functions_explicit,
        build: &build,
        object_bases: &object_bases,
        initial_data,
        layout_loader,
        concurrent,
    };
    let mut leaf_reuse = None;
    if !products.leaf_vtables.is_empty() {
        leaf_reuse = discovery_ctx.run_leaf_partition(
            &mut functions,
            &mut profile,
            &mut products,
            &partition_args,
            reuse.old.as_ref(),
        )?;
    }
    if let Some(prepared) = &prepared_callbacks {
        let notes = discovery_ctx.run_import_callback_partition(
            prepared,
            &mut functions,
            primary_len,
            &mut profile,
            &partition_args,
        )?;
        if !notes.is_empty() {
            header.contracts.extend(notes);
            ir_index::driver::header_preflight(&header, project)?;
        }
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
        decode_us: discovery_ctx.decode_time.load(Ordering::Relaxed) / 1000,
        canonical_us: discovery_ctx.canonical_time.load(Ordering::Relaxed) / 1000,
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
