//! Whole-image artifacts published after the component worklist drains.
use super::{authority::ComponentDirectory, *};

pub(super) struct ExportContext<'a> {
    pub(super) directory: &'a ComponentDirectory,
    pub(super) abi: &'a Abi<'a>,
    pub(super) options: BuildOptions<'a>,
    pub(super) reuse: Option<&'a crate::ReuseTable>,
    pub(super) schedule: Option<String>,
    pub(super) same_build: bool,
    pub(super) replaying: bool,
}

pub(super) fn exports(context: ExportContext<'_>, catalog: &[CatalogEntry], published: &mut worklist::Published,
    mut cached_exports: BTreeMap<Address, Option<effects::ExportSummary>>, mut records: Vec<SccRecord>, products: Option<&mut Products>,
) {
    let ExportContext { directory, abi, options, reuse, schedule, same_build, replaying } = context;
    let BuildOptions { jobs, exports, .. } = options;
    let mut export_summaries = BTreeMap::new();
    for export in exports.into_iter().flatten() {
        // A branch folded using distinct synthetic bindings can leave a
        // perfectly ordinary scalar outside every relocation window. No
        // part of that scheme is an unconditional cross-image interface.
        if directory.component_of_addr(*export).is_some_and(|id| !directory.is_numeric_safe(id)) { continue; }
        let scheme = published.schemes.remove(export);
        let mut summary = published.imports.get(export).filter(|e| !e.proved_receipt).zip(scheme.as_deref())
            .and_then(|(effects, scheme)| {
                if effects.declared_noreturn || (!effects.has_returned_out_writes()
                    && (effects.declared || scheme.return_values().remainder_claims().any(|claim| claim.scoped.basis.depends_on_declarations)))
                {
                    effects::ExportSummary::declared_interface(effects, scheme, abi)
                } else {
                    Some(effects::ExportSummary::new(effects, scheme))
                }
            })
            .or_else(|| cached_exports.remove(export).flatten());
        // Flow is a post-join product, never an SCC input or result.
        if let Some(summary) = &mut summary { summary.flow = None; }
        export_summaries.insert(*export, summary);
    }
    // Replayed records were verified before admission and already contain
    // their pre-flow exports. Only new results need sealing.
    if !same_build || !replaying {
        for record in &mut records {
            for member in &mut record.members {
                if let Some(summary) = export_summaries.get(&member.row.entry.into()) {
                    member.export.clone_from(summary);
                }
            }
        }
        let hashes = crate::ordered_map(records.len(), jobs, |i| records[i].summary_digest());
        for (record, hash) in records.iter_mut().zip(hashes) { record.summary_digest = hash; }
    }
    if let Some(products) = products {
        products.exports = export_summaries.into_iter().filter_map(|(export, summary)| Some((export, summary?))).collect();
        // Keep the binding, but no facts derived from a possibly pruned CFG.
        if directory.has_static_only() {
            for &export in exports.into_iter().flatten() {
                let Some(i) = directory.function_index(export) else { continue };
                let id = directory.component_of(i).expect("catalog export has a component");
                if !directory.is_numeric_safe(id)
                    && catalog[i].wire.failure.is_none() && !catalog[i].wire.proved_receipt && !catalog[i].wire.declared {
                    products.exports.insert(export, effects::ExportSummary::dispatch_only(abi));
                }
            }
        }
        // Replayed rows rest on the evictions of an earlier build that evicted by
        // residency; this one's evictions follow from each function's own variants.
        products.evicted = replaying && reuse.is_some_and(|table| table.evicted);
        products.components = records;
        products.schedule = schedule.unwrap_or_default();
    }
}

pub(super) fn profile(profile: &mut RunProfile, published: worklist::Published, specialization: specialization::Counts,
    peaks: memory::Tracker, cache: cache::Cache,
) {
    profile.specialization_built = specialization.built;
    profile.specialization_used = specialization.used;
    profile.specialization_fallback = specialization.fallback;
    profile.specialization_solver_nodes = specialization.solver_nodes;
    profile.specialization_peak_held_nodes = published.peak;
    profile.specialization_evicted = 0;
    profile.specialization_released = published.released;
    profile.specialization_kernel_us = us(specialization.kernel_solve);
    profile.specialization_witnesses = specialization.witnesses.into_iter().map(|w| SpecializationWitness {
        caller: w.caller.into(), callee: w.callee.into(), source: w.source.into(),
        arg: w.key.reg.0, width: w.key.width.bits(),
        value: (!w.key.is_range()).then(|| w.key.bounds().0),
        unsigned: w.key.is_range().then(|| w.key.bounds()),
    }).collect();
    profile.rss_sampling_us=us(peaks.overhead);
    profile.high_water=peaks.samples;
    profile.canonical_cache = cache.finish();
}

pub(super) struct EvidenceContext<'a, 'options, 'image, 'data, 'evaluations> {
    pub(super) options: BuildOptions<'options>,
    pub(super) abi: &'a Abi<'a>,
    pub(super) image: Option<&'a ReadOnlyImage<'image>>,
    pub(super) initial_data: Option<&'a ReadOnlyImage<'data>>,
    pub(super) addresses: &'a [Address],
    pub(super) directory: &'a ComponentDirectory,
    pub(super) edges: &'a [Vec<usize>],
    pub(super) linked_tables: &'a BTreeMap<u64, crate::DispatchTable>,
    pub(super) catalog_coverage: bool,
    pub(super) known_entry: &'a dyn Fn(Address) -> bool,
    pub(super) known_entry_pc: &'a dyn Fn(u64) -> bool,
    pub(super) evaluations: &'a ir_analysis::codeptr::Evaluations<'evaluations>,
}

pub(super) fn evidence(context: EvidenceContext<'_, '_, '_, '_, '_>, catalog: &mut [CatalogEntry],
    mut products: Option<&mut Products>, overlay: Option<&mut codeptr::flow::preservation::Pass<'_>>,
    load: &mut impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<codeptr::Joined, String> {
    let EvidenceContext { options, abi, image, initial_data, addresses, directory, edges,
        linked_tables, catalog_coverage, known_entry, known_entry_pc, evaluations } = context;
    let (indices, components) = (directory.indices(), directory.components());
    let BuildOptions { boot_memory, pe_loader, memory_regions, leaf_vtables, layout_loader, linked, linked_sources,
        linked_entries, linked_methods, observed_vptr_stability, initial_thunk, dispatch_data, exports, declared, proved, .. } = options;
    let declared_body = |entry: &Address| declared.is_some_and(|bodies| bodies.contains_key(entry));
    let proved_body = |entry: &Address| !declared_body(entry) && proved.is_some_and(|bodies| bodies.contains_key(entry));
    let collected: BTreeMap<Address, codeptr::Collected> = addresses.iter().zip(catalog.iter_mut())
        .filter_map(|(&a, item)| {
            item.verify_flow_exits();
            let mut code = item.code.take()?;
            code.discovery.restrict_to_live();
            Some((a, code))
        }).collect();
    if let Some(products) = products.as_deref_mut() && exports.is_some() {
        products.dispatch_tables = crate::dispatch::export(&mut products.exports, image, dispatch_data, abi,
            &|entry| indices.get(&entry).is_some_and(|&i| catalog[i].wire.failure.is_none()),
            linked_tables, collected.values().flat_map(|item| item.facts.table_stores.iter().map(|&(_, table)| table)));
    }
    // Replay snapshots describe pre-join facts. Mark body identities once
    // replay is done, before evaluating any proof eligibility predicate.
    for (address,item) in addresses.iter().zip(catalog.iter_mut()) {
        if declared_body(address) { (item.wire.declared,item.wire.declared_here) = (true,true); }
        if proved_body(address) { (item.wire.proved_receipt,item.wire.proved_receipt_here) = (true,true); }
    }
    let premises = |catalog: &[CatalogEntry], a: Address| {
        let row = indices.get(&a).map(|&i| &catalog[i].wire);
        crate::CodePtrConditions {
            declared_body: declared_body(&a) || row.is_some_and(|row| row.declared),
            proved_receipt: proved_body(&a) || row.is_some_and(|row| row.proved_receipt),
            linked_library: row.is_some_and(|row| row.linked_library),
            ..Default::default()
        }
    };
    let mut joined = codeptr::join(boot_memory, &collected, evaluations, known_entry, known_entry_pc, image,
        &|a| premises(catalog, a), linked_tables, leaf_vtables, initial_data);
    if pe_loader.is_none() && directory.has_static_only() {
        joined.restrict_static_only(|a| !directory.is_numeric_safe(directory.component_of_addr(a).expect("join owner has a component")));
    }
    // Close global footprints before ownership decisions, after freezing
    // reusable rows. Corroboration never removes an open boundary.
    let boundary: Vec<_> = catalog.iter().map(|item| item.direct.iter().any(|(_, target)| !indices.contains_key(target))
        || item.edges.iter().any(|e| e.wire.kind == EdgeKind::DirectExternal
        || e.wire.kind == EdgeKind::Direct && indices.get(&e.wire.target.into()).is_none_or(|&j| catalog[j].wire.failure.is_some()))
        || joined.records.get(&item.wire.entry.into()).is_some_and(|sites| sites.iter().any(|s|
            s.completeness == crate::Completeness::Open || s.kind != crate::SiteKind::IndirectJump))).collect();
    memory::summarize(&mut catalog.iter_mut().map(|e| &mut e.wire).collect::<Vec<_>>(), memory_regions, components, edges, &boundary);
    if leaf_vtables.is_none() && let Some(loader) = layout_loader {
        // Limited PE indexing disables new roots, not callback rejection
        // or the receiver/store evidence required for layout membership.
        joined.recover_layouts(loader, &collected, known_entry, &|a| premises(catalog, a));
    }
    if let Some(image) = image {
        let mut transport = codeptr::flow::Transport { all_image_roots:catalog_coverage, imports: linked, sources: linked_sources,
            entries: linked_entries, methods: linked_methods, tables: Some(linked_tables),
            data_ranges: options.data_ranges, object_bases: options.object_bases,
            observed_vptr_stability, initial_thunk: initial_thunk.map(|t| t.0), evaluations: Some(evaluations),
            products: products.filter(|_| exports.is_some()), ..Default::default() };
        let mut reload = |entry| {
            let f = load(entry).ok()?.functions.remove(&entry)?;
            let item = &catalog[indices[&entry]];
            (Footprint::of(&f) == item.size && direct_calls(&f).eq(item.direct.iter().copied())).then_some(f)
        };
        transport.filter_copies(abi, image, catalog, indices, &mut reload);
        transport.certify(options, abi, &joined, &collected, catalog, components, indices, reload);
        transport.facts.record_checks(catalog, indices);
        let marked = |a| premises(catalog, a);
        // Prefix validation still needs leaf boundaries in a limited catalog;
        // flow may use its validated words but must not publish new roots.
        let loader = leaf_vtables.or_else(|| layout_loader.map(|l| LeafVtables { word: l.word, leaf_end: &|_| None }));
        codeptr::flow::resolve(catalog, &collected, &mut joined, abi, image, initial_data, loader, &marked, transport);
        if let Some(pass) = overlay {
            // Different scratch join and transport; never publish its edges,
            // producers, slots or cache products through the ordinary build.
            let mut transient = codeptr::join(boot_memory, &collected, evaluations, known_entry, known_entry_pc,
                Some(image), &marked, linked_tables, leaf_vtables, initial_data);
            if leaf_vtables.is_none() && let Some(l) = layout_loader {
                transient.recover_layouts(l,&collected,known_entry,&marked);
            }
            let mut trial = codeptr::flow::Transport { evaluations:Some(evaluations), all_image_roots:catalog_coverage,
                data_ranges:options.data_ranges, object_bases:options.object_bases, tables:Some(linked_tables), ..Default::default() };
            let mut reload = |a| Some(pass.frames.programs().get(&a)?.original().function().clone());
            trial.filter_copies(abi,image,catalog,indices,&mut reload);
            trial.certify(options,abi,&transient,&collected,catalog,components,indices,reload);
            trial.links.frames = Some(pass.frames);
            trial.links.retiring.extend(pass.retiring.iter().copied());
            trial.attempts = Some(&mut pass.attempts);
            codeptr::flow::resolve(catalog,&collected,&mut transient,abi,image,initial_data,loader,&marked,trial);
            pass.finish(&joined,transient);
        }
        for (entry, producer) in std::mem::take(&mut joined.producers) {
            for installation in producer.installations() {
                catalog[indices[&installation.stamp.writer.into()]].wire.installations.push(installation);
            }
            catalog[indices[&entry]].wire.installed_return = Some(Box::new(producer));
        }
        for (&owner, records) in &joined.records {
            for site in records {
                if let Some((writer, store)) = site.fresh_writer() {
                    catalog[indices[&writer.into()]].wire.fresh_stores.push(store);
                }
                if let Some(load) = site.confined_load(owner.into()) {
                    catalog[indices[&owner]].wire.confined_loads.push(load);
                }
                if let Some(a) = site.evidence.writer_accounting {
                    use crate::ownership::CallbackStore;
                    if let Some((pc, store)) = a.installation {
                        catalog[indices[&pc.into()]].wire.callback_stores.push(CallbackStore::Installation(store));
                    }
                    for writer in &site.evidence.writers {
                        catalog[indices[&writer.function.into()]].wire.callback_stores.push(CallbackStore::write(a.field, writer));
                    }
                }
            }
        }
        codeptr::flow::record_layouts(catalog, &mut joined, abi, image, &options, indices);
        // Only now are all contributing stores sorted and deduplicated.
        if !joined.registry_checks.is_empty() {
            let digest = crate::ownership::catalog_digest(indices.values().map(|&i| &catalog[i].wire))
                .ok_or("incomplete closed registry catalog")?;
            for (owner, checks) in std::mem::take(&mut joined.registry_checks) {
                let row = &mut catalog[indices[&owner]].wire;
                row.registry_checks = checks;
                row.registry_catalog = Some(Box::new(digest));
            }
        }
        codeptr::record_scopes(catalog,indices,&collected,&mut joined,abi,image);
        for (entry, checks) in std::mem::take(&mut joined.callback_checks) {
            for (check,site) in checks.iter().zip(joined.records[&entry].iter().filter(|s| s.observed_callback())) {
                check.bindings(entry.into(),site,|b| catalog[indices[&b.owner().into()]].wire.callback_bindings.push(b.clone()));
                use crate::ownership::{Binding,CallbackBasis};
                if let CallbackBasis::Grounded { reader,writers } = &check.basis
                    && let [Binding::Veneer { call,.. }] = reader.steps.as_slice() {
                    let owner = call.callee;
                    let row = &mut catalog[indices[&owner.into()]].wire;
                    for p in writers {
                        let [Binding::TableCopy(copy)] = p.steps.as_slice() else { unreachable!() };
                        let target = evaluations.target(owner.into(),copy.word).expect("admitted veneer evaluation");
                        row.callback_bindings.push(Binding::Decode { owner,word:copy.word,target:target.into() });
                    }
                }
            }
            for arg in checks.iter().flat_map(|c| &c.actuals) {
                catalog[indices[&arg.caller.into()]].wire.callback_actuals.push(*arg);
            }
            catalog[indices[&entry]].wire.callback_checks = checks;
        }
        for item in &mut *catalog {
            let row = &mut item.wire;
            if row.failure.is_some() { continue; }
            row.callback_actuals.sort_unstable();
            row.callback_actuals.dedup();
            if let Some(body) = &item.flow { row.record_copy_geometry(body); }
            row.callback_bindings.sort_unstable();
            row.callback_bindings.dedup();
            let Some(body) = &item.flow else { continue };
            row.record_returning_tails(body);
            if row.receiver_stamps.is_empty() { continue; }
            for (i,b) in body.blocks.iter().enumerate() {
                for store in &b.stores {
                    let (Some(source), Some(addr), Some(value)) = (store.source, store.address, store.value) else { continue };
                    use ir_analysis::codeptr::flow::Base;
                    let (Base::Entry(reg), Base::Static(table)) = (addr.base, value.base) else { continue };
                    if addr.index.stride == 0 && value.index.stride == 0 && value.offset == 0 && store.access.width == abi.pointer_width
                        && store.access.endian == ir_core::ast::Endian::Little && addr.offset % i64::from(abi.pointer_width.bits()/8) == 0
                        && row.receiver_stamps.iter().any(|s| s.table == table && s.register == reg.0 && s.offset == addr.offset && s.store == source.into()) {
                        row.receiver_stores.push(crate::FreshStore { block: i as u32, instruction: store.index, source: source.into(), table, receiver_offset: addr.offset });
                    }
                }
            }
            row.receiver_stores.sort_unstable();
            row.receiver_stores.dedup();
        }
    } else {
        codeptr::flow::diagnose_unmapped(&mut joined, &collected, abi);
    }

    Ok(joined)
}

pub(super) fn record_indirect(joined: codeptr::Joined, abi: &Abi<'_>, catalog: &mut [CatalogEntry],
    indices: &BTreeMap<Address, usize>, caller_use: &mut BTreeMap<Address, CallerUse>, profile: &mut RunProfile, seeded: usize,
) {
    // Continuation reads are not analyzed at indirect call sites: caller-dead
    // conclusions for their targets would not cover these callers, written or not.
    for &target in &joined.targets {
        caller_use.entry(target).or_default().incomplete = true;
    }
    for (a, edges) in joined.edges {
        catalog[indices[&a]].wire.calls.extend(edges);
    }
    for (a, mut sites) in joined.records {
        let item = &mut catalog[indices[&a]];
        let row = &mut item.wire;
        if sites.iter().any(|s| s.evidence.installed.is_some())
            && let Some(body) = &item.flow {
            row.installed_predecessors.extend(body.blocks.iter().enumerate().filter_map(|(id,b)| {
                let &[prev] = b.predecessors.as_slice() else { return None };
                Some((id as u32,prev.0))
            }));
        }
        let word = abi.pointer_displacement.word_width(abi.pointer_width).bits();
        for site in &mut sites {
            if site.evidence.load_source.is_some() && crate::audit::load_witness(row, site, word, abi.pointer_width.bits()).is_none() {
                site.evidence.load_source = None;
            }
            if let Some(load) = site.installed_load(row.entry) { row.installed_loads.push(load); }
        }
        row.indirect_sites = Some(sites);
    }
    for (a, losses) in joined.losses { catalog[indices[&a]].wire.flow_losses = losses; }
    for (a, witnesses) in joined.leaf_relays { catalog[indices[&a]].wire.diagnostics.extend(witnesses); }
    profile.indirect = joined.profile;
    profile.indirect.parameter_seeded = seeded;
    profile.sat_dead_transfers = catalog.iter().map(|item| item.dead.len()).sum();
    for item in &mut *catalog {
        if item.wire.declared_here {
            // In a declared body the only unconstrained memory addresses
            // represent the declaration's explicit `unknown` footprint.
            for causes in [&mut item.wire.unknown_causes.read, &mut item.wire.unknown_causes.write] {
                if causes.contains(crate::UnknownCause::NonAffineAddress) {
                    causes.remove(crate::UnknownCause::NonAffineAddress);
                    causes.insert(crate::UnknownCause::DeclaredMemory);
                }
            }
            for sites in [&mut item.wire.unknown_sites.read, &mut item.wire.unknown_sites.write] {
                for site in sites.iter_mut().filter(|site| site.cause == crate::UnknownCause::NonAffineAddress) {
                    site.cause = crate::UnknownCause::DeclaredMemory;
                }
                sites.sort_unstable_by_key(|site| (site.block, site.op.map_or(u64::MAX, u64::from), site.cause));
                sites.dedup();
            }
        }
    }
}

pub(super) fn finalize(
    mut catalog: Vec<CatalogEntry>,
    indices: &BTreeMap<Address, usize>,
    caller_use: &BTreeMap<Address, CallerUse>,
    caller_arguments: &BTreeMap<Address, BTreeMap<u16, record::ArgumentUse>>,
    shared: &Times,
    mut profile: RunProfile,
) -> (Vec<FunctionSummary>, RunProfile) {
    let available: Vec<bool> = catalog.iter().map(|e| e.wire.failure.is_none()).collect();
    let mut local_times = Times::default();
    for item in &mut catalog {
        let start = Instant::now();
        for &(_, target) in &item.direct {
            if !indices.get(&target).is_some_and(|&i| available[i]) {
                item.wire.diagnostics.push(format!("direct call target {} not analyzed", address(target)));
            }
        }
        let uses = caller_use.get(&item.wire.entry.into());
        if let Some(uses) = uses && uses.known && !uses.incomplete && !uses.unobserved {
            item.wire.caller_dead = item.wire.outputs.iter().copied()
                .filter(|r| !uses.observed.contains(r)).collect();
        }
        // Evidence about the known sites only: the function's own summary was
        // complete before any caller was read and is not revisited here.
        if item.wire.failure.is_none() && let Some(arguments) = caller_arguments.get(&item.wire.entry.into()) {
            let pointer = |reg| item.wire.input_types.get(&reg).is_some_and(|ty| ty.is_pointer() || ty.is_code());
            item.wire.caller_arguments = item.wire.inputs.iter()
                .filter_map(|&reg| Some(arguments.get(&reg)?.finish(reg, pointer(reg)))).collect();
            item.wire.caller_arguments_incomplete = !item.wire.caller_arguments.is_empty()
                && caller_use.get(&item.wire.entry.into()).is_none_or(|uses| uses.incomplete);
        }
        item.wire.declared_callers = uses.is_some_and(|uses| uses.declared)
            && (!item.wire.caller_dead.is_empty() || !item.wire.caller_arguments.is_empty());
        item.wire.proved_receipt_callers = uses.is_some_and(|uses| uses.proved_receipt)
            && (!item.wire.caller_dead.is_empty() || !item.wire.caller_arguments.is_empty());
        // Without a joined site the legacy edge alone drives trace comparison.
        // A folded callee in the static view is only a candidate, even when
        // its canonical destination happens to be an admitted function.
        let failed_static = item.wire.failure.is_some() && item.wire.static_only_reads();
        for edge in std::mem::take(&mut item.edges) {
            let mut wire = edge.wire;
            if failed_static && edge.folded_call {
                wire.kind = EdgeKind::StaticCall;
            } else if wire.kind == EdgeKind::Direct && !indices.get(&wire.target.into()).is_some_and(|&i| available[i]) {
                wire.kind = EdgeKind::DirectExternal;
            }
            item.wire.calls.push(wire);
        }
        item.wire.calls.sort_by(|a, b| (&a.source, &a.target, &a.kind).cmp(&(&b.source, &b.target, &b.kind)));
        item.wire.calls.dedup_by(|later, first| {
            let same = (later.source, later.target, &later.kind) == (first.source, first.target, &first.kind);
            if same {
                if let (Some(a), Some(b)) = (&mut first.reads, &mut later.reads) {
                    a.append(b);
                    a.sort_unstable();
                    a.dedup();
                } else {
                    first.reads = None; // An unknown observation dominates the union.
                }
                first.args.retain(|arg| later.args.binary_search(arg).is_ok());
            }
            same
        });
        item.wire.call_facts.retain_sites(item.wire.indirect_sites.as_deref().unwrap_or_default(), &item.wire.calls);
        item.wire.diagnostics.sort();
        item.wire.diagnostics.dedup();
        item.wire.indirect_analysis_limits.sort_unstable();
        item.wire.indirect_analysis_limits.dedup();
        item.times.aggregation += start.elapsed();
        local_times.include(&item.times);
    }
    profile.functions = catalog.iter().map(|e| e.times.function(&e.wire,e.scc_members,e.materialized_nodes)).collect();
    profile.analyzed_functions = available.iter().filter(|&&ok| ok).count();
    profile.failed_functions = catalog.len() - profile.analyzed_functions;
    local_times.include(shared);
    profile.discovery_lift_us = us(local_times.lift);
    profile.abstract_analysis_us = us(local_times.abstract_analysis);
    profile.retypd_us = us(local_times.retypd);
    profile.aggregation_us = us(local_times.aggregation);
    (catalog.into_iter().map(|e| e.wire).collect(), profile)
}
