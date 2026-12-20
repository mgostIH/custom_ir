//! Prepare immutable inputs, run components, then publish the whole image.
use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn build_once(
    entries: &BTreeMap<Address, String>,
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    options: BuildOptions<'_>,
    cache: cache::Cache,
    seed_code: Option<&dyn Fn(Address) -> bool>,
    allow_replay: bool,
    audit: Option<&mut Audit<'_>>,
    mut products: Option<&mut Products>,
    overlay: Option<&mut codeptr::flow::preservation::Pass<'_>>,
    mut load: impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Vec<FunctionSummary>, RunProfile), String> {
    let BuildOptions { frame_contract, private_stack_values, sample_memory, declared, declared_allocators, proved,
        linked, linked_sources, linked_tables, numeric_readonly, pe_loader, initial_data, guard_dispatch, all_image_roots,
        unrestricted_catalog, data_ranges, object_bases, exports, reusable, reuse, replay_input, jobs, discover, .. } = options;
    if replay_input.is_some() && (reuse.is_some() || reusable.is_none()) {
        return Err("archive replay needs a build fingerprint and no other reuse source".into());
    }
    let mut arg_registers: Vec<_> = abi.all_arg_registers().collect();
    arg_registers.sort_unstable();
    arg_registers.dedup();
    let data_address = |addr| object_bases.is_some_and(|bases| bases.contains(&addr))
        || data_ranges.partition_point(|&(start, _)| start <= addr).checked_sub(1)
            .is_some_and(|i| addr < data_ranges[i].1);
    let collect_data_refs = !data_ranges.is_empty() || object_bases.is_some_and(|bases| !bases.is_empty());
    let empty_tables = BTreeMap::new();
    let linked_tables = linked_tables.unwrap_or(&empty_tables);
    let mut cache = cache;
    let linked_source = |entry: Address| linked_sources.and_then(|sources| sources.get(&entry)).map(String::as_str);
    // Records of what each component leaves behind, under this fingerprint.
    let fingerprint = reusable.or(reuse.map(|table| table.fingerprint.as_str()));
    let declared_body = |entry: &Address| declared.and_then(|bodies| bodies.get(entry));
    let track_sizes = declared_allocators.is_some_and(|ops| ops.values().any(|op| op.exclusive()));
    let proved_body = |entry: &Address| proved.filter(|_| declared_body(entry).is_none()).and_then(|bodies| bodies.get(entry));
    // Replacement entries are never lifted and have no machine provenance.
    let mut load = |entry: Address| match declared_body(&entry).or_else(|| proved_body(&entry)) {
        Some(body) => {
            let mut found = Discovery::default();
            found.functions.insert(entry, body.clone());
            Ok(found)
        }
        None => load(entry),
    };
    let replaced = discover.map(|Discoverer(discover)| move |entry: Address| match declared_body(&entry).or_else(|| proved_body(&entry)) {
        Some(body) => {
            let mut found = Discovery::default();
            found.functions.insert(entry, body.clone());
            Ok(found)
        }
        None => discover(entry),
    });
    let parallel = replaced.as_ref().filter(|_| jobs > 1).map(|discover| (discover as &Discover<'_>, jobs));
    if private_stack_values && frame_contract != FrameContract::AbiPrivateLocals {
        return Err("guarded private stack values require the ABI-private frame contract".into());
    }
    if let Some(bodies) = declared {
        for (&entry, body) in bodies {
            ir_analysis::frame::check_replacement_return(body, abi)
                .map_err(|error| format!("declared bodies: {}: {error}", address(entry)))?;
        }
    }
    let immutable = ReadOnlyImage::new(readonly)?;
    let initial_data = ReadOnlyImage::new(initial_data)?;
    if initial_data.ranges().iter().any(|&(base, bytes)| {
        let last = base + (bytes.len() - 1) as u64;
        immutable.ranges().partition_point(|&(start, _)| start <= last).checked_sub(1)
            .is_some_and(|i| {
                let (start, bytes) = immutable.ranges()[i];
                start + (bytes.len() - 1) as u64 >= base
            })
    }) {
        return Err("writable initial data overlaps immutable image bytes".into());
    }
    // A mapped image without any initialized writable bytes is still an
    // image. Don't fall back to the unscoped field join for its BSS.
    let catalog_coverage = unrestricted_catalog || all_image_roots == Some(true);
    let initial_data = (!initial_data.is_empty() || all_image_roots.is_some()).then_some(&initial_data);
    // The registry needs every body, even in a writable-only image.
    let image = (!immutable.is_empty() || catalog_coverage).then_some(&immutable);
    let numeric = numeric_readonly.map(ReadOnlyImage::new).transpose()?;
    let numeric_image = numeric.as_ref().or(image);
    let mut peaks=memory::Tracker::new(sample_memory);
    peaks.sample("image_loaded",None,0);
    let guarded = specialization::RegisterContext { abi, image: numeric_image };
    let mut planning = Planning::default();
    let seed_code = seed_code.map(|in_code| (frame_contract, in_code));
    if parallel.is_none() && let Some(input) = replay_input {
        input.load(jobs)?;
    }
    let replacement = |a: &Address| declared_body(a).is_some() || proved_body(a).is_some();
    let (catalog, rejected_seeds, seeded) = collect_catalog(entries, limits, &mut load, parallel, &replacement, replay_input,
        &mut peaks, &mut cache, guarded, frame_contract, guard_dispatch, &mut planning, seed_code, fingerprint.is_some());
    let reuse = replay_input.map(|input| input.load(jobs)).transpose()?.or(reuse);
    let (addresses, mut catalog): (Vec<_>, Vec<_>) = catalog.into_iter().unzip();
    let bounded_returns: BTreeMap<_,_> = addresses.iter().zip(&mut catalog)
        .filter(|(_,item)| !item.bounded_returns.is_empty())
        .map(|(&a,item)| (a,std::mem::take(&mut item.bounded_returns))).collect();
    let start = Instant::now();
    let indices: BTreeMap<_, _> = addresses.iter().copied().zip(0..).collect();
    let trampolines: BTreeMap<Address, ir_analysis::codeptr::Trampoline> = addresses.iter().zip(&catalog)
        .filter_map(|(&a, item)| Some((a, item.trampoline.clone()?))).collect();
    let entry_pcs: BTreeSet<u64> = addresses.iter().filter(|a| !rejected_seeds.contains(*a)).map(|a| a.pc).collect();
    let known_entry_pc = |pc: u64| entry_pcs.contains(&pc);
    let dead_transfers: BTreeSet<(Address, BlockId)> = addresses.iter().zip(&catalog)
        .flat_map(|(&a, item)| item.dead.iter().map(move |&b| (a, b))).collect();
    let dead = |a: Address, b: BlockId| dead_transfers.contains(&(a, b));
    let is_declared = |entry| declared_body(&entry).is_some();
    let evaluations = ir_analysis::codeptr::Evaluations::new(&trampolines, codeptr::MAX_TRAMPOLINE_EVALUATIONS);
    // Proved targets of trampoline calls, before the call graph is ordered: each
    // target is summarized before its caller, which imports the targets' effects
    // in place of the trampoline's transfer (see `effects::Transfers::trampolines`).
    let mut through: Vec<Vec<(BlockId, Vec<Address>)>> = vec![Vec::new(); addresses.len()];
    for (i, item) in catalog.iter_mut().enumerate() {
        if item.wire.failure.is_some() || !item.direct.iter().any(|(_, a)| trampolines.contains_key(a)) { continue; }
        let a = addresses[i];
        let start = Instant::now();
        // As in planning: a body the cache cannot give is rediscovered, so
        // the rows do not depend on the cache.
        let body = match item.canonical.as_ref().and_then(|stored| cache.body(stored)) {
            Some(f) => Some(f),
            None => {
                cache.profile.reloads += 1;
                reload_uncached(a, item, &mut load).ok().map(|(f, _)| f)
            }
        };
        item.times.lift += start.elapsed();
        let Some(body) = body else { continue };
        let start = Instant::now();
        let known = |target: Address| target != a && indices.contains_key(&target) && !rejected_seeds.contains(&target);
        if let Ok(sites) = ir_analysis::codeptr::catalog_trampoline_targets(&body, a, abi, numeric_image, frame_contract, &evaluations, &known) {
            through[i] = sites;
        }
        item.times.abstract_analysis += start.elapsed();
    }
    let mut graph = worklist::Graph::build(&catalog, indices, &through, exports)?;
    let (edges, component_callees) = (&graph.edges, &graph.component_callees);
    let exact_before = planning.exact;
    let (demands, mut cache, plan_reads) = planning::specialize(planning::Inputs {
        addresses: &addresses, directory: &graph.directory, guarded, jobs,
    }, &mut catalog, cache, &mut planning, &mut load)?;
    // A folded load or branch can affect any member of a recursive group.
    // PE callers can analyze an ordinary direct call across this boundary
    // as opaque (below). A trampoline substitution is not an ordinary call;
    // retain the dependency there, and in the unbound ELF dispatch model.
    if numeric.is_some() {
        let components = graph.directory.components();
        let mut static_only = Vec::with_capacity(components.len());
        for (members, callees) in components.iter().zip(component_callees) {
            let tainted = members.iter().any(|&i| catalog[i].static_only_reads)
                || (pe_loader.is_none() || members.iter().any(|&i| !through[i].is_empty()))
                    && callees.iter().any(|&callee| static_only[callee]);
            static_only.push(tainted);
        }
        graph.directory.set_static_only(static_only)?;
    }
    // Narrow only callers with a concrete request and a verified leaf.
    // This pass, like the rest of the flow catalog, also runs on SCC replay.
    let mut extents = BTreeMap::new();
    for (i, (&entry, item)) in addresses.iter().zip(&catalog).enumerate() {
        let id = graph.directory.component_of(i).expect("catalog function has a component");
        if !graph.directory.is_numeric_safe(id) { continue; }
        if let Some(body) = &item.flow {
            for &e in &body.extents { extents.insert((entry, ir_core::ast::RegId(e.register)), e); }
        }
    }
    for (&entry, (summary, _)) in linked.into_iter().flatten() {
        if linked_source(entry).is_none() { continue; }
        if let Some(flow) = &summary.flow {
            for &e in &flow.extents {
                if e.alias.is_none_or(|r| abi.results.contains(&ir_core::ast::RegId(r))) {
                    extents.insert((entry, ir_core::ast::RegId(e.register)), e);
                }
            }
        }
    }
    for (&entry, item) in addresses.iter().zip(&mut catalog) {
        if !item.flow.as_ref().is_some_and(|body| body.requests.iter().any(|k| extents.contains_key(k))) { continue; }
        let (body, sources) = match item.canonical.as_ref().and_then(|stored| cache.artifact(stored)) {
            Some(artifact) => artifact,
            None => {
                cache.profile.reloads += 1;
                reload_uncached(entry, item, &mut load)?
            }
        };
        if let Some(sources) = sources {
            item.set_flow(ir_analysis::codeptr::flow::collect_with_dispatch(&body, abi, frame_contract, &sources,
                &|callee, reg| extents.get(&(callee, reg)).copied(), guard_dispatch));
        }
    }
    let linked_declares = |target| linked.and_then(|bound| bound.get(target))
        .is_some_and(|(summary, _)| summary.uses_declared_contract());
    let declares = declared.is_some_and(|bodies| !bodies.is_empty())
        || linked.is_some_and(|bound| bound.values().any(|(summary, _)| summary.uses_declared_contract()));
    if declares {
        let components = graph.directory.components();
        let mut declared_dependencies = Vec::with_capacity(components.len());
        for (members, callees) in components.iter().zip(component_callees) {
            let depends = callees.iter().any(|&callee| declared_dependencies[callee])
                || members.iter().any(|&i| is_declared(addresses[i])
                    || catalog[i].direct.iter().any(|(_, target)| linked_declares(target)));
            declared_dependencies.push(depends);
        }
        graph.directory.set_declared_dependencies(declared_dependencies)?;
    }
    let directory = &graph.directory;
    let indices = directory.indices();
    let known_entry = |a: Address| directory.function_index(a).is_some() && !rejected_seeds.contains(&a);
    let depends_on_declarations = |entry| directory.component_of_addr(entry)
        .is_some_and(|id| directory.is_declared_dependency(id));
    let digests = worklist::replay::digests(worklist::replay::DigestContext {
        fingerprint, options, abi, limits, catalog: &catalog, addresses: &addresses,
        graph: &graph, through: &through, demands: &demands, bounded_returns: &bounded_returns,
        rejected_seeds: &rejected_seeds, trampolines: &trampolines, linked_tables, image, initial_data,
        numeric: numeric.as_ref(), catalog_coverage, track_sizes,
    })?;
    // Failure removes unsourced canonical calls. Only retained machine
    // edges can witness a boundary in a failed row, including on replay.
    let failed_boundary = |item: &CatalogEntry| item.edges.iter().any(|e| e.wire.kind.is_direct()
        && directory.component_of_addr(e.wire.target.into()).is_some_and(|id| !directory.is_numeric_safe(id)));
    if directory.has_static_only() {
        for (i, members) in directory.components().iter().enumerate() {
            if !directory.is_numeric_safe(directory.component_id(i)) {
                let marker = if pe_loader.is_some() { crate::BOUND_DISPATCH_READS } else { crate::STATIC_ONLY_READS };
                for &i in members { catalog[i].wire.diagnostics.push(marker.into()); }
            } else if pe_loader.is_some() {
                for &i in members {
                    if edges[i].iter().any(|&j| !directory.is_numeric_safe(directory.component_of(j).expect("callee has a component")))
                        && (catalog[i].wire.failure.is_none() || failed_boundary(&catalog[i])) {
                        catalog[i].wire.diagnostics.push(crate::OPAQUE_STATIC_CALLS.into());
                    }
                }
            }
        }
    }
    let worklist::replay::PreparedReplay { schedule, call_sites, plan, replayed_lookups, replaying,
        same_build, declined } = worklist::replay::prepare(worklist::replay::ReplayContext {
            options, abi, catalog: &catalog, graph: &graph, addresses: &addresses,
            fingerprint, digests: &digests, failed_boundary: &failed_boundary, allow_replay,
        }, reuse);
    let shared = Times {
        aggregation: start.elapsed().saturating_sub(plan_reads + (planning.exact - exact_before)),
        ..Default::default()
    };
    let profile = RunProfile {
        jobs: jobs.max(1),
        requested_roots: entries.len(),
        specialization_plan_exact_functions: planning.functions,
        specialization_plan_exact_lanes: planning.lanes,
        specialization_plan_uncached_functions: planning.uncached,
        specialization_plan_exact_us: us(planning.exact),
        ..Default::default()
    };
    let analysis = analysis::Context { options, guarded, image, initial_data, addresses: &addresses, indices,
        through: &through, demands: &demands, call_sites: &call_sites, arg_registers: &arg_registers, bounded_returns: &bounded_returns,
        known_entry: &known_entry, known_entry_pc: &known_entry_pc, data_address: &data_address, dead: &dead,
        depends_on_declarations: &depends_on_declarations, collect_data_refs, track_sizes, auditing: audit.is_some() };
    let needed = graph.needed;
    let worklist = worklist::Plan { edges, directory, component_callees, needed, digests: &digests,
        replay: &plan, fingerprint, linked_tables, failed_boundary: &failed_boundary };
    let worklist::Output { mut catalog, mut published, cached_exports, records, mut profile, shared, specialization,
        peaks, cache, mut caller_use, caller_arguments, audited } = worklist::run(&analysis, worklist,
            worklist::Inputs { catalog, cache, peaks, profile, shared }, &evaluations, &mut load)?;
    profile.reuse_fallback = declined;
    publication::exports(publication::ExportContext { directory,
        abi, options, reuse, schedule, same_build, replaying }, &catalog, &mut published, cached_exports, records, products.as_deref_mut());
    publication::profile(&mut profile, published, specialization, peaks, cache);
    let mut joined = publication::evidence(publication::EvidenceContext { options, abi, image, initial_data,
        addresses: &addresses, directory, edges,
        linked_tables, catalog_coverage, known_entry: &known_entry, known_entry_pc: &known_entry_pc,
        evaluations: &evaluations }, &mut catalog, products.as_deref_mut(), overlay, &mut load)?;
    // Trampoline evaluations share one budget. A replayed component's lookups
    // were spent before; this build spends them at the join, if at all. Without
    // a refusal in a build without the records, the order changes nothing.
    // (The build that wrote them did not refuse.)
    (joined.profile.evaluations, joined.profile.evaluations_refused) = evaluations.counts();
    let refused = joined.profile.evaluations_refused > 0;
    if replaying && (refused || !same_build && evaluations.spent().saturating_add(replayed_lookups) > codeptr::MAX_TRAMPOLINE_EVALUATIONS) {
        return Err(REUSE_FALLBACK.into());
    }
    // Which lookups a parallel build refused depends on its schedule.
    if jobs > 1 && refused {
        return Err(SERIAL_RERUN.into());
    }
    // Only the build whose rows these are shows its effect summaries.
    if let Some(audit) = audit {
        for (a, summary) in &audited {
            audit(*a, summary);
        }
    }
    if let Some(products) = products {
        products.evaluations_refused = refused;
        products.leaf_vtables = std::mem::take(&mut joined.leaf_vtables);
    }

    publication::record_indirect(joined, abi, &mut catalog, indices, &mut caller_use, &mut profile, seeded);
    // Static-only words cannot witness an exhaustive inventory of pointers.
    let complete = numeric.is_none() && all_image_roots == Some(true) && rejected_seeds.is_empty() && seeded == 0
        && catalog.iter().all(|f| !f.admitted_windows.is_empty());
    let mut exposed = BTreeSet::new();
    if complete && catalog.len() > entries.len() {
        for (&owner, item) in addresses.iter().zip(&catalog) {
            // A foreign body can enter a helper without a call or an
            // address literal. Recompute this evidence even on SCC replay.
            for &(start, last) in &item.admitted_windows {
                for (&entry, _) in indices.range(start..=Address { pc:last, ..start }) {
                    if entry != owner { exposed.insert(entry.into()); }
                }
            }
            for v in &item.data_literals {
                if let Some(entry) = abi.code_pointer.decode(*v).filter(|a| known_entry(*a)) { exposed.insert(entry.into()); }
            }
        }
    }
    let (mut rows, profile) = publication::finalize(catalog, indices, &caller_use, &caller_arguments, &shared, profile);
    crate::numeric::join(&mut rows, abi, entries, exports, complete, (numeric_image.unwrap_or(&immutable), initial_data), exposed);
    Ok((rows, profile))
}
