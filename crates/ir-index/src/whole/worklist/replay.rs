//! Fingerprint canonical inputs and admit only replayable components.
use super::*;

pub(in crate::whole) struct DigestContext<'a, 'options, 'bytes> {
    pub(in crate::whole) fingerprint: Option<&'a str>,
    pub(in crate::whole) options: BuildOptions<'options>,
    pub(in crate::whole) abi: &'a Abi<'a>,
    pub(in crate::whole) limits: Limits,
    pub(in crate::whole) catalog: &'a [CatalogEntry],
    pub(in crate::whole) addresses: &'a [Address],
    pub(in crate::whole) graph: &'a Graph,
    pub(in crate::whole) through: &'a [TrampolineSites],
    pub(in crate::whole) demands: &'a [specialization::Demand],
    pub(in crate::whole) bounded_returns: &'a BTreeMap<Address, ir_analysis::frame::LoanReturns>,
    pub(in crate::whole) rejected_seeds: &'a BTreeSet<Address>,
    pub(in crate::whole) trampolines: &'a BTreeMap<Address, ir_analysis::codeptr::Trampoline>,
    pub(in crate::whole) linked_tables: &'a BTreeMap<u64, crate::DispatchTable>,
    pub(in crate::whole) image: Option<&'a ReadOnlyImage<'bytes>>,
    pub(in crate::whole) initial_data: Option<&'a ReadOnlyImage<'bytes>>,
    pub(in crate::whole) numeric: Option<&'a ReadOnlyImage<'bytes>>,
    pub(in crate::whole) catalog_coverage: bool,
    pub(in crate::whole) track_sizes: bool,
}

/// Each field is a self-delimiting tagged tuple. As for summary_digest,
/// stream only typed, ordered evidence, never rendered IR or Rust diagnostics.
struct Inputs(arch_common::sha256::Sha256);

impl Inputs {
    fn new(domain: &str) -> Self {
        let mut h = Self(arch_common::sha256::Sha256::new());
        h.field("custom-ir-scc-v1", domain);
        h
    }

    fn field(&mut self, tag: &str, value: impl Serialize) {
        serde_json::to_writer(&mut self.0, &(tag, value)).expect("ordered index evidence serializes");
    }

    fn finish(self) -> [u8; 32] { self.0.finish() }
}

fn lane(key: Key) -> (u16, u16, (u64, u64)) {
    (key.reg.0, key.width.bits(), key.bounds())
}

pub(in crate::whole) fn digests(context: DigestContext<'_, '_, '_>) -> Result<Digests, String> {
    let DigestContext { fingerprint, options, abi, limits, catalog, addresses, graph, through, demands,
        bounded_returns, rejected_seeds, trampolines, linked_tables, image, initial_data, numeric,
        catalog_coverage, track_sizes } = context;
    let Graph { edges, directory, needed, component_callees } = graph;
    let components = directory.components();
    let BuildOptions { frame_contract, private_stack_values, max_region_nodes, declared, declared_allocators,
        linked, linked_sources, delegation, all_image_roots, leaf_vtables, layout_loader,
        elf_imports, guard_dispatch, data_ranges, object_bases, exports, import_callbacks, .. } = options;
    let coverage = (all_image_roots,catalog_coverage);
    let max_region_nodes = max_region_nodes.unwrap_or(MAX_REGION_NODES);
    let linked_source = |entry: Address| linked_sources.and_then(|sources| sources.get(&entry)).map(String::as_str);
    let declared_body = |entry: &Address| declared.is_some_and(|bodies| bodies.contains_key(entry));
    let Some(fingerprint) = fingerprint else { return Ok(Vec::new()) };
    let context = ir_analysis::AnalysisContext::from_image(abi, frame_contract, &ir_passes::CANONICAL,
        None, ir_analysis::BodyView::Canonical);
    let contract = crate::session::sha256::serialized(("custom-ir-scc-contract-v1", fingerprint,
        context.digest(), private_stack_values, track_sizes, delegation.region_work, delegation.root_work,
        max_region_nodes, limits.max_functions, limits.max_blocks_per_function, limits.max_indirect_targets, coverage));
    let mut global = Inputs::new("global");
    global.field("roots", (addresses, rejected_seeds));
    for (entry, trampoline) in trampolines {
        let i = directory.function_index(*entry).expect("catalog trampoline");
        global.field("trampoline", (entry, trampoline.register, catalog[i].body.as_ref().map(BodyStore::binding)));
    }
    global.field("loader", (leaf_vtables.is_some(), layout_loader.is_some(), elf_imports, guard_dispatch,
        data_ranges, object_bases.filter(|bases| !bases.is_empty()), linked_tables));
    if let Some(registrations) = import_callbacks {
        global.field("import_callbacks", registrations);
    }
    for (tag, ranges) in [("image", image), ("initial", initial_data), ("numeric", numeric)] {
        global.field(tag, (ranges.is_some(), ranges.and_then(|r| arch_common::sha256::readonly_spans(r.ranges().iter().copied()))));
    }
    let global = global.finish();
    let mut digests = Digests::with_capacity(components.len());
    let mut sorted = Vec::new();
    let mut imports = BTreeMap::new();
    for (id, members) in components.iter().enumerate() {
        let component_id = directory.component_id(id);
        let mut body = Inputs::new("body");
        let mut declaration = Inputs::new("declaration");
        let mut callee = Inputs::new("callee");
        let mut specialization = Inputs::new("specialization");
        let mut evidence = Inputs::new("evidence");
        evidence.field("global", (global, directory.static_only(component_id)));
        sorted.clear();
        sorted.extend(members.iter().copied());
        sorted.sort_unstable();
        for &i in &sorted {
            let (a, item) = (addresses[i], &catalog[i]);
            let binding = item.body.as_ref().map(BodyStore::binding);
            if declared_body(&a) {
                declaration.field("member", (a, binding, declared_allocators.and_then(|m| m.get(&a))));
            } else {
                body.field("member", (a, binding));
            }
            evidence.field("member", (a, &item.analysis, &item.direct, &item.dead, &through[i], &item.code_discovery,
                item.missing_register_paths, needed[i] != 0, exports.is_some_and(|set| set.contains(&a))));
            for edge in &item.edges {
                evidence.field("edge", (edge.site, edge.folded_call, &edge.wire));
            }
            for (block, verdict) in bounded_returns.get(&a).into_iter().flatten() {
                evidence.field("link-loan", (block, verdict.as_ref().map(|ret| ret.scratch).map_err(|r| r.as_str())));
            }
            specialization.field("demand", (a, demands[i].candidate()));
            for key in demands[i].requests() {
                specialization.field("request", lane(key));
            }
            for &(_, target) in &item.direct {
                if directory.function_index(target).is_some() { continue; }
                if let Some((summary, places)) = linked.and_then(|bound| bound.get(&target)) {
                    // A shared library summary can be referenced by thousands of sites.
                    let hash = imports.entry(target).or_insert_with(|| crate::session::sha256::serialized((
                        "custom-ir-linked-v1", summary, places, linked_source(target),
                        options.linked_entries.and_then(|entries| entries.get(&target)),
                    )));
                    callee.field("linked", (target, hash));
                } else {
                    callee.field("external", target);
                }
            }
        }
        for &dependency in &component_callees[id] {
            callee.field("component", digests[dependency].1);
        }
        let callees: BTreeSet<usize> = sorted.iter().flat_map(|&i| &edges[i]).copied()
            .filter(|&j| directory.component_of(j).expect("callee has a component") != component_id).collect();
        for j in callees {
            for key in demands[j].keys() {
                specialization.field("resident", (addresses[j], lane(key)));
            }
        }
        let inputs = reuse::InputDigests {
            body: body.finish(), contract, declaration: declaration.finish(), callee: callee.finish(),
            specialization: specialization.finish(), evidence: evidence.finish(),
        };
        let digest = inputs.digest();
        digests.push((inputs, digest));
    }
    Ok(digests)
}

pub(in crate::whole) struct ReplayContext<'a> {
    pub(in crate::whole) options: BuildOptions<'a>,
    pub(in crate::whole) abi: &'a Abi<'a>,
    pub(in crate::whole) catalog: &'a [CatalogEntry],
    pub(in crate::whole) graph: &'a Graph,
    pub(in crate::whole) addresses: &'a [Address],
    pub(in crate::whole) fingerprint: Option<&'a str>,
    pub(in crate::whole) digests: &'a Digests,
    pub(in crate::whole) failed_boundary: &'a (dyn Fn(&CatalogEntry) -> bool + Sync),
    pub(in crate::whole) allow_replay: bool,
}

pub(in crate::whole) struct PreparedReplay<'a> {
    pub(in crate::whole) schedule: Option<[u8; 32]>,
    pub(in crate::whole) call_sites: CallSites,
    pub(in crate::whole) plan: Vec<Result<&'a SccRecord, reuse::Miss>>,
    pub(in crate::whole) replayed_lookups: usize,
    pub(in crate::whole) replaying: bool,
    pub(in crate::whole) same_build: bool,
    pub(in crate::whole) declined: bool,
}

pub(in crate::whole) fn prepare<'r>(context: ReplayContext<'_>, reuse: Option<&'r crate::ReuseTable>) -> PreparedReplay<'r> {
    let ReplayContext { options, abi, catalog, graph, addresses, fingerprint, digests, failed_boundary, allow_replay } = context;
    let Graph { edges, directory, .. } = graph;
    let components = directory.components();
    let BuildOptions { jobs, frame_contract, .. } = options;
    // Every component's digest in analysis order, failed ones too: two
    // builds with the same schedule analyze the same inputs in the same order.
    let schedule = fingerprint.map(|_| {
        let mut schedule = Inputs::new("schedule");
        for (_, digest) in digests { schedule.field("component", digest); }
        schedule.finish()
    });
    use reuse::Miss;
    // All component workers can resolve imported call identities without
    // reloading another body or guessing the issuer of a Thumb BL bundle.
    let mut call_sites = BTreeMap::new();
    for item in catalog {
        for edge in &item.edges {
            if edge.wire.kind == EdgeKind::Direct && let Some(block) = edge.site {
                call_sites.entry((item.analysis.identity.entry, block.0, edge.wire.target))
                    .and_modify(|pc| { if *pc != Some(edge.wire.source) { *pc = None; } })
                    .or_insert(Some(edge.wire.source));
            }
        }
    }
    let mut plan = match reuse {
        None => vec![Err(Miss::Unavailable); components.len()],
        Some(old) if Some(old.fingerprint.as_str()) != fingerprint => vec![Err(Miss::Contract); components.len()],
        Some(old) => {
            let model = crate::query::abi_lifter(abi).map(|lifter| (lifter, abi));
            // A changed input digest cannot be used to find the old record.
            // Match on the stable, sorted entries actually analyzed instead.
            let by_entry: BTreeMap<_, _> = old.components.iter()
                .filter_map(|record| Some((record.entries().next()?, record))).collect();
            crate::ordered_map(components.len(), jobs, |id| {
                let (inputs, digest) = &digests[id];
                let mut ordered: Vec<_> = components[id].iter().copied().filter(|&i| catalog[i].analysis.failure.is_none()).collect();
                ordered.sort_unstable();
                let first = *ordered.first().ok_or(Miss::Unavailable)?;
                let record = *by_entry.get(&Pc::from(addresses[first])).ok_or(Miss::Unavailable)?;
                if !record.entries().eq(ordered.iter().map(|&i| Pc::from(addresses[i]))) {
                    return Err(Miss::Unavailable);
                }
                let record = record.compare(inputs, digest)?;
                if record.members.iter().zip(&ordered).any(|(m, &i)| {
                    let discovered = catalog[i].analysis.authority;
                    let expected = if m.row.failure().is_some() { discovered.after_failure(failed_boundary(&catalog[i])) } else { discovered };
                    m.row.authority() != expected
                }) {
                    return Err(Miss::GlobalEvidence);
                }
                // Without a width model we cannot certify cached arguments.
                let model = model.ok_or(Miss::Unavailable)?;
                record.validate_with_model(Some(model), frame_contract == FrameContract::StrictFlatMemory)
                    .map_err(|_| Miss::Unavailable)?;
                for (member, &i) in record.members.iter().zip(&ordered) {
                    // Reads and arguments are analysis results. The entire
                    // machine transfer inventory must come from this build.
                    let identity = |site, e:&CallEdge| (site,e.source,e.target,e.kind,e.location);
                    if !member.edges.iter().map(|(site,e)| identity(*site,e))
                        .eq(catalog[i].edges.iter().map(|e| identity(e.site,&e.wire))) {
                        return Err(Miss::GlobalEvidence);
                    }
                    if let Some(code) = &member.code {
                        if !code.discovery.matches_catalog(&catalog[i].code_discovery) { return Err(Miss::GlobalEvidence); }
                    } else if member.row.failure().is_none() && !catalog[i].code_discovery.matches_catalog(&Default::default()) {
                        return Err(Miss::GlobalEvidence);
                    }
                    if member.row.call_facts().computed.iter().any(|(b,_)| catalog[i].computed.binary_search(b).is_err()) {
                        return Err(Miss::Unavailable);
                    }
                    if member.row.failure().is_none() {
                        if member.row.call_facts().redirects != catalog[i].analysis.redirects { return Err(Miss::GlobalEvidence); }
                        if !member.row.call_facts().direct.iter().copied().eq(catalog[i].direct.iter().map(|&(b, target)| {
                            let target = Pc::from(target);
                            (b.0, target, call_sites.get(&(member.row.entry, b.0, target)).copied().flatten())
                        })) { return Err(Miss::Unavailable); }
                    } else if !member.row.call_facts().is_empty() || !member.row.local().delegated_accesses.is_empty()
                        || member.edges.iter().any(|(b, edge)| edge.kind.is_direct() && b.is_some_and(|b|
                            !catalog[i].direct.contains(&(b, edge.target.into()))))
                    {
                        return Err(Miss::Unavailable);
                    }
                    for d in &member.row.local().delegated_accesses {
                        let mut owner = member.row.entry;
                        for &(target,block,source) in std::iter::once(&(d.callee,d.block,d.access.source)).chain(&d.tail) {
                            let Some(j) = directory.function_index(owner.into()) else { return Err(Miss::Unavailable) };
                            if !catalog[j].direct.contains(&(BlockId(block),target.into()))
                                || source.is_some() && call_sites.get(&(owner,block,target)) != Some(&source) {
                                return Err(Miss::Unavailable);
                            }
                            owner = target;
                        }
                    }
                }
                Ok(record)
            })
        }
    };
    // Analyzed callers need live callee summaries, which replay does not
    // publish. Propagate that requirement only through members that run.
    for (id, members) in components.iter().enumerate().rev() {
        if plan[id].is_ok() { continue; }
        for &i in members.iter().filter(|&&i| catalog[i].analysis.failure.is_none()) {
            for &j in &edges[i] {
                let callee = directory.component_of(j).expect("callee has a component").index();
                if callee != id && plan[callee].is_ok() {
                    plan[callee] = Err(Miss::Unavailable);
                }
            }
        }
    }
    let (replayed_count, mut replayed_lookups) = plan.iter().filter_map(|decision| decision.as_ref().ok())
        .fold((0, 0usize), |(count, lookups), record| (count + 1, lookups.saturating_add(record.trampoline_lookups)));
    let mut replaying = replayed_count != 0;
    let same_build = reuse.is_some_and(|table| replayed_count == table.components.len()
        && replayed_count == components.iter().filter(|members| members.iter().any(|&i| catalog[i].analysis.failure.is_none())).count()
        && Some(&table.schedule) == schedule.as_ref());
    // Evictions or refused evaluations can make a record depend on the
    // old run's order rather than just on the component's inputs.
    let declined = replaying && reuse.is_some_and(|table| table.evaluations_refused || table.evicted && !same_build);
    if declined || !allow_replay {
        for decision in &mut plan {
            if decision.is_ok() {
                *decision = Err(Miss::Unavailable);
            }
        }
        replaying = false;
        replayed_lookups = 0;
    }

    PreparedReplay { schedule, call_sites, plan, replayed_lookups, replaying, same_build, declined }
}
