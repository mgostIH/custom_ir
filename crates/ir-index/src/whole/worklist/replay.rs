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

pub(in crate::whole) fn digests(context: DigestContext<'_, '_, '_>) -> Result<Digests, String> {
    let DigestContext { fingerprint, options, abi, limits, catalog, addresses, graph, through, demands,
        bounded_returns, rejected_seeds, trampolines, linked_tables, image, initial_data, numeric,
        catalog_coverage, track_sizes } = context;
    let Graph { edges, directory, needed, component_callees } = graph;
    let components = directory.components();
    let BuildOptions { frame_contract, private_stack_values, max_region_nodes, declared, declared_allocators,
        linked, linked_sources, delegation, all_image_roots, leaf_vtables, layout_loader,
        elf_imports, guard_dispatch, data_ranges, object_bases, exports, .. } = options;
    let coverage = (all_image_roots,catalog_coverage);
    let max_region_nodes = max_region_nodes.unwrap_or(MAX_REGION_NODES);
    let linked_source = |entry: Address| linked_sources.and_then(|sources| sources.get(&entry)).map(String::as_str);
    let declared_body = |entry: &Address| declared.is_some_and(|bodies| bodies.contains_key(entry));
    Ok(match fingerprint {
        Some(fingerprint) => {
            use std::fmt::Write as _;
            let contract = reuse::hex_sha1(format!(
                "arch-host-observer-v3/projected-call-footprint-v1/flow-v4/param-fields-v3/canonical-calls-v2/numeric-fields-v1\n{fingerprint}\n{frame_contract:?} {private_stack_values} {track_sizes} {delegation:?} {max_region_nodes} {limits:?} {coverage:?}\n\
                 {:?} {:?} {:?} {} {} {} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?}\n",
                abi.name, abi.stack_pointer, abi.program_counter, abi.stack_alignment,
                abi.call_return_stack_adjust, abi.call_stack_home, abi.pointer_width, abi.pointer_displacement,
                abi.return_address, abi.args, abi.results, abi.callee_saved, abi.fp_args, abi.fp_results, abi.arg_banks,
            ).as_bytes());
            // These inputs are shared by all regions. Hash the normalized
            // byte ranges that analysis actually sees, not the caller's ordering.
            let mut evidence = format!("{addresses:?}\n{rejected_seeds:?}\n{trampolines:?}\n{}", leaf_vtables.is_some()).into_bytes();
            evidence.push(u8::from(layout_loader.is_some()));
            evidence.extend(format!("\nimage-bindings-v2 {elf_imports:?} {guard_dispatch:?}\n").bytes());
            serde_json::to_writer(&mut evidence, &(data_ranges, object_bases.filter(|bases| !bases.is_empty()), linked_tables))
                .map_err(|e| e.to_string())?;
            for ranges in [image, initial_data, numeric] {
                evidence.push(u8::from(ranges.is_some()));
                let ranges = ranges.map_or(&[][..], ReadOnlyImage::ranges);
                evidence.extend((ranges.len() as u64).to_le_bytes());
                for &(base, bytes) in ranges {
                    evidence.extend(base.to_le_bytes());
                    evidence.extend((bytes.len() as u64).to_le_bytes());
                    evidence.extend(arch_common::image_sha1(bytes));
                }
            }
            let global_evidence = reuse::hex_sha1(&evidence);
            let mut digests: Vec<(reuse::InputDigests, String)> = Vec::with_capacity(components.len());
            let (mut body, mut declaration, mut callee, mut specialization) =
                (String::new(), String::new(), String::new(), String::new());
            let mut evidence = String::new();
            let mut sorted = Vec::new();
            // The same library summary may be imported by thousands of sites.
            // Hash its full canonical payload once, not once per reference.
            let mut imports = BTreeMap::new();
            for (id, members) in components.iter().enumerate() {
                let component_id = directory.component_id(id);
                let _ = writeln!(evidence, "{global_evidence} {:?}", directory.static_only(component_id));
                sorted.clear();
                sorted.extend(members.iter().copied());
                sorted.sort_unstable();
                for &i in &sorted {
                    let (a, item) = (addresses[i], &catalog[i]);
                    let declared = declared_body(&a);
                    if declared {
                        let op = declared_allocators.and_then(|m| m.get(&a));
                        // V29 declaration digests retain the original absent-receipt marker.
                        let _ = writeln!(declaration, "{a:?} true false {:?} {op:?}", item.content);
                    } else {
                        let _ = writeln!(body, "{a:?} {:?}", item.content);
                    }
                    let discovered = &item.analysis;
                    let wire = serde_json::to_string(&(discovered.identity.entry, &discovered.identity.name,
                        discovered.identity.blocks, discovered.identity.ops, &discovered.redirects,
                        &discovered.notes.0, &discovered.failure, discovered.machine.local_unresolved,
                        &discovered.machine.indirect_analysis_limits, discovered.machine.linkage_stub)).map_err(|e| e.to_string())?;
                    let _ = writeln!(evidence, "machine-calls-v2 member {a:?} {wire} {:?} {:?} {:?} {:?} {:?} {} {} {}",
                        item.direct, item.dead, through[i], item.trampoline, item.code_discovery,
                        item.missing_register_paths, needed[i] != 0, exports.is_some_and(|set| set.contains(&a)));
                    for edge in &item.edges {
                        let _ = writeln!(evidence, "{:?} {:?}", edge.site, edge.wire);
                    }
                    if let Some(exits) = bounded_returns.get(&a) { let _ = writeln!(evidence, "link-loans {exits:?}"); }
                    // Incoming requests affect the variants it publishes.
                    let _ = write!(specialization, "{a:?} {}", demands[i].candidate());
                    for key in demands[i].requests() {
                        let _ = write!(specialization, " {key:?}");
                    }
                    specialization.push('\n');
                    for &(_, target) in &item.direct {
                        if directory.function_index(target).is_some() { continue; }
                        let _ = match linked.and_then(|bound| bound.get(&target)) {
                            Some((summary, places)) => {
                                let hash = imports.entry(target).or_insert_with(|| {
                                    crate::session::sha256::serialized((summary, places))
                                });
                                writeln!(callee, "linked {target:?} {hash:?} {:?}", linked_source(target))
                            }
                            None => writeln!(callee, "external {target:?}"),
                        };
                    }
                }
                for &dependency in &component_callees[id] {
                    let _ = writeln!(callee, "callee {}", digests[dependency].1);
                }
                // The variants its callees built stay resident while it is analyzed.
                let callees: BTreeSet<usize> = sorted.iter().flat_map(|&i| &edges[i]).copied()
                    .filter(|&j| directory.component_of(j).expect("callee has a component") != component_id).collect();
                for j in callees {
                    let resident: Vec<Key> = demands[j].keys().collect();
                    if !resident.is_empty() {
                        let _ = writeln!(specialization, "resident {:?} {resident:?}", addresses[j]);
                    }
                }
                let inputs = reuse::InputDigests {
                    body: reuse::hex_sha1(body.as_bytes()),
                    contract: contract.clone(),
                    declaration: reuse::hex_sha1(declaration.as_bytes()),
                    callee: reuse::hex_sha1(callee.as_bytes()),
                    specialization: reuse::hex_sha1(specialization.as_bytes()),
                    evidence: reuse::hex_sha1(evidence.as_bytes()),
                };
                let digest = inputs.digest();
                digests.push((inputs, digest));
                body.clear();
                declaration.clear();
                callee.clear();
                specialization.clear();
                evidence.clear();
            }
            digests
        }
        None => Vec::new(),
    })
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
    pub(in crate::whole) schedule: Option<String>,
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
        let text: String = digests.iter().map(|(_, digest)| digest.as_str()).collect();
        reuse::hex_sha1(text.as_bytes())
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
