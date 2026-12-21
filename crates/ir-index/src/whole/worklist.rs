//! Callee-first worklist, residency, and deterministic component merges.
use super::*;
use analysis::{Attempt, Members, reload};
use ir_analysis::body::BodyRegion;
use authority::ComponentDirectory;
use ir_analysis::module::components::callee_first;

pub(super) mod replay;

/// What finished components published for their callers: generic type schemes
/// with every type variant built for them, generic effect summaries and
/// footprint variants. A callee's entries go once its last calling component
/// has finished (exports stay to the end), so every caller sees all of its
/// variants: which variants a call finds cannot depend on the schedule. One
/// function's own variants are bounded by [`specialization::MAX_HELD_NODES`] when it builds them.
#[derive(Default)]
pub(super) struct Published {
    pub(super) schemes: BTreeMap<Address, Arc<Scheme>>,
    pub(super) imports: effects::ImportedEffects,
    footprints: effects::Variants,
    /// Variant nodes of the published schemes, and their high-water mark.
    held: usize,
    pub(super) peak: usize,
    /// Variants dropped with their generic scheme.
    pub(super) released: usize,
}


/// What one component gives the run, merged in the callee-first order.
#[derive(Default)]
struct ComponentOutput {
    record: Option<Box<SccRecord>>,
    uses: BTreeMap<Address, CallerUse>,
    passed: Vec<Passed>,
    cached_exports: Vec<(Address, Option<effects::ExportSummary>)>,
    profile: RunProfile,
    shared: Times,
    counts: specialization::Counts,
    audited: Vec<(Address, Effects)>,
}

/// A failed joint attempt's error and each member, with its own body when held.
type Fallback = (String, Vec<(usize, Option<BodyRegion>)>);
/// One member retried alone: its body when held, and its attempt.
type Alone<'e> = (usize, Option<BodyRegion>, Attempt<'e>);

pub(super) type TrampolineSites = Vec<(BlockId, Vec<Address>)>;
pub(super) type CallSites = BTreeMap<(Pc, u32, Pc), Option<Pc>>;
pub(super) type Digests = Vec<(reuse::InputDigests, [u8; 32])>;

pub(super) struct Graph {
    pub(super) edges: Vec<Vec<usize>>,
    pub(super) directory: ComponentDirectory,
    pub(super) needed: Vec<usize>,
    pub(super) component_callees: Vec<BTreeSet<usize>>,
}

impl Graph {
    pub(super) fn build(catalog: &[CatalogEntry], indices: BTreeMap<Address, usize>, through: &[TrampolineSites],
        exports: Option<&BTreeSet<Address>>,
    ) -> Result<Self, String> {
        let edges: Vec<Vec<usize>> = catalog.iter().zip(through).map(|(item, through)| {
            let mut targets: Vec<_> = item.direct.iter().map(|(_, a)| a)
                .chain(through.iter().flat_map(|(_, targets)| targets))
                .filter_map(|a| indices.get(a).copied()).collect();
            targets.sort_unstable();
            targets.dedup();
            targets
        }).collect();
        let directory = ComponentDirectory::new(callee_first(&edges), catalog.len(), indices)?;
        let component = |i| directory.component_of(i).expect("catalog function has a component");
        let mut needed = vec![0usize; catalog.len()];
        for (i, callees) in edges.iter().enumerate() {
            if catalog[i].analysis.failure.is_none() {
                for &j in callees {
                    if component(i) != component(j) {
                        needed[j] += 1;
                    }
                }
            }
        }
        // An exported function's summary outlives its callers in this image.
        for export in exports.into_iter().flatten() {
            if let Some(i) = directory.function_index(*export) { needed[i] += 1; }
        }
        // Content digests of the components, callees first (see `reuse`).
        let component_callees = directory.components().iter().enumerate().map(|(id, members)| {
            members.iter().flat_map(|&i| &edges[i]).map(|&j| component(j).index()).filter(|&c| c != id).collect()
        }).collect();
        Ok(Self { edges, directory, needed, component_callees })
    }
}

pub(super) struct Output {
    pub(super) catalog: Vec<JoinedEntry>,
    pub(super) published: Published,
    pub(super) cached_exports: BTreeMap<Address, Option<effects::ExportSummary>>,
    pub(super) records: Vec<SccRecord>,
    pub(super) profile: RunProfile,
    pub(super) shared: Times,
    pub(super) specialization: specialization::Counts,
    pub(super) peaks: memory::Tracker,
    pub(super) cache: cache::Cache,
    pub(super) caller_use: BTreeMap<Address, CallerUse>,
    pub(super) caller_arguments: BTreeMap<Address, BTreeMap<u16, record::ArgumentUse>>,
    pub(super) audited: Vec<(Address, Effects)>,
}

pub(super) struct Inputs {
    pub(super) catalog: Vec<CatalogEntry>,
    pub(super) cache: cache::Cache,
    pub(super) peaks: memory::Tracker,
    pub(super) profile: RunProfile,
    pub(super) shared: Times,
}

pub(super) struct Plan<'a> {
    pub(super) edges: &'a [Vec<usize>],
    pub(super) directory: &'a ComponentDirectory,
    pub(super) component_callees: &'a [BTreeSet<usize>],
    pub(super) needed: Vec<usize>,
    pub(super) digests: &'a Digests,
    pub(super) replay: &'a [Result<&'a SccRecord, reuse::Miss>],
    pub(super) fingerprint: Option<&'a str>,
    pub(super) linked_tables: &'a BTreeMap<u64, crate::DispatchTable>,
    pub(super) failed_boundary: &'a (dyn Fn(&CatalogEntry) -> bool + Sync),
}

pub(super) fn run(analysis: &analysis::Context<'_, '_, '_, '_>, plan: Plan<'_>, input: Inputs,
    evaluations: &ir_analysis::codeptr::Evaluations<'_>, load: &mut impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<Output, String> {
    let Plan { edges, directory, component_callees, needed, digests, replay: plan, fingerprint,
        linked_tables, failed_boundary } = plan;
    let components = directory.components();
    let component = |i| directory.component_of(i).expect("catalog function has a component");
    let Inputs { catalog, cache, peaks, mut profile, mut shared } = input;
    let analysis::Context { addresses, options, guarded, auditing, .. } = *analysis;
    let BuildOptions { jobs, linked, exports, frame_contract, linked_sources, .. } = options;
    let abi = guarded.abi;
    let linked_source = |entry: Address| linked_sources.and_then(|sources| sources.get(&entry)).map(String::as_str);
    let mut records: Vec<SccRecord> = Vec::new();
    let mut cached_exports = BTreeMap::<Address, Option<effects::ExportSummary>>::new();
    let mut published = Published::default();
    // Calls bound to another image's exports take the summaries its index exports.
    for (&at, (summary, placement)) in linked.into_iter().flatten() {
        if directory.function_index(at).is_some() {
            return Err(format!("linked import {at:?} is also a function of this image"));
        }
        if frame_contract == FrameContract::StrictFlatMemory {
            summary.validate_conservative_unmodeled()?;
        }
        let (mut effects, scheme) = summary.import_with_source(placement, linked_source(at))?;
        effects.out_writes.retain(|field| field.dispatch_table.is_none_or(|table| linked_tables.get(&table)
            .is_some_and(|table| table.matches(field.access.width.bits(), field.access.endian == ir_core::ast::Endian::Big))));
        published.imports.insert(at, Arc::new(effects));
        published.schemes.insert(at, Arc::new(scheme));
    }
    let mut caller_use = BTreeMap::<Address, CallerUse>::new();
    let mut caller_arguments = BTreeMap::<Address, BTreeMap<u16, record::ArgumentUse>>::new();
    for item in &catalog {
        // Continuation reads at computed-call sites, and at transfers whose target is
        // only witnessed or hinted as an entry, are not aggregated (as at indirect sites
        // below): caller-dead conclusions for their targets would not cover them.
        let computed = item.edges.iter()
            .filter(|e| e.wire.kind.independent_target())
            .map(|e| (e.site, Address::from(e.wire.target)))
            .filter(|&(site, target)| !site.is_some_and(|block| item.direct.contains(&(block, target))))
            .map(|(_, target)| target);
        let failed = item.direct.iter().filter(|_| item.analysis.failure.is_some()).map(|&(_, callee)| callee);
        for callee in failed.chain(computed) {
            caller_use.entry(callee).or_default().incomplete = true;
        }
    }
    let export_set = exports;
    // Reusable and audited results carry much larger payloads than ordinary
    // builds. Keep their original count limit; for other builds use a cheap
    // estimate of each pending result's profile and per-call evidence.
    let byte_offsets = (jobs > 1 && fingerprint.is_none() && !auditing).then(|| {
        let mut offsets = Vec::with_capacity(components.len() + 1);
        offsets.push(0usize);
        let call_bytes = size_of::<(Address, CallerUse)>() + abi.all_arg_registers().count() * size_of::<Passed>();
        let mut offset = 0usize;
        for members in components {
            let mut size = size_of::<ComponentOutput>();
            for &i in members {
                let sites = catalog[i].direct.len().max(catalog[i].edges.len());
                size = size.saturating_add(size_of::<FunctionProfile>())
                    .saturating_add(sites.saturating_mul(call_bytes));
            }
            offset = offset.saturating_add(size);
            offsets.push(offset);
        }
        offsets
    });
    let published = Mutex::new(published);
    let needed: Vec<AtomicUsize> = needed.into_iter().map(AtomicUsize::new).collect();
    let slots: Vec<Mutex<Option<CatalogEntry>>> = catalog.into_iter().map(|item| Mutex::new(Some(item))).collect();
    let cache = Mutex::new(cache);
    let peaks = Mutex::new(peaks);
    // One component, analyzed from its members' bodies and the summaries its
    // callees published (or replayed from an earlier build's record).
    let task = |id: usize, reloader: &schedule::Reloader, permits: &schedule::Permits<'_>| -> Result<ComponentOutput, String> {
        let component_id = directory.component_id(id);
        let numeric_safe = directory.is_numeric_safe(component_id);
        let mut catalog = Members::take(&slots, &components[id]);
        let mut members = components[id].clone();
        members.retain(|&i| catalog[i].analysis.failure.is_none());
        if members.is_empty() {
            catalog.restore(&slots);
            let mut out = ComponentOutput::default();
            out.profile.reanalyzed_sccs = 1;
            out.profile.reuse_misses.record(plan[id].expect_err("no record for catalog failures"));
            return Ok(out);
        }
        members.sort_unstable();
        for &i in &members {
            catalog[i].scc_members = members.len();
        }
        let mut cached_exports = Vec::new();
        let mut st = Attempt::new(catalog, BTreeMap::new(), evaluations.view());
        st.profile.largest_scc = members.len();
        let replayed = plan[id].ok();
        if let Some(record) = replayed {
            // An earlier build analyzed the same inputs: take what it left behind.
            st.profile.reused_sccs += 1;
            for (member, &i) in record.members.iter().zip(&members) {
                let item = &mut st.catalog[i];
                let mut row = member.row.clone();
                row.refresh_machine(&mut item.analysis.machine.indirect_analysis_limits, item.analysis.machine.linkage_stub);
                item.analysis.ready = Some(Arc::new(row));
                item.returning_saved = member.returning_saved;
                for (edge,(_,saved)) in item.edges.iter_mut().zip(&member.edges) {
                    edge.wire.reads.clone_from(&saved.reads);
                    edge.wire.args.clone_from(&saved.args);
                }
                item.code = member.code.clone();
                if let Some(code) = &mut item.code {
                    for site in &mut code.facts.tail_sites {
                        site.forwarded = item.forwarded_tails.binary_search(&site.block).is_ok();
                    }
                }
                if export_set.is_some_and(|set| set.contains(&addresses[i])) {
                    cached_exports.push((addresses[i], member.export.clone()));
                }
            }
            st.scc_uses.clone_from(&record.uses);
            st.passed.clone_from(&record.passed);
        } else {
            st.profile.reanalyzed_sccs += 1;
            st.profile.reuse_misses.record(plan[id].expect_err("component is not replayed"));
            // Only analysis reads live callee summaries; replay uses the record.
            let own: BTreeSet<Address> = members.iter().map(|&i| addresses[i]).collect();
            let callees: BTreeSet<Address> = members.iter()
                .flat_map(|&i| edges[i].iter().map(|&j| addresses[j]).chain(st.catalog[i].direct.iter().map(|&(_, a)| a)))
                // One shared deny-list for type / numeric schemes, generic
                // effects and all specialized footprint variants. Omission
                // uses the ordinary ABI-only unknown-call transfer, never a
                // summary inferred from the static view (even for replay).
                .filter(|a| !own.contains(a) && (!numeric_safe || !directory.has_static_only()
                    || directory.component_of_addr(*a).is_none_or(|callee| directory.is_numeric_safe(callee))))
                .collect();
            fn published_for<V>(map: &BTreeMap<Address, Arc<V>>, wanted: &BTreeSet<Address>) -> Vec<(Address, Arc<V>)> {
                wanted.iter().filter_map(|a| Some((*a, Arc::clone(map.get(a)?)))).collect()
            }
            let (schemes, imports, footprint_variants) = {
                let p = schedule::lock(&published);
                (published_for(&p.schemes, &callees), published_for(&p.imports, &callees), published_for(&p.footprints, &callees))
            };
            let schemes: BTreeMap<Address, Scheme> = schemes.into_iter().map(|(a, s)| (a, Scheme::clone(&s))).collect();
            st.imports = imports.into_iter().collect();
            let footprint_variants = footprint_variants.into_iter().collect();
            let resident = reload(&members, addresses, &mut st.catalog, &mut |entry| reloader.load(entry), &peaks, &cache);

            let context = analysis::AttemptContext { schemes: &schemes, footprint_variants: &footprint_variants,
                peaks: &peaks, needed: &needed, numeric_safe };
            let analyze = |st: &mut Attempt<'_>, members: &[usize], resident: Result<&BodyRegion, String>, fallback: bool| {
                analysis.attempt(&context, st, members, resident, fallback)
            };
            // Members retried alone: no attempt reads another's results (each
            // starts from the same immutable callees' summaries), so idle capacity may help.
            let alone = |imports: &effects::ImportedEffects, attempts: &mut [Alone<'_>]| -> Result<Vec<Option<String>>, IntegrityError> {
                let run = |(i, resident, attempt): &mut Alone<'_>| {
                    let one = std::slice::from_ref(i);
                    let body = match resident.take() {
                        Some(body) => Ok(body),
                        None => reload(one, addresses, &mut attempt.catalog, &mut |entry| reloader.load(entry), &peaks, &cache),
                    };
                    let input = match &body {
                        Ok(body) => Ok(body),
                        Err(ReloadError::Unavailable(error)) => Err(error.clone()),
                        Err(ReloadError::Integrity(error)) => return Err(*error),
                    };
                    attempt.imports = imports.clone();
                    let error = analyze(attempt, one, input, true).err();
                    attempt.imports = BTreeMap::new();
                    Ok(error)
                };
                let helpers = if jobs > 1 { permits.enlist(attempts.len().saturating_sub(1)) } else { Vec::new() };
                if helpers.is_empty() {
                    return attempts.iter_mut().map(run).collect();
                }
                let next = AtomicUsize::new(0);
                let slots: Vec<_> = attempts.iter_mut().map(|attempt| Mutex::new((attempt, Ok(None)))).collect();
                // Each helper holds a scheduler permit until its attempts run out, so
                // total active analysis threads never exceed `jobs`.
                let work = || loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    let Some(slot) = slots.get(k) else { break };
                    let mut slot = schedule::lock(slot);
                    let (attempt, error) = &mut *slot;
                    *error = run(attempt);
                };
                std::thread::scope(|scope| {
                    for permit in helpers {
                        // A thread the system refuses drops its permit and leaves its share to the others.
                        if std::thread::Builder::new().spawn_scoped(scope, move || {
                            let _permit = permit;
                            work();
                        }).is_err() {
                            break;
                        }
                    }
                    work();
                });
                slots.into_iter().map(|slot| slot.into_inner().unwrap_or_else(PoisonError::into_inner).1).collect()
            };
            // `Ok(Some(..))`: the joint attempt failed; each member goes alone,
            // from its own body (reloaded when `None`).
            let outcome: Result<Option<Fallback>, String> = match resident {
                // Never send an identity mismatch through the recoverable
                // analysis-error channel, even for an oversized component.
                Err(ReloadError::Integrity(error)) => return Err(error.into()),
                Err(ReloadError::Unavailable(error)) if members.len() > 1 =>
                    Ok(Some((error, members.iter().map(|&i| (i, None)).collect()))),
                Err(ReloadError::Unavailable(error)) => analyze(&mut st, &members, Err(error), false).map(|()| None),
                Ok(mut resident) => match analyze(&mut st, &members, Ok(&resident), false) {
                    Ok(()) => Ok(None),
                    Err(error) if members.len() == 1 => Err(error),
                    Err(error) => Ok(Some((error, members.iter().map(|&i| {
                        let addr = addresses[i];
                        let mut own = BodyRegion::default();
                        own.bodies.insert(addr, resident.bodies.remove(&addr).expect("reloaded body"));
                        (i, Some(own))
                    }).collect()))),
                },
            };
            let mut failed = Vec::new();
            match outcome {
                Ok(Some((error, residents))) => {
                    let mut attempts: Vec<_> = residents.into_iter()
                        .map(|(i, resident)| (i, resident, st.split(i, evaluations.view()))).collect();
                    let errors = alone(&st.imports, &mut attempts)?;
                    // Merged in member order, as one attempt after another would have.
                    for ((i, _, attempt), alone_error) in attempts.into_iter().zip(errors) {
                        st.absorb(attempt);
                        if let Some(alone_error) = alone_error {
                            failed.push((i, format!("SCC analysis: {error}; singleton analysis: {alone_error}")));
                        }
                    }
                    st.profile.scc_fallback_functions += members.len();
                    let note = format!("SCC fallback: the joint analysis of {} mutually recursive functions failed ({error}); \
                        retried alone with calls to other members of the cycle treated as unknown calls", members.len());
                    for &i in &members {
                        if let Some(row) = st.rows.get_mut(&addresses[i]) {
                            row.machine.local_blockers.push(note.clone());
                            row.notes.0.push(note.clone());
                        } else {
                            st.catalog[i].analysis.machine.local_blockers.push(note.clone());
                            st.catalog[i].analysis.notes.0.push(note.clone());
                        }
                        for &j in edges[i].iter().filter(|&&j| component(j) == component_id) {
                            st.scc_uses.entry(addresses[j]).or_default().incomplete = true;
                        }
                    }
                }
                Ok(None) => {}
                Err(error) => failed.extend(members.iter().map(|&i| (i, format!("SCC analysis: {error}")))),
            }
            for (i, error) in failed {
                let item = &mut st.catalog[i];
                item.analysis.failure = Some(error);
                for &(_, target) in &item.direct {
                    st.scc_uses.entry(target).or_default().incomplete = true;
                }
            }
            // Members' effects a non-fallback attempt left with the callees'.
            for a in &own {
                if let Some(effects) = st.imports.remove(a) {
                    st.effect_exports.insert(*a, effects);
                }
            }
        }
        let Attempt { mut catalog, mut rows, exports, effect_exports, footprint_exports, profile, shared, specialization, scc_uses, passed, audited, scc_nodes, scc_lookups, .. } = st;
        let mut results = Vec::with_capacity(members.len());
        for &i in &members {
            let item = &mut catalog[i];
            let row = if let Some(saved) = item.analysis.ready.take() {
                Arc::unwrap_or_clone(saved)
            } else if let Some(error) = item.analysis.failure.take() {
                let boundary = failed_boundary(item);
                item.analysis.fail(error, boundary)
            } else {
                let attempt = rows.remove(&addresses[i]).ok_or("missing member result")?;
                ComponentSummary::success(attempt, item.analysis.authority)?
            };
            results.push(row);
        }
        let analyzed = summary::analyze_component(results.into_boxed_slice(), scc_uses, passed,
            summary::ComponentResources { variant_nodes: scc_nodes, trampoline_lookups: scc_lookups })?;
        let (results, scc_uses, passed, resources) = analyzed.into_parts();
        for (&i, row) in members.iter().zip(results) { catalog[i].analysis.ready = Some(Arc::new(row)); }
        // What this component leaves behind, as a later build replays it.
        let record = fingerprint.is_some().then(|| Box::new(match replayed {
            Some(record) => record.clone(),
            None => {
                SccRecord {
                digest: digests[id].1,
                inputs: digests[id].0.clone(),
                members: members.iter().map(|&i| {
                    let item = &catalog[i];
                    let edges: Vec<_> = item.edges.iter().map(|edge| (edge.site, edge.wire.clone())).collect();
                    reuse::MemberRecord {
                        row: item.analysis.ready.as_deref().expect("analyzed member").clone(),
                        returning_saved: item.returning_saved,
                        edges,
                        code: item.code.clone(),
                        export: None,
                    }
                }).collect(),
                uses: scc_uses.clone(),
                summary_digest: [0;32],
                passed: passed.clone(),
                variant_nodes: resources.variant_nodes,
                trampoline_lookups: resources.trampoline_lookups,
                }
            },
        }));
        for &i in &members {
            // Failed or oversized SCCs may leave artifacts that were never materialized.
            catalog[i].body.as_mut().expect("admitted SCC member").evict();
        }
        catalog.restore(&slots);
        {
            let mut p = schedule::lock(&published);
            for (addr, scheme) in exports {
                p.held += scheme.variant_nodes();
                p.schemes.insert(addr, Arc::new(scheme));
            }
            p.peak = p.peak.max(p.held);
            for (addr, effects) in effect_exports {
                p.imports.insert(addr, effects);
            }
            for (addr, built) in footprint_exports {
                p.footprints.insert(addr, Arc::new(built));
            }
        }
        // A callee's summaries go once its last caller here has finished.
        for &i in &members {
            for &j in &edges[i] {
                if component(j) != component_id && needed[j].fetch_sub(1, Ordering::AcqRel) == 1 {
                    let mut p = schedule::lock(&published);
                    if let Some(scheme) = p.schemes.remove(&addresses[j]) {
                        p.held -= scheme.variant_nodes();
                        p.released += scheme.variant_keys().count();
                    }
                    p.imports.remove(&addresses[j]);
                    p.footprints.remove(&addresses[j]);
                }
            }
        }
        Ok(ComponentOutput {
            record, uses: scc_uses, passed, cached_exports, profile, shared, counts: specialization, audited,
        })
    };
    // Merge in the callee-first order, as one serial pass would have, as soon
    // as every earlier component has merged.
    let mut specialization = specialization::Counts::default();
    let mut audited = Vec::new();
    schedule::run(jobs, component_callees, byte_offsets.as_deref(), &task, &mut |out: ComponentOutput| {
        for (callee, uses) in &out.uses {
            caller_use.entry(*callee).or_default().merge(uses);
        }
        for p in out.passed {
            caller_arguments.entry(p.callee).or_default().entry(p.register).or_default().observe(p.value, p.place);
        }
        if let Some(record) = out.record {
            records.push(*record);
        }
        cached_exports.extend(out.cached_exports);
        shared.include(&out.shared);
        profile.absorb(out.profile);
        specialization.absorb(out.counts);
        audited.extend(out.audited);
    }, load)?;
    let catalog: Vec<JoinedEntry> = slots.into_iter()
        .map(|slot| slot.into_inner().unwrap_or_else(PoisonError::into_inner).map(CatalogEntry::into_join).ok_or_else(|| "a catalog entry was not returned".to_owned()))
        .collect::<Result<_, _>>()?;
    let published = published.into_inner().unwrap_or_else(PoisonError::into_inner);
    let peaks = peaks.into_inner().unwrap_or_else(PoisonError::into_inner);
    let cache = cache.into_inner().unwrap_or_else(PoisonError::into_inner);

    Ok(Output { catalog, published, cached_exports, records, profile, shared, specialization, peaks, cache,
        caller_use, caller_arguments, audited })
}
