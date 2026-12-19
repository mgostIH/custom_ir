//! Materialize one component and analyze its resident bodies.
use super::*;
use catalog::diagnostic_message;
use ir_analysis::{AnalysisBudget, AnalysisError, discover::DiagnosticKind, module};
use std::ops::{Index, IndexMut};

/// One component's catalog entries, out of the shared slots while it is analyzed.
pub(super) struct Members(Vec<(usize, CatalogEntry)>);

impl Members {
    pub(super) fn take(slots: &[Mutex<Option<CatalogEntry>>], ids: &[usize]) -> Self {
        Self(ids.iter().map(|&i| (i, schedule::lock(&slots[i]).take().expect("a catalog entry is analyzed once"))).collect())
    }

    pub(super) fn restore(self, slots: &[Mutex<Option<CatalogEntry>>]) {
        for (i, item) in self.0 {
            *schedule::lock(&slots[i]) = Some(item);
        }
    }
}

/// What analysis attempts on a component's members change: their catalog
/// entries, the callees' effects they see (plus, outside a fallback, the
/// members' own), and what they give the component.
pub(super) struct Attempt<'e> {
    pub(super) catalog: Members,
    pub(super) imports: effects::ImportedEffects,
    pub(super) exports: BTreeMap<Address, Scheme>,
    pub(super) effect_exports: effects::ImportedEffects,
    pub(super) footprint_exports: Vec<(Address, BTreeMap<Key, Effects>)>,
    pub(super) profile: RunProfile,
    pub(super) shared: Times,
    pub(super) specialization: specialization::Counts,
    pub(super) scc_uses: BTreeMap<Address, CallerUse>,
    pub(super) passed: Vec<Passed>,
    pub(super) audited: Vec<(Address, Effects)>,
    pub(super) scc_nodes: usize,
    pub(super) scc_lookups: usize,
    pub(super) evaluations: ir_analysis::codeptr::Evaluations<'e>,
}

impl<'e> Attempt<'e> {
    pub(super) fn new(catalog: Members, imports: effects::ImportedEffects, evaluations: ir_analysis::codeptr::Evaluations<'e>) -> Self {
        Self {
            catalog, imports, evaluations, exports: BTreeMap::new(), effect_exports: BTreeMap::new(), footprint_exports: Vec::new(),
            profile: RunProfile::default(), shared: Times::default(), specialization: specialization::Counts::default(),
            scc_uses: BTreeMap::new(), passed: Vec::new(), audited: Vec::new(), scc_nodes: 0, scc_lookups: 0,
        }
    }

    /// A fresh attempt on member `i` alone; it takes the member's catalog entry
    /// until [`Self::absorb`] returns it. Its callee effects are filled in only
    /// while it runs (see `alone` in the build).
    pub(super) fn split(&mut self, i: usize, evaluations: ir_analysis::codeptr::Evaluations<'e>) -> Self {
        let at = self.catalog.0.iter().position(|(id, _)| *id == i).expect("a member of the component");
        let entry = self.catalog.0.swap_remove(at);
        Self::new(Members(vec![entry]), BTreeMap::new(), evaluations)
    }

    /// Take back a split attempt's catalog entries and what it gives the component.
    pub(super) fn absorb(&mut self, other: Self) {
        self.catalog.0.extend(other.catalog.0);
        self.catalog.0.sort_unstable_by_key(|(id, _)| *id);
        self.exports.extend(other.exports);
        self.effect_exports.extend(other.effect_exports);
        self.footprint_exports.extend(other.footprint_exports);
        self.profile.absorb(other.profile);
        self.shared.include(&other.shared);
        self.specialization.absorb(other.specialization);
        for (callee, uses) in &other.scc_uses {
            self.scc_uses.entry(*callee).or_default().merge(uses);
        }
        self.passed.extend(other.passed);
        self.audited.extend(other.audited);
        self.scc_nodes += other.scc_nodes;
        self.scc_lookups += other.scc_lookups;
    }
}

impl Index<usize> for Members {
    type Output = CatalogEntry;

    fn index(&self, i: usize) -> &CatalogEntry {
        &self.0.iter().find(|(id, _)| *id == i).expect("a member of the component").1
    }
}

impl IndexMut<usize> for Members {
    fn index_mut(&mut self, i: usize) -> &mut CatalogEntry {
        &mut self.0.iter_mut().find(|(id, _)| *id == i).expect("a member of the component").1
    }
}
pub(super) type Resident = (BTreeMap<Address, Function>, BTreeMap<Address, Provenance>);

pub(super) fn reload(
    members: &[usize],
    addresses: &[Address],
    catalog: &mut impl IndexMut<usize, Output = CatalogEntry>,
    load: &mut impl FnMut(Address) -> Result<Discovery, String>,
    peaks: &Mutex<memory::Tracker>,
    cache: &Mutex<cache::Cache>,
) -> Result<Resident, String> {
    let size = members.iter().fold(0usize, |n, &i| n.saturating_add(catalog[i].size.items));
    if size > MAX_REGION_ITEMS {
        return Err("SCC exceeds resident IR budget".into());
    }
    let mut fs = BTreeMap::new();
    let mut sources = BTreeMap::new();
    for &i in members {
        let entry = addresses[i];
        let start = Instant::now();
        let cached = catalog[i].canonical.take().and_then(|record| cache::Cache::take(cache, record));
        let (phase, artifact) = if let Some(artifact) = cached {
            ("cache_read", Ok(artifact))
        } else {
            schedule::lock(cache).profile.reloads += 1;
            ("reload", reload_uncached(entry, &mut catalog[i], load))
        };
        catalog[i].times.lift += start.elapsed();
        schedule::lock(peaks).sample(phase, Some(entry), members.len());
        let (f, source) = artifact?;
        fs.insert(entry, f);
        if let Some(source) = source {
            sources.insert(entry, source);
        }
    }
    Ok((fs, sources))
}

pub(super) fn reload_uncached(
    entry: Address,
    item: &mut CatalogEntry,
    load: &mut impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Function, Option<Provenance>), String> {
    let mut found = load(entry).map_err(|e| format!("reloading {}: {e}", address(entry)))?;
    let Some(f) = found.functions.remove(&entry) else {
        for d in found.diagnostics.into_iter().filter(|d| d.function == entry && d.kind != DiagnosticKind::MxcsrControlGuard) {
            if d.kind == DiagnosticKind::IndirectAnalysisLimit {
                item.wire.indirect_analysis_limits.push(d.source.into());
                item.wire.indirect_analysis_limits.sort_unstable();
                item.wire.indirect_analysis_limits.dedup();
            }
            item.wire.diagnostics.push(diagnostic_message(d));
        }
        return Err(format!("missing reloaded body at {}", address(entry)));
    };
    if found.static_only_reads != item.static_only_reads
        || found.folded_writes.remove(&entry).unwrap_or_default() != item.folded_writes
        || Footprint::of(&f) != item.size || !direct_calls(&f).eq(item.direct.iter().copied()) {
        return Err(format!("canonical discovery changed at {} between passes", address(entry)));
    }
    Ok((f, found.provenance.remove(&entry)))
}


pub(super) struct Context<'a, 'options, 'image, 'numeric> {
    pub(super) options: BuildOptions<'options>,
    pub(super) guarded: specialization::RegisterContext<'a, 'numeric>,
    pub(super) image: Option<&'a ReadOnlyImage<'image>>,
    pub(super) initial_data: Option<&'a ReadOnlyImage<'image>>,
    pub(super) addresses: &'a [Address],
    pub(super) indices: &'a BTreeMap<Address, usize>,
    pub(super) through: &'a [worklist::TrampolineSites],
    pub(super) demands: &'a [specialization::Demand],
    pub(super) call_sites: &'a worklist::CallSites,
    pub(super) arg_registers: &'a [ir_core::ast::RegId],
    pub(super) bounded_returns: &'a BTreeMap<Address, ir_analysis::frame::LoanReturns>,
    pub(super) known_entry: &'a (dyn Fn(Address) -> bool + Sync),
    pub(super) known_entry_pc: &'a (dyn Fn(u64) -> bool + Sync),
    pub(super) data_address: &'a (dyn Fn(u64) -> bool + Sync),
    pub(super) dead: &'a (dyn Fn(Address, BlockId) -> bool + Sync),
    pub(super) depends_on_declarations: &'a (dyn Fn(Address) -> bool + Sync),
    pub(super) collect_data_refs: bool,
    pub(super) track_sizes: bool,
    pub(super) auditing: bool,
}

pub(super) struct AttemptContext<'a> {
    pub(super) schemes: &'a BTreeMap<Address, Scheme>,
    pub(super) footprint_variants: &'a effects::Variants,
    pub(super) reloader: &'a schedule::Reloader,
    pub(super) peaks: &'a Mutex<memory::Tracker>,
    pub(super) cache: &'a Mutex<cache::Cache>,
    pub(super) needed: &'a [AtomicUsize],
    pub(super) numeric_safe: bool,
}

impl Context<'_, '_, '_, '_> {
    /// A joint attempt, or a retry from one member's own body and the same imports.
    pub(super) fn attempt(&self, context: &AttemptContext<'_>, st: &mut Attempt<'_>, members: &[usize],
        resident: Result<Option<&Resident>, String>, fallback: bool,
    ) -> Result<(), String> {
        let Self { options, guarded, image, initial_data, addresses, indices, through, demands, call_sites,
            arg_registers, bounded_returns, known_entry, known_entry_pc, data_address, dead, depends_on_declarations,
            collect_data_refs, track_sizes, auditing,
        } = *self;
        let AttemptContext { schemes, footprint_variants, reloader, peaks, cache, needed, numeric_safe } = *context;
        let abi = guarded.abi;
        let numeric_image = guarded.image;
        let BuildOptions { frame_contract, private_stack_values, max_region_nodes, declared, proved,
            proved_return_bounds, declared_allocators, delegation, elf_imports, guard_dispatch, leaf_vtables, layout_loader, ..
        } = options;
        let max_region_nodes = max_region_nodes.unwrap_or(MAX_REGION_NODES);
        let is_declared = |entry| declared.is_some_and(|bodies| bodies.contains_key(&entry));
        let is_proved = |entry| !is_declared(entry) && proved.is_some_and(|bodies| bodies.contains_key(&entry));
        let code_value = |value| abi.code_pointer.decode(value).is_some_and(known_entry);
        let Attempt {
            catalog, imports, exports, effect_exports, footprint_exports, profile, shared, specialization,
            scc_uses, passed, audited, scc_nodes, scc_lookups, evaluations,
        } = st;
        let code_facts = ir_analysis::extract::CodeFacts {
            value: &code_value, dead, declared_body: &is_declared, depends_on_declarations,
            return_bounds: proved_return_bounds, bounded_returns: Some(bounded_returns),
        };
        let reloaded;
        let resident = match resident {
            Ok(Some(resident)) => Ok(resident),
            Ok(None) => {
                reloaded = reload(members, addresses, &mut *catalog, &mut |entry| reloader.load(entry), peaks, cache);
                reloaded.as_ref().map_err(String::clone)
            }
            Err(error) => Err(error),
        };
        let wanted = members.iter().filter(|&&i| needed[i].load(Ordering::Relaxed) != 0).map(|&i| addresses[i]).collect();
        let mut attempt_exports = BTreeMap::new();
        let mut analysis_times = AnalysisTimes::default();
        let mut joint = Times::default();
        let mut region_nodes = None;
        let mut type_budget = None;
        let selection_counts = (specialization.used, specialization.fallback, specialization.witnesses.len());
        let result: Result<(), String> = (|| {
            let (fs, sources) = resident?;
            let analyze_types = |footprint_only, times: &mut AnalysisTimes, counts: &mut specialization::Counts, exports: &mut BTreeMap<Address, Scheme>| {
                module::analyze_region(fs, abi, max_region_nodes, sources, numeric_image,
                    module::Region {
                        imports: schemes, wanted: &wanted, exports, times,
                        frame_contract, guard: None, counts, code: Some(&code_facts), footprint_only,
                    })
            };
            let analysis = analyze_types(false, &mut analysis_times, &mut *specialization, &mut attempt_exports);
            let analysis = match analysis {
                // Keep the existing singleton retries for combined node pressure:
                // they can recover complete types for individual SCC members.
                Err(error) if module::region_type_budget(&error)
                    && (members.len() == 1 || !matches!(error, AnalysisError::Budget(AnalysisBudget::TypeConstraintNode))) =>
                {
                    (specialization.used, specialization.fallback, _) = selection_counts;
                    specialization.witnesses.truncate(selection_counts.2);
                    specialization.uses.clear();
                    attempt_exports.clear();
                    analysis_times.partial_regions.clear();
                    analysis_times.widened_regions.clear();
                    analysis_times.reduced_summaries.clear();
                    analysis_times.withheld_summaries.clear();
                    let analysis = analyze_types(true, &mut analysis_times, &mut *specialization, &mut attempt_exports)
                        .map_err(|error| error.to_string())?;
                    analysis_times.partial_regions.extend(fs.keys().copied());
                    type_budget = Some(format!("partial types: {error}; type constraints omitted"));
                    Ok(analysis)
                }
                other => other,
            };
            specialization.uses.clear();
            schedule::lock(peaks).sample("type_region", Some(addresses[members[0]]), members.len());
            let mut analysis = analysis.map_err(|error| error.to_string())?;
            profile.largest_nodes = profile.largest_nodes.max(analysis.constraints.count);
            region_nodes = Some(analysis.constraints.count);
            let start = Instant::now();
            let transfers = effects::Transfers {
                private_stack_values,
                incomplete: members.iter().filter(|&&i| catalog[i].wire.local_unresolved).map(|&i| addresses[i]).collect(),
                register_cfg_complete: members.iter().filter(|&&i| {
                    catalog[i].wire.local_unresolved && !catalog[i].missing_register_paths
                }).map(|&i| addresses[i]).collect(),
                dead: members.iter().flat_map(|&i| {
                    let a = addresses[i];
                    catalog[i].dead.iter().map(move |&b| (a, b))
                }).collect(),
                proved_receipts: members.iter().map(|&i| addresses[i]).filter(|a| is_proved(*a)).collect(),
                allocators: fs.keys().filter(|a| is_declared(**a)).filter_map(|&a| {
                    Some((a, *declared_allocators?.get(&a)?))
                }).collect(),
                trampolines: members.iter().flat_map(|&i| {
                    let a = addresses[i];
                    through[i].iter().map(move |(block, targets)| ((a, *block), targets.clone()))
                }).collect(),
            };
            let records = effects::summarize_region_with_variants(fs, &analysis, abi, &*imports, Some(footprint_variants),
                &transfers, sources, delegation)
                .and_then(|mut region| {
                let mut records = record::summarize(fs, sources, &analysis, &region, abi, numeric_safe)?;
                let effects = &mut region.effects;
                // Finish every fallible step before writing rows or accumulating caller evidence.
                if !fs.keys().eq(records.keys()) {
                    return Err("summary extraction did not cover the resident region".into());
                }
                for site in region.range_uses.into_iter().take(effects::MAX_RANGE_USES - profile.range_effect_uses.len()) {
                    let source = sources.get(&site.caller).and_then(|p| p.get(&ir_core::provenance::Site::Term(site.block)))
                        .and_then(|bundle| bundle.last()).map(|inst| inst.address.into());
                    profile.range_effect_uses.push(RangeEffectWitness {
                        caller: site.caller.into(), callee: site.callee.into(), source, block: site.block.0,
                        arg: site.key.reg.0, width: site.key.width.bits(), unsigned: site.key.bounds(),
                        bounded_read: site.bounded_read, bounded_write: site.bounded_write,
                    });
                }
                for &i in members {
                    let a = addresses[i];
                    let start = Instant::now();
                    let reads = if numeric_safe {
                        record::continuation_reads(&fs[&a], a, &analysis, abi,
                            |target| effects.get(&target).or_else(|| imports.get(&target).map(Arc::as_ref)))
                    } else { BTreeMap::new() };
                    let item = &mut catalog[i];
                    let ranges = &analysis.ranges[&a];
                    let effect = &effects[&a];
                    if track_sizes && numeric_safe {
                        item.returning_saved = reuse::saved_mask(abi, |r| effect.preserves(r));
                    }
                    let unobserved = !effect.linked && !item.direct.is_empty() && record::holds_unmodeled(&fs[&a]);
                    let mut observations = Vec::new();
                    for &(block, callee) in &item.direct {
                        let uses = scc_uses.entry(callee).or_default();
                        // Evidence resting on another image's summary has no
                        // premise the callee's row can state: it is withheld.
                        if effect.linked && numeric_safe {
                            uses.incomplete = true;
                            continue;
                        }
                        uses.known = true;
                        uses.unobserved |= unobserved;
                        uses.declared |= effect.declared;
                        uses.proved_receipt |= effect.proved_receipt;
                        if let Some(reads) = reads.get(&block) {
                            uses.observed.extend(reads);
                        } else {
                            uses.incomplete = true;
                        }
                        // What this reachable site holds in the registers its callee may read.
                        if ranges.reachable(block) && let Some(call) = analysis.calls.get(&(a, block)) {
                            let places = region.arguments.get(&(a, block)).map_or(&[][..], Vec::as_slice);
                            for &reg in call.signature.inputs.keys() {
                                // Count a static-only caller as unknown, not absent:
                                // dropping it would narrow the remaining sites' join.
                                let (value, place) = if numeric_safe {
                                    (ranges.register(block,reg), places.iter().find(|(at, _)| *at == reg).map(|&(_, place)| place))
                                } else { (None, None) };
                                let p = Passed { caller:a, block, callee, register:reg.0, value, place };
                                if abi.is_arg_register(reg) { observations.push(p.observation()); }
                                passed.push(p);
                            }
                        }
                    }
                    for edge in item.edges.iter_mut().filter(|_| numeric_safe) {
                        if edge.wire.kind.is_direct()
                            && let Some(block) = edge.site.filter(|&b| ranges.reachable(b))
                        {
                            let places = region.arguments.get(&(a, block)).map_or(&[][..], Vec::as_slice);
                            let frame = analysis.frames[&a].call_stack_arguments(block);
                            edge.wire.args = record::call_site_args(ranges, block, places, frame, arg_registers, abi);
                        }
                        if edge.wire.kind.is_call()
                            && let Some(regs) = edge.site.and_then(|b| reads.get(&b)) {
                            edge.wire.reads = Some(regs.clone());
                        }
                    }
                    let mut summary = records.remove(&a).expect("checked coverage");
                    summary.call_facts = std::mem::take(&mut item.wire.call_facts);
                    summary.call_facts.direct = item.direct.iter().map(|&(b,target)| {
                        let target = Pc::from(target);
                        (b.0, target, call_sites.get(&(summary.entry,b.0,target)).copied().flatten())
                    }).collect();
                    // Site facts survive the SCC cache before the whole-image
                    // join supplies targets. Never propagate these into caller joins.
                    if numeric_safe && !effect.linked && !is_declared(a) && !is_proved(a) {
                        for (i, body) in fs[&a].blocks.iter().enumerate() {
                            if !matches!(body.term, Term::Call { .. }) { continue; }
                            let block = BlockId(i as u32);
                            if !ranges.reachable(block) || destination(&body.term).is_some()
                                && !item.code_discovery.folded_call(block) { continue; }
                            let args: Vec<_> = arg_registers.iter().filter_map(|&reg| {
                                let value = ranges.register(block, reg)?;
                                let (lo, hi) = value.unsigned()?;
                                (lo == hi && value.width().bits() <= 64).then_some((reg.0, lo))
                            }).take(crate::MAX_CALL_SITE_ARGS).collect();
                            if !args.is_empty() { summary.call_facts.computed.push((block.0, args)); }
                        }
                    }
                    if collect_data_refs && !is_declared(a) && !is_proved(a) {
                        let mut accessed: Vec<_> = summary.accesses.iter()
                            .filter_map(|access| Some((access.direct_addr()?, access.source))).collect();
                        accessed.sort_unstable();
                        let additional = |addr, pc| data_address(addr) && accessed.binary_search(&(addr, pc)).is_err();
                        (summary.data_refs, summary.data_refs_truncated) = record::data_refs(
                            &fs[&a], sources.get(&a), ranges, &additional,
                        );
                    }
                    for d in &mut summary.delegated_accesses {
                        d.access.source = call_sites.get(&(summary.entry, d.block, d.callee)).copied().flatten();
                        let mut owner = d.callee;
                        for (target, block, pc) in &mut d.tail {
                            *pc = call_sites.get(&(owner, *block, *target)).copied().flatten();
                            owner = *target;
                        }
                    }
                    summary.name = std::mem::take(&mut item.wire.name);
                    summary.unknown_callers = true; // No closed-world claim for ROM entry targets.
                    summary.local_unresolved = item.wire.local_unresolved;
                    summary.call_observations = observations;
                    if item.wire.opaque_static_calls() {
                        // Structural edges survive pruning and body replacement. The
                        // published row must describe the boundary even when the solver
                        // never reached the call and produced no open-call effect.
                        summary.effects.unknown_call = true;
                        summary.effects.unknown_read = true;
                        summary.effects.unknown_write = true;
                        summary.effects.host_observer = true;
                        summary.out_writes.clear();
                    }
                    if numeric_safe {
                        summary.return_range = crate::ReturnRange::project(&summary, abi);
                    } else {
                        summary.returns.clear();
                        summary.returns_mode = None;
                        summary.return_origins.clear();
                        summary.return_remainders.clear();
                        summary.remainder_uses.clear();
                        summary.must_write_regs.clear();
                        summary.preserved.clear();
                    }
                    summary.diagnostics.append(&mut item.wire.diagnostics);
                    summary.indirect_analysis_limits.append(&mut item.wire.indirect_analysis_limits);
                    summary.indirect_analysis_limits.sort_unstable();
                    summary.indirect_analysis_limits.dedup();
                    summary.linkage_stub = item.wire.linkage_stub;
                    item.wire = summary;
                    let preserves_entry_vptr = |block| {
                        let Some(&target) = analysis.calls.get(&(a, block)).and_then(|call| call.target.as_ref()) else { return false };
                        let Some(callee) = effects.get(&target).or_else(|| imports.get(&target).map(Arc::as_ref)) else { return false };
                        // An admitted trampoline footprint may describe its targets, not
                        // the trampoline's own register-computed body.
                        if transfers.trampolines.contains_key(&(a, block)) { return false; }
                        let args = region.arguments.get(&(a, block)).map_or(&[][..], Vec::as_slice);
                        let modeled = (fs.contains_key(&target) || schemes.contains_key(&target))
                            && !analysis.unmodeled_calls.contains(&(a, block));
                        codeptr::call_preserves_entry_vptr(callee, modeled, args, &analysis.frames[&a], abi)
                    };
                    let shared = codeptr::Shared { abi, image, initial_data, entry: known_entry, entry_pc: known_entry_pc,
                        bindings: ir_analysis::codeptr::ImageBindings { elf_imports: elf_imports.filter(|_| !numeric_safe),
                            folded_writes: Some(&item.folded_writes), guard_dispatch },
                        trampolines: &*evaluations, dispatch: leaf_vtables.is_some() || layout_loader.is_some(),
                        preserves_entry_vptr: &preserves_entry_vptr };
                    evaluations.watch();
                    item.code = Some(codeptr::collect(a, &fs[&a], &analysis, sources, &shared,
                        std::mem::take(&mut item.code_discovery), &effect.dispatch_loads));
                    *scc_lookups = scc_lookups.saturating_add(evaluations.watched());
                    item.times.aggregation += start.elapsed();
                }
                if auditing {
                    audited.extend(effects.iter().map(|(a, summary)| (*a, summary.clone())));
                }
                // Footprint refinement needs this attempt's own generic effects.
                // Give it a scratch map with only those and the callees'.
                let mut scratch = fallback.then(|| std::mem::take(&mut *imports));
                let visible = scratch.as_mut().unwrap_or(&mut *imports);
                for a in &wanted {
                    let mut import = effects.remove(a).expect("effect coverage").for_import();
                    // Export loss blocks consumers, not the resident body's own effects.
                    catalog[indices[a]].wire.unknown_causes = import.unknown_causes;
                    // What a caller takes from here it takes from the declared body.
                    import.declared |= is_declared(*a);
                    visible.insert(*a, Arc::new(import));
                }
                Ok(scratch)
            });
            joint.aggregation += start.elapsed().saturating_sub(
                members.iter().map(|&i| catalog[i].times.aggregation).sum::<Duration>());
            let scratch = records?;
            let visible = scratch.as_ref().unwrap_or(&*imports);
            let frames = std::mem::take(&mut analysis.frames);
            drop(analysis);
            let empty_sources = Provenance::new();
            for &i in members {
                let addr = addresses[i];
                if let Some(export) = attempt_exports.get_mut(&addr) {
                    // `build` keeps one function's variants within `MAX_HELD_NODES`.
                    let installed = specialization::build(specialization::Build {
                        addr, function: &fs[&addr], source: sources.get(&addr).unwrap_or(&empty_sources),
                        context: guarded, frame: &frames[&addr], private_stack_values,
                        demand: &demands[i], imports: schemes, code: Some(&code_facts),
                    }, export, &mut analysis_times, &mut *specialization);
                    specialization.uses.clear();
                    *scc_nodes += installed.iter().map(|&(_, nodes)| nodes).sum::<usize>();
                }
                // Effect variants live exactly as long as their generic summary
                // and take no part in the type variants' resident bound.
                if let Some(export) = attempt_exports.get(&addr) && visible.contains_key(&addr) {
                    let against = specialization::Footprints { imports: visible, variants: footprint_variants, limits: delegation };
                    let built = specialization::footprints(specialization::Build {
                        addr, function: &fs[&addr], source: sources.get(&addr).unwrap_or(&empty_sources),
                        context: guarded, frame: &frames[&addr], private_stack_values,
                        demand: &demands[i], imports: schemes, code: Some(&code_facts),
                    }, export, against, &mut analysis_times);
                    if !built.is_empty() {
                        profile.specialization_footprints += built.len();
                        profile.specialization_range_footprints += built.keys().filter(|key| key.is_range()).count();
                        footprint_exports.push((addr, built));
                    }
                }
            }
            if let Some(mut scratch) = scratch {
                for a in &wanted {
                    effect_exports.insert(*a, scratch.remove(a).expect("effect export"));
                }
                *imports = scratch;
            }
            Ok(())
        })();
        schedule::lock(peaks).sample("record_region", Some(addresses[members[0]]), members.len());
        joint.abstract_analysis = analysis_times.shared.abstract_analysis;
        joint.retypd = analysis_times.shared.retypd;
        profile.kernel_solve_us += us(analysis_times.kernel_solve);
        profile.exact_region_attempts += analysis_times.attempts.exact_regions;
        profile.widened_region_retries += analysis_times.attempts.widened_retries;
        profile.successful_omission_recoveries += analysis_times.attempts.omission_recoveries;
        profile.inherited_widening_without_retry += analysis_times.attempts.inherited_widening_without_retry;
        let phases = &analysis_times.phases;
        profile.rule_setup_us += us(phases.rule_setup);
        profile.variance_closure_us += us(phases.variance_closure);
        profile.affine_projection_us += us(phases.affine_projection);
        profile.sketch_record_us += us(phases.sketch_record);
        profile.scalar_evidence_us += us(phases.scalar_evidence);
        profile.scheme_projection_us += us(analysis_times.scheme_projection);
        for &i in members {
            catalog[i].materialized_nodes = region_nodes;
        }
        if let [only] = members {
            catalog[*only].times.include(&joint);
        } else {
            profile.shared_components.push(ComponentProfile {
                members: members.iter().map(|&i| addresses[i].into()).collect(),
                shared_abstract_us: us(joint.abstract_analysis),
                shared_retypd_us: us(joint.retypd),
                shared_aggregation_us: us(joint.aggregation),
            });
            shared.include(&joint);
        }
        for (&addr, times) in &analysis_times.functions {
            let item = &mut catalog[indices[&addr]];
            item.times.abstract_analysis += times.abstract_analysis;
            item.times.retypd += times.retypd;
        }
        if result.is_ok() {
            publish_type_diagnostics(&analysis_times, profile, |addr, partial, note| {
                let row = &mut catalog[indices[&addr]].wire;
                row.diagnostics.push(if partial { type_budget.as_deref().unwrap_or(note) } else { note }.into());
                row.partial_types |= partial;
            });
            if fallback {
                exports.extend(attempt_exports);
            } else {
                *exports = attempt_exports;
            }
        } else {
            (specialization.used, specialization.fallback, _) = selection_counts;
            specialization.witnesses.truncate(selection_counts.2);
            specialization.uses.clear();
        }
        result

    }
}

pub(super) fn publish_type_diagnostics(times: &AnalysisTimes, profile: &mut RunProfile, mut emit: impl FnMut(Address, bool, &str)) {
    let notes = crate::compact::diagnostics::NOTES;
    for (list, count, partial, note) in [
        (&times.reduced_summaries, &mut profile.reduced_summaries, false, notes[2]),
        (&times.withheld_summaries, &mut profile.withheld_summaries, false, notes[3]),
        (&times.partial_regions, &mut profile.partial_regions, true, notes[1]),
        (&times.widened_regions, &mut profile.widened_regions, true, notes[0]),
    ] {
        for &addr in list.iter().collect::<BTreeSet<_>>() {
            *count += 1;
            emit(addr, partial, note);
        }
    }
}
