//! Fresh results are a separate, must-preserve lane. No may-alias or
//! conditional heap witness can substitute for a failed certificate.
use super::*;
use crate::whole::{BuildOptions, Products};
use ir_analysis::{codeptr::flow::fresh::{self, ObjectState, Source}, effects::ExportSummary};
use ir_core::ast::Function;

#[derive(Default)]
pub(in crate::whole) struct Facts {
    sources: BTreeSet<Address>,
    reads: BTreeMap<(Address, At), ObjectState>,
    pub(super) exports: BTreeMap<Address, ObjectState>,
    // The failed instruction can be in a helper. Keep the allocation's
    // defining call in its caller separately from that diagnostic location.
    pub(super) rejections: BTreeMap<(Address, BlockId), String>,
}

impl Transport<'_> {
    /// Rebuild after the SCC solve, including replay. Never retain the L1
    /// bodies of the image, or trust a cached post-join result.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::whole) fn certify(&mut self, options: BuildOptions<'_>, abi: &Abi<'_>, joined: &Joined,
        collected: &BTreeMap<Address, Collected>, catalog: &[JoinedEntry], components: &[Vec<usize>], indices: &BTreeMap<Address, usize>,
        mut load: impl FnMut(Address) -> Result<Option<Function>, crate::whole::IntegrityError>,
    ) -> Result<(), crate::whole::IntegrityError> {
        use ir_analysis::project::contracts::Allocation;
        let mut sources = BTreeMap::new();
        self.links = self.bind(abi);
        for (&entry, &op) in options.declared_allocators.into_iter().flatten() {
            if !options.declared.is_some_and(|b| b.contains_key(&entry)) { continue; }
            if op.exclusive() { sources.insert(entry, Source::Declared(op)); }
            if matches!(op, Allocation::Release { .. } | Allocation::Resize { .. }) { self.links.retiring.insert(entry); }
        }
        for (entry, link) in std::mem::take(&mut self.links.factories) {
            if indices.contains_key(&entry) { continue; }
            sources.insert(entry, Source::Factory(link));
        }
        if sources.is_empty() && options.exports.is_none() { return Ok(()); }
        self.facts.sources.extend(sources.keys().copied());
        // Demand flows from open transfers and exported results to possible
        // result producers, in caller-first order. Neither seed requires a
        // backward receiver slice, including for nullable phis.
        let mut demanded = vec![false; catalog.len()];
        for group in components.iter().rev() {
            let [i] = group.as_slice() else { continue };
            let item = &catalog[*i];
            let Some(body) = item.flow.as_ref() else { continue };
            let owner = Address::from(item.analysis.entry);
            // Use the resolver's shapes, provisionally allowing a raw load;
            // the normal slice can also see through a private slot reload.
            let read = joined.records.get(&owner).zip(collected.get(&owner)).is_some_and(|(rows, facts)| rows.iter()
                .filter(|r| admitted(r) && r.completeness == Completeness::Open && r.targets.is_empty() && r.source.is_some())
                .filter_map(|row| site_for(facts, row))
                .any(|site| Query::from_site(owner, body, site, abi.pointer_width, |_| true)
                    .is_some_and(|q| q.dispatch && matches!(q.start.value.base, Base::Load(_)))));
            let result = body.may_return_pointer && !body.exits.is_empty()
                && (demanded[*i] || options.exports.is_some_and(|set| set.contains(&owner)));
            demanded[*i] = read || result;
            if demanded[*i] {
                for &(_, callee) in &item.direct {
                    if let Some(&j) = indices.get(&callee) { demanded[j] = true; }
                }
            }
        }
        let preserves = |callee, reg: RegId| indices.get(&callee).is_some_and(|&i| {
            let row = &catalog[i].analysis;
            row.failure().is_none() && row.local().effects_mode.is_none() && !row.local().proved_receipt && !row.local().linked_library
                && reg.0 < 64 && catalog[i].returning_saved & (1 << reg.0) != 0
        });
        let mut budget = MAX_IMAGE_WORK;
        for group in components {
            let [i] = group.as_slice() else { continue };
            let item = &catalog[*i];
            let row = &item.analysis;
            let owner = Address::from(row.entry);
            let Some(body) = item.flow.as_ref() else { continue };
            let exported = options.exports.is_some_and(|set| set.contains(&owner));
            let reject = |facts: &mut Facts, reason, at: At| {
                let callee = body.blocks[at.block.0 as usize].callee;
                let failure = fresh::Rejection { owner, at, reason, callee };
                facts.rejections.insert((owner, at.block), rejection::describe("fresh", failure, catalog, indices));
            };
            if row.failure().is_some() || row.local().unmodeled_here || row.local().proved_receipt || row.local().effects_mode.is_some()
                || row.transfers().returns_mode.is_some() || !row.machine().declared || body.blocks.len() > 512
                || item.direct.iter().any(|&(_, callee)| callee == owner) {
                if demanded[*i] && (exported || row.machine().declared) && let Some(at) = rejection::candidate(body) {
                    let reason = if row.failure().is_some() { FactoryRejection::AnalysisFailed } else if row.local().unmodeled_here { FactoryRejection::Unmodeled }
                        else if row.local().proved_receipt { FactoryRejection::ProvedReceipt } else if row.local().effects_mode.is_some() || row.transfers().returns_mode.is_some() { FactoryRejection::ModeDependent }
                        else if !row.machine().declared { FactoryRejection::NoSeed } else if body.blocks.len() > 512 { FactoryRejection::Body(FlowRejection::BlocksLimit) } else { FactoryRejection::Recursive };
                    reject(&mut self.facts, reason, at);
                }
                continue;
            }
            // A failed factory cannot re-enter through the conditional
            // result walk, including through a forwarding wrapper.
            if body.results.iter().any(|&(_, _, path)| matches!(path.base, Base::Result(b, _) if
                body.blocks[b.0 as usize].callee.is_some_and(|c| self.facts.sources.contains(&c)))) {
                self.facts.sources.insert(owner);
            }
            if !demanded[*i] { continue; }
            let Some(seed) = body.blocks.iter().position(|b| b.callee.is_some_and(|callee| sources.contains_key(&callee))) else {
                if let Some(at) = rejection::candidate(body) { reject(&mut self.facts, FactoryRejection::NoSeed, at); }
                continue;
            };
            let seed = At::end(BlockId(seed as u32));
            let Some(left) = budget.checked_sub(item.size.items) else { reject(&mut self.facts, FactoryRejection::Budget(BudgetKind::Work), seed); continue };
            budget = left;
            let Some(f) = load(owner)? else { reject(&mut self.facts, FactoryRejection::Body(FlowRejection::NoBody), seed); continue };
            let env = fresh::Environment {
                regions: options.memory_regions,
                method: &|table, offset| {
                    let slot = crate::dispatch::slot_index(offset, abi.pointer_width.bits())?;
                    let run = joined.prefixes.get(&table)?;
                    if !run.admitted() { return None; }
                    run.words.get(slot).copied()
                },
                buffer: &|p| indices.get(&p.writer.into()).is_some_and(|&i| catalog[i].analysis.binds_publication(p)),
                preservation: &|callee, publications| {
                    catalog[*indices.get(&callee)?].analysis.preservation(publications, options.memory_regions, options.frame_contract)
                },
            };
            // The helper walk reports only factory rejections. An integrity
            // error invalidates the entire walk, including any earlier successes.
            let mut integrity = None;
            let verified = fresh::analyze(owner, &f, body, abi, options.frame_contract, &env, |a| sources.get(&a).cloned(), preserves, |callee| {
                let item = &catalog[*indices.get(&callee).ok_or(FactoryRejection::NoExportSummary)?];
                let body = rejection::helper_body(item)?;
                budget = budget.checked_sub(item.size.items).ok_or(FactoryRejection::HelperLoadWork)?;
                if integrity.is_some() { return Err(FactoryRejection::LoadFailed); }
                let f = load(callee).map_err(|error| {
                    integrity = Some(error);
                    FactoryRejection::LoadFailed
                })?.ok_or(FactoryRejection::LoadFailed)?;
                Ok((body, f))
            });
            if let Some(error) = integrity { return Err(error); }
            if let Some(summary) = verified.forwarded { sources.insert(owner, Source::Forwarded(summary)); }
            self.facts.reads.extend(verified.reads.into_iter().map(|(at, obj)| ((owner, at), obj)));
            if verified.forwarded.is_none() && verified.rejected_births.is_empty() && let Some(failure) = verified.rejection {
                self.facts.rejections.insert((owner, failure.at.block), rejection::describe("fresh", failure, catalog, indices));
            }
            for (birth, failure) in verified.rejected_births {
                self.facts.rejections.insert((owner, birth), rejection::describe("fresh", failure, catalog, indices));
            }
            let Some(result) = verified.returned else { continue };
            self.facts.sources.insert(owner);
            if exported {
                let reason = if result.binding.is_some() { Some(FactoryRejection::ImportedBinding) }
                    else if result.stamps.is_empty() { Some(FactoryRejection::NoStamp) }
                    else if row.authority().is_unbound() { Some(FactoryRejection::StaticOnlyReads) }
                    else { None };
                if let Some(reason) = reason {
                    for birth in verified.returned_births { reject(&mut self.facts, reason, At::end(birth)); }
                } else { self.facts.exports.insert(owner, result.clone()); }
            }
            sources.insert(owner, Source::Factory(result));
        }
        Ok(())
    }
}

impl Facts {
    /// Capture completed L1 walks before the resolver selects dispatch
    /// candidates. Replays regenerate these directories, never import them.
    pub(in crate::whole) fn record_checks(&self, catalog: &mut [JoinedEntry], indices: &BTreeMap<Address, usize>) {
        for ((owner, _), detail) in &self.rejections {
            catalog[indices[owner]].analysis.publication_notes().push(format!("factory-reject {detail}"));
        }
        for (entry, object) in &self.exports {
            if object.origin.fresh_except_escaped_to.is_some() {
                catalog[indices[entry]].analysis.joined_mut().confined_return = Some(Box::new(crate::ownership::ConfinedReturn {
                    origin: object.origin.clone(), stamps: object.stamps.iter().map(|&(s, _)| s).collect(),
                }));
            }
        }
        for object in self.reads.values().chain(self.exports.values()) {
            let Some(e) = &object.origin.fresh_except_escaped_to else { continue };
            if object.binding.is_none() {
                for &publication in &e.publications {
                    catalog[indices[&publication.writer.into()]].analysis.joined_mut().publication_stores.push(publication);
                }
            }
            for &step in &e.calls {
                let Some(&i) = indices.get(&step.caller.into()) else { continue };
                catalog[i].analysis.joined_mut().checked_uses.push(crate::ownership::CheckedUses {
                    step, publications: e.publications[..usize::from(step.regions)].to_vec(),
                    slots: e.slots_preserved.clone(),
                });
            }
        }
        for item in catalog {
            item.analysis.joined_mut().publication_stores.sort_unstable();
            item.analysis.joined_mut().publication_stores.dedup();
            item.analysis.joined_mut().checked_uses.sort_unstable();
            item.analysis.joined_mut().checked_uses.dedup();
        }
    }

    pub(super) fn witness(&self, owner: Address, at: At) -> &ObjectState {
        &self.reads[&(owner, at)]
    }

    pub(super) fn certified(&self, owner: Address, at: At) -> bool {
        self.reads.contains_key(&(owner, at))
    }

    pub(super) fn publish(&self, products: &mut Products, abi: &Abi<'_>, checked: impl Fn(u64) -> bool,
        notes: &mut BTreeMap<Address, Vec<String>>) {
        for (&entry, object) in &self.exports {
            // Existing summaries pass through linked prefix validation below.
            if products.exports.contains_key(&entry) { continue; }
            if object.stamps.iter().any(|(s, _)| checked(s.table)) {
                products.exports.insert(entry, ExportSummary::opaque_declared(abi));
            } else if let Some((stamp, _)) = object.stamps.first() {
                notes.entry(entry).or_default().push(format!("factory-reject fresh prefix_unvalidated owner={} pc={}", stamp.writer, stamp.store));
            } else {
                notes.entry(entry).or_default().push(format!("factory-reject fresh no_stamp owner={:#x}", entry.pc));
            }
        }
    }

    pub(super) fn resolve(&self, world: &World<'_, '_, '_>, query: &Query, work: &mut Work) -> bool {
        let start = query.start;
        let Base::Load(at) = start.value.base else { return false };
        if !query.dispatch { return false; }
        let body = world.bodies[&start.owner].0;
        let receiver = body.reads.get(&at).map(|p| p.0);
        let Some(object) = self.reads.get(&(start.owner, at)) else {
            #[cfg(test)]
            if ignoring(Mutant::Freshness) { return false; }
            return matches!(receiver.map(|p| p.base), Some(Base::Result(block, _)) if body.blocks[block.0 as usize].callee
                .is_some_and(|callee| self.sources.contains(&callee)));
        };
        let &[(stamp, installation)] = object.stamps.as_slice() else { return true };
        let mut proof = start.proof;
        proof.include((world.premises)(start.owner));
        proof.include(object.conditions.into());
        proof.conditions.fresh_unaliased = true;
        proof.conditions.declared_body = true;
        proof.fresh = Some(at);
        if let Some(binding) = object.binding {
            let Some(&linked) = world.links.fresh_stamps.get(&(binding, stamp.offset)) else { return true };
            if stamp.table != linked.stamp.table { return true; }
            proof.conditions.linked_library = true;
            proof.linked = Some(linked);
        } else {
            let owner = Address::from(stamp.writer);
            let Some(at) = installation else { return true };
            if !world.bodies.get(&owner).is_some_and(|(_, row)| row.eligible_fresh_writer()) { return true; }
            proof.writer = Some(Writer { owner, at, source: stamp.store.into() });
            proof.installation = true;
        }
        work.tables.insert(stamp.table, proof);
        true
    }
}
