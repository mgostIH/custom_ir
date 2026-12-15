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
    exclusive_receivers: Vec<(Address, BlockId, ir_analysis::codeptr::Conditions)>,
    exclusive_results: Vec<(Address, BlockId, ir_analysis::codeptr::Conditions)>,
    pub(super) exports: BTreeMap<Address, ObjectState>,
}

impl Transport<'_> {
    /// Rebuild after the SCC solve, including replay. Never retain the L1
    /// bodies of the image, or trust a cached post-join result.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::whole) fn certify(&mut self, options: BuildOptions<'_>, abi: &Abi<'_>, joined: &Joined,
        collected: &BTreeMap<Address, Collected>, catalog: &[CatalogEntry], components: &[Vec<usize>], indices: &BTreeMap<Address, usize>,
        mut load: impl FnMut(Address) -> Option<Function>) {
        let mut sources = BTreeMap::new();
        for (&entry, &op) in options.declared_allocators.into_iter().flatten() {
            if op.exclusive() && options.declared.is_some_and(|b| b.contains_key(&entry)) {
                sources.insert(entry, Source::Declared(op));
            }
        }
        if self.imports.into_iter().flatten().any(|(_, (s, _))| s.flow.as_ref().is_some_and(|f| f.fresh.is_some())) {
            for (entry, link) in self.bind(abi).factories {
                if indices.contains_key(&entry) { continue; }
                sources.insert(entry, Source::Factory(link));
            }
        }
        if sources.is_empty() { return; }
        self.facts.sources.extend(sources.keys().copied());
        // Demand flows from open transfers and exported results to possible
        // result producers, in caller-first order. Neither seed requires a
        // backward receiver slice, including for nullable phis.
        let mut demanded = vec![false; catalog.len()];
        for group in components.iter().rev() {
            let [i] = group.as_slice() else { continue };
            let item = &catalog[*i];
            let Some(body) = item.flow.as_ref() else { continue };
            let owner = Address::from(item.wire.entry);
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
            let row = &catalog[i].wire;
            row.failure.is_none() && row.effects_mode.is_none() && !row.proved_receipt && !row.linked_library
                && reg.0 < 64 && catalog[i].returning_saved & (1 << reg.0) != 0
        });
        let mut budget = MAX_IMAGE_WORK;
        for group in components {
            let [i] = group.as_slice() else { continue };
            let item = &catalog[*i];
            let row = &item.wire;
            let owner = Address::from(row.entry);
            let Some(body) = item.flow.as_ref() else { continue };
            if row.failure.is_some() || row.unmodeled_here || row.proved_receipt || row.effects_mode.is_some()
                || row.returns_mode.is_some() || !row.declared || body.blocks.len() > 512
                || item.direct.iter().any(|&(_, callee)| callee == owner) { continue; }
            // A failed factory cannot re-enter through the conditional
            // result walk, including through a forwarding wrapper.
            if body.results.iter().any(|&(_, _, path)| matches!(path.base, Base::Result(b, _) if
                body.blocks[b.0 as usize].callee.is_some_and(|c| self.facts.sources.contains(&c)))) {
                self.facts.sources.insert(owner);
            }
            if !demanded[*i] || !body.blocks.iter().any(|b| b.callee.is_some_and(|callee| sources.contains_key(&callee))) { continue; }
            let Some(left) = budget.checked_sub(item.size.items) else { continue };
            budget = left;
            let Some(f) = load(owner) else { continue };
            let env = fresh::Environment {
                regions: options.memory_regions,
                method: &|table, offset| {
                    let slot = crate::dispatch::slot_index(offset, abi.pointer_width.bits())?;
                    let run = joined.prefixes.get(&table)?;
                    if !run.admitted() { return None; }
                    run.words.get(slot).copied()
                },
                buffer: &|p| indices.get(&p.writer.into()).is_some_and(|&i| catalog[i].wire.binds_publication(p)),
                preservation: &|callee, publications| {
                    catalog[*indices.get(&callee)?].wire.preservation(publications, options.memory_regions, options.frame_contract)
                },
            };
            let verified = fresh::analyze(owner, &f, body, abi, options.frame_contract, &env, |a| sources.get(&a).cloned(), preserves, |callee| {
                let item = &catalog[*indices.get(&callee)?];
                let row = &item.wire;
                let body = item.flow.as_ref()?;
                if row.failure.is_some() || row.unmodeled_here || row.effects.host_observer || row.direct_inputs_incomplete
                    || row.effects_mode.is_some() || row.returns_mode.is_some() || row.proved_receipt || row.declared_here
                    || body.exits.is_empty() || body.blocks.len() > 512 { return None; }
                budget = budget.checked_sub(item.size.items)?;
                Some((body, load(callee)?))
            });
            if let Some(summary) = verified.forwarded { sources.insert(owner, Source::Forwarded(summary)); }
            if !options.immutable_vtables.is_empty() {
                self.facts.exclusive_receivers.extend(verified.exclusive_receivers.into_iter().map(|(id,c)| (owner,id,c)));
                self.facts.exclusive_results.extend(verified.exclusive_results.into_iter().map(|(id,c)| (owner,id,c)));
            }
            self.facts.reads.extend(verified.reads.into_iter().map(|(at, obj)| ((owner, at), obj)));
            let Some(result) = verified.returned else { continue };
            self.facts.sources.insert(owner);
            if result.binding.is_none() && !result.stamps.is_empty() && options.exports.is_some_and(|set| set.contains(&owner))
                && !catalog[*i].wire.static_only_reads() {
                self.facts.exports.insert(owner, result.clone());
            }
            sources.insert(owner, Source::Factory(result));
        }
    }
}

impl Facts {
    /// Capture completed L1 walks before the resolver selects dispatch
    /// candidates. Replays regenerate these directories, never import them.
    pub(in crate::whole) fn record_checks(&self, catalog: &mut [CatalogEntry], indices: &BTreeMap<Address, usize>) {
        for &(owner,id,conditions) in &self.exclusive_receivers {
            if let Some(body) = &mut catalog[indices[&owner]].flow {
                body.blocks[id.0 as usize].exclusive_receiver = Some(conditions);
            }
        }
        for &(owner,id,conditions) in &self.exclusive_results {
            if let Some(body) = &mut catalog[indices[&owner]].flow {
                body.blocks[id.0 as usize].exclusive_result = Some(conditions);
            }
        }
        for (entry, object) in &self.exports {
            if object.origin.fresh_except_escaped_to.is_some() {
                catalog[indices[entry]].wire.confined_return = Some(Box::new(crate::ownership::ConfinedReturn {
                    origin: object.origin.clone(), stamps: object.stamps.iter().map(|&(s, _)| s).collect(),
                }));
            }
        }
        for object in self.reads.values().chain(self.exports.values()) {
            let Some(e) = &object.origin.fresh_except_escaped_to else { continue };
            if object.binding.is_none() {
                for &publication in &e.publications {
                    catalog[indices[&publication.writer.into()]].wire.publication_stores.push(publication);
                }
            }
            for &step in &e.calls {
                let Some(&i) = indices.get(&step.caller.into()) else { continue };
                catalog[i].wire.checked_uses.push(crate::ownership::CheckedUses {
                    step, publications: e.publications[..usize::from(step.regions)].to_vec(),
                    slots: e.slots_preserved.clone(),
                });
            }
        }
        for item in catalog {
            item.wire.publication_stores.sort_unstable();
            item.wire.publication_stores.dedup();
            item.wire.checked_uses.sort_unstable();
            item.wire.checked_uses.dedup();
        }
    }

    pub(super) fn witness(&self, owner: Address, at: At) -> &ObjectState {
        &self.reads[&(owner, at)]
    }

    pub(super) fn certified(&self, owner: Address, at: At) -> bool {
        self.reads.contains_key(&(owner, at))
    }

    pub(super) fn publish(&self, products: &mut Products, abi: &Abi<'_>, checked: impl Fn(u64) -> bool) {
        for (&entry, object) in &self.exports {
            if object.stamps.iter().any(|(s, _)| checked(s.table)) {
                products.exports.entry(entry).or_insert_with(|| ExportSummary::opaque_declared(abi));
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
