//! Fresh results are a separate, must-preserve lane. No may-alias or
//! conditional heap witness can substitute for a failed certificate.
use super::*;
use crate::whole::{BuildOptions, Products};
use ir_analysis::{codeptr::flow::fresh::{self, ObjectState, Source}, effects::ExportSummary, project::Allocation};
use ir_core::ast::Function;

#[derive(Default)]
pub(in crate::whole) struct Facts {
    sources: BTreeSet<Address>,
    reads: BTreeMap<(Address, At), ObjectState>,
    pub(super) exports: BTreeMap<Address, ObjectState>,
}

impl Transport<'_> {
    /// Rebuild after the SCC solve, including replay. Never retain the L1
    /// bodies of the image, or trust a cached post-join result.
    pub(in crate::whole) fn certify(&mut self, options: BuildOptions<'_>, abi: &Abi<'_>,
        catalog: &[CatalogEntry], components: &[Vec<usize>], indices: &BTreeMap<Address, usize>,
        mut load: impl FnMut(Address) -> Option<Function>) {
        let mut sources = BTreeMap::new();
        for (&entry, &op) in options.declared_allocators.into_iter().flatten() {
            if options.declared.is_some_and(|b| b.contains_key(&entry))
                && matches!(op, Allocation::Allocate { .. } | Allocation::AlignedOut { .. }) {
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
            if !body.blocks.iter().any(|b| b.callee.is_some_and(|callee| sources.contains_key(&callee))) { continue; }
            let Some(left) = budget.checked_sub(item.size.items) else { continue };
            budget = left;
            let Some(f) = load(owner) else { continue };
            let verified = fresh::analyze(owner, &f, body, abi, options.frame_contract, |a| sources.get(&a).copied(), |callee| {
                let item = &catalog[*indices.get(&callee)?];
                let row = &item.wire;
                let body = item.flow.as_ref()?;
                if row.failure.is_some() || row.unmodeled_here || row.effects.host_observer || row.direct_inputs_incomplete
                    || row.effects_mode.is_some() || row.returns_mode.is_some() || row.proved_receipt || row.declared_here
                    || body.exits.is_empty() || body.blocks.len() > 64 { return None; }
                budget = budget.checked_sub(item.size.items)?;
                Some((body, load(callee)?))
            });
            if let Some(summary) = verified.forwarded { sources.insert(owner, Source::Forwarded(summary)); }
            self.facts.reads.extend(verified.reads.into_iter().map(|(at, obj)| ((owner, at), obj)));
            let Some(result) = verified.returned else { continue };
            self.facts.sources.insert(owner);
            sources.insert(owner, Source::Factory(result));
            if result.binding.is_none() && result.stamp.is_some() && options.exports.is_some_and(|set| set.contains(&owner)) {
                self.facts.exports.insert(owner, result);
            }
        }
    }
}

impl Facts {
    pub(super) fn publish(&self, products: &mut Products, abi: &Abi<'_>, checked: impl Fn(u64) -> bool) {
        for (&entry, object) in &self.exports {
            if object.stamp.is_some_and(|s| checked(s.table)) {
                products.exports.entry(entry).or_insert_with(|| ExportSummary::opaque_declared(abi));
            }
        }
    }

    pub(super) fn resolve(&self, world: &World<'_, '_, '_>, query: &Query, work: &mut Work) -> bool {
        let start = query.start;
        let Base::Load(at) = start.value.base else { return false };
        if !query.dispatch { return false; }
        let body = world.bodies[&start.owner].0;
        let Some(&(receiver, access)) = body.reads.get(&at) else { return false };
        let Some(object) = self.reads.get(&(start.owner, at)) else {
            return matches!(receiver.base, Base::Result(block, _) if body.blocks[block.0 as usize].callee
                .is_some_and(|callee| self.sources.contains(&callee)));
        };
        if access.width != world.width || access.endian != Endian::Little || receiver.index.stride != 0 { return true; }
        let Some(stamp) = object.stamp else { return true };
        let mut proof = start.proof;
        proof.include((world.premises)(start.owner));
        proof.include(receiver.conditions.into());
        proof.conditions.stack_frame |= stamp.stack_frame || body.assumes_private_frame;
        proof.conditions.open_call_preservation |= stamp.open_call_preservation;
        proof.conditions.declared_body = true;
        proof.fresh = Some(object.origin);
        if let Some(binding) = object.binding {
            let Some(&linked) = world.links.fresh_stamps.get(&binding) else { return true };
            if stamp.table != linked.stamp.table { return true; }
            proof.conditions.linked_library = true;
            proof.linked = Some(linked);
        } else {
            let owner = Address::from(stamp.writer);
            let Some((writer, _)) = world.bodies.get(&owner) else { return true };
            proof.writer = writer.blocks.iter().enumerate().find_map(|(n, block)| {
                let store = block.stores.iter().find(|store| store.source == Some(stamp.store.into())
                    && store.value.is_some_and(|p| p.base == Base::Static(stamp.table)))?;
                Writer::new(owner, BlockId(n as u32), store)
            });
            if proof.writer.is_none() { return true; }
            proof.installation = true;
        }
        work.tables.insert(stamp.table, proof);
        true
    }
}
