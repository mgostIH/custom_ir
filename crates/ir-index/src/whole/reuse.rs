//! Content-addressed reuse of strongly connected components across builds
//! (`--reuse-index`). Separate input digests distinguish local changes from
//! changes to global contracts, shared evidence or callee inputs. A component
//! whose inputs an earlier build recorded can take that
//! build's record in place of its analysis: its rows as it left them, its
//! call edges, its code-pointer facts, and the evidence its call sites gave
//! its callees, replayed where the component falls in the callee-first order.
//! Live type schemes and effects are not recorded: a component analyzed again
//! needs any analyzable callees to publish those summaries again.

pub(crate) mod archive;

use std::collections::BTreeMap;

use ir_analysis::effects::{ExportSummary, Place};
use ir_analysis::value::AbsVal;
use ir_core::{ast::BlockId, provenance::Address};
use serde::{Deserialize, Serialize};

use super::{CallerUse, codeptr::Collected};
use crate::{CallEdge, FunctionSummary};

fn collect_unique_map<K: Ord, V, E: serde::de::Error>(
    pairs: impl IntoIterator<Item = Result<(K, V), E>>,
) -> Result<BTreeMap<K, V>, E> {
    let mut map = BTreeMap::new();
    for pair in pairs {
        let (key, value) = pair?;
        match map.entry(key) {
            std::collections::btree_map::Entry::Vacant(entry) => { entry.insert(value); }
            std::collections::btree_map::Entry::Occupied(_) => return Err(E::custom("duplicate key in persisted map")),
        }
    }
    Ok(map)
}

/// A map as a list of pairs, for keys JSON cannot name.
pub(super) mod pairs {
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use std::collections::BTreeMap;

    pub fn serialize<K: Serialize, V: Serialize, S: Serializer>(map: &BTreeMap<K, V>, s: S) -> Result<S::Ok, S::Error> {
        s.collect_seq(map.iter())
    }

    pub fn deserialize<'de, K: Deserialize<'de> + Ord, V: Deserialize<'de>, D: Deserializer<'de>>(d: D) -> Result<BTreeMap<K, V>, D::Error> {
        super::collect_unique_map(Vec::<(K, V)>::deserialize(d)?.into_iter().map(Ok))
    }
}

/// [`pairs`] one level down.
pub(super) mod nested_pairs {
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use std::collections::BTreeMap;

    pub fn serialize<K: Serialize, J: Serialize, V: Serialize, S: Serializer>(
        map: &BTreeMap<K, BTreeMap<J, V>>, s: S,
    ) -> Result<S::Ok, S::Error> {
        s.collect_seq(map.iter().map(|(key, inner)| (key, inner.iter().collect::<Vec<_>>())))
    }

    pub fn deserialize<'de, K, J, V, D>(d: D) -> Result<BTreeMap<K, BTreeMap<J, V>>, D::Error>
    where K: Deserialize<'de> + Ord, J: Deserialize<'de> + Ord, V: Deserialize<'de>, D: Deserializer<'de> {
        super::collect_unique_map(Vec::<(K, Vec<(J, V)>)>::deserialize(d)?.into_iter().map(|(key, inner)| {
            Ok((key, super::collect_unique_map(inner.into_iter().map(Ok))?))
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug, Deserialize)]
    struct PersistedMaps {
        #[serde(default, with = "pairs")]
        flat: BTreeMap<u16, u16>,
        #[serde(default, with = "nested_pairs")]
        nested: BTreeMap<u16, BTreeMap<u16, u16>>,
    }

    #[test]
    fn rejects_duplicate_keys_at_every_persisted_map_level() {
        let valid: PersistedMaps = serde_json::from_str(r#"{"flat":[[1,2]],"nested":[[1,[[1,2]]],[2,[[1,3]]]]}"#)
            .expect("unique keys within each map");
        assert_eq!(valid.flat[&1], 2);
        assert_eq!(valid.nested[&2][&1], 3);
        for wire in [
            r#"{"flat":[[1,2],[1,3]]}"#,
            r#"{"nested":[[1,[[2,3]]],[1,[[4,5]]]]}"#,
            r#"{"nested":[[1,[[2,3],[2,4]]]]}"#,
        ] {
            let error = serde_json::from_str::<PersistedMaps>(wire).expect_err("duplicate key");
            assert!(error.is_data() && error.to_string().contains("duplicate key"), "{error}");
        }
    }
}

/// One reason per SCC that was not replayed, including cold builds.
/// If several inputs change, prefer contract, declaration, body, evidence,
/// specialization demand, then callee inputs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub struct ReuseMisses {
    pub body_changed: usize,
    pub contract_changed: usize,
    pub declaration_changed: usize,
    /// A linked summary or the reuse key for a local callee's summary changed.
    pub callee_summary_changed: usize,
    pub specialization_demand_changed: usize,
    pub global_evidence_changed: usize,
    /// No matching record, or its replay could not supply everything needed.
    pub unavailable: usize,
}

#[derive(Clone, Copy)]
pub(super) enum Miss {
    Body,
    Contract,
    Declaration,
    CalleeSummary,
    SpecializationDemand,
    GlobalEvidence,
    Unavailable,
}

impl ReuseMisses {
    pub(super) fn record(&mut self, reason: Miss) {
        *match reason {
            Miss::Body => &mut self.body_changed,
            Miss::Contract => &mut self.contract_changed,
            Miss::Declaration => &mut self.declaration_changed,
            Miss::CalleeSummary => &mut self.callee_summary_changed,
            Miss::SpecializationDemand => &mut self.specialization_demand_changed,
            Miss::GlobalEvidence => &mut self.global_evidence_changed,
            Miss::Unavailable => &mut self.unavailable,
        } += 1;
    }

    pub(super) fn absorb(&mut self, other: Self) {
        self.body_changed += other.body_changed;
        self.contract_changed += other.contract_changed;
        self.declaration_changed += other.declaration_changed;
        self.callee_summary_changed += other.callee_summary_changed;
        self.specialization_demand_changed += other.specialization_demand_changed;
        self.global_evidence_changed += other.global_evidence_changed;
        self.unavailable += other.unavailable;
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct InputDigests {
    pub body: String,
    pub contract: String,
    pub declaration: String,
    pub callee: String,
    pub specialization: String,
    pub evidence: String,
}

impl InputDigests {
    pub fn digest(&self) -> String {
        let mut bytes = [0; 6 * 40];
        for (out, digest) in bytes.as_chunks_mut::<40>().0.iter_mut().zip(self.parts()) {
            out.copy_from_slice(digest.as_bytes());
        }
        hex_sha1(&bytes)
    }

    fn parts(&self) -> [&str; 6] {
        [&self.body, &self.contract, &self.declaration, &self.callee, &self.specialization, &self.evidence]
    }

    fn difference(&self, old: &Self) -> Miss {
        if self.contract != old.contract { Miss::Contract }
        else if self.declaration != old.declaration { Miss::Declaration }
        else if self.body != old.body { Miss::Body }
        else if self.evidence != old.evidence { Miss::GlobalEvidence }
        else if self.specialization != old.specialization { Miss::SpecializationDemand }
        else if self.callee != old.callee { Miss::CalleeSummary }
        else { Miss::Unavailable }
    }
}

pub(super) fn saved_mask(abi: &arch_common::Abi<'_>, preserves: impl Fn(ir_core::ast::RegId) -> bool) -> u64 {
    abi.callee_saved.iter().copied().filter(|r| r.0 < 64 && preserves(*r))
        .fold(0, |mask, r| mask | (1 << r.0))
}

/// What one component's analysis left behind (see the module documentation).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SccRecord {
    /// SHA-1 (hex) of everything the component's analysis read.
    pub digest: String,
    pub(super) inputs: InputDigests,
    pub(super) members: Vec<MemberRecord>,
    /// What its members' call sites told each callee, merged.
    #[serde(with = "pairs")]
    pub(super) uses: BTreeMap<Address, CallerUse>,
    /// Register contents at its members' call sites, in the order observed.
    pub(super) passed: Vec<Passed>,
    /// All pre-join results, including the uses shared by the component.
    pub(super) summary_digest: [u8;32],
    /// Type-variant nodes it installed for its callers.
    pub(super) variant_nodes: usize,
    /// Distinct trampoline evaluations its members' code-pointer collection
    /// looked up: what a replay leaves the shared budget to spend elsewhere.
    pub(super) trampoline_lookups: usize,
}

// Partition FunctionSummary exhaustively: adding a field requires choosing
// its phase here. Names and notes travel with the component even when the
// published row supplies all other pre-join evidence.
macro_rules! component_fields {
    (shared: $($field:ident),*; joined: $($joined:ident),*) => {
        impl FunctionSummary {
            fn component_row(&self) -> bool {
                let Self { name: _, diagnostics, unknown_callers, $($field: _,)* $($joined,)* } = self;
                let empty = Self::default();
                *unknown_callers $(&& *$joined == empty.$joined)*
                    && !diagnostics.iter().any(|line| crate::compact::diagnostics::post_join(line))
            }

            fn same_component(&self, published: &Self) -> bool {
                $(self.$field == published.$field)&&*
            }

            pub(super) fn pre_join(&self, name: String, diagnostics: Vec<String>) -> Self {
                Self { name, diagnostics, unknown_callers: true, $($field: self.$field.clone(),)* ..Self::default() }
            }
        }
    };
}

component_fields! {
    shared: entry, blocks, ops, arithmetic_candidate, return_range, call_observations, field_deps,
        field_deps_truncated, field_payload_incomplete, inputs, direct_inputs, direct_inputs_incomplete, outputs,
        preserved, must_write_regs, input_types, output_types, machine_returns, machine_return_sites, call_facts,
        local_unresolved, failure, accesses, param_fields, param_fields_truncated, delegated_accesses, unlisted,
        effects_mode, delegation_truncated, shapes, indirect_analysis_limits, linkage_stub, effects, unknown_causes, unknown_sites, returns, returns_mode,
        unmodeled, unmodeled_here, mxcsr_guard_sites, return_origins, regular_accesses, return_remainders,
        remainder_uses, out_writes, linked_initializers, declared, proved_receipt, linked_library, partial_types,
        data_refs, data_refs_truncated, call_args_truncated;
    joined: direct_globals, transitive_globals, caller_ranges, entry_coverage, entry_witness, fresh_stores,
        receiver_stores, returning_tails, callback_checks, callback_actuals, callback_bindings,
        receiver_scopes, publication_stores, checked_uses, confined_loads, confined_return,
        installed_loads, installed_return, installations, installed_tables, installed_predecessors,
        callback_stores, registry_checks, registry_catalog, calls, indirect_sites, flow_losses,
        method_slots, method_slots_truncated, receiver_stamps, caller_dead, caller_arguments,
        caller_arguments_incomplete, declared_here, declared_callers, proved_receipt_here,
        proved_receipt_callers
}

impl SccRecord {
    pub(super) fn summary_digest(&self) -> [u8;32] {
        #[derive(Serialize)]
        struct Uses<'a>(#[serde(with="pairs")] &'a BTreeMap<Address,CallerUse>);
        // Bind replay to the schema's join semantics. The published indirect
        // sites (including their budgets) are recomputed, never replayed.
        crate::session::sha256::serialized((crate::CURRENT_SCHEMA_VERSION,&self.digest,&self.members,Uses(&self.uses),&self.passed,
            self.variant_nodes,self.trampoline_lookups))
    }

    /// A replayable record has a digest, members in ascending order, and
    /// valid code-pointer locations.
    pub fn validate(&self, abi: &arch_common::Abi<'_>) -> Result<(), String> {
        let lifter = crate::query::abi_lifter(abi).ok_or("unrecognized component register model")?;
        self.validate_with_model(Some((lifter, abi)), false)
    }

    pub(crate) fn validate_with_model(
        &self, model: Option<(&dyn arch_common::Lifter, &arch_common::Abi<'_>)>, conservative: bool,
    ) -> Result<(), String> {
        if !self.inputs.parts().into_iter().all(crate::is_sha1) || self.digest != self.inputs.digest() {
            return Err("a component record's input digests do not match its digest".into());
        }
        if self.members.is_empty() || self.members.windows(2).any(|pair| pair[0].row.entry >= pair[1].row.entry) {
            return Err(format!("component record {} lists no members, or not in order", self.digest));
        }
        if self.members.iter().any(|m| m.row.static_only_reads())
            && (self.members.iter().any(|m| m.export.is_some() || !m.row.static_only_reads())
                || self.passed.iter().any(|p| p.value.is_some() || p.place.is_some())
                || self.uses.values().any(|u| !u.incomplete || !u.observed.is_empty())) {
            return Err("semantic results in static-only executable component".into());
        }
        let mut observed = BTreeMap::new();
        let mut lanes = std::collections::BTreeSet::new();
        for p in &self.passed {
            let (lifter,abi) = model.ok_or("unknown observation register model")?;
            let reg = ir_core::ast::RegId(p.register);
            let member = self.members.binary_search_by_key(&p.caller.into(),|m| m.row.entry).ok()
                .map(|i| &self.members[i]).ok_or("unknown observation caller")?;
            if !lanes.insert((p.caller,p.block,p.register)) || member.row.failure.is_some()
                || !member.row.has_call(p.block.0,p.callee.into(),None)
                || lifter.register(reg).is_none_or(|d| p.value.is_some_and(|v| d.width != v.width()
                    || v.width().bits() <= 64 && crate::RegisterFact::new(p.register,v).and_then(crate::RegisterFact::domain).is_none())) {
                return Err("invalid component observation site or register".into());
            }
            if abi.is_arg_register(reg) {
                observed.entry(member.row.entry).or_insert_with(Vec::new).push(p.observation());
            }
        }
        for code in self.members.iter().filter_map(|member| member.code.as_ref()) {
            code.validate().map_err(|error| format!("component record {}: {error}", self.digest))?;
        }
        for member in &self.members {
            if member.returning_saved != 0 && (member.row.failure.is_some() || member.row.static_only_reads() || model.is_some_and(|(_, abi)|
                member.returning_saved & !saved_mask(abi, |_| true) != 0)) {
                return Err(format!("invalid saved register proof in component {}", self.digest));
            }
            if !member.row.component_row() {
                return Err(format!("post-join fields in component {}", self.digest));
            }
            member.row.validate_types()?;
            member.row.validate_accesses(model)?;
            member.row.validate_values()?;
            member.row.validate_numeric(model)?;
            member.row.validate_static_only(member.edges.iter().map(|(_,edge)| edge))?;
            member.row.validate_dependencies()?;
            if observed.remove(&member.row.entry).unwrap_or_default() != member.row.call_observations {
                return Err("invalid component call-site numeric evidence".into());
            }
            member.row.validate_refs()?;
            member.row.call_facts.validate(&member.row, model, member.edges.iter().map(|(_, edge)| edge), false)?;
            if !member.row.call_facts.computed.is_empty() {
                let blocks = member.code.as_ref().ok_or("computed arguments without call evidence")?.computed_blocks();
                if member.row.call_facts.computed.iter().any(|(b,_)| !blocks.contains(b)) {
                    return Err(format!("computed argument on a non-call block in component {}",self.digest));
                }
            }
            if member.row.failure.is_some() {
                if !member.row.call_facts.is_empty() || !member.row.delegated_accesses.is_empty() {
                    return Err(format!("failed component {} carries call facts or delegations", self.digest));
                }
            } else {
                for (block, edge) in &member.edges {
                    if edge.kind.is_direct() && let Some(block) = block
                        && !member.row.has_call(block.0, edge.target, Some(edge.source)) {
                        return Err(format!("disconnected direct edge in component {}", self.digest));
                    }
                }
            }
            member.row.validate_fields(model)?;
            member.row.validate_input_observations(conservative)?;
            if member.edges.iter().map(|(_, edge)| edge)
                .any(|edge| !edge.validate_args(member.row.failure.is_some(), model))
            {
                return Err(format!("invalid direct call-site arguments in component {}", self.digest));
            }
            if let Some(export) = &member.export {
                if export.flow.is_some() {
                    return Err(format!("post-join export flow in component {}", self.digest));
                }
                export.validate()?;
                if conservative {
                    export.validate_conservative_unmodeled()?;
                }
                // Dispatch windows are checked again after rebuilding the
                // export table; here validate the field's scope and shape.
                export.validate_dispatch_tables(|_, _, _| true)?;
            }
        }
        if self.summary_digest != self.summary_digest() {
            return Err("invalid component summary digest or replay observations".into());
        }
        Ok(())
    }

    pub(crate) fn rows(&self) -> impl Iterator<Item=&FunctionSummary> {
        self.members.iter().map(|m| &m.row)
    }

    /// Members' entries, in the component's order.
    pub fn entries(&self) -> impl Iterator<Item = ir_analysis::Pc> + '_ {
        self.members.iter().map(|member| member.row.entry)
    }

    pub(super) fn compare(&self, inputs: &InputDigests, digest: &str) -> Result<&Self, Miss> {
        if self.digest == digest && self.inputs == *inputs {
            Ok(self)
        } else {
            Err(inputs.difference(&self.inputs))
        }
    }
}

/// One member as the component left it, before callers' evidence joins it.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct MemberRecord {
    pub row: FunctionSummary,
    pub returning_saved: u64,
    pub edges: Vec<(Option<BlockId>, CallEdge)>,
    pub code: Option<Collected>,
    /// What it exports to other images, where the build exported it.
    pub export: Option<ExportSummary>,
}

/// A register's content at a call site: `callee`'s known-caller evidence.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Passed {
    pub caller: Address,
    pub block: BlockId,
    pub callee: Address,
    pub register: u16,
    pub value: Option<AbsVal>,
    pub place: Option<Place>,
}

impl Passed {
    pub(super) fn observation(&self) -> (u32,crate::Pc,u16,Option<crate::RegisterFact>) {
        let value = self.value.filter(|v| *v != AbsVal::top(v.width())).and_then(|v| crate::RegisterFact::new(self.register,v));
        (self.block.0,self.callee.into(),self.register,value)
    }
}

/// The digest of a byte string, as lowercase hex.
pub(super) fn hex_sha1(bytes: &[u8]) -> String {
    arch_common::image_sha1(bytes).iter().map(|byte| format!("{byte:02x}")).collect()
}

