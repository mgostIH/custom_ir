//! Diagnose nominations against the already validated derivation. Do not feed
//! a witness into flow analysis, or infer joint events from adjacent samples.
use super::{Completeness, FlowLoss, Index, IndirectRecord, Pc, Row, Status, Trace, Witness, Value, json};
use serde::Serialize;

#[derive(Serialize)]
#[serde(tag = "kind")]
enum Verdict<'a> {
    CorroboratedWithPremise {
        target: Pc,
        // Static membership remains conditional on this root even for a
        // unique indexed owner: an unindexed shared-tail entry may exist.
        requires_entry: Option<Pc>,
        completeness: Completeness,
        premise: ir_index::CodePtrConditions,
        writer: Option<&'a ir_index::FieldWriter>,
    },
    BlockedBy { blocker: Block<'a>, pc: Option<Pc>, coordinate: &'static str },
    StaticConflict { target: Pc, bound: Completeness },
}

#[derive(Serialize)]
#[serde(untagged)]
enum Block<'a> { Recorded(&'a ir_analysis::codeptr::flow::Blocker), Other(&'static str) }

fn frontier(index: &Index, loss: &FlowLoss) -> Option<Pc> {
    if let Some(store) = loss.store { return Some(store); }
    if loss.instruction.is_some() { return None; }
    let block = loss.at_block?;
    let function = index.functions.iter().find(|f| f.entry == loss.owner)?;
    function.call_facts.direct.iter().find(|(b,_,_)| *b == block).and_then(|r| r.2)
        .or_else(|| function.indirect_sites.iter().flatten().find(|s| s.block == Some(block))?.source)
}

pub(super) fn report(index: &Index, trace: &Trace, owner: Pc, site: &IndirectRecord, loss: Option<&FlowLoss>,
    rows: &[Row<'_>]) -> Value {
    let evidence = &site.evidence;
    let at = loss.and_then(|l| frontier(index, l));
    // A site may have many installations of the same target. In that case
    // leave the complete inventory on the site; never select one by order.
    let mut writers = std::collections::BTreeMap::new();
    for writer in &evidence.writers {
        writers.entry(writer.target).and_modify(|unique| *unique = None).or_insert(Some(writer));
    }
    let blocked = |reason| Verdict::BlockedBy { blocker: Block::Other(reason), pc: site.source, coordinate: "site" };
    let diagnose = |row: &Row<'_>| {
        if matches!(row.status, Status::Ambiguous | Status::UnmatchedSite) || row.owner != Some(owner) {
            return blocked("ambiguous_owner_or_context");
        }
        let destination = row.witness.target().and_then(|n| trace.exact(trace.code(n, row.witness.contexts().1)));
        let target = destination.or(row.slot_target);
        if site.completeness == Completeness::Exhaustive && row.root_witnessed && evidence.boot_memory.is_none()
            && let Some(target) = target && !site.targets.contains(&target) {
            return Verdict::StaticConflict { target, bound: site.completeness };
        }
        if site.completeness == Completeness::Open {
            return match loss {
                Some(l) => Verdict::BlockedBy { blocker: Block::Recorded(&l.blocker), pc: at.or(site.source),
                    coordinate: if at.is_some() { "frontier" } else { "site (frontier PC not recorded)" } },
                None => blocked("no_static_derivation"),
            };
        }
        if row.status == Status::Discrepancy { return blocked("static_premise_disagrees_with_observation"); }
        let Some(target) = target else { return blocked("unverified_vptr_load_or_slot"); };
        if !site.targets.contains(&target) {
            return blocked(if site.completeness != Completeness::Exhaustive { "outside_non_exhaustive_inventory" }
                else if !row.root_witnessed { "unwitnessed_owner" } else { "conditional_boot_memory" });
        }
        let writer = writers.get(&target).copied().flatten();
        Verdict::CorroboratedWithPremise { target, requires_entry: (!row.root_witnessed).then_some(owner),
            completeness: site.completeness, premise: evidence.conditions, writer }
    };
    let mut verdicts = Vec::with_capacity(rows.len().max(1));
    for r in rows {
        let mut verdict = json!(diagnose(r));
        verdict["root_witnessed"] = r.root_witnessed.into();
        verdict["site_pc"] = r.source.into();
        if let Some(target) = r.witness.target() { verdict["target_pc"] = target.into(); }
        match r.witness {
            Witness::VptrSample { sample } => verdict["vptr_sample"] = json!(sample),
            Witness::Edge { .. } => verdict["edge"] = json!(r.witness),
            Witness::CallSample { .. } => verdict["call_sample"] = true.into(),
        }
        if !r.reasons.is_empty() { verdict["details"] = json!(r.reasons); }
        verdicts.push(verdict);
    }
    if verdicts.is_empty() { verdicts.push(json!(blocked("no_observation_at_site"))); }
    // One static chain per site. The conditions are those recorded for this
    // derivation, not every assumption enabled in the image contract.
    json!({"provenance":"observed-runtime", "verdicts":verdicts,
        "chain":{"entry":owner,"source":site.source,"origin":site.origin,"reason":site.reason,
            "load_source":evidence.load_source,"slot":evidence.slot,"active_conditions":evidence.conditions,
            "vptr_immutable_post_ctor":evidence.vptr_immutable_post_ctor,"freshness":evidence.fresh,
            "linked_table":evidence.linked_table,"linked_exports":evidence.linked_exports,
            "parameter_table":evidence.parameter_table,"writer_accounting":evidence.writer_accounting,
            "fat_pointer":evidence.fat_pointer,"boot_memory":evidence.boot_memory,"frontier":loss}})
}
