//! Diagnose nominations against the already validated derivation. Do not feed
//! a witness into flow analysis, or infer joint events from adjacent samples.
use super::{
    Completeness, FlowLoss, Index, IndirectRecord, Pc, Row, Status, Trace, Value, Witness, json,
};
use super::{Nomination, Vptr};
use serde::Serialize;

#[derive(Serialize)]
#[serde(tag = "kind")]
pub enum Verdict<'a> {
    CorroboratedWithPremise {
        target: Pc,
        // Static membership remains conditional on this root even for a
        // unique indexed owner: an unindexed shared-tail entry may exist.
        requires_entry: Option<Pc>,
        completeness: Completeness,
        premise: crate::CodePtrConditions,
        #[serde(skip_serializing_if = "Option::is_none")]
        boot_memory: Option<crate::BootMemory>,
        writer: Option<&'a crate::FieldWriter>,
    },
    BlockedBy {
        blocker: Block<'a>,
        pc: Option<Pc>,
        coordinate: &'static str,
    },
    StaticConflict {
        target: Option<Pc>,
        bound: Completeness,
    },
}

#[derive(Serialize)]
#[serde(untagged)]
pub enum Block<'a> {
    Recorded(&'a ir_analysis::codeptr::flow::Blocker),
    Other(&'static str),
}

fn frontier(index: &Index, loss: &FlowLoss) -> Option<Pc> {
    if let Some(store) = loss.store {
        return Some(store);
    }
    if loss.instruction.is_some() {
        return None;
    }
    let block = loss.at_block?;
    let function = index.functions.iter().find(|f| f.entry == loss.owner)?;
    function
        .call_facts()
        .direct
        .iter()
        .find(|(b, _, _)| *b == block)
        .and_then(|r| r.2)
        .or_else(|| {
            function
                .joined()
                .indirect_sites
                .iter()
                .flatten()
                .find(|s| s.block == Some(block))?
                .source
        })
}

pub(super) fn diagnose<'a>(
    index: &Index,
    trace: &Trace,
    owner: Pc,
    site: &'a IndirectRecord,
    loss: Option<&'a FlowLoss>,
    rows: &[Row<'_>],
) -> Vec<Verdict<'a>> {
    let evidence = &site.evidence;
    let at = loss.and_then(|l| frontier(index, l));
    // A site may have many installations of the same target. In that case
    // leave the complete inventory on the site; never select one by order.
    let mut writers = std::collections::BTreeMap::new();
    if evidence.full_writer_inventory()
        && !evidence.writers.is_empty()
        && let Some(slot) = evidence.slot
        && let Some(offset) = slot.vptr
    {
        for writer in &evidence.writers {
            let Some(table) = writer.base.checked_sub_signed(slot.offset) else {
                continue;
            };
            let exact = writer.stride == 0 && writer.count == Some(1) && writer.parameter.is_none();
            writers
                .entry((writer.target, table))
                .and_modify(|unique| *unique = None)
                .or_insert(exact.then_some(writer));
        }
        // A displayed store may have been joined by target or by shape.
        // Only a certificate for this installation binds it to the load.
        let mut owners: std::collections::BTreeMap<_, _> = writers
            .values()
            .flatten()
            .map(|w| (w.function, None))
            .collect();
        for f in &index.functions {
            if let Some(owner) = owners.get_mut(&f.entry) {
                *owner = Some(f);
            }
        }
        writers.retain(|&(_, table), w| {
            let Some(w) = *w else { return false };
            let Some(f) = owners[&w.function] else {
                return false;
            };
            f.joined().receiver_stamps.iter().any(|s| {
                !s.returned
                    && s.offset == offset
                    && s.table == table
                    && s.writer == w.function
                    && Some(s.store) == w.source
            }) || f.joined().fresh_stores.iter().any(|s| {
                s.receiver_offset == offset
                    && s.table == table
                    && Some(s.source) == w.source
                    && s.block == w.block
                    && s.instruction == w.instruction
            }) || evidence.installed.is_some()
                && f.joined().installations.iter().any(|s| {
                    s.stamp.offset == offset
                        && s.stamp.table == table
                        && Some(s.stamp.store) == w.source
                        && s.block == w.block
                        && s.instruction == w.instruction
                })
        });
    }
    let blocked = |reason| Verdict::BlockedBy {
        blocker: Block::Other(reason),
        pc: site.source,
        coordinate: "site",
    };
    let diagnose = |row: &Row<'_>| {
        if matches!(row.status, Status::Ambiguous | Status::UnmatchedSite)
            || row.owner != Some(owner)
        {
            return blocked("ambiguous_owner_or_context");
        }
        let destination = row
            .witness
            .target()
            .and_then(|n| trace.exact(trace.code(n, row.witness.contexts().1)));
        let target = destination.or(row.slot_target.filter(|_| row.witness.target().is_none()));
        if row.nomination == Nomination::LinkedWindow {
            return blocked("unbound_linked_image_placement");
        }
        if site.completeness == Completeness::Exhaustive
            && row.root_witnessed
            && evidence.boot_memory.is_none()
            && row.nomination == Nomination::Disjoint
        {
            return Verdict::StaticConflict {
                target,
                bound: site.completeness,
            };
        }
        if site.completeness == Completeness::Open {
            return match loss {
                Some(l) => Verdict::BlockedBy {
                    blocker: Block::Recorded(&l.blocker),
                    pc: at.or(site.source),
                    coordinate: if at.is_some() {
                        "frontier"
                    } else {
                        "site (frontier PC not recorded)"
                    },
                },
                None => blocked("no_static_derivation"),
            };
        }
        if row.status == Status::Discrepancy {
            return blocked("static_premise_disagrees_with_observation");
        }
        let Some(target) = target else {
            return blocked("unverified_vptr_load_or_slot");
        };
        if row.nomination == Nomination::Disjoint {
            return blocked(if site.completeness != Completeness::Exhaustive {
                "outside_non_exhaustive_inventory"
            } else if !row.root_witnessed {
                "unwitnessed_owner"
            } else {
                "conditional_boot_memory"
            });
        }
        if row.nomination != Nomination::Supported {
            return blocked("no_independent_static_derivation");
        }
        let writer = match row.witness.pointer() {
            Some((Vptr::Module(table), Some(offset), true))
                if row.slot_target == Some(target)
                    && evidence.slot.is_some_and(|slot| slot.vptr == Some(offset)) =>
            {
                writers.get(&(target, table)).copied().flatten()
            }
            _ => None,
        };
        Verdict::CorroboratedWithPremise {
            target,
            requires_entry: (!row.root_witnessed).then_some(owner),
            completeness: site.completeness,
            premise: evidence.conditions,
            boot_memory: evidence.boot_memory,
            writer,
        }
    };

    if rows.is_empty() {
        vec![blocked("no_observation_at_site")]
    } else {
        rows.iter().map(diagnose).collect()
    }
}

pub(super) fn projection(result: &super::SiteAudit<'_>) -> Value {
    let (index, site, owner, loss, rows) = (
        result.index,
        result.site,
        result.owner,
        result.loss,
        &result.witnesses,
    );
    let evidence = &site.evidence;
    let mut verdicts = Vec::with_capacity(result.verdicts.len());
    for (r, diagnosis) in rows.iter().zip(&result.verdicts) {
        let mut verdict = json!(diagnosis);
        verdict["root_witnessed"] = r.root_witnessed.into();
        verdict["site_pc"] = r.source.into();
        if let Some(target) = r.witness.target() {
            verdict["target_pc"] = target.into();
        }
        match r.witness {
            Witness::VptrSample { sample } => verdict["vptr_sample"] = json!(sample),
            Witness::Edge { .. } => verdict["edge"] = json!(r.witness),
            Witness::CallSample { .. } => verdict["call_sample"] = true.into(),
        }
        if !r.reasons.is_empty() {
            verdict["details"] = json!(r.reasons);
        }
        verdicts.push(verdict);
    }

    if rows.is_empty() {
        verdicts.push(json!(result.verdicts[0]));
    }
    // One static chain per site. The conditions are those recorded for this
    // derivation, not every assumption enabled in the image contract.
    json!({"provenance":"observed-runtime", "verdicts":verdicts,
        "chain":{"entry":owner,"source":site.source,"origin":site.origin,"reason":site.reason,
            "load_source":evidence.load_source,"slot":evidence.slot,"active_conditions":evidence.conditions,
            "freshness":evidence.fresh,
            "installed_load":evidence.installed,
            "installed_return":evidence.installed.as_ref().and_then(|load|load.producer(index)),
            "stability_premise":evidence.conditions.observed_vptr_stability.then_some(crate::InstalledLoad::PREMISE),
            "captured_premise":evidence.installed.as_deref().filter(|l| l.is_captured()).map(|_| crate::InstalledLoad::CAPTURED_PREMISE),
            "linked_table":evidence.linked_table,"linked_exports":evidence.linked_exports,
            "parameter_table":evidence.parameter_table,"writer_accounting":evidence.writer_accounting,
            "fat_pointer":evidence.fat_pointer,"boot_memory":evidence.boot_memory,"frontier":loss}})
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{EdgeKind, Header, PublishedSummary, SemanticContract, SiteKind, SiteOrigin};

    fn fixture() -> Index {
        let owner = Pc(1, 0x100);
        let target = Pc(1, 0x200);
        let site = IndirectRecord {
            source: Some(owner),
            block: Some(0),
            kind: SiteKind::ComputedCall,
            origin: SiteOrigin::TableRun,
            completeness: Completeness::Corroborated,
            location: None,
            targets: vec![target],
            reason: None,
            evidence: Default::default(),
        };
        let edge = crate::CallEdge {
            source: owner,
            target,
            kind: EdgeKind::TraceCall,
            reads: None,
            location: None,
            args: vec![],
        };
        Index {
            header: Header {
                semantic_contract: SemanticContract::new(
                    &"a".repeat(40),
                    "gba",
                    "",
                    Default::default(),
                ),
                ..Default::default()
            },
            functions: vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = owner;
                fixture.edit_joined().calls = vec![edge];
                fixture.edit_joined().indirect_sites = Some(vec![site]);
                fixture
            }],
            ..Default::default()
        }
    }

    fn verdict(index: &Index, record: Value) -> Value {
        let c = &index.header.semantic_contract;
        let doc = json!({"trace_version":2,"image_sha1":c.sha1,"module_base":0,"records":[record]});
        let trace = Trace::parse(&doc.to_string(), &c.sha1, 0)
            .expect("trace")
            .bind_isa(&c.isa)
            .expect("isa");
        let f = &index.functions[0];
        let site = &f.joined().indirect_sites.as_ref().expect("site")[0];

        let report = super::super::explain(index, &trace, f.entry, site).expect("compare");
        projection(&report)["verdicts"][0].take()
    }

    #[test]
    fn trace_candidate_needs_an_independent_target_specific_derivation() {
        let mut index = fixture();
        let edge = json!({"kind":"edge","src_rva":256,"src_context":1,"dst_rva":512,"dst_context":1,
            "edge_kind":"indirect_call","count":1});
        let mut support = index.functions[0].joined().calls[0].clone();
        support.kind = EdgeKind::StaticCall;
        support.target = Pc(1, 0x204);
        index.functions[0].edit_joined().calls.push(support);
        assert_eq!(
            verdict(&index, edge.clone())["blocker"],
            "no_independent_static_derivation"
        );
        index.functions[0].edit_joined().calls[1].target = Pc(1, 0x200);
        assert_eq!(verdict(&index, edge)["kind"], "CorroboratedWithPremise");
    }

    #[test]
    fn residual_closure_excludes_without_confirming_a_trace_guard() {
        let mut index = fixture();
        index.functions[0].edit_joined().calls[0].kind = EdgeKind::TraceBranch;
        let site = &mut index.functions[0]
            .edit_joined()
            .indirect_sites
            .as_mut()
            .expect("site")[0];
        site.kind = SiteKind::IndirectJump;
        site.completeness = Completeness::Exhaustive;
        for (dst, kind) in [(512, "BlockedBy"), (516, "StaticConflict")] {
            let v = verdict(
                &index,
                json!({"kind":"edge","src_rva":256,"src_context":1,"dst_rva":dst,
                "dst_context":1,"edge_kind":"indirect_jump","count":1}),
            );
            assert_eq!(v["kind"], kind, "{v}");
        }
    }

    #[test]
    fn shared_source_edges_do_not_cross_transfer_kind_or_block() {
        let mut index = fixture();
        let edge = json!({"kind":"edge","src_rva":256,"src_context":1,"dst_rva":512,"dst_context":1,
            "edge_kind":"indirect_call","count":1});
        index.functions[0].edit_joined().calls[0].kind = EdgeKind::IndirectField;
        let sites = index.functions[0]
            .edit_joined()
            .indirect_sites
            .as_mut()
            .expect("sites");
        sites.push(IndirectRecord {
            kind: SiteKind::IndirectJump,
            block: Some(1),
            ..sites[0].clone()
        });
        assert_eq!(
            verdict(&index, edge.clone())["blocker"],
            "no_independent_static_derivation"
        );
        let sites = index.functions[0]
            .edit_joined()
            .indirect_sites
            .as_mut()
            .expect("sites");
        sites[1].kind = SiteKind::ComputedCall;
        assert_eq!(
            verdict(&index, edge)["blocker"],
            "ambiguous_owner_or_context"
        );
    }

    #[test]
    fn folded_boot_certificate_is_not_a_direct_edge_heuristic() {
        let mut index = fixture();
        let edge = json!({"kind":"edge","src_rva":256,"src_context":1,"dst_rva":512,"dst_context":1,
            "edge_kind":"indirect_call","count":1});
        index.functions[0].edit_joined().calls[0].kind = EdgeKind::Direct;
        let site = &mut index.functions[0]
            .edit_joined()
            .indirect_sites
            .as_mut()
            .expect("site")[0];
        site.origin = SiteOrigin::Constant;
        site.evidence.boot_memory = Some(crate::BootMemory::ImmutablePayload);
        assert_eq!(
            verdict(&index, edge.clone())["blocker"],
            "no_independent_static_derivation"
        );
        index.functions[0]
            .edit_joined()
            .indirect_sites
            .as_mut()
            .expect("site")[0]
            .evidence
            .derivation = Some(crate::TargetDerivation::FoldedCall);
        let v = verdict(&index, edge);
        assert_eq!(v["kind"], "CorroboratedWithPremise");
        assert_eq!(v["boot_memory"], json!(crate::BootMemory::ImmutablePayload));
    }

    #[test]
    fn partial_target_can_disprove_but_not_establish_membership() {
        let mut index = fixture();
        index.functions[0]
            .edit_joined()
            .indirect_sites
            .as_mut()
            .expect("site")[0]
            .completeness = Completeness::Exhaustive;
        for isa in ["gba", "mips"] {
            index.header.semantic_contract.isa = isa.into();
            for (dst, expected) in [(0x200, "BlockedBy"), (0x204, "StaticConflict")] {
                let v = verdict(
                    &index,
                    json!({"kind":"edge","src_rva":256,"src_context":1,"dst_rva":dst,
                    "edge_kind":"indirect_call","count":1}),
                );
                assert_eq!(v["kind"], expected, "{v}");
                assert!(v["target"].is_null());
                assert_eq!(v["target_pc"], dst);
            }
        }
    }

    #[test]
    fn shared_target_does_not_identify_a_writer() {
        let mut index = fixture();
        let target = Pc(1, 0x200);
        let stamp = ir_analysis::codeptr::flow::Stamp {
            returned: false,
            register: 0,
            offset: 8,
            table: 0x1000,
            writer: Pc(1, 0x100),
            store: Pc(1, 0x102),
            stack_frame: false,
            open_call_preservation: false,
        };
        index.functions[0].edit_joined().receiver_stamps.push(stamp);
        index.functions.push({
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = target;
            fixture.edit_joined().method_slots = vec![(0x1000, 1), (0x2000, 1)];
            fixture
        });
        let evidence = &mut index.functions[0]
            .edit_joined()
            .indirect_sites
            .as_mut()
            .expect("site")[0]
            .evidence;
        evidence.slot = Some(crate::DispatchSlot {
            offset: 4,
            vptr: Some(8),
        });
        evidence.writers.push(crate::FieldWriter {
            function: stamp.writer,
            source: Some(stamp.store),
            block: 0,
            instruction: 1,
            target,
            base: 0x1004,
            stride: 0,
            count: Some(1),
            parameter: None,
            conditions: Default::default(),
        });
        for (table, offset, truncated, expected) in [
            (0x1000, 8, false, true),
            (0x2000, 8, false, false),
            (0x1000, 4, false, false),
            (0x1000, 8, true, false),
        ] {
            index.functions[0]
                .edit_joined()
                .indirect_sites
                .as_mut()
                .expect("site")[0]
                .evidence
                .installation_witnesses_coalesced = truncated;
            let v = verdict(
                &index,
                json!({"kind":"edge","src_rva":256,"src_context":1,"dst_rva":512,"dst_context":1,
                "edge_kind":"indirect_call","count":1,"vptr_rva":table,"vptr_offset":offset,"vptr_at_load":true}),
            );
            assert_eq!(v["kind"], "CorroboratedWithPremise", "{v}");
            assert_eq!(v["writer"].is_object(), expected, "{v}");
        }
    }
}
