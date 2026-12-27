//! Original-coordinate applications and guard decisions for admitted v5 receipts.
use crate::claim::{MachineSubject, QueryLimits};
use ir_core::{ast::BlockId, provenance::Address};
use ir_sat::receipt::{Admission, Evidence, PremiseId, Refusal};
use serde_json::{Value, json};
pub const DEFAULT_MXCSR: &str = "MXCSR & !0x603f == 0x1f80 at every modeled SSE operation, including callees; rounding and sticky flags remain dynamic";
pub fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut text = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        write!(text, "{b:02x}").expect("string");
    }
    text
}

pub fn refusal(reason: Option<&Refusal>, message: &str) -> Value {
    let (kind, detail) = match reason {
        Some(Refusal::Invalid(s)) => ("Invalid".into(), s.clone()),
        Some(Refusal::Io(s)) => ("Io".into(), s.clone()),
        Some(Refusal::Budget(s)) => ("Budget".into(), (*s).to_string()),
        Some(other) => (format!("{other:?}"), other.to_string()),
        None => ("Invalid".into(), message.to_string()),
    };
    json!({"kind":kind,"detail":detail})
}

pub fn node<T>(e: &Evidence<T>) -> Value {
    json!({"method":format!("{:?}",e.method()),"proof":hex(e.root().bytes()),
        "mxcsr_premise":e.premises().contains(&PremiseId::default_mxcsr()).then_some(DEFAULT_MXCSR),
        "premise_ids":e.premises().iter().map(|p|hex(p.key().bytes())).collect::<Vec<_>>(),
        "dependencies":e.dependencies().iter().map(|d|json!({"subject":hex(d.subject.bytes()),"claim":hex(d.claim.bytes()),"proof":hex(d.proof.bytes()),"site":d.site.map(|s|format!("{s:?}"))})).collect::<Vec<_>>(),
        "obligations":e.obligations().iter().map(|o|json!({"id":hex(o.id.key().bytes()),"kind":format!("{:?}",o.kind),"source":o.source.map(|b|b.0),"destination":o.destination.map(|b|b.0),"case":o.case})).collect::<Vec<_>>()})
}
fn evidence(admission: &Admission) -> Value {
    let (mut value, trust) = match admission {
        Admission::Closed(c) => (node(c.evidence()), "Closed"),
        Admission::Conditional(c) => (node(c.evidence()), "Conditional"),
    };
    // Induction can have hundreds of children. Encode the field names once
    // without dropping identities, sources, destinations or split cases.
    let obligations = value["obligations"]
        .as_array_mut()
        .expect("evidence obligations");
    for child in obligations {
        *child = Value::Array(
            ["id", "kind", "source", "destination", "case"]
                .map(|key| child[key].take())
                .into(),
        );
    }
    value["obligation_fields"] = json!(["id", "kind", "source", "destination", "case"]);
    value["trust"] = trust.into();
    value["subject"] = hex(admission.statement().subject().id().bytes()).into();
    value["claim"] = hex(admission.statement().id().bytes()).into();
    value
}

pub fn binding_report(
    subject: &MachineSubject<'_>,
    limits: QueryLimits<'_>,
    filter: Option<BlockId>,
) -> Result<Vec<Value>, String> {
    Ok(binding_rows(subject, limits, filter)?
        .into_iter()
        .map(|(_, _, row)| row)
        .collect())
}

/// Coordinates are from the relifted original, never the presentation CFG.
pub fn binding_rows(
    subject: &MachineSubject<'_>,
    limits: QueryLimits<'_>,
    filter: Option<BlockId>,
) -> Result<Vec<(Address, Address, Value)>, String> {
    let Some(calls) = &subject.calls else {
        return Ok(vec![]);
    };
    let mut rows = Vec::new();
    for (block, binding) in calls
        .sites()
        .filter(|(id, _)| filter.is_none_or(|b| b == *id))
    {
        let inv = binding.invocation();
        let key = inv.site();
        let proof = calls
            .plan()
            .receipt(key.linked_target)
            .expect("binding from admitted plan");
        let guards = binding
            .guards()
            .iter()
            .map(|(r, w, lo, hi)| {
                let fmt_bits = |b: &ir_core::ast::Bits| {
                    if b.width().bits() <= 64 {
                        json!(b.low_u64())
                    } else {
                        let hex = b
                            .as_biguint()
                            .map_or_else(|| format!("{:x}", b.low_u64()), |u| u.to_str_radix(16));
                        json!(format!("0x{hex}"))
                    }
                };
                json!({"register":r.0,"width":w.bits(),"unsigned":[fmt_bits(lo),fmt_bits(hi)]})
            })
            .collect::<Vec<_>>();
        let mut row = super::guard_report(subject, limits, block)?;
        let dag = calls
            .proof_nodes(block)
            .filter(|p| p.root() != proof.root())
            .map(evidence)
            .collect::<Vec<_>>();
        let post = binding.relation().map(|r| {
            let predicate = &r.statement().claim().predicate;
            json!({"arguments":predicate.arguments().iter().map(|a|format!("{a:?}")).collect::<Vec<_>>(),
                "body":predicate.body().function().to_string(),"claim":hex(r.statement().id().bytes()),"projection":node(r.evidence())})
        });
        let Value::Object(metadata) = json!({"block":block.0,"pc":ir_analysis::Pc::from(key.source),"entry":ir_analysis::Pc::from(key.linked_target),
            "machine_target":ir_analysis::Pc::from(key.machine_target),"resume":ir_analysis::Pc::from(key.resume),
            "invocation":hex(inv.id().bytes()),"host":hex(inv.contract().bytes()),"observation":hex(inv.observation().bytes()),
            "binding":if post.is_some(){"NormalReturns"}else{"Original"},"postcondition":post,
            "countermodel":if post.is_some(){"abstract_normal_return"}else{"candidate_requires_replay"},
            "witness_requirement":"original_body_replay",
            "control":format!("{:?}",binding.control()),"required_guards":guards,
            "refusal":binding.refusal().map(|e|refusal(Some(e),&e.to_string())),
            "receipt":evidence(proof),"proof_dag":{"root":hex(proof.root().bytes()),"dependencies":dag},"witness_provenance":"no_witness"})
        else {
            unreachable!("binding metadata")
        };
        row.as_object_mut().expect("guard record").extend(metadata);
        rows.push((key.source, key.machine_target, row));
    }
    Ok(rows)
}
