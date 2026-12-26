use super::*;
use crate::verify::evidence::{hex, node, refusal};
use ir_sat::receipt::{self, Admission, Refusal};

pub(crate) struct Session<'a> {
    pub(crate) checked: claim::receipts::Session<'a>,
}
impl<'a> From<claim::receipts::Session<'a>> for Session<'a> {
    fn from(checked: claim::receipts::Session<'a>) -> Self { Self { checked } }
}
impl<'a> Session<'a> {
    pub(crate) fn load(
        dir: &Path,
        image: &'a Image,
        raw: Option<&'a [u8]>,
        project: Option<&'a Project>,
        mxcsr: bool,
    ) -> Result<Self, Refusal> {
        Ok(Self {
            checked: ir_sdk::verify::ReceiptSession::load(dir, image, raw, project, mxcsr)?
                .into_inner(),
        })
    }
    pub(crate) fn write_pseudo_notes(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        let mut wrote_header = false;
        for (entry, admission) in self.checked.plan().receipts() {
            if !std::mem::replace(&mut wrote_header, true) {
                writeln!(
                    out,
                    "  // Checked v5 receipts (re-verified against current image, default MXCSR={}):",
                    self.checked.assumes_default_mxcsr()
                )?;
            }
            let (tag, premise_count) = match admission {
                Admission::Closed(_) => ("Proved (Closed)", 0),
                Admission::Conditional(c) => ("Proved (Conditional)", c.evidence().premises().len()),
            };
            let pc = ir_analysis::Pc::from(*entry);
            let root = hex(admission.root().bytes());
            if premise_count == 0 {
                writeln!(out, "  // {pc} [{tag}] root={root}")?;
            } else {
                writeln!(out, "  // {pc} [{tag}: {premise_count} premise(s)] root={root}")?;
            }
        }
        Ok(())
    }

    pub(crate) fn ram(
        &self,
        image: &Image,
        entry: Address,
        host: receipt::RamHost<'_>,
    ) -> Result<(claim::Originals, Value), Refusal> {
        let originals = self.checked.ram(image, entry, host)?;
        let calls = originals.plan();
        let applications = calls
            .decisions()
            .map(|d| {
                let admission = self.checked.plan().receipt(d.target).expect("admitted callee");
                json!({"invocation":hex(d.invocation.bytes()),"entry":ir_analysis::Pc::from(d.target),
                "host":hex(calls.observation().host.id().bytes()),"observation":hex(calls.observation().id().bytes()),
                "projection":if d.applied.is_some() {"identical_executable"} else {"original_residual"},
                "complement":"original_body","proof":evidence(admission)})
            })
            .collect::<Vec<_>>();
        Ok((originals, applications.into()))
    }
}
fn evidence(admission: &Admission) -> Value {
    let (mut value, trust) = match admission {
        Admission::Closed(c) => (node(c.evidence()), "Closed"),
        Admission::Conditional(c) => (node(c.evidence()), "Conditional"),
    };
    // Induction can have hundreds of children. Encode the field names once
    // without dropping identities, sources, destinations or split cases.
    let obligations = value["obligations"].as_array_mut().expect("evidence obligations");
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

pub(crate) fn binding_report(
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
pub(crate) fn binding_rows(
    subject: &MachineSubject<'_>,
    limits: QueryLimits<'_>,
    filter: Option<BlockId>,
) -> Result<Vec<(Address, Address, Value)>, String> {
    let Some(calls) = &subject.calls else { return Ok(vec![]) };
    let mut rows = Vec::new();
    for (block, binding) in calls.sites().filter(|(id, _)| filter.is_none_or(|b| b == *id)) {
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
                        let hex = b.as_biguint().map_or_else(
                            || format!("{:x}", b.low_u64()),
                            |u| u.to_str_radix(16),
                        );
                        json!(format!("0x{hex}"))
                    }
                };
                json!({"register":r.0,"width":w.bits(),"unsigned":[fmt_bits(lo),fmt_bits(hi)]})
            })
            .collect::<Vec<_>>();
        let mut row = claim::receipts::guard_report(subject,limits,block)?;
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
            else { unreachable!("binding metadata") };
        row.as_object_mut().expect("guard record").extend(metadata);
        rows.push((key.source,key.machine_target,row));
    }
    Ok(rows)
}
