//! Versioned structured AST. The borrowed report adds plan-only decorations
//! to the same arena projection used for retained functions and zooms.
mod arena;
use std::io::{self, Write};

use ir_core::{
    ast::Operand,
    provenance::{Address, Site},
};
use serde_json::{Value, json};

use super::{
    PresentationOverlay, ProofCompleteness, ProofSource, ProofValidity,
    PseudoOptions, SiteReceiptAnnotation, lower, render_pseudo_inner,
    plan::{AccessView, FieldLabel, MemoryAddress, PseudoPlan},
    render::note_text,
};
use crate::dossier::Input;

pub const PSEUDO_JSON_VERSION: u32 = 1;

fn fmt_addr(addr: Address) -> String {
    format!("{:#x}/ctx{}", addr.pc, addr.context.0)
}

fn fmt_operand(op: &Operand) -> String {
    match op {
        Operand::Value(id) => format!("%{}", id.0),
        Operand::Imm(bits) if bits.width().bits() <= 64 => {
            format!("{:#x}:bv{}", bits.low_u64(), bits.width().bits())
        }
        Operand::Imm(bits) => format!("{bits}:bv{}", bits.width().bits()),
    }
}

fn field_label_json(label: &FieldLabel<'_>) -> Value {
    json!({
        "name": label.name,
        "type": label.ty,
        "evidence": label.evidence,
        "alternatives": label.alternatives,
    })
}

fn access_view_json(view: &AccessView<'_>) -> Value {
    let strided = view.strided.map(|s| {
        let index_kind = match s.index_kind {
            ir_analysis::stride::IndexKind::Value => "value",
            ir_analysis::stride::IndexKind::Iteration => "iteration",
        };
        json!({
            "base_node": s.base.0,
            "constant_base": s.constant_base.map(|a| format!("{a:#x}")),
            "offset": s.offset,
            "stride": s.stride,
            "index": format!("%{}", s.index.0),
            "index_kind": index_kind,
            "count_bound": s.count_bound.map(|(lo, hi)| json!([lo, hi])),
            "arithmetic": format!("{:?}", s.arithmetic),
        })
    });
    json!({
        "width_bits": view.access.width.bits(),
        "endian": match view.access.endian {
            ir_core::ast::Endian::Little => "le",
            ir_core::ast::Endian::Big => "be",
        },
        "align": view.access.align,
        "address": fmt_operand(view.address),
        "field": view.field.as_ref().map(field_label_json),
        "strided": strided,
        "array_note": view.array_note,
    })
}

fn receipt_annotation_json(ann: &SiteReceiptAnnotation) -> Value {
    let source = match ann.source {
        ProofSource::SatSmt => "sat-smt",
        ProofSource::External => "external",
        ProofSource::Unknown => "unknown",
    };
    let completeness = match ann.completeness {
        ProofCompleteness::Complete => "complete",
        ProofCompleteness::Partial => "partial",
        ProofCompleteness::Unknown => "unknown",
    };
    let validity = match ann.validity {
        ProofValidity::Valid => "valid",
        ProofValidity::Conditional => "conditional",
        ProofValidity::Unverified => "unverified",
    };
    json!({
        "call_block": format!("bb{}", ann.call_block.0),
        "invocation": fmt_addr(ann.invocation),
        "source": source,
        "scope": ann.scope,
        "observer": ann.observer,
        "premises": ann.premises,
        "completeness": completeness,
        "validity": validity,
        "guard_status": ann.guard_status,
        "termination": ann.termination,
        "reads": ann.reads,
        "writes": ann.writes,
        "original_used": ann.original_used,
        "summary": ann.format_summary(),
    })
}

fn plan_to_json(
    plan: &PseudoPlan<'_>,
    overlay: Option<&dyn PresentationOverlay>,
    strict: bool,
) -> io::Result<Value> {
    let function = lower::prepared(plan, None)?;
    let mut doc = arena::function(&function, None);
    let overlay_fn = if strict {
        None
    } else {
        overlay.map(|ov| {
            let mut locals: Vec<_> = plan.local_notes.iter().map(|n| n.hint()).collect();
            locals.sort();
            let mut metadata = json!({
                "name": ov.function_name(plan.entry),
                "comment": ov.function_comment(plan.entry),
                "return_hint": ov.return_hint(plan.entry),
                "locals": locals,
            });
            if !plan.local_notes.is_empty() {
                metadata["local_resolutions"] = Value::Array(plan.local_notes.iter().map(|note| {
                    let (status, reason) = note.status();
                    json!({"anchor":note.local.anchor, "name":note.local.name.value, "body_id":note.local.body_id,
                        "provenance":note.local.name.provenance, "status":status, "reason":reason})
                }).collect());
            }
            metadata
        })
    };
    let capabilities = plan.signature.capabilities.map(|sig| {
        json!({
            "rendered": format!("{sig:?}"),
            "open": plan.signature.open,
        })
    });
    let params: Vec<Value> = plan
        .entry_params
        .iter()
        .map(|(&reg, &width)| {
            let reg_name = plan
                .input
                .supplements
                .reg_names
                .and_then(|f| f(reg))
                .map(str::to_owned)
                .unwrap_or_else(|| format!("r{}", reg.0));
            let alias = plan.entry_aliases.get(&reg);
            let param_type = if strict {
                None
            } else {
                overlay.and_then(|ov| ov.param_type(plan.entry, &reg_name))
            };
            json!({
                "reg": reg_name,
                "reg_id": reg.0,
                "width_bits": width.map(ir_core::ast::Width::bits),
                "alias": alias,
                "type_hint": param_type,
            })
        })
        .collect();
    for (&site, view) in &plan.accesses {
        let id = function.provenance().statement(site).expect("accounted access");
        let mut access = access_view_json(view);
        if let Some(MemoryAddress::Local(off)) = plan.addresses.get(&site)
            && let Some(name) = plan.resolved_locals.get(off) {
            access["local_name"] = json!(name);
        }
        doc["nodes"][id.0]["access"] = access;
    }
    for n in 0..plan.body.blocks.len() {
        let id = function.provenance().statement(Site::Term(ir_core::ast::BlockId(n as u32))).expect("accounted transfer");
        let dispatch = plan.dispatches.get(&n).map(|d| {
            json!({
                "base": fmt_operand(d.base),
                "vptr_offset": d.vptr,
                "slot_offset": d.offset,
                "field": d.field.as_ref().map(field_label_json),
            })
        });
        let fp_predicate = if strict {
            None
        } else {
            plan.fp_comparisons
                .get(n)
                .and_then(|c| c.as_ref())
                .map(|fp| {
                    json!({
                        "operator": fp.operator(),
                        "lhs": fmt_operand(fp.lhs),
                        "rhs": fmt_operand(fp.rhs),
                        "format": match fp.format {
                            ir_core::ast::FpFormat::F32 => "f32",
                            ir_core::ast::FpFormat::F64 => "f64",
                        },
                    })
                })
        };
        let term = &mut doc["nodes"][id.0];
        term["dispatch"] = json!(dispatch);
        term["fp_predicate"] = json!(fp_predicate);
    }
    let proof_branches: Vec<String> = plan
        .sat_proofs()
        .map(|p| p.branches.iter().map(|s| note_text(s).into_owned()).collect())
        .unwrap_or_default();
    let all_receipts: Vec<Value> = if strict {
        Vec::new()
    } else {
        plan.sat_proofs()
            .map(|p| p.site_receipts.iter().map(receipt_annotation_json).collect())
            .unwrap_or_default()
    };
    doc["overlay"] = json!(overlay_fn);
    doc["params"] = Value::Array(params);
    doc["capabilities"] = json!(capabilities);
    doc["proof_branches"] = json!(proof_branches);
    doc["site_receipt_annotations"] = Value::Array(all_receipts);
    Ok(doc)
}

/// Render selected functions as a single versioned JSON document derived
/// directly from [`PseudoPlan`] (with `verify_accounting` enforced per body).
pub fn render_pseudo_json(
    out: &mut impl Write,
    input: &Input<'_>,
    opts: &PseudoOptions,
    overlay: Option<&dyn PresentationOverlay>,
) -> io::Result<()> {
    if opts.window.is_some() {
        return Err(io::Error::other("use DecompFunc::zoom for structured JSON windows"));
    }
    let mut functions = Vec::new();
    render_pseudo_inner(&mut io::sink(), input, opts, overlay, None, |_, plan| {
        functions.push(plan_to_json(plan, overlay, plan.opts.strict)?);
        Ok(())
    })?;
    let mut doc = serde_json::Map::new();
    doc.insert("format".into(), json!("custom-ir-pseudo-json"));
    doc.insert("format_version".into(), json!(PSEUDO_JSON_VERSION));
    doc.insert("isa".into(), json!(input.isa));
    doc.insert("abi".into(), json!(input.abi_name));
    doc.insert("view".into(), json!(format!("{:?}", input.view)));
    doc.insert("frame".into(), json!(format!("{:?}", input.frame)));
    doc.insert("memory".into(), json!(format!("{:?}", input.memory)));
    doc.insert("strict".into(), json!(opts.strict));
    if let Some(notice) = input.supplements.type_notice {
        doc.insert("type_analysis_notice".into(), json!(notice));
    }
    doc.insert("functions".into(), json!(functions));
    serde_json::to_writer_pretty(&mut *out, &Value::Object(doc)).map_err(io::Error::other)?;
    writeln!(out)
}

pub fn render_pseudo_json_to_string(
    input: &Input<'_>,
    opts: &PseudoOptions,
    overlay: Option<&dyn PresentationOverlay>,
) -> io::Result<String> {
    let mut bytes = Vec::new();
    render_pseudo_json(&mut bytes, input, opts, overlay)?;
    String::from_utf8(bytes).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_analysis::discover::{Discovery, Limits};
    use ir_core::{ast::ContextId, provenance::Provenance, text::parse};
    use ir_passes::MemoryContract;
    use crate::dossier::{Image, Supplements};

    #[test]
    fn pseudo_json_emits_versioned_plan_and_preserves_strict_semantics() -> Result<(), String> {
        let entry = Address { context: ContextId(0), pc: 0x1000 };
        let f = parse(
            "fn @fp_cmp(%a: bv32, %b: bv32) -> bv32 {
              entry:
                %u: bv1, %f1: bv5 = funordered[f32, ieee] %a, %b, 0:bv3
                %lt: bv1, %f2: bv5 = flt[f32, ieee] %a, %b, 0:bv3
                %cond: bv1 = or %lt, %u
                br_if %cond, yes, no
              yes:
                ret 1:bv32
              no:
                ret 0:bv32
            }",
        )?;
        let functions = ir_analysis::view::PreparedModule::single(entry, f, Provenance::new())?;
        let analysis = functions.analyze(&arch_common::abi::SYSV, 1000, ir_analysis::frame::FrameContract::StrictFlatMemory, &[])?;
        let discovery = Discovery::default();
        let input = Input {
            module: "test",
            isa: "x86",
            abi_name: "sysv",
            abi: &arch_common::abi::SYSV,
            image: Image {
                origin: "test",
                digest: None,
                mappings: &[],
                readonly: &[],
                placement: ir_index::ImagePlacement::Unmapped,
                readonly_contract: crate::dossier::ReadonlyContract::Supplied,
            },
            discovery: &discovery,
            view: ir_analysis::view::IrView::Canonical,
            functions: &functions,
            provenance: &functions,
            analysis: &analysis,
            memory: MemoryContract::Normal,
            frame: ir_analysis::frame::FrameContract::StrictFlatMemory,
            limits: Limits::default(),
            supplements: Supplements::default(),
        };
        let rendered = render_pseudo_json_to_string(&input, &PseudoOptions::default(), None).map_err(|e| e.to_string())?;
        let doc: Value = serde_json::from_str(&rendered).map_err(|e| e.to_string())?;
        assert_eq!(doc["format"], "custom-ir-pseudo-json");
        assert_eq!(doc["format_version"], PSEUDO_JSON_VERSION);
        assert_eq!(doc["functions"][0]["accounting_verified"], true);
        let function = &doc["functions"][0];
        let transfer = |f: &Value| f["nodes"].as_array().expect("arena").iter()
            .find(|n| n["kind"] == "transfer" && n["block"] == 0).expect("entry transfer")["fp_predicate"].clone();
        assert_eq!(transfer(function)["operator"], "f32.lt_or_unordered");
        assert_eq!(function["proof"]["status"], "Unattempted");
        assert_eq!(function["nodes"][0]["kind"], "function");
        assert!(!function["expressions"].as_array().expect("expressions").is_empty());
        assert_eq!(function["subject"]["body_id"].as_str().expect("body").len(), 64);
        // Strict mode suppresses FP folding annotations.
        let strict_rendered = render_pseudo_json_to_string(&input, &PseudoOptions { strict: true, ..Default::default() }, None).map_err(|e| e.to_string())?;
        let strict_doc: Value = serde_json::from_str(&strict_rendered).map_err(|e| e.to_string())?;
        assert!(transfer(&strict_doc["functions"][0]).is_null());
        // Text pseudo renderer also emits the exact NaN-preserving predicate.
        let text = super::super::render_pseudo_to_string(&input, &PseudoOptions::default(), None).map_err(|e| e.to_string())?;
        assert!(text.contains("f32.lt_or_unordered("), "{text}");
        let strict_text = super::super::render_pseudo_to_string(&input, &PseudoOptions { strict: true, ..Default::default() }, None).map_err(|e| e.to_string())?;
        assert!(!strict_text.contains("f32.lt_or_unordered("), "{strict_text}");
        Ok(())
    }
}
