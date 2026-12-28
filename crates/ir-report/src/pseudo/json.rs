//! Versioned structured AST. The borrowed report adds plan-only decorations
//! to the same arena projection used for retained functions and zooms.
mod arena;
mod schema;
use std::io::{self, Write};

use ir_core::{
    ast::Operand,
    provenance::Address,
};
use serde_json::{Value, json};

use super::{
    PresentationOverlay, ProofCompleteness, ProofSource, ProofValidity,
    PseudoOptions, SiteReceiptAnnotation, lower, render_pseudo_inner,
    plan::{AccessView, FieldLabel, MemoryAddress, PseudoPlan},
};
use crate::dossier::Input;

pub const PSEUDO_JSON_VERSION: u32 = 3;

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
            "arithmetic": s.arithmetic,
            "symbolic_bound": s.symbolic_bound.map(|b| {
                use ir_analysis::value::Relation::*;
                let relation = match b.relation {
                    Ult => "<u", Ule => "<=u", Slt => "<s", Sle => "<=s", Eq => "==", Ne => "!=",
                };
                json!({"relation":relation, "rhs":b.rhs.0})
            }),
        })
    });
    json!({
        "width_bits": view.access.width.bits(),
        "endian": view.access.endian,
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
    })
}

fn plan_to_json(
    plan: &PseudoPlan<'_>,
    overlay: Option<&dyn PresentationOverlay>,
    strict: bool,
) -> io::Result<Value> {
    let function = lower::prepared(plan, String::new())?;
    let mut doc = arena::function(&function, None, Some(plan));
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
        let node = |n: &ir_analysis::Node| {
            let mut row = json!({"node":n.0});
            if let Some(info) = plan.input.analysis.types.get(n.0) {
                row["tags"] = json!(info.tags.iter().collect::<Vec<_>>());
                row["evidence"] = json!(info.evidence.keys().collect::<Vec<_>>());
                row["fields"] = Value::Array(info.fields().map(|(field, targets)| {
                    json!({"offset":field.offset, "width_bits":field.width.bits(),
                        "access":field.access, "endian":if field.big_endian {"Big"} else {"Little"},
                        "targets":targets})
                }).collect());
            }
            row
        };
        let reg = |(r, n): (&ir_core::ast::RegId, &ir_analysis::Node)| {
            let mut row = node(n);
            row["register"] = json!(r.0);
            row
        };
        json!({
            "inputs": sig.inputs.iter().map(reg).collect::<Vec<_>>(),
            "outputs": sig.outputs.iter().map(reg).collect::<Vec<_>>(),
            "params": sig.params.iter().map(node).collect::<Vec<_>>(),
            "returns": sig.returns.iter().map(node).collect::<Vec<_>>(),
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
    let (proof_branches, all_receipts): (&[String], Vec<Value>) = if let Some(facts) = function.facts.as_deref() {
        (&facts.branches, facts.site_receipts.iter().map(receipt_annotation_json).collect())
    } else {
        (&[], Vec::new())
    };
    doc["overlay"] = json!(overlay_fn);
    doc["params"] = Value::Array(params);
    doc["capabilities"] = json!(capabilities);
    doc["proof_branches"] = json!(proof_branches);
    doc["site_receipt_annotations"] = Value::Array(all_receipts);
    Ok(doc)
}

/// Common document metadata for a report, a retained AST, or a zoom.
/// A null type_analysis_notice means no analysis warning was issued.
struct Envelope<'a> {
    target: (&'a str, &'a str),
    view: ir_analysis::view::IrView,
    frame: ir_analysis::frame::FrameContract,
    memory: ir_core::MemoryContract,
    strict: bool,
    type_notice: Option<&'a str>,
}

impl Envelope<'_> {
    fn document(self, functions: Vec<Value>) -> Value {
        let mut doc = json!({
            "format": "custom-ir-pseudo-json",
            "format_version": PSEUDO_JSON_VERSION,
            "isa": self.target.0,
            "abi": self.target.1,
            "view": self.view.name(),
            "frame": match self.frame {
                ir_analysis::frame::FrameContract::AbiPrivateLocals => "AbiPrivateLocals",
                ir_analysis::frame::FrameContract::StrictFlatMemory => "StrictFlatMemory",
            },
            "memory": match self.memory {
                ir_core::MemoryContract::Normal => "Normal",
                ir_core::MemoryContract::PreciseFaults => "PreciseFaults",
            },
            "strict": self.strict,
            "type_analysis_notice": self.type_notice,
        });
        if let ir_analysis::view::IrView::Clean { packs, private_stack } = self.view {
            doc["clean"] = json!({"packs":packs.names().collect::<Vec<_>>(), "private_stack":private_stack});
        }
        doc["functions"] = Value::Array(functions);
        doc
    }
}

/// Render selected functions as a single versioned JSON document from the
/// same verified display schedule used for retained text and zooms.
/// Compact by default; strict reports retain the original byte format.
pub fn render_pseudo_json(
    out: &mut impl Write,
    input: &Input<'_>,
    opts: &PseudoOptions,
    overlay: Option<&dyn PresentationOverlay>,
) -> io::Result<()> {
    write_document(out, input, opts, overlay, None)
}

/// Indented JSON with the same projection as [`render_pseudo_json`].
pub fn render_pseudo_json_pretty(
    out: &mut impl Write,
    input: &Input<'_>,
    opts: &PseudoOptions,
    overlay: Option<&dyn PresentationOverlay>,
) -> io::Result<()> {
    write_document(out, input, opts, overlay, Some(false))
}

/// A single JSON line, including for strict reports.
pub fn render_pseudo_json_compact(
    out: &mut impl Write,
    input: &Input<'_>,
    opts: &PseudoOptions,
    overlay: Option<&dyn PresentationOverlay>,
) -> io::Result<()> {
    write_document(out, input, opts, overlay, Some(true))
}

fn write_document(
    out: &mut impl Write,
    input: &Input<'_>,
    opts: &PseudoOptions,
    overlay: Option<&dyn PresentationOverlay>,
    compact: Option<bool>,
) -> io::Result<()> {
    if opts.window.is_some() {
        return Err(io::Error::other("use DecompFunc::zoom for structured JSON windows"));
    }
    let mut functions = Vec::new();
    render_pseudo_inner(&mut io::sink(), input, opts, overlay, None, |_, plan| {
        functions.push(plan_to_json(plan, overlay, plan.opts.strict)?);
        Ok(())
    })?;
    let doc_strict = opts.strict || !functions.is_empty() && functions.iter().all(|f| f["strict"] == true);
    let doc = Envelope {
        target: (input.isa, input.abi_name),
        view: input.view,
        frame: input.frame,
        memory: input.memory,
        strict: doc_strict,
        type_notice: input.supplements.type_notice,
    }.document(functions);
    if compact.unwrap_or(!doc_strict) {
        serde_json::to_writer(&mut *out, &doc)
    } else {
        serde_json::to_writer_pretty(&mut *out, &doc)
    }.map_err(io::Error::other)?;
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
    fn retained_zoom_and_report_share_the_envelope_and_strict_proof_policy()
    -> Result<(), Box<dyn std::error::Error>> {
        use crate::pseudo::{FunctionProofs, ProofAuthority, decompile_report};
        use ir_core::ast::BlockId;
        let entry = Address { context: ContextId(0), pc: 0x1000 };
        let single = ir_analysis::view::PreparedModule::single(
            entry, parse("fn @branch(%c: bv1) -> () { entry: br_if %c, left, right\nleft: ret\nright: ret }")?,
            Provenance::new(),
        )?;
        let frame = ir_analysis::frame::FrameContract::StrictFlatMemory;
        let abi = &arch_common::abi::SYSV;
        let names = std::collections::BTreeMap::from([(entry, "a \"quoted\" function\t*/".to_owned())]);
        let mut input = Input {
            module: "test", isa: "x86", abi_name: abi.name, abi,
            image: Image {
                origin: "test", digest: None, mappings: &[], readonly: &[],
                placement: ir_index::ImagePlacement::Unmapped, readonly_contract: Default::default(),
            },
            discovery: &Discovery::default(),
            view: ir_analysis::view::IrView::Canonical,
            functions: &single, provenance: &single,
            analysis: &single.analyze(abi, 1000, frame, &[])?,
            frame, memory: MemoryContract::Normal, limits: Limits::default(),
            supplements: Supplements { names: Some(&names), type_notice: Some("partial types"), ..Default::default() },
        };
        let proofs = std::collections::BTreeMap::from([(entry, FunctionProofs {
            subject_entry: Some(entry),
            body_id: Some(single.bodies[&entry].id()),
            authority: ProofAuthority::sat_smt(None, ProofCompleteness::Partial, vec![]),
            branches: vec!["bounded\nresult */".into()],
            ..Default::default()
        })]);
        for strict in [false, true] {
            let opts = PseudoOptions { strict, proofs: Some(&proofs), ..Default::default() };
            let mut report: Value = serde_json::from_str(&render_pseudo_json_to_string(&input, &opts, None)?)?;
            let ast = decompile_report(&input, entry, &opts, None)?;
            let report_body = report["functions"].take();
            assert_eq!(report_body[0]["proof_branches"].as_array().ok_or("branches")?.is_empty(), strict);
            assert_eq!(report_body[0]["nodes"][0]["name"], names[&entry]);
            assert!(ast.render().contains(r#"fn "a \"quoted\" function\\t* /"("#));
            if !strict {
                assert_eq!(report_body[0]["proof_branches"][0], "bounded\nresult */");
            }
            assert_eq!(report["strict"], strict);
            assert_eq!(report["type_analysis_notice"], "partial types");
            for projection in [ast.to_json()?, ast.zoom([BlockId(0)])?.to_json()?] {
                let mut doc: Value = serde_json::from_str(&projection)?;
                let body = doc["functions"].take();
                assert_eq!(doc, report);
                assert_eq!(doc["format_version"], PSEUDO_JSON_VERSION);
                assert_eq!(body[0]["proof"], report_body[0]["proof"]);
                assert_eq!(body[0]["nodes"][0]["name"], names[&entry]);
                assert_eq!(body[0]["proof"]["status"], if strict { "Unattempted" } else { "Incomplete" });
            }
        }
        input.isa = "mips";
        assert!(decompile_report(&input, entry, &PseudoOptions::default(), None)
            .expect_err("wrong ISA").to_string().contains("ISA/ABI"));
        input.isa = "x86";
        input.memory = MemoryContract::PreciseFaults;
        assert!(decompile_report(&input, entry, &PseudoOptions::default(), None)
            .expect_err("wrong observation").to_string().contains("policy mismatch"));
        Ok(())
    }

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
        let mut compact = Vec::new();
        render_pseudo_json_compact(&mut compact, &input, &PseudoOptions::default(), None).map_err(|e| e.to_string())?;
        assert_eq!(compact.iter().filter(|&&b| b == b'\n').count(), 1);
        assert_eq!(rendered.as_bytes(), compact);
        let mut pretty = Vec::new();
        render_pseudo_json_pretty(&mut pretty, &input, &PseudoOptions::default(), None).map_err(|e| e.to_string())?;
        assert!(pretty.len() > compact.len());
        assert_eq!(serde_json::from_slice::<Value>(&pretty).map_err(|e| e.to_string())?, doc);
        assert_eq!(serde_json::from_slice::<Value>(&compact).map_err(|e| e.to_string())?, doc);
        assert_eq!(doc["format_version"], 3);
        let fp = doc["functions"][0]["nodes"].as_array().expect("arena").iter()
            .map(|n| &n["operation"]).find(|op| op["kind"] == "fp").expect("FP comparison");
        assert_eq!(fp["format"], "f32");
        assert!(fp["policy"]["daz"].is_boolean() && fp["operator"].is_string());
        assert!(!rendered.contains("FpInst {") && !rendered.contains("Signature {"));
        assert_eq!(doc["format_version"], PSEUDO_JSON_VERSION);
        assert_eq!(doc.get("type_analysis_notice"), Some(&Value::Null));
        assert_eq!(doc["functions"][0]["accounting_verified"], true);
        let function = &doc["functions"][0];
        let transfer = |f: &Value| f["nodes"].as_array().expect("arena").iter()
            .find(|n| n["kind"] == "transfer" && n["block"] == 0).expect("entry transfer")["fp_predicate"].clone();
        assert_eq!(transfer(function)["operator"], "f32.lt_or_unordered");
        let f = super::super::decompile_report(&input, entry, &PseudoOptions::default(), None)
            .map_err(|e| e.to_string())?;
        let zoom = f.zoom([ir_core::ast::BlockId(0)]).map_err(|e| e.to_string())?;
        let projected: Value = serde_json::from_str(&zoom.to_json().map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
        assert_eq!(transfer(&projected["functions"][0]), transfer(function));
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
