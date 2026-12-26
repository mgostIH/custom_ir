//! Versioned JSON projection of a completed [`PseudoPlan`].
//!
//! Serializes `PseudoPlan<'a>` directly (zero second AST), preserving `%N`
//! `ValueId`s, `bbN` block coordinates, `0xPC` provenance, Retypd capability
//! headers, `AccessView` strides, `Overlay v2` provenance tags,
//! `SiteReceiptAnnotation`, and `verify_accounting` parity.
use std::io::{self, Write};

use ir_core::{
    ast::{BlockId, Op, Operand, Term},
    provenance::{Address, Site},
    text::display_inst,
};
use serde_json::{Value, json};

use super::{
    EffectRun, PresentationOverlay, ProofCompleteness, ProofSource, ProofValidity,
    PseudoOptions, SiteReceiptAnnotation,
    facts::{CallFlagReads, FlagObservations},
    indexed, locally_unmodeled,
    plan::{AccessView, FieldLabel, MemoryAddress, PseudoPlan},
    render::note_text,
};
use crate::dossier::Input;
use ir_passes::ReadOnlyImage;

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

fn source_pcs(plan: &PseudoPlan<'_>, site: Site) -> Vec<Value> {
    plan.annotations
        .provenance
        .and_then(|prov| prov.get(&site))
        .map(|bundle| {
            bundle
                .iter()
                .map(|src| json!({"pc": format!("{:#x}", src.address.pc), "context": src.address.context.0}))
                .collect()
        })
        .unwrap_or_default()
}

fn plan_to_json(
    plan: &PseudoPlan<'_>,
    overlay: Option<&dyn PresentationOverlay>,
    strict: bool,
) -> Result<Value, String> {
    plan.verify_accounting(plan.body)?;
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
    let mut receipts_by_block: Vec<Vec<Value>> = (0..plan.body.blocks.len()).map(|_| Vec::new()).collect();
    if !strict
        && let Some(proofs) = plan.sat_proofs()
    {
        for ann in &proofs.site_receipts {
            if let Some(slot) = receipts_by_block.get_mut(ann.call_block.0 as usize) {
                slot.push(receipt_annotation_json(ann));
            }
        }
    }
    let mut blocks = Vec::with_capacity(plan.body.blocks.len());
    for (n, block) in plan.body.blocks.iter().enumerate() {
        let b_id = BlockId(n as u32);
        let block_params: Vec<Value> = block
            .params
            .iter()
            .map(|p| json!({"id": format!("%{}", p.id.0), "width_bits": p.width.bits()}))
            .collect();
        let mut insts = Vec::with_capacity(block.insts.len());
        for (i, inst) in block.insts.iter().enumerate() {
            let site = Site::Inst(b_id, i);
            let mut rendered = String::new();
            let _ = std::fmt::Write::write_fmt(&mut rendered, format_args!("{}", display_inst(inst, plan.input.supplements.reg_names)));
            let mut access = plan.accesses.get(&site).map(access_view_json);
            if let Some(access) = &mut access
                && let Some(MemoryAddress::Local(off)) = plan.addresses.get(&site)
                && let Some(name) = plan.resolved_locals.get(off) {
                access["local_name"] = json!(name);
            }
            let dead = plan.dead.get(n).and_then(|row| row.get(i)).copied().unwrap_or(false);
            let op_kind = match &inst.op {
                Op::ReadMem(_) => "read_mem",
                Op::WriteMem(_) => "write_mem",
                Op::ReadReg(..) => "read_reg",
                Op::WriteReg(..) => "write_reg",
                Op::Const(_) => "const",
                Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select | Op::Extract { .. }
                | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. }
                | Op::ByteSelect | Op::Fp(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Trap(_)
                | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Observe(_) => "op",
            };
            let op_detail = match &inst.op {
                Op::ReadMem(_) => "read_mem",
                Op::WriteMem(_) => "write_mem",
                Op::ReadReg(..) => "read_reg",
                Op::WriteReg(..) => "write_reg",
                Op::Const(_) => "const",
                Op::Unary(_) => "unary",
                Op::Binary(_) => "binary",
                Op::Adc => "adc",
                Op::Sbb => "sbb",
                Op::Select => "select",
                Op::Extract { .. } => "extract",
                Op::Concat => "concat",
                Op::ZExt(_) => "zext",
                Op::SExt(_) => "sext",
                Op::Trunc(_) => "trunc",
                Op::LaneMap { .. } => "lane_map",
                Op::ByteSelect => "byte_select",
                Op::Fp(_) => "fp",
                Op::ReadInput(..) => "read_input",
                Op::Havoc(_) => "havoc",
                Op::Trap(_) => "trap",
                Op::Barrier(_) => "barrier",
                Op::DeviceRead(..) => "device_read",
                Op::DeviceWrite(..) => "device_write",
                Op::Observe(_) => "observe",
            };
            insts.push(json!({
                "index": i,
                "site": format!("bb{n}:{i}"),
                "op_kind": op_kind,
                "op_detail": op_detail,
                "ir": rendered,
                "results": inst.results.iter().map(|b| json!({"id": format!("%{}", b.id.0), "width_bits": b.width.bits()})).collect::<Vec<_>>(),
                "args": inst.args.iter().map(fmt_operand).collect::<Vec<_>>(),
                "dead": dead,
                "sources": source_pcs(plan, site),
                "access": access,
            }));
        }
        let term_site = Site::Term(b_id);
        let (term_kind, term_edges, term_payload): (&'static str, Vec<Value>, Value) = match &block.term {
            Term::Jump(e) => (
                "jump",
                vec![json!({"to": format!("bb{}", e.block.0), "args": e.args.iter().map(fmt_operand).collect::<Vec<_>>()})],
                Value::Null,
            ),
            Term::BranchIf { cond, yes, no } => (
                "br_if",
                vec![
                    json!({"branch": "then", "cond": fmt_operand(cond), "to": format!("bb{}", yes.block.0), "args": yes.args.iter().map(fmt_operand).collect::<Vec<_>>()}),
                    json!({"branch": "else", "cond": fmt_operand(cond), "to": format!("bb{}", no.block.0), "args": no.args.iter().map(fmt_operand).collect::<Vec<_>>()}),
                ],
                json!({"cond": fmt_operand(cond)}),
            ),
            Term::Call { context, target, continuation } => (
                "call",
                vec![json!({"resume": format!("bb{}", continuation.block.0), "args": continuation.args.iter().map(fmt_operand).collect::<Vec<_>>()})],
                json!({"context": fmt_operand(context), "target": fmt_operand(target)}),
            ),
            Term::IndirectJump { context, target } => (
                "indirect_jump",
                vec![],
                json!({"context": fmt_operand(context), "target": fmt_operand(target)}),
            ),
            Term::Return(values) => (
                "return",
                vec![],
                json!({"values": values.iter().map(fmt_operand).collect::<Vec<_>>()}),
            ),
            Term::TrapExit(reason) => (
                "trap_exit",
                vec![],
                json!({"reason": format!("{reason:?}")}),
            ),
        };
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
        let receipts: Vec<Value> = std::mem::take(&mut receipts_by_block[n]);
        blocks.push(json!({
            "id": format!("bb{n}"),
            "params": block_params,
            "insts": insts,
            "term": {
                "kind": term_kind,
                "payload": term_payload,
                "edges": term_edges,
                "sources": source_pcs(plan, term_site),
                "dispatch": dispatch,
                "fp_predicate": fp_predicate,
                "receipt_annotations": receipts,
            },
        }));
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
    Ok(json!({
        "entry": fmt_addr(plan.entry),
        "strict": strict,
        "accounting_verified": true,
        "capabilities": capabilities,
        "params": params,
        "overlay": overlay_fn,
        "proof_branches": proof_branches,
        "site_receipt_annotations": all_receipts,
        "blocks": blocks,
    }))
}

/// Render selected functions as a single versioned JSON document derived
/// directly from [`PseudoPlan`] (with `verify_accounting` enforced per body).
pub fn render_pseudo_json(
    out: &mut impl Write,
    input: &Input<'_>,
    opts: &PseudoOptions,
    overlay: Option<&dyn PresentationOverlay>,
) -> io::Result<()> {
    indexed::validate(input)?;
    indexed::validate_pseudo_placement(input)?;
    let effect_run = EffectRun::compute(input, opts.strict);
    let fallback;
    let opts = if matches!(effect_run, EffectRun::Unavailable(_)) {
        fallback = PseudoOptions { strict: true, infix: opts.strict && opts.infix, proofs: None, ..*opts };
        &fallback
    } else {
        opts
    };
    let image = ReadOnlyImage::new(input.image.readonly).map_err(io::Error::other)?;
    let none = std::collections::BTreeMap::new();
    let effects = match &effect_run {
        EffectRun::Available(effects) => effects,
        EffectRun::NotNeeded | EffectRun::Unavailable(_) => &none,
    };
    let (flag_reads, caller_registers) = if opts.strict {
        (CallFlagReads::default(), std::collections::BTreeMap::new())
    } else {
        let reads = CallFlagReads::new(input, effects);
        let registers = reads.register_returns(input, effects);
        (reads, registers)
    };
    let selected = |entry| input.supplements.report_roots.is_none_or(|roots| roots.contains(&entry));
    let register_names = std::cell::OnceCell::new();
    let mut functions = Vec::new();
    for (&entry, body) in input.functions {
        if !selected(entry) {
            continue;
        }
        let function_options = if !opts.strict && locally_unmodeled(body) {
            PseudoOptions { strict: true, infix: false, proofs: None, ..*opts }
        } else {
            *opts
        };
        let plan = super::plan::PseudoPlan::build(
            input,
            entry,
            body,
            &function_options,
            overlay,
            &image,
            effects,
            &register_names,
            FlagObservations {
                callers: flag_reads.flags_at_return(entry),
                registers: caller_registers.get(&entry),
                reads: &flag_reads,
            },
        )
        .map_err(io::Error::other)?;
        let fn_json = plan_to_json(&plan, overlay, function_options.strict).map_err(io::Error::other)?;
        functions.push(fn_json);
    }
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
        assert_eq!(doc["functions"][0]["blocks"][0]["term"]["fp_predicate"]["operator"], "f32.lt_or_unordered");
        // Strict mode suppresses FP folding annotations.
        let strict_rendered = render_pseudo_json_to_string(&input, &PseudoOptions { strict: true, ..Default::default() }, None).map_err(|e| e.to_string())?;
        let strict_doc: Value = serde_json::from_str(&strict_rendered).map_err(|e| e.to_string())?;
        assert!(strict_doc["functions"][0]["blocks"][0]["term"]["fp_predicate"].is_null());
        // Text pseudo renderer also emits the exact NaN-preserving predicate.
        let text = super::super::render_pseudo_to_string(&input, &PseudoOptions::default(), None).map_err(|e| e.to_string())?;
        assert!(text.contains("f32.lt_or_unordered("), "{text}");
        let strict_text = super::super::render_pseudo_to_string(&input, &PseudoOptions { strict: true, ..Default::default() }, None).map_err(|e| e.to_string())?;
        assert!(!strict_text.contains("f32.lt_or_unordered("), "{strict_text}");
        Ok(())
    }
}
