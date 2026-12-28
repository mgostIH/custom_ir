//! Sparse projections keep the same node and expression IDs as the full AST.
use super::schema;
use super::super::{
    DecompEdge, DecompFunc, DecompSource, ExprId, ExprKind, NodeId, NodeKind, PlanDisposition,
    ProofStatus, TransferKind, Zoom,
    render::{Event, projected_view},
    schedule::{Predicate, Recovery, ReturnLane, Rewrite},
};
use ir_core::{
    ast::{Bits, Op},
    provenance::{Address, Site},
    verified::DefSite,
};
use serde_json::{Value, json};
use std::{collections::BTreeSet, fmt::Write as _, io};

fn digest(bytes: &[u8]) -> String {
    let mut result = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(result, "{byte:02x}").expect("String write");
    }
    result
}
fn addr(pc: Address) -> Value {
    json!({"pc":format!("{:#x}", pc.pc), "context":pc.context.0})
}
fn site(s: Site) -> String {
    match s {
        Site::Inst(b, i) => format!("bb{}:{i}", b.0),
        Site::Term(b) => format!("bb{}:term", b.0),
    }
}
fn disposition(d: PlanDisposition) -> Value {
    match d {
        PlanDisposition::Printed => json!({"kind":"printed"}),
        PlanDisposition::PreservedFallback => json!({"kind":"preserved_fallback"}),
        PlanDisposition::FoldedInto(s) => json!({"kind":"folded_into", "target":site(s)}),
        PlanDisposition::InlineGuard { trap_block } => {
            json!({"kind":"inline_guard", "trap_block":trap_block.0})
        }
        PlanDisposition::Summarized(kind) => {
            json!({"kind":"summarized", "summary":schema::summary(kind)})
        }
        PlanDisposition::Elided(reason) => json!({"kind":"elided", "reason":schema::elision(reason)}),
    }
}
fn bits(b: &Bits) -> Value {
    json!({"value":b.to_string(), "width_bits":b.width().bits()})
}
fn expr_ids(ids: &[ExprId], used: &mut BTreeSet<ExprId>) -> Vec<usize> {
    used.extend(ids.iter().copied());
    ids.iter().map(|id| id.0).collect()
}
fn edge(e: &DecompEdge, used: &mut BTreeSet<ExprId>) -> Value {
    let bindings: Vec<_> = e
        .bindings
        .iter()
        .map(|b| {
            used.insert(b.argument);
            json!({"parameter":b.parameter.0, "argument":b.argument.0})
        })
        .collect();
    json!({"target":e.target.0, "parallel_bindings":bindings})
}
fn transfer(kind: TransferKind) -> Value {
    match kind {
        TransferKind::If { inverted } => json!({"kind":"if", "inverted":inverted}),
        TransferKind::While { inverted } => json!({"kind":"while", "inverted":inverted}),
        TransferKind::DoWhile { inverted } => json!({"kind":"do_while", "inverted":inverted}),
        TransferKind::Case { context, key } => {
            json!({"kind":"case", "context":context, "key":format!("{key:#x}")})
        }
        TransferKind::TrapExit(reason) => json!({"kind":"trap_exit", "reason":reason.to_string()}),
        TransferKind::Guard => json!({"kind":"guard"}),
        TransferKind::Jump => json!({"kind":"jump"}),
        TransferKind::Branch => json!({"kind":"branch"}),
        TransferKind::Call => json!({"kind":"call"}),
        TransferKind::IndirectJump => json!({"kind":"indirect_jump"}),
        TransferKind::Return => json!({"kind":"return"}),
    }
}
fn operation(op: &Op) -> Value {
    match op {
        Op::Const(value) => json!({"kind":"const", "literal": bits(value)}),
        Op::Unary(op) => json!({"kind":"unary", "operator":op.name()}),
        Op::Binary(op) => json!({"kind":"binary", "operator":op.name()}),
        Op::Adc => json!({"kind":"adc"}),
        Op::Sbb => json!({"kind":"sbb"}),
        Op::Select => json!({"kind":"select"}),
        Op::Concat => json!({"kind":"concat"}),
        Op::Extract { lo, width } => json!({"kind":"extract", "lo":lo,"width_bits":width.bits()}),
        Op::ZExt(w) => json!({"kind":"zext", "width_bits":w.bits()}),
        Op::SExt(w) => json!({"kind":"sext", "width_bits":w.bits()}),
        Op::Trunc(w) => json!({"kind":"trunc", "width_bits":w.bits()}),
        Op::LaneMap { lane, op } => {
            json!({"kind":"lane_map", "lane_bits":lane.bits(),"operator":op.name()})
        }
        Op::ByteSelect => json!({"kind":"byte_select"}),
        Op::Fp(op) => schema::floating_point(*op),
        Op::ReadReg(r, w) | Op::WriteReg(r, w) => {
            json!({"kind":if matches!(op,Op::ReadReg(..)) {"read_reg"} else {"write_reg"},"register":r.0,"width_bits":w.bits()})
        }
        Op::ReadMem(a) | Op::WriteMem(a) => {
            json!({"kind":if matches!(op,Op::ReadMem(_)) {"read_mem"} else {"write_mem"},"width_bits":a.width.bits(),"align":a.align,"endian":a.endian})
        }
        Op::ReadInput(n, w) => json!({"kind":"read_input", "port":n,"width_bits":w.bits()}),
        Op::Havoc(w) => json!({"kind":"havoc", "width_bits":w.bits()}),
        Op::DeviceRead(n, w) | Op::DeviceWrite(n, w) => {
            json!({"kind":if matches!(op,Op::DeviceRead(..)) {"device_read"} else {"device_write"}, "port":n,"width_bits":w.bits()})
        }
        Op::Trap(reason) => json!({"kind":"trap", "reason":reason.to_string()}),
        Op::Barrier(reason) => json!({"kind":"barrier", "reason":reason.to_string()}),
        Op::Observe(op) => schema::observe(*op),
    }
}
fn proof(function: &DecompFunc) -> Value {
    let status = function.proof_status();
    let mut row = json!({"status":status.label()});
    // Coverage and validity are independent: bounded pruning is incomplete
    // even when a particular fact was verified under explicit premises.
    let active = function.facts.as_deref().map(|facts| facts.effective_authority());
    if let Some(authority) = active.as_deref().or(function.witnesses.fallback_run.as_deref()) {
        row["validity"] = json!(schema::validity(authority.validity));
        row["completeness"] = json!(schema::completeness(authority.completeness));
        row["run"] = json!(authority.run.map(crate::pseudo::ProofRun::label));
        row["premises"] = json!(authority.premises);
        row["scope"] = json!(authority.scope);
    }
    match status {
        ProofStatus::Incomplete { reason } => row["reason"] = json!(reason),
        ProofStatus::Disproven(w) => {
            use crate::pseudo::BranchArm;
            let arm = match w.arm() { BranchArm::Then => "Then", BranchArm::Else => "Else" };
            row["witness"] = json!({"entry_arm":arm,"arguments":w.arguments().iter().map(bits).collect::<Vec<_>>()})
        }
        ProofStatus::Unattempted | ProofStatus::Proved | ProofStatus::Conditional { .. } => {}
    }
    row
}

fn operand(f: &DecompFunc, id: ExprId) -> String {
    match &f.expressions[id.0].kind {
        ExprKind::Value { id, .. } => format!("%{}", id.0),
        ExprKind::Literal(bits) if bits.width().bits() <= 64 => {
            format!("{:#x}:{}", bits.low_u64(), bits.width())
        }
        ExprKind::Literal(bits) => format!("{bits}:{}", bits.width()),
    }
}

pub(super) fn function(f: &DecompFunc, zoom: Option<&Zoom<'_>>, report: Option<&super::PseudoPlan<'_>>) -> Value {
    let collapsed = f.collapsed_projection(zoom);
    let zoom = collapsed.as_ref().or(zoom);
    let view = projected_view(f, zoom);
    let subject = f.subject();
    let source = match &subject.source {
        DecompSource::Frozen(key) => json!({"kind":"frozen", "snapshot_key":key.to_hex()}),
        DecompSource::Image {
            digest,
            placement,
            discipline,
        } => {
            json!({"kind":"image", "digest":digest, "placement":placement, "discipline":schema::discipline(*discipline)})
        }
        DecompSource::Report {
            digest: hash,
            placement,
            original,
        } => {
            json!({"kind":"report", "digest":hash, "placement":placement,"original_body_id":original.map(|b|digest(b.digest()))})
        }
    };
    let mut used = BTreeSet::new();
    let mut registers = BTreeSet::new();
    // An annotation changes the presentation revision, not the encoding
    // of the strict arena's semantic rows.
    let sparse = !f.strict;
    if sparse && let Some(plan) = report {
        // Report-only argument and capability evidence need not correspond
        // to an explicit register operation in this function.
        registers.extend(plan.entry_params.keys().copied());
        if let Some(sig) = plan.signature.capabilities {
            registers.extend(sig.inputs.keys().chain(sig.outputs.keys()).copied());
        }
    }
    // The table is in semantic ID order, not drawing order. Mark each
    // selected owner and its ancestors, including hidden snapshot owners,
    // then serialize the rows without renumbering either arena.
    let mut visible = vec![false; f.nodes.len()];
    visible[f.root().0] = true;
    view.visit(|event, _| {
        if let Event::Owner(site) = event {
            let mut cursor = Some(f.display.site(site).expect("owner").statement);
            while let Some(id) = cursor {
                if std::mem::replace(&mut visible[id.0], true) {
                    break;
                }
                cursor = f.nodes[id.0].parent;
            }
        }
        Ok(())
    })
    .expect("infallible ownership projection");
    let mut boundary = Vec::new();
    let projection = zoom.map(|z| {
        let omitted = z.omitted.as_ref().map(|summary| {
            for cut in &summary.boundary {
                boundary.push(json!({"from":cut.from.0, "ordinal":cut.ordinal, "edge":edge(cut.edge, &mut used)}));
            }
            json!({"blocks":summary.blocks,"sites":summary.sites})
        });
        json!({"entry_omitted":z.entry_omitted, "omitted":omitted, "external_defs":expr_ids(&z.external_defs,&mut used)})
    });
    let selected = |id: &NodeId| visible[id.0];
    let keep = |ids: &[NodeId]| {
        ids.iter()
            .filter(|id| selected(id))
            .map(|id| id.0)
            .collect::<Vec<_>>()
    };
    let map = &f.provenance;
    let mut sites = BTreeSet::new();
    let mut values = BTreeSet::new();
    let mut pcs = BTreeSet::new();
    let mut nodes = Vec::new();
    let emit = |id: NodeId| {
        let node = &f.nodes[id.0];
        let origins = &map.origins[id.0];
        sites.extend(origins.sites.iter().copied());
        values.extend(origins.values.iter().copied());
        pcs.extend(origins.pcs.iter().copied());
        let mut row = match &node.kind {
            NodeKind::Function {
                name, parameters, ..
            } => {
                json!({"kind":"function", "name":name, "parameters":expr_ids(parameters,&mut used)})
            }
            NodeKind::Loop { header, latches } => {
                json!({"kind":"loop", "header":header.0, "latches":latches.iter().map(|b|b.0).collect::<Vec<_>>()})
            }
            NodeKind::Labels { entries } => {
                json!({"kind":"labels", "entries":entries.iter().map(|b|b.0).collect::<Vec<_>>()})
            }
            NodeKind::Block { block, parameters } => {
                json!({"kind":"block", "block":block.0, "parameters":expr_ids(parameters,&mut used)})
            }
            NodeKind::Statement {
                block,
                index,
                results,
                operands,
            } => {
                let op = f.operation(id).expect("statement");
                if sparse && let Op::ReadReg(reg, _) | Op::WriteReg(reg, _) = op {
                    registers.insert(*reg);
                }
                let mut row = json!({"kind":"statement", "block":block.0,"index":index,"operation":operation(op),"results":expr_ids(results,&mut used),"operands":expr_ids(operands,&mut used)});
                let recipe = f.display.site(Site::Inst(*block, *index)).expect("statement recipe");
                if sparse && recipe.result_count == 0 && matches!(op, Op::ReadMem(_)) && !view.materialized_at(recipe) {
                    row["result_elided"] = Value::Bool(true);
                }
                if let Recovery::Memory(m) = &recipe.recovery && let Some(w) = &m.discharge {
                    row["discharge"] = json!({"kind":"immutable_read", "address":w.address,
                        "mapped_start":w.mapped_start, "mapped_length":w.mapped_length,
                        "word":bits(&w.word), "observer_authority":if w.assumed {"assumption"} else {"plain_ram"}});
                }
                if let Recovery::Rewrite(rewrite) = &recipe.recovery {
                    let group = match **rewrite {
                        Rewrite::FpStatus { .. } => Some("fp_complete"),
                        Rewrite::SseStatus { base, .. } => Some(if base.is_some() { "sse_complete" } else { "sse_status" }),
                        Rewrite::Rounding(_) => Some("rounding_mode"),
                        Rewrite::Slice { .. } | Rewrite::Binary(..) | Rewrite::Broadcast(_)
                        | Rewrite::EqMask(..) | Rewrite::HighBits(..) | Rewrite::Multiply(..)
                        | Rewrite::BorrowMask { .. } | Rewrite::SignedZero(..) | Rewrite::Extend { .. }
                        | Rewrite::Offset { .. } | Rewrite::Literal(_) | Rewrite::InsertLow { .. }
                        | Rewrite::EntryStack(_) => None,
                    };
                    if let Some(group) = group {
                        let expanded = results.iter().any(|&r| f.expanded(r));
                        row["fp_bookkeeping"] = json!({"kind":group});
                        if expanded || !sparse { row["fp_bookkeeping"]["expanded"] = json!(expanded); }
                    }
                }
                row
            }
            NodeKind::Transfer {
                block,
                kind,
                operands,
                edges,
            } => {
                let transfer_kind = if view.explicit(*block) && edges.len() == 2 {
                    TransferKind::Branch
                } else {
                    *kind
                };
                let mut row = json!({"kind":"transfer", "block":block.0,"transfer":transfer(transfer_kind),"invert_display":f.inverted(id),"operands":expr_ids(operands,&mut used),"edges":edges.iter().map(|e|edge(e,&mut used)).collect::<Vec<_>>()});
                // Full reports retain the historical nullable decoration keys.
                // Sparse documents include only evidence actually recovered.
                if report.is_some() {
                    row["dispatch"] = Value::Null;
                    row["fp_predicate"] = Value::Null;
                }
                let recovery = &f
                    .display
                    .site(Site::Term(*block))
                    .expect("transfer")
                    .recovery;
                if let Recovery::Return(lanes) = recovery
                    && matches!(lanes.first(), Some(ReturnLane::State(..)))
                {
                    row["return_state"] = Value::Array(lanes.iter().filter_map(|lane| {
                        let ReturnLane::State(reg, width, value) = *lane else { return None };
                        used.extend(value);
                        registers.insert(reg);
                        Some(json!({"register":reg.0, "width_bits":width.bits(), "value":value.map(|id|id.0)}))
                    }).collect());
                }
                if let Recovery::Call(call) = recovery
                    && let Some(d) = &call.dispatch
                {
                    used.insert(d.base);
                    row["dispatch"] = json!({
                        "base": operand(f, d.base), "vptr_offset": d.vptr, "slot_offset": d.offset,
                        "field":d.field.as_ref().map(|field| json!({
                            "name":field.name, "type":field.ty, "evidence":field.evidence,
                            "alternatives":field.alternatives,
                        })),
                    });
                } else if let Recovery::Predicate(Predicate::Float {
                    lhs, rhs, format, ..
                }) = recovery
                {
                    used.extend([*lhs, *rhs]);
                    // Predicates describe edges[0]; planner and user inversions
                    // affect display order only, never the canonical edge array.
                    row["fp_predicate"] = json!({
                        "operator":f.metadata.fp_predicates[block][0],
                        "lhs":operand(f, *lhs), "rhs":operand(f, *rhs),
                        "format":match format { ir_core::ast::FpFormat::F32 => "f32", ir_core::ast::FpFormat::F64 => "f64" },
                    });
                }
                row
            }
        };
        row["id"] = json!(id.0);
        row["parent"] = json!(node.parent.map(|p| p.0));
        let children = keep(&node.children);
        if !sparse || !children.is_empty() { row["children"] = json!(children); }
        let comment = f.node_comment(id);
        if !sparse || comment.is_some() { row["comment"] = json!(comment); }
        if !sparse || f.collapsed(id) { row["collapsed"] = json!(f.collapsed(id)); }
        row["origins"] = json!({"sites":origins.sites.iter().copied().map(site).collect::<Vec<_>>(),"values":origins.values.iter().map(|v|v.0).collect::<Vec<_>>(),"pcs":origins.pcs.iter().copied().map(addr).collect::<Vec<_>>()});
        nodes.push(row);
    };
    (0..f.nodes.len())
        .map(NodeId)
        .filter(selected)
        .for_each(emit);
    let expressions: Vec<_> = used
        .into_iter()
        .map(|id| {
            let e = &f.expressions[id.0];
            let mut row = match &e.kind {
                ExprKind::Literal(b) => json!({"kind":"literal", "value":b.to_string()}),
                ExprKind::Value {
                    id: value,
                    definition,
                } => {
                    let def = match definition {
                        DefSite::FunctionParam => json!({"kind":"function_param"}),
                        DefSite::BlockParam(b) => json!({"kind":"block_param", "block":b.0}),
                        DefSite::InstResult { block, inst } => {
                            json!({"kind":"instruction", "site":site(Site::Inst(*block,*inst))})
                        }
                    };
                    json!({"kind":"value", "value_id":value.0, "definition":def})
                }
            };
            row["id"] = json!(id.0);
            row["width_bits"] = json!(e.width.bits());
            let name = f.expression_name(id);
            if !sparse || name.is_some() { row["name"] = json!(name); }
            if !sparse || f.expanded(id) { row["expanded"] = json!(f.expanded(id)); }
            let hint = f.display_hint(id);
            if !sparse || hint.is_some() {
                row["hint"] = json!(hint.map(|h| json!({"kind":h.kind(),"text":h.text()})));
            }
            row
        })
        .collect();
    let site_rows: Vec<_> = sites.into_iter().map(|s| {
        let row = &map.sites[&s];
        let mut result = json!({"site":site(s), "statement":row.statement.0, "disposition":disposition(row.disposition), "nodes":keep(&row.nodes)});
        let external = !selected(&row.statement);
        if !sparse || external { result["external_owner"] = json!(external); }
        result
    }).collect();
    let value_rows: Vec<_> = values
        .into_iter()
        .map(|v| json!({"value":v.0,"nodes":keep(map.for_value(v))}))
        .collect();
    let pc_rows: Vec<_> = pcs
        .into_iter()
        .map(|pc| json!({"address":addr(pc),"nodes":keep(map.for_pc(pc))}))
        .collect();
    let diagnostics: Vec<_> = f.diagnostics().iter().filter(|d| d.function != subject.entry)
        .chain(f.display.diagnostics())
        .map(|d| {
            let (kind, detail) = schema::diagnostic(&d.kind);
            json!({"function":addr(d.function), "source":addr(d.source), "target":d.target.map(addr), "kind":kind, "detail":detail})
        }).collect();
    let limits = subject.limits;
    let annotation = f.proof_annotation().map(|a| json!({"note":a.note,"source":schema::source(a.authority.source),"scope":a.authority.scope,"validity":schema::validity(a.authority.validity),"completeness":schema::completeness(a.authority.completeness),"premises":a.authority.premises,"descriptive_only":true}));
    use crate::dossier::ReadonlyContract;
    let readonly = match subject.readonly_contract {
        ReadonlyContract::Supplied => json!({"kind":"supplied"}),
        ReadonlyContract::LoadBound => json!({"kind":"load_bound"}),
        ReadonlyContract::Eval { relro, initial_data } => json!({"kind":"eval", "relro":relro, "initial_data":initial_data}),
    };
    let mut result = json!({"subject":{"entry":addr(subject.entry), "body_id":digest(subject.body_id.digest()), "context":digest(subject.context.digest()), "source":source,"target":subject.target.identity(),"readonly_contract":readonly,"assume_aligned_loads":subject.assume_aligned_loads,"mxcsr":subject.mxcsr,"limits":{"functions":limits.max_functions,"blocks":limits.max_blocks_per_function,"indirect_targets":limits.max_indirect_targets}},
        "assumptions":{"unobserved_immutable_reads":f.display.policy().unobserved_immutable_reads, "aligned_loads":subject.assume_aligned_loads, "mxcsr":subject.mxcsr},
        "strict":f.strict(),"presentation_revision":f.presentation_revision(),"root":f.root.0,"nodes":nodes,"expressions":expressions,"zoom":projection,"boundary_edges":boundary,
        "provenance":{"sites":site_rows,"values":value_rows,"pcs":pc_rows},"proof":proof(f),"annotation":annotation,"diagnostics":diagnostics,"accounting_verified":true});
    if sparse {
        let bank = subject.target.bank();
        result["registers"] = Value::Object(registers.into_iter().map(|reg| {
            let name = bank.name(reg).map_or_else(|| format!("r#{}", reg.0), str::to_owned);
            (reg.0.to_string(), Value::String(name))
        }).collect());
    }
    result
}
fn document(f: &DecompFunc, zoom: Option<&Zoom<'_>>) -> io::Result<String> {
    let doc = super::Envelope {
        target: f.subject().target.identity(),
        view: f.witnesses.view,
        frame: f.witnesses.frame,
        memory: f.body().observation().memory(),
        strict: f.strict(),
        type_notice: f.type_notice.as_deref(),
    }
    .document(vec![function(f, zoom, None)]);
    if f.strict { serde_json::to_string_pretty(&doc) } else { serde_json::to_string(&doc) }
        .map_err(io::Error::other)
}
impl DecompFunc {
    pub fn to_json(&self) -> io::Result<String> {
        document(self, None)
    }
}
impl Zoom<'_> {
    pub fn to_json(&self) -> io::Result<String> {
        document(self.function, Some(self))
    }
}
