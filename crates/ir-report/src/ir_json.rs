//! Versioned, ordered L1 export. Index results corroborate sites; they never replace L1.
use std::{collections::{BTreeMap, BTreeSet}, io::{self, Write}};

use ir_analysis::{Node, discover::EdgeEvidence, extract::destination, layout::Layout, value::AbsVal, view::IrView};
use ir_core::{ast::*, provenance::{Address, Provenance, Site}};
use ir_index::SiteKind;
use serde_json::{Value, json};

use crate::{brief::indexed, dossier::Input};

pub const VERSION: u32 = 1;

/// Write one object. Stream the functions and blocks so a bounded writer does not
/// need to hold the full export in memory. All lists have a deterministic order.
pub fn write(out: &mut impl Write, input: &Input<'_>) -> io::Result<()> {
    write_with_header(out, input, None, None)
}

/// Add premises for a verified executable specialization, without changing ordinary exports.
pub fn write_specialized(out: &mut impl Write, input: &Input<'_>, premises: &Value) -> io::Result<()> {
    write_with_header(out, input, Some(premises), None)
}

/// Include a standalone optimization report without buffering the function bodies.
pub fn write_optimized(out: &mut impl Write, input: &Input<'_>, report: Value) -> io::Result<()> {
    write_with_header(out, input, None, Some(report))
}

fn write_with_header(out: &mut impl Write, input: &Input<'_>, specialization: Option<&Value>, opt_report: Option<Value>) -> io::Result<()> {
    indexed::validate(input)?;
    indexed::validate_pseudo_placement(input)?;
    let layout = Layout::build(input.analysis).map_err(io::Error::other)?;
    let reg = |id: RegId| json!({"id":id.0,"name":input.supplements.reg_names.and_then(|lookup|lookup(id))});
    let mut header = json!({
        "ir_json_version": VERSION, "module": input.module, "isa": input.isa, "abi": input.abi_name,
        "pointer_width_bits": input.abi.pointer_width.bits(),
        "abi_registers": {"argument_candidates":input.abi.all_arg_registers().map(reg).collect::<Vec<_>>(),
            "return_candidates":input.abi.all_result_registers().map(reg).collect::<Vec<_>>()},
        "contracts": {
            "view": format!("{:?}", input.view), "frame": format!("{:?}", input.frame),
            "memory": format!("{:?}", input.memory),
            "image": {"origin":input.image.origin,"sha1":input.image.digest,
                "readonly":input.image.readonly.iter().map(|(start, data)| json!({"start":hex(*start),"length":data.len()})).collect::<Vec<_>>(),
                "mappings":input.image.mappings.iter().map(|mapping|json!({"address":address(mapping.guest),"file_offset":mapping.file_offset,"length":mapping.len})).collect::<Vec<_>>()},
            "assume_aligned_loads":input.supplements.assume_aligned_loads,
            "assume_default_mxcsr":input.supplements.assume_default_mxcsr == ir_index::MxcsrAssumption::DefaultControlsAtOpSites,
            "declared":input.supplements.declared_contracts,
            "proved_receipt":[],
            "summary_projection":null,
        },
    });
    if let Some(premises) = specialization {
        header["contracts"]["specialization"] = premises.clone();
    }
    if let Some(report) = opt_report {
        header["opt_report"] = report;
    }
    open_array(out, &header, "functions")?;
    let mut edges = input.discovery.edges().iter().peekable();
    let mut first = true;
    for (&entry, f) in input.functions {
        if input.supplements.report_roots.is_some_and(|roots| !roots.contains(&entry)) { continue; }
        comma(out, &mut first)?;
        let ty = |node: Node| type_info(&layout, node);
        let signature = input.analysis.signatures.get(&entry).map(|signature| {
            let ports = |ports: &BTreeMap<RegId, Node>| ports.iter().map(|(&id, &node)| {
                json!({"register":reg(id),"type":ty(node)})
            }).collect::<Vec<_>>();
            json!({"observed_live_in_regs":ports(&signature.inputs),"possible_result_regs":ports(&signature.outputs),
                "explicit_params":signature.params.iter().copied().map(ty).collect::<Vec<_>>(),
                "explicit_returns":signature.returns.iter().copied().map(ty).collect::<Vec<_>>()})
        });
        let source = input.provenance.get(&entry);
        let ranges = input.analysis.ranges.get(&entry);
        let binding = |binding: &Binding, block: Option<BlockId>| {
            let fact = block.and_then(|block| ranges?.operand(block, &Operand::Value(binding.id)));
            let node = input.analysis.values.get(&(entry, binding.id));
            json!({"id":binding.id.0,"width_bits":binding.width.bits(),
                "bounds_at_block_exit":fact.map(bounds),"type":node.map(|&node|ty(node))})
        };
        let widths: BTreeMap<_, _> = f.params.iter().chain(f.blocks.iter().flat_map(|b| {
            b.params.iter().chain(b.insts.iter().flat_map(|i| &i.results))
        })).map(|binding| (binding.id, binding.width)).collect();
        let arg = |arg: &Operand| match arg {
            Operand::Imm(bits) => literal(bits),
            Operand::Value(id) => json!({"kind":"value","id":id.0,"width_bits":widths[id].bits()}),
        };
        let args = |values: &[Operand]| values.iter().map(arg).collect::<Vec<_>>();
        let indexed = input.supplements.index.and_then(|index| index.summary(entry));
        let indexed_sites = indexed.and_then(|row| row.joined().indirect_sites.as_ref());
        // Indexed block IDs belong to the snapshot's discovery, not this view.
        let machine_body = !input.discovery.is_declared(entry);
        let mut sites_by_source: Vec<_> = indexed_sites.filter(|_| machine_body).into_iter().flatten().enumerate()
            .filter_map(|(n, site)| Some((site.source?, n, site))).collect();
        sites_by_source.sort_unstable_by_key(|&(pc, n, _)| (pc, n));
        let jumps = input.discovery.indirect_jumps(entry);
        let folded = input.discovery.folded_computed_calls(entry);
        let canonical_sites = input.view == IrView::Canonical;
        // Discovery retains the original sites even when a switch became
        // branches or a register call folded to an immediate.
        let jump_sites: BTreeSet<_> = jumps.iter().map(|jump| (jump.window, jump.site)).collect();
        let canonical = input.discovery.function(&entry);
        let folded_call = |block| folded.binary_search_by_key(&block, |&(site, _)| site).is_ok();
        let computed_call = |block: BlockId| {
            folded_call(block) || canonical.and_then(|f| f.blocks.get(block.0 as usize)).is_some_and(|b|
                matches!(b.term, Term::Call { .. }) && destination(&b.term).is_none())
        };
        let canonical_source = input.discovery.source(&entry);
        let transfer_sources = |blocks: &mut dyn Iterator<Item = BlockId>| -> BTreeSet<_> {
            if sites_by_source.is_empty() { return BTreeSet::new(); }
            blocks.filter_map(|block| canonical_source?.transfer(block)).collect()
        };
        let jump_blocks: BTreeSet<_> = jumps.iter().flat_map(|jump| jump.block.into_iter().chain(jump.residual)).collect();
        let jump_sources = transfer_sources(&mut jump_blocks.iter().copied());
        let calls_at = |function: &Function, provenance: Option<&Provenance>, include: &dyn Fn(BlockId) -> bool| {
            let mut calls = BTreeMap::new();
            if !sites_by_source.is_empty() && let Some(provenance) = provenance {
                for (n, b) in function.blocks.iter().enumerate() {
                    if !matches!(b.term, Term::Call { .. }) { continue; }
                    let block = BlockId(n as u32);
                    if include(block) && let Some(bundle) = provenance.get(&Site::Term(block)) {
                        for inst in bundle.iter() {
                            calls.entry(inst.address).and_modify(|unique| {
                                if *unique != Some(block) { *unique = None; }
                            }).or_insert(Some(block));
                        }
                    }
                }
            }
            calls
        };
        let canonical_calls = canonical.map(|f| calls_at(f, canonical_source, &|_| true)).unwrap_or_default();
        let canonical_computed = canonical.map(|f| calls_at(f, canonical_source, &computed_call)).unwrap_or_default();
        let rewritten_calls = (!canonical_sites).then(|| calls_at(f, source, &|_| true));
        while edges.next_if(|edge| edge.function < entry).is_some() {}
        let live_indirect_edges = std::iter::from_fn(|| edges.next_if(|edge| edge.function == entry))
            .filter(|edge| {
                if jump_sites.contains(&(edge.window, edge.site)) { return true; }
                let Some(Site::Term(block)) = edge.analysis_site else { return false; };
                let Some(term) = canonical.and_then(|f| f.blocks.get(block.0 as usize)).map(|b| &b.term) else { return false; };
                match term {
                    Term::Call { .. } => destination(term).is_none() || computed_call(block),
                    Term::IndirectJump { .. } => edge.evidence != EdgeEvidence::ObservedReturn,
                    Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) | Term::TrapExit(_) => false,
                }
            }).map(|edge|json!({
                "source":address(edge.source),"target":address(edge.target),"window":address(edge.window),
                "window_site":edge.site,"canonical_site":edge.analysis_site,"evidence":evidence(edge.evidence)
            })).collect::<Vec<_>>();
        let function = json!({
            "entry":address(input.supplements.display_entry(entry)), "name":input.supplements.project.and_then(|p|p.function_name(entry))
                .or_else(|| input.supplements.names?.get(&entry).map(String::as_str)).unwrap_or(&f.name),
            "ir_name":f.name, "entry_block":0, "abi_signature":signature,
            "parameters":f.params.iter().map(|p|binding(p, None)).collect::<Vec<_>>(),
            "return_width_bits":f.returns.iter().map(|w|w.bits()).collect::<Vec<_>>(),
            "declared_contract":input.supplements.declared_evidence(input.discovery, entry),
            "proved_receipt":null,
            "live_indirect_edges":live_indirect_edges,
            "live_indirect_jumps":jumps.iter().map(|jump|json!({
                "source":jump.source.map(address),"window":address(jump.window),"window_site":jump.site,
                "canonical_block":jump.block,"canonical_residual_block":jump.residual,"originally_constant":jump.constant,
                "exhaustive_targets":jump.exhaustive_targets.as_ref().map(|targets|targets.iter().copied().map(address).collect::<Vec<_>>())
            })).collect::<Vec<_>>(),
            "canonical_folded_computed_calls":folded.iter().map(|&(block,target)|json!({
                "block":block,"target":address(target)
            })).collect::<Vec<_>>(),
            "indexed_indirect_sites":indexed_sites,
            "indexed_indirect_edges":indexed.filter(|row|row.joined().indirect_sites.is_none()).map(|row|row.joined().calls.iter()
                .filter(|edge|edge.kind.indirect_confidence().is_some()).collect::<Vec<_>>()),
        });
        open_array(out, &function, "blocks")?;
        for (n, b) in f.blocks.iter().enumerate() {
            if n != 0 { out.write_all(b",")?; }
            let block = BlockId(n as u32);
            let term_site = Site::Term(block);
            let edge = |edge: &Edge| json!({"block":edge.block.0,"args":args(&edge.args)});
            let term = match &b.term {
                Term::Jump(to) => json!({"op":"jump","edge":edge(to)}),
                Term::BranchIf { cond, yes, no } => json!({"op":"branch_if","condition":arg(cond),"yes":edge(yes),"no":edge(no)}),
                Term::Call { context, target, continuation } => json!({"op":"call","context":arg(context),"target":arg(target),"continuation":edge(continuation)}),
                Term::IndirectJump { context, target } => json!({"op":"indirect_jump","context":arg(context),"target":arg(target)}),
                Term::Return(values) => json!({"op":"return","args":args(values)}),
                Term::TrapExit(reason) => json!({"op":"trap_exit","reason":reason.to_string()}),
            };
            let indirect_call = (matches!(&b.term, Term::Call { .. }) && destination(&b.term).is_none())
                || canonical_sites && computed_call(block);
            let call_evidence = indirect_call.then(|| json!({
                "resolved_target": input.analysis.calls.get(&(entry, block)).and_then(|call|call.target).map(address)
            }));
            let mut row = json!({"id":n,"reachable_terminator":ranges.map(|r|r.reachable(block)),
                "parameters":b.params.iter().map(|p|binding(p, Some(block))).collect::<Vec<_>>(),
                "terminator":term,"terminator_provenance":provenance(source, term_site),"live_indirect_call":call_evidence});
            if !sites_by_source.is_empty()
                && let Some(bundle) = source.and_then(|p| p.get(&term_site))
                && let Some(inst) = bundle.first()
            {
                let pc = inst.address.into();
                let start = sites_by_source.partition_point(|&(source, _, _)| source < pc);
                if sites_by_source.get(start).is_some_and(|&(source, _, _)| source == pc) {
                    let sites = sites_by_source[start..].iter().take_while(|&&(source, _, _)| source == pc);
                    let direct = destination(&b.term);
                    let canonical_call = canonical_calls.get(&inst.address).copied().flatten();
                    let computed_origin = canonical_computed.get(&inst.address).copied().flatten();
                    let unique_rewrite = rewritten_calls.as_ref().is_some_and(|calls| calls.get(&inst.address) == Some(&Some(block)));
                    let computed = matches!(&b.term, Term::Call { .. }) && if canonical_sites {
                        computed_origin == Some(block)
                    } else {
                        unique_rewrite && computed_origin.is_some() && computed_origin == canonical_call
                            && computed_origin.and_then(|origin| canonical_source?.transfer(origin))
                                .is_some_and(|original| source.and_then(|p| p.transfer(block)) == Some(original))
                    };
                    let unique_call = canonical_call.is_some_and(|origin| {
                        (if canonical_sites { origin == block } else { unique_rewrite })
                            && bundle.iter().all(|inst| canonical_calls.get(&inst.address) == Some(&Some(origin))
                                && rewritten_calls.as_ref().is_none_or(|calls| calls.get(&inst.address) == Some(&Some(block))))
                    });
                    // A direct edge can name a different instruction in the same transfer bundle (e.g. Thumb BL).
                    let trampoline = unique_call && sites.clone().any(|&(_, _, site)| site.kind == SiteKind::TrampolineCall)
                        && direct.is_some_and(|target| {
                            let Some(index) = input.supplements.index else { return false; };
                            let mut destinations = bundle.iter().flat_map(|inst| index.call_candidates_at(entry, inst.address))
                                .filter(|edge| matches!(edge.kind, ir_index::EdgeKind::Direct | ir_index::EdgeKind::DirectExternal))
                                .map(|edge| edge.target);
                            let target = target.into();
                            destinations.next() == Some(target) && destinations.all(|at| at == target)
                        });
                    let recovered_jump = if canonical_sites { jump_blocks.contains(&block) }
                        else { source.and_then(|p| p.transfer(block)).is_some_and(|t| jump_sources.contains(&t)) };
                    let jump = match &b.term {
                        Term::IndirectJump { context, target } =>
                            !matches!((context, target), (Operand::Imm(_), Operand::Imm(_))) || recovered_jump,
                        Term::Jump(_) | Term::BranchIf { .. } => recovered_jump,
                        Term::Call { .. } | Term::Return(_) | Term::TrapExit(_) => false,
                    };
                    let matched: Vec<_> = sites.filter(|&&(_, _, site)| match site.kind {
                        SiteKind::ComputedCall => computed,
                        SiteKind::TrampolineCall => trampoline,
                        SiteKind::IndirectJump => jump,
                    })
                        .map(|&(_, _, site)| json!(site)).collect();
                    if !matched.is_empty() { row["indexed_indirect_sites"] = Value::Array(matched); }
                }
            }
            open_array(out, &row, "instructions")?;
            for (i, inst) in b.insts.iter().enumerate() {
                if i != 0 { out.write_all(b",")?; }
                let (op, attributes) = operation(&inst.op);
                serde_json::to_writer(&mut *out, &json!({"id":i,"op":op,"attributes":attributes,"args":args(&inst.args),
                    "results":inst.results.iter().map(|r|binding(r, Some(block))).collect::<Vec<_>>(),
                    "provenance":provenance(source, Site::Inst(block, i))}))?;
            }
            out.write_all(b"]}")?;
        }
        out.write_all(b"]}")?;
    }
    out.write_all(b"]}\n")
}

fn evidence(evidence: EdgeEvidence) -> Value {
    match evidence {
        EdgeEvidence::Direct => json!({"kind":"direct"}),
        EdgeEvidence::RomStatic { exhaustive } => json!({"kind":"rom_static","exhaustive":exhaustive}),
        EdgeEvidence::SatExhaustive => json!({"kind":"sat_exhaustive"}),
        EdgeEvidence::ExternallyResolved { exhaustive } => json!({"kind":"external_resolver","exhaustive":exhaustive}),
        EdgeEvidence::Dynamic(kind) => json!({"kind":"observed_transfer","scope":format!("{kind:?}")}),
        EdgeEvidence::ObservedReturn => json!({"kind":"observed_return"}),
        EdgeEvidence::ProjectHint { origin, kind } => json!({"kind":"project_hint","origin":format!("{origin:?}"),"target_kind":format!("{kind:?}")}),
    }
}

fn open_array(out: &mut impl Write, header: &Value, key: &str) -> io::Result<()> {
    // Only the small object prefix is buffered, never its body.
    let serialized = serde_json::to_string(header)?;
    out.write_all(serialized.strip_suffix('}').expect("object prefix").as_bytes())?;
    write!(out, ",\"{key}\":[")
}

fn comma(out: &mut impl Write, first: &mut bool) -> io::Result<()> {
    if !std::mem::replace(first, false) { out.write_all(b",")?; }
    Ok(())
}

fn hex(value: u64) -> String { format!("{value:#x}") }

fn address(at: Address) -> Value { json!({"context":at.context.0,"pc":hex(at.pc)}) }

fn provenance(source: Option<&Provenance>, site: Site) -> Vec<Value> {
    source.and_then(|source| source.get(&site)).into_iter().flat_map(|bundle| bundle.iter()).map(|inst| {
        const DIGITS: &[u8] = b"0123456789abcdef";
        let mut bytes = String::with_capacity(inst.bytes.len() * 2);
        for &byte in &inst.bytes {
            bytes.push(char::from(DIGITS[usize::from(byte >> 4)]));
            bytes.push(char::from(DIGITS[usize::from(byte & 15)]));
        }
        json!({"pc":hex(inst.address.pc),"context":inst.address.context.0,"bytes_hex":bytes})
    }).collect()
}

fn literal(bits: &Bits) -> Value {
    let value = bits.as_biguint().map_or_else(|| hex(bits.low_u64()), |big| format!("0x{big:x}"));
    json!({"kind":"immediate","value":value,"width_bits":bits.width().bits()})
}

fn bounds(fact: AbsVal) -> Value {
    json!({"unsigned":fact.unsigned().map(|(lo,hi)|[hex(lo),hex(hi)]),
        "signed":fact.signed().map(|(lo,hi)|[lo.to_string(),hi.to_string()]),
        "known_zero_one":fact.known_bits().map(|(zero,one)|[hex(zero),hex(one)])})
}

fn type_info(layout: &Layout<'_>, node: Node) -> Value {
    let scalar = layout.scalar(node).map(|s| json!({"kind":format!("{:?}",s.kind),
        "width_bits":s.width.map(|w|w.bits()), "tags":s.tags.iter().map(|tag|format!("{tag:?}")).collect::<Vec<_>>()}));
    json!({"node":node.0,"scalar":scalar,"shape":layout.shape(node).map(|s|s.id.0),
        "interior":layout.interior_view(node).map(|v|json!({"shape":v.root.0,"offset":v.offset}))})
}

fn operation(op: &Op) -> (&'static str, Value) {
    let width = |w: Width| json!({"width_bits":w.bits()});
    let reg = |reg: RegId, w: Width| json!({"register":reg.0,"width_bits":w.bits()});
    let port = |id, w: Width| json!({"port":id,"width_bits":w.bits()});
    let access = |a: Access| json!({"width_bits":a.width.bits(),"endian":a.endian,"alignment_bytes":a.align});
    match op {
        Op::Const(bits) => ("const", literal(bits)),
        Op::Unary(op) => (op.name(), Value::Null),
        Op::Binary(op) => (op.name(), Value::Null),
        Op::Adc => ("adc", Value::Null),
        Op::Sbb => ("sbb", Value::Null),
        Op::Select => ("select", Value::Null),
        Op::Extract { lo, width } => ("extract", json!({"low_bit":lo,"width_bits":width.bits()})),
        Op::Concat => ("concat", Value::Null),
        Op::ZExt(w) => ("zext", width(*w)),
        Op::SExt(w) => ("sext", width(*w)),
        Op::Trunc(w) => ("trunc", width(*w)),
        Op::LaneMap { lane, op } => ("lane_map", json!({"lane_width_bits":lane.bits(),"op":op.name()})),
        Op::ByteSelect => ("byte_select", Value::Null),
        Op::Fp(fp) => floating(*fp),
        Op::ReadReg(id, w) => ("read_reg", reg(*id, *w)),
        Op::WriteReg(id, w) => ("write_reg", reg(*id, *w)),
        Op::ReadMem(a) => ("read_mem", access(*a)),
        Op::WriteMem(a) => ("write_mem", access(*a)),
        Op::ReadInput(id, w) => ("read_input", port(*id, *w)),
        Op::Observe(observer) => match observer {
            ir_core::ast::ObservationOp::RequireConcrete(w) => ("require_concrete", width(*w)),
            ir_core::ast::ObservationOp::RequireValid(s) => ("require_valid", json!({"slot":s.index()})),
            ir_core::ast::ObservationOp::Invalidate(s) => ("invalidate", json!({"slot":s.index()})),
            ir_core::ast::ObservationOp::WriteStatus(s) => ("write_status", json!({"slot":s.index()})),
        },
        Op::Havoc(w) => ("havoc", width(*w)),
        Op::Trap(reason) => ("trap", json!({"reason":reason.to_string()})),
        Op::Barrier(reason) => ("barrier", json!({"reason":reason.to_string()})),
        Op::DeviceRead(id, w) => ("device_read", port(*id, *w)),
        Op::DeviceWrite(id, w) => ("device_write", port(*id, *w)),
    }
}

fn floating(fp: FpInst) -> (&'static str, Value) {
    let (name, integer, convert) = match fp.kind {
        FpKind::Add => ("fadd", None, None), FpKind::Sub => ("fsub", None, None),
        FpKind::Mul => ("fmul", None, None), FpKind::Div => ("fdiv", None, None),
        FpKind::Sqrt => ("fsqrt", None, None), FpKind::Fma => ("ffma", None, None),
        FpKind::Eq => ("feq", None, None), FpKind::Lt => ("flt", None, None),
        FpKind::Le => ("fle", None, None), FpKind::Unordered => ("funordered", None, None),
        FpKind::ToInt { width, signed } => ("ftoi", Some(json!({"width_bits":width.bits(),"signed":signed})), None),
        FpKind::FromInt { width, signed } => ("itof", Some(json!({"width_bits":width.bits(),"signed":signed})), None),
        FpKind::Convert(dst) => ("fconvert", None, Some(dst.width().bits())),
    };
    (name, json!({"format_bits":fp.format.width().bits(),"integer":integer,"convert_to_bits":convert,
        "policy":{"daz":fp.policy.daz,"ftz":fp.policy.ftz,"nan":format!("{:?}",fp.policy.nan),
            "tininess":format!("{:?}",fp.policy.tininess),"trap_subnormal":fp.policy.trap_subnormal}}))
}
