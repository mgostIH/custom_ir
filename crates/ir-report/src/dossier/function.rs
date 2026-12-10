use super::{
    Focus, Input, SliceDirection, address, analyzed_site, frame_contract, hex,
    objects, regs, site, write_row,
};
use ir_analysis::{Node, Signature, effects::{Effects, MemoryRegion, RegionBase}, layout::Layout, slice::{MemoryPolicy, Seed, Slice, SliceGraph}, stride::AddressArithmetic, value::{AbsVal, Relation, SatSample, SatStatus}};
use ir_core::{ast::{BlockId, Operand, Width}, provenance::{Address, Site}};
use serde_json::{Value, json};
use std::{collections::BTreeMap, io::{self, Write}};

const MAX_SAMPLES: usize = 64;

pub(super) fn write(
    out: &mut impl Write,
    input: &Input<'_>,
    layout: &Layout<'_>,
    effects: &BTreeMap<Address, Effects>,
) -> io::Result<()> {
    for (&function, body) in input.functions {
        let effects = &effects[&function];
        let signature = input.analysis.signatures.get(&function);
        let frame = input.analysis.frames.get(&function);
        let counts = input.supplements.saturation.and_then(|m| m.get(&function));
        let canonical = counts.map(|counts| counts.canonical).or_else(|| {
            input.discovery.functions.get(&function).map(|body| {
                body.blocks.iter().map(|block| block.insts.len()).sum::<usize>()
            })
        });
        let project_name = input.supplements.project.and_then(|project| project.function_name(function));
        let declared_bodies: Vec<_> = input.declared_dependencies(function, effects).map(|(entry, evidence)| {
            json!({"entry": address(entry), "evidence": evidence})
        }).collect();
        let proved_receipts: Vec<_> = input.proved_receipt_dependencies(function, effects).map(|(entry, digest)| {
            json!({"entry": address(entry), "sha1": digest})
        }).collect();
        write_row(out, &json!({
            "kind": "function",
            "function": address(function),
            "name": project_name.or_else(|| input.supplements.names.and_then(|names| names.get(&function)).map(String::as_str)),
            "analyzed_ir": super::analyzed_ir(input),
            "declared_contract": !declared_bodies.is_empty(),
            "declared_here": input.discovery.is_declared(function),
            "declared_bodies": declared_bodies,
            "proved_receipt": !proved_receipts.is_empty(),
            "proved_receipt_here": input.discovery.is_proved_receipt(function),
            "proved_receipts": proved_receipts,
            "blocks": body.blocks.len(),
            "signature": signature.map(|signature| present_signature(layout, signature)),
            "l1_ops": {
                "counts_exclude_terminators": true,
                "analyzed": body.blocks.iter().map(|b| b.insts.len()).sum::<usize>(),
                "canonical": canonical,
                "unconditional": counts.map(|counts| counts.unconditional),
                "guided": counts.map(|counts| counts.guided),
            },
            "effects": present_effects(effects, input.analysis.unmodeled.contains(&function), input.abi.pointer_width),
            "stack_web_count": frame.map(|frame| frame.scoped.len()),
        }))?;

        for (access, regions) in [("read", &effects.memory_reads), ("write", &effects.memory_writes)] {
            for region in regions {
                write_row(out, &json!({
                    "kind": "memory_effect",
                    "function": address(function),
                    "access": access,
                    "region": memory_region(region),
                }))?;
            }
        }
        if let Some(frame) = frame {
            let sites = |sites: &[Site]| sites.iter().map(|&site| analyzed_site(input, function, site)).collect::<Vec<_>>();
            for web in &frame.scoped {
                let node = input.analysis.scoped_nodes.get(&(function, web.web_id)).copied();
                let mut row = json!({
                    "kind": "stack_web",
                    "function": address(function),
                    "web_id": web.web_id,
                    "offset": web.offset,
                    "width_bits": web.width.bits(),
                    "frame_contract": frame_contract(frame.contract()),
                    "scope": "non_escaping_on_continuing_paths_under_frame_contract",
                    "node": node.map(|node| present_node(layout, node)),
                    "live_blocks": web.live_blocks.iter().map(|block| block.0).collect::<Vec<_>>(),
                    "reads": sites(&web.reads),
                    "writes": sites(&web.writes),
                });
                if let Some(anchor) = web.realigned {
                    row["realigned"] = json!({"entry_offset": anchor.entry_offset, "alignment": anchor.alignment});
                }
                write_row(out, &row)?;
            }
        }
        if let Some(ranges) = input.analysis.ranges.get(&function) {
            for (index, _) in body.blocks.iter().enumerate() {
                let block = BlockId(index as u32);
                let mut facts = ranges.relations(block);
                let comparisons: Vec<_> = facts.by_ref().take(MAX_SAMPLES).map(|(lhs, rhs, relation)| {
                    json!({"lhs": lhs.0, "rhs": rhs.0, "relation": relation_name(relation)})
                }).collect();
                if !comparisons.is_empty() {
                    write_row(out, &json!({
                        "kind": "relations",
                        "function": address(function),
                        "witness_site": analyzed_site(input, function, Site::Term(block)),
                        "scope": "at_reachable_block_terminator",
                        "certainty": "proved_outer_fact",
                        "comparisons": comparisons,
                        "comparisons_omitted": facts.count(),
                    }))?;
                }
            }
        }
    }
    for sample in input.supplements.sat {
        write_sat_sample(out, input, sample)?;
    }
    write_foci(out, input)
}

fn present_signature(layout: &Layout<'_>, signature: &Signature) -> Value {
    let registers = |regs: &BTreeMap<ir_core::ast::RegId, Node>| regs.iter().map(|(&reg, &node)| {
        json!({ "reg": reg.0, "type": present_node(layout, node) })
    }).collect::<Vec<_>>();
    let values = |nodes: &[Node]| nodes.iter().map(|&node| present_node(layout, node)).collect::<Vec<_>>();
    json!({
        "certainty": "abi_conditional_evidence",
        "observed_live_in_regs": registers(&signature.inputs),
        "possible_result_regs": registers(&signature.outputs),
        "explicit_params": values(&signature.params),
        "explicit_returns": values(&signature.returns),
    })
}

fn present_node(layout: &Layout<'_>, node: Node) -> Value {
    json!({
        "id": node.0,
        "scalar": layout.scalar(node).map(objects::scalar),
        "view": objects::node_view(layout, node),
    })
}

fn present_effects(effects: &Effects, unmodeled: bool, pointer: Width) -> Value {
    let unmodeled_transfer = effects.unknown_call || effects.unresolved_indirect;
    // These are may-flags for explicit operations; handlers are not analyzed.
    // A trap that ends the modeled execution is not among them; one the code
    // runs on from is. An instruction the lifter did not model does not end
    // it either, and nothing after it is listed.
    let opaque = effects.device_read || effects.device_write || effects.barrier || effects.trap_resumes || unmodeled;
    let extra_state = unmodeled_transfer || opaque;
    let unknown_memory_read = extra_state || effects.unknown_memory_read;
    let unknown_memory_write = extra_state || effects.unknown_memory_write;
    let op_status = |observed| {
        if observed {
            "may"
        } else if unmodeled_transfer {
            "unknown"
        } else {
            "absent_in_modeled_ir"
        }
    };
    let coverage = |unknown| if unknown { "unknown_additional" } else { "complete_for_scope" };
    json!({
        "scope": "presented_l1_and_transitively_modeled_abi_calls",
        "effect_kind": "may",
        "read_regs": regs(&effects.register_inputs),
        "register_scope": "explicit_accesses_not_implicit_fault_snapshots",
        "write_regs": regs(&effects.register_outputs),
        "preserved_entry_regs": regs(&effects.preserved_registers),
        "register_coverage": coverage(extra_state),
        "memory_read_count": effects.memory_reads.len(),
        "immutable_read_count": effects.immutable_reads.len(),
        "immutable_read_sites": effects.immutable_reads.iter().take(MAX_SAMPLES).map(|&(function, where_)| {
            json!({"function": address(function), "site": site(where_)})
        }).collect::<Vec<_>>(),
        "immutable_read_sites_omitted": effects.immutable_reads.len().saturating_sub(MAX_SAMPLES),
        "memory_write_count": effects.memory_writes.len(),
        "out_writes": effects.out_writes.iter().filter_map(|field| ir_index::OutWrite::from_analysis(field, pointer)).collect::<Vec<_>>(),
        "out_writes_scope": (!effects.out_writes.is_empty()).then(|| json!({
            "at_every_modeled_return": true,
            "where_address_is_a_multiple_of_its_size": true,
            "where_destination_is_plain_ram_one_address_per_byte_keeping_what_is_written": true,
            "required_link_mode": effects.out_write_mode(),
            "private_stack_values": effects.guarded,
        })),
        "memory_read_coverage": coverage(unknown_memory_read),
        "memory_write_coverage": coverage(unknown_memory_write),
        "unknown_memory_read": unknown_memory_read,
        "unknown_memory_write": unknown_memory_write,
        "unknown_call": effects.unknown_call,
        "unresolved_indirect": effects.unresolved_indirect,
        "opaque_host_effects_unknown": opaque,
        "direct_callees": effects.direct_callees.iter().copied().map(address).collect::<Vec<_>>(),
        "transitive_callees": effects.transitive_callees.iter().copied().map(address).collect::<Vec<_>>(),
        "device_read": op_status(effects.device_read),
        "device_write": op_status(effects.device_write),
        "trap": op_status(effects.trap),
        "unmodeled_instruction": unmodeled,
        "barrier": op_status(effects.barrier),
        "read_input": op_status(effects.read_input),
    })
}

fn memory_region(region: &MemoryRegion) -> Value {
    let base = region_base(region.base);
    json!({
        "base": base,
        "byte_offset": region.offset,
        "address_width_bits": region.address_width.bits(),
        "access_width_bits": region.width.bits(),
        "arithmetic": address_arithmetic(region.arithmetic, region.address_width),
        "stride": region.stride.map(|stride| json!({
            "byte_step": stride.step,
            "index_unsigned_inclusive": stride.index_bounds.map(|(lo, hi)| [hex(lo), hex(hi)]),
        })),
    })
}

fn region_base(base: RegionBase) -> Value {
    match base {
        RegionBase::Global(base) => json!({"kind": "absolute", "address": hex(base)}),
        RegionBase::Register(reg) => json!({"kind": "entry_register", "reg": reg.0}),
        RegionBase::Parameter(index) => json!({"kind": "ir_parameter", "index": index}),
        RegionBase::Stack => json!({"kind": "entry_stack_pointer"}),
        RegionBase::Fresh(site) => json!({"kind": "fresh_allocation", "block": site.block, "register": site.register.0, "min_bytes": site.min_bytes}),
        // A word some load read from the cell during the activation: not the
        // cell's bytes and not a fixed address.
        RegionBase::Loaded(cell) => json!({"kind": "loaded_pointer", "cell": hex(cell.address), "cell_width_bits": cell.width.bits()}),
        // As above, read from a cell that has no one constant address: at a
        // displacement from its own base (itself perhaps a pointer read
        // through cells), or some cell of a sequence.
        RegionBase::LoadedFrom(slot) => {
            let (cell, last) = (slot.cell(), slot.last());
            json!({
                "kind": "loaded_pointer_slot",
                "cell_base": region_base(cell.base),
                "cell_byte_offset": last.offset,
                "cell_arithmetic": address_arithmetic(last.arithmetic, last.address),
                "cell_byte_step": (last.step != 0).then_some(last.step),
                "cell_width_bits": last.width.bits(),
                "repeated": last.repeated,
            })
        }
    }
}

fn address_arithmetic(arithmetic: AddressArithmetic, address_width: Width) -> Value {
    match arithmetic {
        AddressArithmetic::Native => json!({
            "kind": "native_modulo",
            "modulus_bits": address_width.bits(),
        }),
        AddressArithmetic::SignExtended { word, outer_offset } => json!({
            "kind": "sign_extended_word_modulo",
            "word_bits": word.bits(),
            "outer_byte_offset": outer_offset,
            "outer_modulus_bits": address_width.bits(),
        }),
    }
}

fn relation_name(relation: Relation) -> &'static str {
    match relation {
        Relation::Ult => "ult",
        Relation::Ule => "ule",
        Relation::Slt => "slt",
        Relation::Sle => "sle",
        Relation::Eq => "eq",
        Relation::Ne => "ne",
    }
}

fn abs_value(value: AbsVal) -> Value {
    json!({
        "width_bits": value.width().bits(),
        "known_bits": value.known_bits().map(|(zero, one)| json!({"zero": hex(zero), "one": hex(one)})),
        "unsigned_inclusive": value.unsigned().map(|(lo, hi)| [hex(lo), hex(hi)]),
        "signed_inclusive": value.signed().map(|(lo, hi)| [lo.to_string(), hi.to_string()]),
    })
}

fn operand(value: &Operand) -> Value {
    match value {
        Operand::Value(id) => json!({"kind": "ssa", "id": id.0}),
        Operand::Imm(bits) => json!({
            "kind": "immediate",
            "width_bits": bits.width().bits(),
            "bits": bits.as_biguint().map_or_else(|| hex(bits.low_u64()), hex),
        }),
    }
}

fn write_sat_sample(out: &mut impl Write, input: &Input<'_>, sample: &SatSample) -> io::Result<()> {
    let (status, certainty) = match sample.status {
        SatStatus::Unreachable => ("unreachable", "proved_unreachable"),
        SatStatus::NotProjected => ("not_projected", "baseline_only"),
        SatStatus::Partial => ("partial", "sound_outer_bounds"),
        SatStatus::Complete => ("complete", "optimal_for_projection"),
    };
    write_row(out, &json!({
        "kind": "sat_sample",
        "function": address(sample.function),
        "witness_site": analyzed_site(input, sample.function, Site::Term(sample.block)),
        "scope": "scalar_at_block_terminator_under_projection_contract",
        "operand": operand(&sample.operand),
        "status": status,
        "stopped": sample.stopped,
        "certainty": certainty,
        "baseline": sample.baseline.map(abs_value),
        "outer": sample.outer.map(abs_value),
        "projection_exact": sample.projection_exact,
        "queries": sample.calls,
        "witnesses": sample.witnesses.iter().take(MAX_SAMPLES).map(|&bits| hex(bits)).collect::<Vec<_>>(),
        "witnesses_omitted": sample.witnesses.len().saturating_sub(MAX_SAMPLES),
    }))
}

fn policy_name(policy: MemoryPolicy<'_>) -> &'static str {
    match policy {
        MemoryPolicy::Generic => "generic_shared_bus",
        MemoryPolicy::PlainRam { .. } => "plain_byte_ram",
    }
}

fn policy_frame(policy: MemoryPolicy<'_>) -> Option<&ir_analysis::frame::Frame> {
    match policy {
        MemoryPolicy::Generic => None,
        MemoryPolicy::PlainRam { frame } => frame,
    }
}

fn write_foci(out: &mut impl Write, input: &Input<'_>) -> io::Result<()> {
    let mut requests: Vec<_> = input.supplements.focus.iter().collect();
    requests.sort_by_key(|focus| (focus.function, policy_name(focus.policy), focus.seed, focus.direction, focus.label));
    let mut cached = None;
    for request in requests {
        let policy = request.policy;
        let key = (request.function, policy_name(policy), policy_frame(policy).map(std::ptr::from_ref));
        if cached.as_ref().is_none_or(|(last, _)| *last != key) {
            let graph = input.functions.get(&request.function).ok_or_else(|| "focus function is not analyzed".to_owned())
                .and_then(|body| SliceGraph::with_policy(body, policy));
            cached = Some((key, graph));
        }
        let graph = &cached.as_ref().expect("focus graph entry installed").1;
        let result = graph.as_ref().map_err(Clone::clone).and_then(|graph| match request.direction {
            SliceDirection::Backward => graph.backward(Seed::Site(request.seed)),
            SliceDirection::Forward => graph.forward(Seed::Site(request.seed)),
        });
        write_focus(out, input, request, result)?;
    }
    Ok(())
}

fn write_focus(out: &mut impl Write, input: &Input<'_>, request: &Focus<'_>, result: Result<Slice, String>) -> io::Result<()> {
    let (status, error, dependence) = match result {
        Ok(result) => ("may_dependence", None, Some(present_slice(input, request.function, &result))),
        Err(error) => ("unknown", Some(error), None),
    };
    write_row(out, &json!({
        "kind": "focus_slice",
        "function": address(request.function),
        "label": request.label,
        "direction": match request.direction {
            SliceDirection::Backward => "backward",
            SliceDirection::Forward => "forward",
        },
        "seed": analyzed_site(input, request.function, request.seed),
        "policy": policy_name(request.policy),
        "policy_frame": policy_frame(request.policy).map(|frame| frame_contract(frame.contract())),
        "scope": "if_seed_is_reached_and_succeeds_not_trace_equivalence",
        "status": status,
        "error": error,
        "dependence": dependence,
    }))
}

fn present_slice(input: &Input<'_>, function: Address, slice: &Slice) -> Value {
    let mut named = [0usize; 3];
    let sites: Vec<_> = slice.sites.iter().take(MAX_SAMPLES).map(|&site| {
        let memory_read = slice.memory_reads.contains(&site);
        let input_read = slice.input_reads.contains(&site);
        let opaque = slice.opaque_sites.contains(&site);
        for (count, present) in named.iter_mut().zip([memory_read, input_read, opaque]) {
            *count += usize::from(present);
        }
        json!({
            "witness_site": analyzed_site(input, function, site),
            "memory_read": memory_read,
            "input_read": input_read,
            "opaque": opaque,
        })
    }).collect();
    json!({
        "sites_omitted": slice.sites.len() - sites.len(),
        "sites": sites,
        "memory_reads_omitted": slice.memory_reads.len() - named[0],
        "input_reads_omitted": slice.input_reads.len() - named[1],
        "opaque_sites_omitted": slice.opaque_sites.len() - named[2],
        "blocks": slice.blocks.iter().take(MAX_SAMPLES).map(|block| block.0).collect::<Vec<_>>(),
        "blocks_omitted": slice.blocks.len().saturating_sub(MAX_SAMPLES),
        "input_regs": regs(slice.input_regs.iter().take(MAX_SAMPLES)),
        "input_regs_omitted": slice.input_regs.len().saturating_sub(MAX_SAMPLES),
        "params": slice.params.iter().take(MAX_SAMPLES).map(|param| param.0).collect::<Vec<_>>(),
        "params_omitted": slice.params.len().saturating_sub(MAX_SAMPLES),
        "block_params": slice.block_params.iter().take(MAX_SAMPLES).map(|(block, param)| [block.0, param.0]).collect::<Vec<_>>(),
        "block_params_omitted": slice.block_params.len().saturating_sub(MAX_SAMPLES),
        "entry_memory": slice.entry_memory,
        "other_input_regs": slice.other_input_regs,
        "entry_host_state": slice.entry_host_state,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_analysis::effects::{Link, Slot, SlotBase};

    #[test]
    fn dossier_json_distinguishes_repeated_and_fixed_links() {
        let link = Link { offset: 4, arithmetic: AddressArithmetic::Native, address: Width::B32, width: Width::B32, step: 0, repeated: true };
        let slot = Slot::new(SlotBase::Global(0x1000), &[link, Link { offset: 8, repeated: false, ..link }]).expect("two path segments");
        let json = region_base(RegionBase::LoadedFrom(slot));
        assert_eq!(json["repeated"], false);
        assert_eq!(json["cell_base"]["repeated"], true);
        assert_eq!(json["cell_base"]["cell_byte_offset"], 4);
    }
}
