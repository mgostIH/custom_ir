use std::io::{self, Write};

use ir_report::dossier::write_row;
use serde_json::{Value, json};

use super::{
    Address, BTreeMap, BTreeSet, Bus, Capture, CpuEvent, Discovery, EdgeEvidence, Label,
    LocatedSite, MemoryReport, Module, Observations, Occurrence, Op, Operand, ROWS, Site, Slice,
    SliceGraph, WITNESSES, branch_sites, hardware_slice, instruction,
};

fn address(address: Address) -> Value {
    json!({"context": address.context.0, "pc": format!("{:#x}", address.pc)})
}

fn site(site: Site) -> Value {
    match site {
        Site::Inst(block, inst) => json!({"kind": "inst", "block": block.0, "inst": inst}),
        Site::Term(block) => json!({"kind": "term", "block": block.0}),
    }
}

fn location(module: &Module<'_>, located: LocatedSite) -> Value {
    let pcs = module.provenance[&located.function]
        .get(&located.site)
        .filter(|b| !b.is_empty())
        .map(|bundle| {
            bundle
                .iter()
                .map(|origin| origin.address)
                .collect::<BTreeSet<_>>()
                .into_iter()
                .map(address)
                .collect::<Vec<_>>()
        });
    json!({
        "function": address(located.function), "site": site(located.site), "pcs": pcs,
        "ir_view": "canonical_discovery_l1", "aligned_dynamic_loads_assumed": false,
        "scope": "capture_correlation_not_selected_report",
    })
}

fn sample<T>(items: impl IntoIterator<Item = T>, convert: impl FnMut(T) -> Value) -> Value {
    let mut items = items.into_iter();
    let witnesses: Vec<_> = items.by_ref().take(WITNESSES).map(convert).collect();
    json!({"items": witnesses, "omitted": items.count()})
}

struct Captures<'a> {
    data: &'a [Capture],
    validated_rom_sha1: &'a str,
}

impl Captures<'_> {
    fn identity(&self, capture: usize, step: Option<usize>) -> Value {
        json!({
            "capture": capture + 1,
            "frame": self.data[capture].trace.frame,
            "rom_sha1": self.validated_rom_sha1,
            "step": step.map(|i| i + 1),
        })
    }

    fn occurrence(&self, hit: Occurrence) -> Value {
        self.identity(hit.capture, Some(hit.step))
    }

    fn write_captures(&self, out: &mut impl Write) -> io::Result<()> {
        for (i, data) in self.data.iter().enumerate() {
            write_row(
                out,
                &json!({
                    "kind": "gba_capture",
                    "scope": "recorded_frame_only",
                    "identity": self.identity(i, None),
                    "source": data.path.display().to_string(),
                    "mgba_version": data.trace.version,
                    "keys": format!("{:#05x}", data.trace.keys),
                    "first_pc": address(data.trace.initial.address()),
                    "final_pc": address(data.trace.final_state.address()),
                    "mapped_entry_root": data.root.map(address),
                    "verification": {
                        "scope": "recorded_execution_only_not_static_assumptions",
                        "not_validated": ["aligned_dynamic_loads", "private_stack_mem2reg", "summary_substitutions"],
                        "exit_cpu_ram_and_ordered_bus": ["original_l0", "canonical_precise_faults", "fact_guided_l1", "native_audit"],
                        "exit_cpu_ram_and_ordered_fallbacks": ["native_fast"],
                        "rom_opcodes_checked": data.rom_steps,
                        "replay_only_steps": data.trace.steps.len() - data.rom_steps,
                        "steps": data.replay.steps,
                        "cpu_bus_actions": data.replay.bus,
                        "dma_actions": data.replay.dma,
                        "irq_transitions": data.replay.irq,
                        "audited_native_fast_hits": data.replay.fast_hits,
                    },
                }),
            )?;
        }
        Ok(())
    }

    fn write_transfers(
        &self,
        out: &mut impl Write,
        discovery: &Discovery,
        observed: &Observations,
    ) -> io::Result<()> {
        let admitted: BTreeMap<_, _> = discovery
            .edges()
            .iter()
            .filter_map(|edge| {
                let admission = match edge.evidence {
                    EdgeEvidence::Dynamic(_) => "independently_identified_external_entry",
                    EdgeEvidence::ObservedReturn => "machine_return_witness",
                    EdgeEvidence::Direct
                    | EdgeEvidence::RomStatic { .. }
                    | EdgeEvidence::SatExhaustive
                    | EdgeEvidence::ExternallyResolved { .. }
                    | EdgeEvidence::ProjectHint { .. } => return None,
                };
                Some(((edge.source, edge.target), admission))
            })
            .collect();
        for (&(source, target), witnesses) in &observed.transfers {
            let admission = admitted
                .get(&(source, target))
                .copied()
                .unwrap_or("external_entry_hint_not_admitted");
            write_row(
                out,
                &json!({
                    "kind": "gba_observed_transfer",
                    "certainty": "observed",
                    "scope": "sampled_indirect_transfers_not_exhaustive",
                    "source": address(source),
                    "admission_view": "canonical_discovery_l1",
                    "target": address(target),
                    "admission": admission,
                    "asserts_call": false,
                    "witnesses": sample(witnesses, |w| json!({
                        "occurrence": self.occurrence(w.hit),
                        "prior_sample": w.previous.map(|(at, function)| json!({
                            "occurrence": self.identity(w.hit.capture, w.hit.step.checked_sub(1)),
                            "pc": address(at),
                            "function": address(function),
                        })),
                    })),
                }),
            )?;
        }
        for (&(source, target, reason), hits) in observed.unused.iter().take(ROWS) {
            write_row(
                out,
                &json!({
                    "kind": "gba_observed_transfer",
                    "certainty": "observed",
                    "scope": "sampled_indirect_transfers_not_exhaustive",
                    "admission_view": "canonical_discovery_l1",
                    "source": address(source),
                    "target": address(target),
                    "admission": admitted.get(&(source, target)).copied().unwrap_or("observation_only"),
                    "reason": (!admitted.contains_key(&(source, target))).then_some(reason),
                    "asserts_call": false,
                    "witnesses": sample(hits, |&hit| json!({"occurrence": self.occurrence(hit)})),
                }),
            )?;
        }
        write_row(
            out,
            &json!({
                "kind": "gba_observed_transfer_summary",
                "hinted_pairs": observed.transfers.len(),
                "admitted_pairs": admitted.len(),
                "observation_only_occurrences": observed.unused.iter()
                    .filter(|&(&(source, target, _), _)| !admitted.contains_key(&(source, target)))
                    .map(|(_, hits)| hits.len()).sum::<usize>(),
                "observation_only_groups_omitted": observed.unused.iter().skip(ROWS)
                    .filter(|&(&(source, target, _), _)| !admitted.contains_key(&(source, target))).count(),
            }),
        )
    }

    fn cpu_event(&self, event: &CpuEvent) -> Value {
        json!({
            "occurrence": self.occurrence(event.hit),
            "pc": address(event.address),
            "bus_action": event.bus_index + 1,
            "bus": bus(&event.bus),
        })
    }

    fn write_memory(
        &self,
        out: &mut impl Write,
        module: &Module<'_>,
        memory: &MemoryReport,
    ) -> io::Result<()> {
        write_row(
            out,
            &json!({
                "kind": "gba_hardware_summary",
                "cpu_hardware_events": memory.cpu_total,
                "correlated_cpu_events": memory.correlated,
                "unmatched_cpu_events": memory.cpu_total - memory.correlated,
                "unmatched_reasons": memory.correlation_reasons,
                "cpu_rows_omitted": memory.cpu_total - memory.cpu_rows.len(),
                "dma_transactions": memory.dma.values().map(|entry| entry.0).sum::<usize>(),
                "irq_enter": memory.irq_enter,
                "irq_return": memory.irq_return,
                "slice_selection": "first correlated occurrence per site, address and width for KEYINPUT reads and hardware writes",
                "correlation_view": "capture_correlated_canonical_discovery_l1",
                "slice_rows_omitted": memory.slices.len().saturating_sub(ROWS),
            }),
        )?;
        for event in &memory.cpu_rows {
            write_row(
                out,
                &json!({
                    "kind": "gba_cpu_bus",
                    "certainty": "observed",
                    "scope": "recorded_physical_cpu_bus_transaction",
                    "event": self.cpu_event(event),
                    "correlation": if event.location.is_ok() { "unique_pc_context_width_direction" } else { "unmatched" },
                    "cpu_memory_site": event.location.ok().map(|at| location(module, at)),
                    "correlation_unknown_reason": event.location.err(),
                }),
            )?;
        }
        for (&(channel, _, _), &(count, event)) in &memory.dma {
            write_row(
                out,
                &json!({
                    "kind": "gba_external_dma",
                    "certainty": "observed",
                    "scope": "external_device_transaction_not_a_cpu_memory_instruction",
                    "channel": channel,
                    "count": count,
                    "omitted_occurrences": count - 1,
                    "cpu_memory_site": null,
                    "first": {
                        "occurrence": self.identity(event.capture, event.after.map(|(hit, _)| hit.step)),
                        "position": if event.after.is_some() { "after_step" } else { "initial_boundary" },
                        "after_instruction_pc": event.after.map(|(_, at)| address(at)),
                        "boundary_event": event.boundary_index + 1,
                        "bus": bus(&event.bus),
                    },
                }),
            )?;
        }
        let mut graphs = BTreeMap::new();
        for (&(_, at, _, _), event) in memory.slices.iter().take(ROWS) {
            let body = &module.functions[&at.function];
            let graph = graphs
                .entry(at.function)
                .or_insert_with(|| SliceGraph::new(body));
            let result = graph
                .as_ref()
                .map_err(Clone::clone)
                .and_then(|graph| hardware_slice(body, at.site, graph));
            write_row(
                out,
                &json!({
                    "kind": "gba_hardware_slice",
                    "certainty": "static_may_dependence",
                    "scope": "conditional_on_seed_reached_and_successful_not_trace_reconstruction",
                    "policy": "generic_shared_bus_and_host_state",
                    "direction": if event.bus.write { "backward" } else { "forward" },
                    "observed_seed_event": self.cpu_event(event),
                    "seed_location": location(module, at),
                    "slice": result.as_ref().ok().map(|result| {
                        let seed = result.read_result.map_or_else(
                            || json!({"kind": "store_site"}),
                            |value| json!({"kind": "read_result", "ssa": value.0}),
                        );
                        let slice = &result.primary;
                        let writes = slice.sites.iter().copied().filter(|&s| {
                            instruction(body, s).is_some_and(|inst| matches!(inst.op, Op::WriteMem(_)))
                        });
                        json!({
                            "seed": seed,
                            "dependencies": dependency_set(module, at.function, slice),
                            "branch_sites": site_sample(module, at.function, branch_sites(body, slice)),
                            "memory_writes": site_sample(module, at.function, writes),
                            "backward_operands": result.operands.as_ref().map(|operands| operands.iter().map(|(role, operand, data)| json!({
                                "role": role,
                                "operand": match operand {
                                    Operand::Value(id) => json!({"ssa": id.0}),
                                    Operand::Imm(bits) => json!({"immediate": super::operand(operand), "width": bits.width().bits()}),
                                },
                                "dependencies": dependency_set(module, at.function, data),
                            })).collect::<Vec<_>>()),
                        })
                    }),
                    "unknown_reason": result.err(),
                }),
            )?;
        }
        Ok(())
    }
}

fn bus(bus: &Bus) -> Value {
    json!({
        "physical_address": format!("{:#x}", bus.address),
        "label": Label(bus.address, u16::from(bus.bytes)).to_string(),
        "direction": if bus.write { "write" } else { "read" },
        "width_bits": u16::from(bus.bytes) * 8,
        "value": format!("{:#x}", bus.value),
    })
}

fn site_sample(
    module: &Module<'_>,
    function: Address,
    sites: impl IntoIterator<Item = Site>,
) -> Value {
    sample(sites, |site| {
        location(module, LocatedSite { function, site })
    })
}

fn dependency_set(module: &Module<'_>, function: Address, slice: &Slice) -> Value {
    json!({
        "sites": site_sample(module, function, slice.sites.iter().copied()),
        "memory_reads": site_sample(module, function, slice.memory_reads.iter().copied()),
        "entry_registers": sample(&slice.input_regs, |reg| json!(reg.0)),
        "entry_memory": slice.entry_memory,
        "other_entry_registers": slice.other_input_regs,
        "entry_host_state": slice.entry_host_state,
    })
}

pub(super) fn write(
    out: &mut impl Write,
    captures: &[Capture],
    digest: &str,
    discovery: &Discovery,
    observations: &Observations,
    module: &Module<'_>,
    memory: &MemoryReport,
) -> io::Result<()> {
    let captures = Captures {
        data: captures,
        validated_rom_sha1: digest,
    };
    captures.write_captures(out)?;
    captures.write_transfers(out, discovery, observations)?;
    captures.write_memory(out, module, memory)
}
