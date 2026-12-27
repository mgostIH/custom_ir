//! CLI rendering of owned [`ir_sdk::eval::EvalResult`] values preserving exact
//! JSON and text output formats.

use ir_sdk::eval::{
    EvalBufferSpec, EvalContract, EvalResult, InspectedMemory, OwnedScratchBuffer,
    SmtConcretizeReport, SmtConcretizeVerdict,
};
use super::*;

pub(super) fn registrations(
    guest: &Guest<'_, '_>,
    regs: &BTreeMap<RegId, Bits>,
    state: Option<&ir_eval::ObservationState>,
) -> BTreeMap<&'static str, String> {
    regs.iter()
        .filter_map(|(&id, bits)| {
            if guest.x86()
                && status::X86_LAYOUT
                    .slot(id)
                    .is_some_and(|slot| state.is_some_and(|s| !s.valid(slot)))
            {
                return None;
            }
            Some((guest.reg_name(id).ok()?, bits_text(bits)))
        })
        .collect()
}

pub(super) fn bits_text(bits: &Bits) -> String {
    match bits.as_biguint() {
        None => format!("{:#x}", bits.low_u64()),
        Some(value) => format!("{value:#x}"),
    }
}

pub(super) fn declared_verdict(v: &Verdict) -> Value {
    let memory = |kind, addr, size, pc: Option<Address>| {
        json!({"kind":kind, "address":addr, "size":size, "pc":pc.map(Pc::from)})
    };
    match v {
        Verdict::Returned => json!({"kind":"Returned"}),
        Verdict::StoppedAtPc => json!({"kind":"StoppedAtPc"}),
        Verdict::Trapped { reason, pc } => {
            json!({"kind":"Trapped", "reason":format!("{reason:?}"), "pc":pc.map(Pc::from)})
        }
        Verdict::UnmodeledCall { target, pc } => {
            json!({"kind":"UnmodeledCall", "target":Pc::from(*target), "pc":pc.map(Pc::from)})
        }
        Verdict::UnmodeledEvent { detail, pc } => {
            json!({"kind":"UnmodeledEvent", "detail":detail, "pc":pc.map(Pc::from)})
        }
        Verdict::CallDepthLimit { depth, pc } => {
            json!({"kind":"CallDepthLimit", "depth":depth, "pc":pc.map(Pc::from)})
        }
        Verdict::StepLimit { pc } => json!({"kind":"StepLimit", "pc":pc.map(Pc::from)}),
        Verdict::UnmappedRead { addr, size, pc } => memory("UnmappedRead", addr, size, *pc),
        Verdict::UnmappedWrite { addr, size, pc } => memory("UnmappedWrite", addr, size, *pc),
        Verdict::ReadOnlyWrite { addr, size, pc } => memory("ReadOnlyWrite", addr, size, *pc),
    }
}

pub(super) fn preview(bytes: &[u8], limit: usize) -> Value {
    let prefix = &bytes[..bytes.len().min(limit)];
    let BytePreview { hex, utf8, utf16le } = BytePreview::new(prefix, limit);
    let safe = |text: &str| !text.is_empty() && text.chars().all(image_bytes::printable);
    let c_policy = ir_eval::bytes::DecodePolicy {
        min_chars: 1,
        max_bytes: prefix.len(),
        terminator: ir_eval::bytes::TerminatorPolicy::RequiredNul,
        allow_whitespace_controls: false,
        reject_format_chars: true,
    };
    let utf8 = if prefix.contains(&0) {
        ir_eval::bytes::decode_text(prefix, ir_eval::bytes::TextEncoding::Utf8, c_policy).map(|d| d.text)
    } else {
        utf8.filter(|s| safe(s))
    };
    let has_wide_nul = prefix.as_chunks::<2>().0.contains(&[0, 0]);
    let utf16le = if has_wide_nul {
        ir_eval::bytes::decode_text(prefix, ir_eval::bytes::TextEncoding::Utf16Le, c_policy).map(|d| d.text)
    } else {
        utf16le.filter(|s| safe(s))
    };
    json!({"hex":hex, "utf8":utf8, "utf16le":utf16le})
}

pub(super) fn render_buffers(buffers: &BTreeMap<String, OwnedScratchBuffer>) -> BTreeMap<&str, Value> {
    buffers
        .iter()
        .map(|(name, buffer)| {
            (
                name.as_str(),
                json!({
                    "address": buffer.addr,
                    "size": buffer.size,
                    "length": buffer.bytes.len(),
                    "truncated": buffer.truncated,
                    "stopped_at_uninitialized_byte": buffer.stopped_at_uninitialized_byte,
                    "preview": preview(&buffer.bytes, image_bytes::MAX_LENGTH),
                }),
            )
        })
        .collect()
}

pub(super) fn render_inspected(items: &[InspectedMemory]) -> Vec<Value> {
    items
        .iter()
        .map(|item| {
            if let Some(err) = &item.error {
                if let Some(address) = item.address {
                    json!({
                        "register": item.register,
                        "address": address,
                        "requested_length": item.requested_length,
                        "error": err,
                    })
                } else {
                    json!({
                        "register": item.register,
                        "requested_length": item.requested_length,
                        "error": err,
                    })
                }
            } else {
                json!({
                    "register": item.register,
                    "address": item.address.unwrap_or(0),
                    "requested_length": item.requested_length,
                    "length": item.bytes.len(),
                    "truncated": item.truncated,
                    "stopped_at_uninitialized_byte": item.stopped_at_uninitialized_byte,
                    "preview": preview(&item.bytes, item.requested_length),
                })
            }
        })
        .collect()
}

pub(super) fn render_contracts(guest: &Guest<'_, '_>, contract: &EvalContract) -> Value {
    json!({
        "abi": contract.abi,
        "immutable_image_bytes": IMMUTABLE,
        "relro": contract.relro_assumed.then_some("assumes dynamic linker enforces eager PT_GNU_RELRO"),
        "initial_code_bytes": contract.initial_code_mapped.then_some(INITIAL_CODE),
        "initial_data_bytes": (contract.include_initial_data && guest.x86()).then_some(INITIAL),
        "initial_data_copy_on_write": contract.include_initial_data && guest.x86(),
        "assume_default_mxcsr": contract.assume_default_mxcsr,
        "stack_bytes": contract.stack_bytes,
        "register_home_bytes": contract.register_home_bytes,
        "max_call_depth": contract.max_call_depth,
        "undefined_status_is_not_observed": contract.undefined_status_is_not_observed,
        "max_lifted_functions": contract.max_lifted_functions,
        "stop_at": contract.stop_at.map(Pc::from),
        "allocator": contract.allocator.as_ref().map(|alloc| json!({
            "kind": "private-bump",
            "heap_base": alloc.heap_base,
            "heap_size": alloc.heap_size,
            "alloc_entries": alloc.alloc_entries.iter().copied().map(Pc::from).collect::<Vec<_>>(),
            "free_entries": alloc.free_entries.iter().copied().map(Pc::from).collect::<Vec<_>>(),
        })),
    })
}

fn render_smt(guest: &Guest<'_, '_>, report: &SmtConcretizeReport) -> Value {
    let witness_json = |inputs: &BTreeMap<RegId, Bits>, value: &Bits| {
        json!({"inputs": registrations(guest, inputs, None), "value": bits_text(value)})
    };
    let verdict = match &report.verdict {
        SmtConcretizeVerdict::Unique { value, witness, solver_calls } => json!({
            "kind": "Unique",
            "value": bits_text(value),
            "witness": witness_json(&witness.inputs, &witness.value),
            "solver_calls": solver_calls,
        }),
        SmtConcretizeVerdict::Ambiguous { witness_a, witness_b, solver_calls } => json!({
            "kind": "Ambiguous",
            "witness_a": witness_json(&witness_a.inputs, &witness_a.value),
            "witness_b": witness_json(&witness_b.inputs, &witness_b.value),
            "solver_calls": solver_calls,
        }),
        SmtConcretizeVerdict::Unfeasible { solver_calls } => json!({
            "kind": "Unfeasible",
            "solver_calls": solver_calls,
        }),
        SmtConcretizeVerdict::Unknown { reason, solver_calls } => json!({
            "kind": "Unknown",
            "reason": reason,
            "solver_calls": solver_calls,
        }),
    };
    json!({"register": report.register, "verdict": verdict})
}

pub(super) fn render_single_result(
    guest: &Guest<'_, '_>,
    run: &EvalResult,
    captured: bool,
) -> Value {
    let input_buffers: Vec<Value> = run
        .initial_buffers
        .iter()
        .map(|buffer: &EvalBufferSpec| {
            json!({
                "name": buffer.name,
                "size": buffer.size,
                "initial": preview(&buffer.initial_bytes, image_bytes::MAX_LENGTH),
                "initial_length": buffer.initial_bytes.len(),
            })
        })
        .collect();
    let inputs = json!({
        "registers": registrations(guest, &run.initial_regs, None),
        "buffers": input_buffers,
    });
    let verdict_raw = run.stop.to_verdict();
    let mut result = json!({
        "image_sha1": run.image_sha1,
        "entry": run.entry.map(Pc::from),
        "inputs": inputs,
        "steps": run.steps,
        "verdict": guest.verdict(&verdict_raw, !captured && !run.contract.include_initial_data),
        "final_regs": registrations(guest, &run.registers, Some(&run.observations)),
        "buffers": render_buffers(&run.buffers),
        "inspected_memory": render_inspected(&run.inspected_memory),
        "contracts": render_contracts(guest, &run.contract),
        "smt_concretization": run.smt_concretization.as_ref().map(|r| render_smt(guest, r)),
    });
    if !captured && !run.supplied_memory.is_empty() {
        result["provenance"] = json!(ANALYST_MEM);
        result["inputs"]["memory"] = json!(
            run.supplied_memory
                .iter()
                .map(|r| json!({
                    "address": r.start,
                    "size": r.bytes.len(),
                    "writable": r.writable,
                    "initial": preview(&r.bytes, image_bytes::MAX_LENGTH),
                }))
                .collect::<Vec<_>>()
        );
    }
    if run.contract.inline_ir {
        result["source"] = json!(ir_sdk::eval::IMAGE_IR_SOURCE);
        result["inputs"]["read_input"] = json!(
            run.initial_inputs
                .iter()
                .map(|(id, bits)| (id, bits_text(bits)))
                .collect::<BTreeMap<_, _>>()
        );
    }
    if let Some(stop_pc) = run.stop_pc {
        result["stop_pc"] = json!(Pc::from(stop_pc));
    }
    result
}

pub(crate) fn write_json(out: &mut impl Write, value: &Value) -> Result<(), String> {
    serde_json::to_writer(&mut *out, value).map_err(|err| err.to_string())?;
    writeln!(out).map_err(|err| err.to_string())
}

pub(crate) fn write_text(out: &mut impl Write, value: &Value) -> io::Result<()> {
    if value["source"] == crate::standalone::SOURCE {
        writeln!(out, "Standalone IR {}", value["function"])?;
    } else {
        writeln!(out, "Guest {} entry {}", value["image_sha1"], value["entry"])?;
    }
    writeln!(out, "Contracts: {}", value["contracts"])?;
    if let Some(rows) = value["call_sites"].as_array() {
        writeln!(
            out,
            "forced={} blocking_effects={} call_args_truncated={}",
            value["forced"], value["blocking_effects"], value["call_args_truncated"]
        )?;
        writeln!(out, "Target provenance: {}", value["target_provenance"])?;
        writeln!(out, "Caller / call PC | verdict | steps | inputs | output registers | buffers | caller provenance")?;
        for row in rows {
            writeln!(
                out,
                "{} {} / {} | {} | {} | {} | {} | {} | {} call_args_truncated={}",
                row["caller_name"],
                row["caller"],
                row["call_pc"],
                row["verdict"],
                row["steps"],
                row["inputs"],
                row["output_regs"],
                row["buffers"],
                row["caller_provenance"],
                row["call_args_truncated"]
            )?;
        }
        writeln!(out, "Summary: {}", value["summary"])?;
        if let Some(groups) = value["grouped_results"].as_array() && !groups.is_empty() {
            writeln!(out, "Grouped results (bounded concrete observations; not general claims):")?;
            for g in groups {
                write!(out, "  {}× {}", g["count"], g["verdict_kind"])?;
                if let Some(text) = g["decoded"].as_str() {
                    write!(out, " decoded={text:?}")?;
                } else if let Some(hex) = g["hex"].as_str() {
                    write!(out, " hex={hex}")?;
                }
                if let Some(reason) = g["reason"].as_str() {
                    write!(out, " reason={reason:?}")?;
                }
                if g["call_args_truncated"] == true {
                    write!(out, " [call_args_truncated]")?;
                }
                if g["preview_truncated"] == true {
                    write!(out, " [preview_truncated]")?;
                }
                if g["stopped_at_uninitialized_byte"] == true {
                    write!(out, " [stopped_at_uninitialized_byte]")?;
                }
                writeln!(out)?;
                if let Some(sites) = g["sites"].as_array() {
                    for s in sites.iter().take(5) {
                        writeln!(out, "    {}@{} call={} prov={}",
                            s["caller_name"].as_str().unwrap_or(""),
                            s["caller"], s["call_pc"], s["caller_provenance"])?;
                    }
                    if sites.len() > 5 {
                        writeln!(out, "    ... plus {} more site(s)", sites.len() - 5)?;
                    }
                }
            }
        }
    } else {
        writeln!(out, "{} after {} IR steps", value["verdict"], value["steps"])?;
        for key in ["inputs", "final_regs", "return_values", "buffers", "inspected_memory", "smt_concretization"] {
            if !value[key].is_null() {
                writeln!(out, "{key}: {}", value[key])?;
            }
        }
    }
    Ok(())
}

type GroupKey = (String, Option<String>, Option<String>, Option<String>, bool, bool);

fn verdict_detail(verdict: &Value) -> Option<String> {
    let mut parts = Vec::new();
    if let Some(reason) = verdict["reason"].as_str() {
        parts.push(reason.to_owned());
    }
    if let Some(detail) = verdict["detail"].as_str() {
        parts.push(detail.to_owned());
    }
    if let Some(arr) = verdict["target"].as_array() && arr.len() == 2 {
        parts.push(format!("target=ctx{}:{}", arr[0], arr[1]));
    } else if let Some(target) = verdict["target"].as_str() {
        parts.push(format!("target={target}"));
    } else if let Some(target) = verdict["target"].as_u64() {
        parts.push(format!("target={target:#x}"));
    }
    if let Some(addr) = verdict["address"].as_str() {
        parts.push(format!("address={addr}"));
    } else if let Some(addr) = verdict["address"].as_u64() {
        parts.push(format!("address={addr:#x}"));
    }
    if let Some(d) = verdict["depth"].as_u64() {
        parts.push(format!("depth={d}"));
    }
    (!parts.is_empty()).then(|| parts.join("; "))
}

pub(super) fn grouped_results(rows: &[Value]) -> Value {
    let mut groups = BTreeMap::<GroupKey, Vec<&Value>>::new();
    for row in rows {
        let verdict_kind = row["verdict"]["kind"].as_str().unwrap_or("Unknown").to_owned();
        let reason = verdict_detail(&row["verdict"]);
        let observation = first_observation(row);
        let preview = observation.map(|o| &o["preview"]);
        let decoded_text = preview.and_then(decoded_preview).map(str::to_owned);
        let hex = preview.and_then(|p| p["hex"].as_str()).filter(|h| !h.is_empty()).map(str::to_owned);
        let preview_truncated = observation.is_some_and(|o| o["truncated"] == true)
            || all_observations(row).any(|o| o["truncated"] == true);
        let stopped_uninit = observation.is_some_and(|o| o["stopped_at_uninitialized_byte"] == true)
            || all_observations(row).any(|o| o["stopped_at_uninitialized_byte"] == true);
        groups
            .entry((verdict_kind, decoded_text, hex, reason, preview_truncated, stopped_uninit))
            .or_default()
            .push(row);
    }
    let out: Vec<Value> = groups
        .into_iter()
        .map(|((verdict_kind, decoded_text, hex, reason, preview_truncated, stopped_uninit), members)| {
            let truncated = members.iter().any(|r| r["call_args_truncated"] == true);
            let sites: Vec<Value> = members
                .iter()
                .map(|r| {
                    json!({
                        "caller_name": r["caller_name"],
                        "caller": r["caller"],
                        "call_pc": r["call_pc"],
                        "caller_provenance": r["caller_provenance"],
                        "steps": r["steps"],
                    })
                })
                .collect();
            json!({
                "verdict_kind": verdict_kind,
                "count": members.len(),
                "decoded": decoded_text,
                "hex": hex,
                "reason": reason,
                "call_args_truncated": truncated,
                "preview_truncated": preview_truncated,
                "stopped_at_uninitialized_byte": stopped_uninit,
                "sites": sites,
            })
        })
        .collect();
    Value::Array(out)
}

fn all_observations(row: &Value) -> impl Iterator<Item = &Value> {
    row["inspected_memory"]
        .as_array()
        .into_iter()
        .flatten()
        .chain(row["buffers"].as_object().into_iter().flat_map(|buffers| buffers.values()))
}

fn observation_iter(row: &Value) -> impl Iterator<Item = &Value> {
    all_observations(row)
        .filter(|observation| observation["preview"]["hex"].as_str().is_some_and(|hex| !hex.is_empty()))
}

fn first_observation(row: &Value) -> Option<&Value> {
    let mut candidates = observation_iter(row);
    let first = candidates.next()?;
    if decoded_preview(&first["preview"]).is_some() {
        Some(first)
    } else {
        candidates.find(|o| decoded_preview(&o["preview"]).is_some()).or(Some(first))
    }
}

fn decoded_preview(preview: &Value) -> Option<&str> {
    let utf8 = preview["utf8"].as_str();
    let utf16 = preview["utf16le"].as_str();
    match (utf8, utf16) {
        (Some(prefix), Some(wide))
            if wide.len() > prefix.len()
                && wide.starts_with(prefix)
                && preview["hex"].as_str().is_some_and(|hex| hex.ends_with("0000")) =>
        {
            Some(wide)
        }
        _ => utf8.or(utf16),
    }
}

fn first_preview(row: &Value) -> Option<&Value> {
    first_observation(row).map(|o| &o["preview"])
}

pub(super) fn record_overlay_ops(result: &Value) -> Result<Vec<ir_workbench::workspace::tx::EditOp>, String> {
    use ir_index::overlay::{OverlayProvenance, SiteNote, Stamped, site_key};
    use ir_workbench::workspace::tx::EditOp;

    fn pc(value: &Value) -> Result<Pc, String> {
        serde_json::from_value(value.clone()).map_err(|e| format!("missing evaluated site coordinate: {e}"))
    }

    let mut ops = Vec::new();
    let mut record = |row: &Value, entry: &Value, source: &Value| -> Result<(), String> {
        if !matches!(row["verdict"]["kind"].as_str(), Some("Returned" | "StoppedAtPc")) {
            return Ok(());
        }
        let Some(preview) = first_preview(row) else {
            return Ok(());
        };
        let key = site_key(pc(entry)?, pc(source)?).to_string();
        let decoded_string = decoded_preview(preview).map(str::to_owned);
        let decoded_utf16le =
            preview["utf16le"].as_str().filter(|wide| Some(*wide) != decoded_string.as_deref()).map(str::to_owned);
        let note = SiteNote {
            comment: Some(Stamped::new(
                "Observed in a bounded concrete evaluation; not a general claim.".into(),
                OverlayProvenance::EvaluatedConstant,
            )),
            decoded_string,
            decoded_utf16le,
            evaluated_bytes_hex: preview["hex"].as_str().map(str::to_owned),
            evaluated_provenance: Some(OverlayProvenance::EvaluatedConstant),
        };
        ops.push(EditOp::SetSiteNote { key, note });
        Ok(())
    };
    if let Some(rows) = result["call_sites"].as_array() {
        for row in rows {
            record(row, &row["caller"], &row["call_pc"])?;
        }
    } else {
        let entry = &result["entry"];
        let source = if result["stop_pc"].is_null() { entry } else { &result["stop_pc"] };
        record(result, entry, source)?;
    }
    Ok(ops)
}

#[cfg(test)]
pub(super) fn record_overlay(overlay: &mut ir_index::overlay::Overlay, result: &Value) -> Result<bool, String> {
    let ops = record_overlay_ops(result)?;
    let mut changed = false;
    for op in ops {
        if let ir_workbench::workspace::tx::EditOp::SetSiteNote { key, note } = op {
            let cur = overlay.site_notes.entry(key).or_default();
            if cur.comment.is_none() {
                cur.comment = note.comment;
            }
            cur.decoded_string = note.decoded_string;
            cur.decoded_utf16le = note.decoded_utf16le;
            cur.evaluated_bytes_hex = note.evaluated_bytes_hex;
            cur.evaluated_provenance = note.evaluated_provenance;
            changed = true;
        }
    }
    Ok(changed)
}
