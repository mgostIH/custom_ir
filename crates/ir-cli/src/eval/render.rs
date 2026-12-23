use ir_image::ImageBytes;
use super::*;

pub(super) fn registrations(guest: &Guest<'_, '_>, regs: &BTreeMap<RegId, Bits>, state: Option<&ir_eval::ObservationState>) -> BTreeMap<&'static str, String> {
    regs.iter()
        .filter_map(|(&id, bits)| {
            if guest.x86()
                && status::X86_LAYOUT.slot(id).is_some_and(|slot| state.is_some_and(|s| !s.valid(slot)))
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
    let memory = |kind, addr, size, pc: Option<Address>| json!({"kind":kind, "address":addr, "size":size, "pc":pc.map(Pc::from)});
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
        Verdict::CallDepthLimit { depth, pc } => json!({"kind":"CallDepthLimit", "depth":depth, "pc":pc.map(Pc::from)}),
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

pub(super) fn buffers<'a>(run: &SandboxResult<'a>) -> BTreeMap<&'a str, Value> {
    run.state
        .buffers
        .iter()
        .filter_map(|(&name, buffer)| {
            if name == FRAME_BACKING_NAME {
                return None;
            }
            let bytes = run.state.memory.read_memory(buffer.addr, buffer.size.min(image_bytes::MAX_LENGTH + 1))?;
            let truncated = bytes.len() > image_bytes::MAX_LENGTH;
            Some((
                name,
                json!({"address":buffer.addr, "size":buffer.size,
            "length":bytes.len().min(image_bytes::MAX_LENGTH), "truncated":truncated,
            "stopped_at_uninitialized_byte": !truncated && bytes.len() < buffer.size,
            "preview":preview(bytes, image_bytes::MAX_LENGTH)}),
            ))
        })
        .collect()
}

pub(super) fn memory(run: &SandboxResult<'_>, reg: RegId, name: &str, len: usize, addr_bits: u16) -> Value {
    let Some(address) =
        run.state.registers.get(&reg).filter(|bits| bits.width().bits() == addr_bits).map(Bits::low_u64)
    else {
        return json!({"register":name, "requested_length":len, "error":"register has no known pointer-width value"});
    };
    let Some(first) = run.state.memory.read_memory(address, len) else {
        return json!({"register":name, "address":address, "requested_length":len, "error":"unmapped guest address"});
    };
    let mut additional = Vec::new();
    let mut read = first.len();
    // A mapped but empty prefix means the next byte is unknown, not zero.
    let mut stopped_at_uninitialized_byte = first.is_empty();
    while read < len && !stopped_at_uninitialized_byte {
        let Some(next) = address.checked_add(read as u64).and_then(|at| run.state.memory.read_memory(at, len - read))
        else {
            break;
        };
        if next.is_empty() {
            stopped_at_uninitialized_byte = true;
            break;
        }
        if additional.is_empty() {
            additional = Vec::with_capacity(len);
            additional.extend_from_slice(first);
        }
        additional.extend_from_slice(next);
        read += next.len();
    }
    let bytes = if additional.is_empty() { first } else { &additional };
    json!({"register":name, "address":address, "requested_length":len, "length":bytes.len(),
        "truncated":bytes.len() < len, "stopped_at_uninitialized_byte":stopped_at_uninitialized_byte,
        "preview":preview(bytes, len)})
}

pub(super) fn contracts(guest: &Guest<'_, '_>, config: &SandboxConfig, initial_data: bool) -> Value {
    json!({"abi":guest.abi.name, "immutable_image_bytes":IMMUTABLE,
        "relro":matches!(guest.image.bytes(), ImageBytes::Elf(image) if image.eval_relro.is_some())
            .then_some("assumes dynamic linker enforces eager PT_GNU_RELRO"),
        "initial_code_bytes":(initial_data && config.has_delay_slots).then_some(INITIAL_CODE),
        "initial_data_bytes":(initial_data && guest.x86()).then_some(INITIAL),
        "initial_data_copy_on_write":initial_data && guest.x86(),
        "assume_default_mxcsr":config.assume_default_mxcsr,
        "stack_bytes":if config.captured_return.is_some() { 0 } else { config.stack_size },
        "register_home_bytes":if config.captured_return.is_some() { 0 } else { guest.abi.call_stack_home },
        "max_call_depth":config.max_call_depth,
        "undefined_status_is_not_observed":guest.x86(),
        "max_lifted_functions":MAX_FUNCTIONS, "stop_at":config.stop_at.map(Pc::from),
        "allocator":config.allocator.as_ref().map(|alloc| json!({"kind":"private-bump", "heap_base":alloc.heap_base,
            "heap_size":alloc.heap_size, "alloc_entries":alloc.alloc_entries.iter().copied().map(Pc::from).collect::<Vec<_>>(),
            "free_entries":alloc.free_entries.iter().copied().map(Pc::from).collect::<Vec<_>>()}))})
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

pub(super) struct SingleReport<'a> {
    pub entry: Address,
    pub inspections: Vec<(RegDesc, usize)>,
    pub checked: Option<Value>,
    pub inline: bool,
    pub captured: bool,
    pub include_initial_data: bool,
    pub supplied_memory: &'a [MemoryRegion],
}

pub(super) fn single_report(
    guest: &Guest<'_, '_>,
    cfg: &SandboxConfig,
    run: &SandboxResult<'_>,
    report: SingleReport<'_>,
) -> Value {
    let SingleReport { entry, inspections, checked, inline, captured, include_initial_data, supplied_memory } = report;
    let inputs = json!({"registers":registrations(guest, &cfg.initial_regs, None), "buffers":cfg.buffers.iter().map(|(_, buffer)| {
        json!({"name":buffer.name, "size":buffer.size, "initial":preview(&buffer.initial_bytes, image_bytes::MAX_LENGTH),
            "initial_length":buffer.initial_bytes.len()})
    }).collect::<Vec<_>>()});
    let inspected: Vec<_> =
        inspections.into_iter().map(|(reg, len)| memory(run, reg.id, reg.name, len, cfg.addr_bits)).collect();
    let mut result = json!({"image_sha1":guest.image.digest(), "entry":Pc::from(entry), "inputs":inputs, "steps":run.steps,
        "verdict":guest.verdict(&run.verdict, !captured && !include_initial_data), "final_regs":registrations(guest, &run.state.registers, Some(&run.state.observations)), "buffers":buffers(run),
        "inspected_memory":inspected, "contracts":contracts(guest, cfg, include_initial_data), "smt_concretization":checked});
    if !captured && !supplied_memory.is_empty() {
        result["provenance"] = json!(ANALYST_MEM);
        result["inputs"]["memory"] = json!(
            supplied_memory
                .iter()
                .map(|r| json!({
                    "address":r.start, "size":r.bytes.len(), "writable":r.writable,
                    "initial":preview(&r.bytes, image_bytes::MAX_LENGTH)
                }))
                .collect::<Vec<_>>()
        );
    }
    if inline {
        result["source"] = json!("image-backed-ir");
        result["inputs"]["read_input"] =
            json!(cfg.inputs.iter().map(|(id, bits)| (id, bits_text(bits))).collect::<BTreeMap<_, _>>());
    }
    // The stopping address is reported only when execution reached it.
    if run.verdict == Verdict::StoppedAtPc {
        result["stop_pc"] = json!(cfg.stop_at.map(Pc::from));
    }
    result
}
