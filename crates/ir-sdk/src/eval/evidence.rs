//! Bounded guest evaluation evidence. Observations can suggest evaluated site notes,
//! never premises for a general claim.
use super::{
    ANALYST_MEM, BatchCallSite, BatchOptions, BatchReport, BatchSiteOutcome, EvalBufferSpec,
    EvalContract, EvalResult, EvidenceProvenance, FRAME_BUFFER, Guest, IMMUTABLE, INITIAL,
    INITIAL_CODE, InspectedMemory, MAX_BUFFER, MAX_FUNCTIONS, OwnedScratchBuffer,
    SmtConcretizeReport, SmtConcretizeVerdict, cartridge_elf, evaluate_call_sites,
};
use ir_analysis::Pc;
use ir_core::{
    ast::{Bits, RegId},
    provenance::Address,
};
use ir_eval::sandbox::{BytePreview, Verdict};
use ir_image::{AdmittedImage, ImageBytes};
use ir_index::{CallSiteArg, PublishedSummary, WorkspaceSession};
use ir_workbench::eval_status as status;
use serde::Deserialize;
use serde::de::DeserializeOwned;
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    io::{self, Write},
};
const MAX_INDEX_QUERY_BYTES: usize = 16 << 20;
impl Guest<'_, '_> {
    pub(super) fn verdict(&self, verdict: &Verdict, can_opt_in: bool) -> Value {
        let mut result = declared_verdict(verdict);
        if can_opt_in
            && let Verdict::UnmappedRead { addr, size, .. } = verdict
            && let ImageBytes::Elf(image) = self.image.bytes()
            && image.has_initial_data(*addr, *size)
        {
            result["detail"] = json!(
                "initial writable image data (including RELRO not admitted as immutable) is unmapped by default; enable include_initial_data to map a private copy"
            );
        }
        result
    }
}
fn registrations(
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

fn bits_text(bits: &Bits) -> String {
    match bits.as_biguint() {
        None => format!("{:#x}", bits.low_u64()),
        Some(value) => format!("{value:#x}"),
    }
}

fn declared_verdict(v: &Verdict) -> Value {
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
        Verdict::CallDepthLimit { depth, pc } => {
            json!({"kind":"CallDepthLimit", "depth":depth, "pc":pc.map(Pc::from)})
        }
        Verdict::StepLimit { pc } => json!({"kind":"StepLimit", "pc":pc.map(Pc::from)}),
        Verdict::UnmappedRead { addr, size, pc } => memory("UnmappedRead", addr, size, *pc),
        Verdict::UnmappedWrite { addr, size, pc } => memory("UnmappedWrite", addr, size, *pc),
        Verdict::ReadOnlyWrite { addr, size, pc } => memory("ReadOnlyWrite", addr, size, *pc),
    }
}

fn preview(bytes: &[u8], limit: usize) -> Value {
    let prefix = &bytes[..bytes.len().min(limit)];
    let BytePreview { hex, utf8, utf16le } = BytePreview::new(prefix, limit);
    let safe = |text: &str| !text.is_empty() && text.chars().all(crate::inspect::printable);
    let c_policy = ir_eval::bytes::DecodePolicy {
        min_chars: 1,
        max_bytes: prefix.len(),
        terminator: ir_eval::bytes::TerminatorPolicy::RequiredNul,
        allow_whitespace_controls: false,
        reject_format_chars: true,
    };
    let utf8 = if prefix.contains(&0) {
        ir_eval::bytes::decode_text(prefix, ir_eval::bytes::TextEncoding::Utf8, c_policy)
            .map(|d| d.text)
    } else {
        utf8.filter(|s| safe(s))
    };
    let has_wide_nul = prefix.as_chunks::<2>().0.contains(&[0, 0]);
    let utf16le = if has_wide_nul {
        ir_eval::bytes::decode_text(prefix, ir_eval::bytes::TextEncoding::Utf16Le, c_policy)
            .map(|d| d.text)
    } else {
        utf16le.filter(|s| safe(s))
    };
    json!({"hex":hex, "utf8":utf8, "utf16le":utf16le})
}

fn render_buffers(buffers: &BTreeMap<String, OwnedScratchBuffer>) -> BTreeMap<&str, Value> {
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
                    "preview": preview(&buffer.bytes, crate::inspect::MAX_BYTE_LENGTH),
                }),
            )
        })
        .collect()
}

fn render_inspected(items: &[InspectedMemory]) -> Vec<Value> {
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

fn render_contracts(guest: &Guest<'_, '_>, contract: &EvalContract) -> Value {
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
    let witness_json = |inputs: &BTreeMap<RegId, Bits>, value: &Bits| json!({"inputs": registrations(guest, inputs, None), "value": bits_text(value)});
    let verdict = match &report.verdict {
        SmtConcretizeVerdict::Unique {
            value,
            witness,
            solver_calls,
        } => json!({
            "kind": "Unique",
            "value": bits_text(value),
            "witness": witness_json(&witness.inputs, &witness.value),
            "solver_calls": solver_calls,
        }),
        SmtConcretizeVerdict::Ambiguous {
            witness_a,
            witness_b,
            solver_calls,
        } => json!({
            "kind": "Ambiguous",
            "witness_a": witness_json(&witness_a.inputs, &witness_a.value),
            "witness_b": witness_json(&witness_b.inputs, &witness_b.value),
            "solver_calls": solver_calls,
        }),
        SmtConcretizeVerdict::Unfeasible { solver_calls } => json!({
            "kind": "Unfeasible",
            "solver_calls": solver_calls,
        }),
        SmtConcretizeVerdict::Unknown {
            reason,
            solver_calls,
        } => json!({
            "kind": "Unknown",
            "reason": reason,
            "solver_calls": solver_calls,
        }),
    };
    json!({"register": report.register, "verdict": verdict})
}

fn render_single_result(guest: &Guest<'_, '_>, run: &EvalResult, captured: bool) -> Value {
    let input_buffers: Vec<Value> = run
        .initial_buffers
        .iter()
        .map(|buffer: &EvalBufferSpec| {
            json!({
                "name": buffer.name,
                "size": buffer.size,
                "initial": preview(&buffer.initial_bytes, crate::inspect::MAX_BYTE_LENGTH),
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
                    "initial": preview(&r.bytes, crate::inspect::MAX_BYTE_LENGTH),
                }))
                .collect::<Vec<_>>()
        );
    }
    if run.contract.inline_ir {
        result["source"] = json!(super::IMAGE_IR_SOURCE);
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
type GroupKey = (
    String,
    Option<String>,
    Option<String>,
    Option<String>,
    bool,
    bool,
);

fn verdict_detail(verdict: &Value) -> Option<String> {
    let mut parts = Vec::new();
    if let Some(reason) = verdict["reason"].as_str() {
        parts.push(reason.to_owned());
    }
    if let Some(detail) = verdict["detail"].as_str() {
        parts.push(detail.to_owned());
    }
    if let Some(arr) = verdict["target"].as_array()
        && arr.len() == 2
    {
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

fn grouped_results(rows: &[Value]) -> Value {
    let mut groups = BTreeMap::<GroupKey, Vec<&Value>>::new();
    for row in rows {
        let verdict_kind = row["verdict"]["kind"]
            .as_str()
            .unwrap_or("Unknown")
            .to_owned();
        let reason = verdict_detail(&row["verdict"]);
        let observation = first_observation(row);
        let preview = observation.map(|o| &o["preview"]);
        let decoded_text = preview.and_then(decoded_preview).map(str::to_owned);
        let hex = preview
            .and_then(|p| p["hex"].as_str())
            .filter(|h| !h.is_empty())
            .map(str::to_owned);
        let preview_truncated = observation.is_some_and(|o| o["truncated"] == true)
            || all_observations(row).any(|o| o["truncated"] == true);
        let stopped_uninit = observation
            .is_some_and(|o| o["stopped_at_uninitialized_byte"] == true)
            || all_observations(row).any(|o| o["stopped_at_uninitialized_byte"] == true);
        groups
            .entry((
                verdict_kind,
                decoded_text,
                hex,
                reason,
                preview_truncated,
                stopped_uninit,
            ))
            .or_default()
            .push(row);
    }
    let out: Vec<Value> = groups
        .into_iter()
        .map(
            |(
                (verdict_kind, decoded_text, hex, reason, preview_truncated, stopped_uninit),
                members,
            )| {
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
            },
        )
        .collect();
    Value::Array(out)
}

fn all_observations(row: &Value) -> impl Iterator<Item = &Value> {
    row["inspected_memory"]
        .as_array()
        .into_iter()
        .flatten()
        .chain(
            row["buffers"]
                .as_object()
                .into_iter()
                .flat_map(|buffers| buffers.values()),
        )
}

fn observation_iter(row: &Value) -> impl Iterator<Item = &Value> {
    all_observations(row).filter(|observation| {
        observation["preview"]["hex"]
            .as_str()
            .is_some_and(|hex| !hex.is_empty())
    })
}

fn first_observation(row: &Value) -> Option<&Value> {
    let mut candidates = observation_iter(row);
    let first = candidates.next()?;
    if decoded_preview(&first["preview"]).is_some() {
        Some(first)
    } else {
        candidates
            .find(|o| decoded_preview(&o["preview"]).is_some())
            .or(Some(first))
    }
}

fn decoded_preview(preview: &Value) -> Option<&str> {
    let utf8 = preview["utf8"].as_str();
    let utf16 = preview["utf16le"].as_str();
    match (utf8, utf16) {
        (Some(prefix), Some(wide))
            if wide.len() > prefix.len()
                && wide.starts_with(prefix)
                && preview["hex"]
                    .as_str()
                    .is_some_and(|hex| hex.ends_with("0000")) =>
        {
            Some(wide)
        }
        _ => utf8.or(utf16),
    }
}

fn first_preview(row: &Value) -> Option<&Value> {
    first_observation(row).map(|o| &o["preview"])
}

fn record_overlay_ops(result: &Value) -> Result<Vec<ir_workbench::workspace::tx::EditOp>, String> {
    use ir_index::overlay::{OverlayProvenance, SiteNote, Stamped, site_key};
    use ir_workbench::workspace::tx::EditOp;

    fn pc(value: &Value) -> Result<Pc, String> {
        serde_json::from_value(value.clone())
            .map_err(|e| format!("missing evaluated site coordinate: {e}"))
    }

    let mut ops = Vec::new();
    let mut record = |row: &Value, entry: &Value, source: &Value| -> Result<(), String> {
        if !matches!(
            row["verdict"]["kind"].as_str(),
            Some("Returned" | "StoppedAtPc")
        ) {
            return Ok(());
        }
        let Some(preview) = first_preview(row) else {
            return Ok(());
        };
        let key = site_key(pc(entry)?, pc(source)?).to_string();
        let decoded_string = decoded_preview(preview).map(str::to_owned);
        let decoded_utf16le = preview["utf16le"]
            .as_str()
            .filter(|wide| Some(*wide) != decoded_string.as_deref())
            .map(str::to_owned);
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
        let source = if result["stop_pc"].is_null() {
            entry
        } else {
            &result["stop_pc"]
        };
        record(result, entry, source)?;
    }
    Ok(ops)
}

#[cfg(test)]
fn record_overlay(
    overlay: &mut ir_index::overlay::Overlay,
    result: &Value,
) -> Result<bool, String> {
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

/// Evidence corresponds to an actual completed guest or batch evaluation. Edits
/// are proposals with evaluated-constant provenance, never proof premises.
pub struct EvaluationRecord(Value);
impl EvaluationRecord {
    pub fn guest(image: &AdmittedImage, result: &EvalResult) -> Result<Self, String> {
        if result.image_sha1.as_deref() != Some(image.digest()) {
            return Err("evaluation/image identity mismatch".into());
        }
        let elf = cartridge_elf(image)?;
        let guest = Guest::new(image, elf.as_ref())?;
        Ok(Self(render_single_result(
            &guest,
            result,
            result.contract.captured,
        )))
    }
    pub fn record(&self) -> &Value {
        &self.0
    }
    pub fn into_record(self) -> Value {
        self.0
    }
    pub fn proposed_notes(&self) -> Result<Vec<ir_workbench::workspace::tx::EditOp>, String> {
        record_overlay_ops(&self.0)
    }
}
#[derive(Deserialize)]
struct IndexedFunction {
    function: PublishedSummary,
}

fn indexed_function(
    index: &mut WorkspaceSession,
    selector: &str,
) -> Result<IndexedFunction, String> {
    index_query(index, "--function", selector)
}

fn index_query<T: DeserializeOwned>(
    index: &mut WorkspaceSession,
    query: &str,
    selector: &str,
) -> Result<T, String> {
    struct Capped(Vec<u8>);
    impl Write for Capped {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            if bytes.len() > MAX_INDEX_QUERY_BYTES - self.0.len() {
                return Err(io::Error::other(
                    "index query exceeds the eval evidence byte cap",
                ));
            }
            self.0.extend_from_slice(bytes);
            Ok(bytes.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let mut out = Capped(Vec::new());
    index.query_json(query, Some(selector), &mut out)?;
    serde_json::from_slice(&out.0)
        .map_err(|err| format!("cannot decode indexed evaluation evidence: {err}"))
}

#[derive(Deserialize)]
struct Sites {
    target: Pc,
    call_sites: Vec<Site>,
    call_args_truncated: bool,
}

#[derive(Deserialize)]
struct Site {
    caller: Pc,
    caller_name: String,
    call_pc: Pc,
    args: Vec<CallSiteArg>,
    #[serde(default)]
    call_args_truncated: bool,
}
#[derive(Clone, Copy, Default)]
pub enum Eligibility {
    #[default]
    RequireEligible,
    OverrideIndexedEffects,
}
/// Admission and call-site argument replay against the active image; overriding
/// summary eligibility never disables the actual sandbox or caller checks.
pub struct IndexedEvaluation {
    pub report: BatchReport,
    pub evidence: EvaluationRecord,
}
pub fn evaluate_indexed(
    image: &AdmittedImage,
    index: &mut WorkspaceSession,
    selected: Address,
    eligibility: Eligibility,
    opts: &BatchOptions,
) -> Result<IndexedEvaluation, String> {
    crate::index::check_index_binding(image, index.header()).map_err(|error| error.to_string())?;
    let elf = cartridge_elf(image)?;
    let guest = Guest::new(image, elf.as_ref())?;
    let force = matches!(eligibility, Eligibility::OverrideIndexedEffects);
    let requested = Pc::from(selected).to_string();
    let target = match indexed_function(index, &requested) {
        Ok(row) => Some(row.function),
        Err(error) if error.ends_with(": no indexed body") => None,
        Err(error) => return Err(error),
    };
    let blockers = eligibility_blockers(target.as_ref());
    if !force && !blockers.is_empty() {
        return Err(format!(
            "target {requested:?} is not eligible: {}; use OverrideIndexedEffects to override indexed eligibility only",
            blockers.join(", ")
        ));
    }
    let sites: Sites = index_query(index, "--call-sites", &requested)?;
    if Pc::from(selected) != sites.target {
        return Err("indexed call-site target changed".into());
    }

    let total_found = sites.call_sites.len();
    let mut sorted_sites = sites.call_sites;
    sorted_sites.sort_by_key(|s| (s.caller, s.call_pc));
    let mut caller_cache: BTreeMap<Pc, EvidenceProvenance> = BTreeMap::new();
    let mut sdk_sites = Vec::with_capacity(total_found.min(opts.max_sites));
    for s in sorted_sites.into_iter().take(opts.max_sites) {
        let prov = match caller_cache.entry(s.caller) {
            std::collections::btree_map::Entry::Occupied(slot) => *slot.get(),
            std::collections::btree_map::Entry::Vacant(slot) => {
                let caller = indexed_function(index, &s.caller.to_string())?;
                *slot.insert(EvidenceProvenance::from(&caller.function))
            }
        };
        sdk_sites.push(BatchCallSite {
            caller: s.caller,
            caller_name: s.caller_name,
            call_pc: s.call_pc,
            args: s.args,
            call_args_truncated: s.call_args_truncated,
            caller_provenance: prov,
        });
    }
    let report = evaluate_call_sites(
        image,
        selected,
        target.as_ref().map(|t| t.local().inputs.as_slice()),
        sdk_sites,
        opts,
    )
    .map_err(|e| e.to_string())?;
    let omitted = total_found
        .saturating_sub(opts.max_sites)
        .max(report.omitted);

    let cfg = guest.config(
        opts.max_steps,
        crate::eval::GuestMappings {
            assume_default_mxcsr: opts.assume_default_mxcsr,
            include_initial_data: opts.include_initial_data,
        },
    )?;
    let contract = super::EvalContract {
        abi: guest.abi.name.to_owned(),
        addr_bits: cfg.addr_bits,
        max_steps: cfg.max_steps,
        include_initial_data: opts.include_initial_data,
        relro_assumed: matches!(image.bytes(), ir_image::ImageBytes::Elf(e) if e.eval_relro.is_some()),
        assume_default_mxcsr: cfg.assume_default_mxcsr,
        initial_code_mapped: opts.include_initial_data && cfg.has_delay_slots,
        stack_bytes: cfg.stack_size,
        register_home_bytes: guest.abi.call_stack_home,
        max_call_depth: cfg.max_call_depth,
        undefined_status_is_not_observed: guest.x86(),
        max_lifted_functions: MAX_FUNCTIONS,
        stop_at: cfg.stop_at,
        allocator: None,
        external_callees: true,
        captured: false,
        inline_ir: false,
    };
    let mut contracts = render_contracts(&guest, &contract);
    contracts["caller_frame"] = json!({
        "initial_contents": "unknown",
        "bytes_after_last_pointer": FRAME_BUFFER,
        "max_bytes": MAX_BUFFER,
        "relative_offsets": "preserved",
        "coordinates": "re-lifted caller under the ABI frame contract",
    });
    contracts["declared_index_evidence"] =
        json!("conditional on indexed declarations; execution uses guest bytes");
    contracts["call_site_arguments"] = json!(
        "constants and frame offsets re-verified from guest code and concrete immutable bytes"
    );
    contracts["required_inputs_source"] = json!(report.required_inputs_source);

    let rows: Vec<Value> = report
        .rows
        .iter()
        .map(|row| {
            let mut out = json!({
                "caller": row.site.caller,
                "caller_name": row.site.caller_name,
                "call_pc": row.site.call_pc,
                "inputs": row.site.args,
                "call_args_truncated": row.site.call_args_truncated,
                "caller_provenance": row.site.caller_provenance,
                "steps": 0,
                "output_regs": {},
                "buffers": {},
                "preview": null,
            });
            match &row.outcome {
                BatchSiteOutcome::Skipped { reason } => {
                    out["verdict"] = json!({"kind": "Skipped", "reason": reason});
                }
                BatchSiteOutcome::UnmodeledTarget { target, call_pc } => {
                    out["verdict"] = declared_verdict(&Verdict::UnmodeledCall {
                        target: *target,
                        pc: Some((*call_pc).into()),
                    });
                }
                BatchSiteOutcome::Evaluated(eval_res) => {
                    out["steps"] = json!(eval_res.steps);
                    out["verdict"] =
                        guest.verdict(&eval_res.stop.to_verdict(), !opts.include_initial_data);
                    out["output_regs"] = json!(registrations(
                        &guest,
                        &eval_res.registers,
                        Some(&eval_res.observations),
                    ));
                    let bufs = render_buffers(&eval_res.buffers);
                    if let Some(buffer) = bufs.values().next() {
                        out["preview"] = buffer["preview"].clone();
                    }
                    out["buffers"] = json!(bufs);
                }
            }
            out
        })
        .collect();

    let evidence = EvaluationRecord(json!({
        "image_sha1": image.digest(),
        "entry": sites.target,
        "target": requested,
        "index_sha1": index.header().semantic_contract.sha1,
        "index_version": ir_index::CURRENT_SCHEMA_VERSION,
        "forced": force,
        "target_provenance": target.as_ref().map(EvidenceProvenance::from),
        "blocking_effects": blockers,
        "contracts": contracts,
        "call_sites": rows,
        "grouped_results": grouped_results(&rows),
        "call_args_truncated": sites.call_args_truncated,
        "summary": {
            "returned": report.returned,
            "skipped": report.skipped,
            "failed": report.failed,
            "omitted": omitted,
            "steps": report.steps,
            "lifted_functions": report.lifted_functions,
            "max_steps": opts.max_steps,
            "max_total_steps": opts.max_total_steps,
            "max_sites": opts.max_sites,
        },
    }));
    Ok(IndexedEvaluation { report, evidence })
}

fn eligibility_blockers(target: Option<&PublishedSummary>) -> Vec<&'static str> {
    let Some(f) = target else {
        return vec!["missing_function_summary"];
    };
    [
        (f.local().unmodeled, "unmodeled"),
        (f.machine().effects.device_read, "device_read"),
        (f.machine().effects.device_write, "device_write"),
        (f.machine().effects.barrier, "barrier"),
        (f.machine().effects.unknown_call, "unknown_call"),
        (f.failure().is_some(), "failure"),
        (f.machine().declared, "declared"),
    ]
    .into_iter()
    .filter_map(|(set, flag)| set.then_some(flag))
    .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::{CallerFacts, Resolver, site_inputs};
    use ir_eval::sandbox::CalleeResolver;
    use ir_index::CallArgValue;
    #[test]
    fn evaluated_utf16_does_not_relabel_analyst_comments() {
        use ir_index::overlay::{Overlay, OverlayProvenance, SiteNote, Stamped};
        let mut overlay = Overlay::new(&"0".repeat(40)).expect("digest");
        overlay.site_notes.insert(
            "0x10@0x10".into(),
            SiteNote {
                comment: Some(Stamped::new(
                    "reviewed site".into(),
                    OverlayProvenance::Analyst,
                )),
                ..Default::default()
            },
        );
        let result = |bytes: &[u8]| {
            json!({"entry":[0,16],"verdict":{"kind":"Returned"},
        "inspected_memory":[{"preview":preview(bytes, bytes.len())}]})
        };
        let first = result(&[0x41, 0, 0x2d, 0x4e, 0, 0]);
        assert!(record_overlay(&mut overlay, &first).expect("record evaluated bytes"));
        let note = &overlay.site_notes["0x10@0x10"];
        assert_eq!(
            note.comment.as_ref().map(|c| c.provenance),
            Some(OverlayProvenance::Analyst)
        );
        assert_eq!(
            note.evaluated_provenance,
            Some(OverlayProvenance::EvaluatedConstant)
        );
        assert_eq!(note.comment_str(), Some("reviewed site"));
        assert_eq!(note.decoded_string.as_deref(), Some("A中"));
        assert!(
            record_overlay(&mut overlay, &result(&[0x2d, 0x4e, 0, 0]))
                .expect("record ambiguous bytes")
        );
        let note = &overlay.site_notes["0x10@0x10"];
        assert_eq!(note.decoded_string.as_deref(), Some("-N"));
        assert_eq!(note.decoded_utf16le.as_deref(), Some("中"));
        assert!(
            record_overlay(&mut overlay, &result(&[0x2d, 0x4e]))
                .expect("record unterminated bytes")
        );
        assert_eq!(
            overlay.site_notes["0x10@0x10"].decoded_utf16le.as_deref(),
            Some("中")
        );
        let counted = result(&[0x41, 0x42, 0x43, 0]);
        assert_eq!(counted["inspected_memory"][0]["preview"]["utf16le"], "䉁C");
        assert!(record_overlay(&mut overlay, &counted).expect("record counted text"));
        assert_eq!(
            overlay.site_notes["0x10@0x10"].decoded_utf16le.as_deref(),
            Some("䉁C")
        );
        let padded = result(b"Alpha\0\0\0");
        assert_eq!(padded["inspected_memory"][0]["preview"]["utf16le"], "汁桰a");
        assert!(record_overlay(&mut overlay, &padded).expect("record padded text"));
        let note = &overlay.site_notes["0x10@0x10"];
        assert_eq!(note.decoded_string.as_deref(), Some("Alpha"));
        assert_eq!(note.decoded_utf16le.as_deref(), Some("汁桰a"));
    }

    #[test]
    fn runtime_and_caller_analysis_share_the_lift_cap() -> Result<(), String> {
        let image = ir_image::admit(
            ir_image::ImageSource::Gba {
                rom: &[0],
                symbols: None,
            },
            Default::default(),
            ir_image::AdmissionPolicy::AllowRawCartridge,
        )
        .map_err(|e| e.to_string())?;
        let guest = Guest::new(&image, None)?;
        let mut resolver = Resolver::new(&guest, &[]);
        let at = |i| Address {
            context: arch_common::registers::gba::ARM,
            pc: gba_image::ROM + 4 * i,
        };
        for i in 0..(MAX_FUNCTIONS / 2) as u64 {
            resolver.resolve(at(i))?;
            resolver.analysis_body(at(i))?;
        }
        let extra = at(MAX_FUNCTIONS as u64);
        resolver.resolve(extra)?;
        assert!(matches!(resolver.analysis_body(extra), Err(why) if why.contains("lift limit")));
        assert_eq!(resolver.lift_count(), MAX_FUNCTIONS);
        assert!(
            !resolver.functions.contains_key(&extra) && !resolver.analysis.contains_key(&extra)
        );
        Ok(())
    }

    #[test]
    fn thumb_native_call_covers_both_instruction_halfwords() -> Result<(), String> {
        let mut bytes = vec![0; (gba_image::HEADER_END - gba_image::ROM) as usize];
        bytes.extend(
            [
                0xb510u16, 0x202a, 0xf000, 0xf803, 0xbc06, 0x4710, 0x46c0, 0x4770,
            ]
            .into_iter()
            .flat_map(u16::to_le_bytes),
        );
        let image = ir_image::admit(
            ir_image::ImageSource::Gba {
                rom: &bytes,
                symbols: None,
            },
            Default::default(),
            ir_image::AdmissionPolicy::AllowRawCartridge,
        )
        .map_err(|e| e.to_string())?;
        let guest = Guest::new(&image, None)?;
        let mut resolver = Resolver::new(&guest, &[]);
        let entry = Address {
            context: arch_common::registers::gba::THUMB,
            pc: gba_image::HEADER_END,
        };
        let caller = CallerFacts::new(&mut resolver, entry)?;
        let second_halfword = Pc::from(Address {
            pc: entry.pc + 6,
            ..entry
        });
        let block = caller.site(second_halfword).expect("one native BL");
        assert_eq!(caller.constant(block, RegId(0)), Some(42));
        Ok(())
    }

    #[test]
    fn gba_literal_pool_argument_is_verified_from_rom() -> Result<(), String> {
        let mut bytes = vec![0; (gba_image::FOLDABLE_START - gba_image::ROM) as usize];
        bytes.extend(
            [
                0xb510u16, 0x4803, 0xf000, 0xf803, 0xbc06, 0x4710, 0x46c0, 0x4770,
            ]
            .into_iter()
            .flat_map(u16::to_le_bytes),
        );
        bytes.extend(0x1234_5678u32.to_le_bytes());
        let image = ir_image::admit(
            ir_image::ImageSource::Gba {
                rom: &bytes,
                symbols: None,
            },
            Default::default(),
            ir_image::AdmissionPolicy::AllowRawCartridge,
        )
        .map_err(|e| e.to_string())?;
        let guest = Guest::new(&image, None)?;
        let mut resolver = Resolver::new(&guest, &[]);
        let entry = Address {
            context: arch_common::registers::gba::THUMB,
            pc: gba_image::FOLDABLE_START,
        };
        let caller = CallerFacts::new(&mut resolver, entry)?;
        let site = BatchCallSite {
            caller: entry.into(),
            caller_name: String::new(),
            call_pc: Address {
                pc: entry.pc + 6,
                ..entry
            }
            .into(),
            args: vec![CallSiteArg {
                register: 0,
                value: CallArgValue::Const { v: 0x1234_5678 },
            }],
            call_args_truncated: false,
            caller_provenance: EvidenceProvenance {
                declared: false,
                proved_receipt: false,
                linked_library: false,
            },
        };
        let mut cfg = guest.config(128, crate::eval::GuestMappings::default())?;
        site_inputs(
            &guest,
            &mut cfg,
            &[0],
            &site,
            Some((&caller, caller.site(site.call_pc).expect("one native BL"))),
        )?;
        assert_eq!(cfg.initial_regs[&RegId(0)].low_u64(), 0x1234_5678);
        Ok(())
    }

    #[test]
    fn predecessor_lifts_stop_at_the_definition_and_preserve_execution_budget() -> Result<(), String>
    {
        let mut bytes = vec![0; (gba_image::FOLDABLE_START - gba_image::ROM) as usize];
        let mut code = vec![0xb510u16];
        let bl = |code: &mut Vec<u16>, target: usize| {
            let next = code.len() * 2 + 4;
            code.extend([0xf000, 0xf800 | ((target - next) / 2) as u16]);
        };
        bl(&mut code, 0x60); // Before the definition: must not spend any proof budget here.
        code.push(0x202a);
        for pc in (0x62..0x74).step_by(2) {
            bl(&mut code, pc);
        }
        bl(&mut code, 0x74);
        let call_offset = (code.len() * 2 - 2) as u64;
        code.extend([0xbc06, 0x4710]);
        code.resize(0x60 / 2, 0x46c0);
        code.resize(0x76 / 2, 0x4770);
        bytes.extend(code.into_iter().flat_map(u16::to_le_bytes));
        let image = ir_image::admit(
            ir_image::ImageSource::Gba {
                rom: &bytes,
                symbols: None,
            },
            Default::default(),
            ir_image::AdmissionPolicy::AllowRawCartridge,
        )
        .map_err(|e| e.to_string())?;
        let guest = Guest::new(&image, None)?;
        let mut resolver = Resolver::new(&guest, &[]);
        let at = |offset| Address {
            context: arch_common::registers::gba::THUMB,
            pc: gba_image::FOLDABLE_START + offset,
        };
        let mut caller = CallerFacts::new(&mut resolver, at(0))?;
        let site = BatchCallSite {
            caller: at(0).into(),
            caller_name: String::new(),
            call_pc: at(call_offset).into(),
            args: vec![CallSiteArg {
                register: 0,
                value: CallArgValue::Const { v: 42 },
            }],
            call_args_truncated: false,
            caller_provenance: EvidenceProvenance {
                declared: false,
                proved_receipt: false,
                linked_library: false,
            },
        };
        let mut budget = 8;
        let (facts, block) = caller
            .prove(&mut resolver, at(0x74), &site, &mut budget)?
            .expect("native call");
        assert_eq!(budget, 0);
        assert_eq!(facts.constant(block, RegId(0)), None); // The ninth predecessor is unproved.
        assert_eq!(resolver.analysis.len(), 9);
        assert!(!resolver.analysis.contains_key(&at(0x60)));
        assert!(resolver.resolve(at(0x74))?.is_some());
        Ok(())
    }
}
