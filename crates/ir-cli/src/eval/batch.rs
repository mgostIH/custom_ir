//! CLI batch call-site evaluation delegating execution to `ir_sdk::eval::evaluate_call_sites`.

use ir_sdk::eval::{
    BatchCallSite, BatchOptions as SdkBatchOptions, BatchSiteOutcome,
    EvidenceProvenance as SdkEvidenceProvenance, evaluate_call_sites,
};

use super::*;

#[derive(Deserialize)]
struct IndexedFunction {
    function: PublishedSummary,
}

fn indexed_function(index: &mut WorkspaceSession, selector: &str) -> Result<IndexedFunction, String> {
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
                return Err(io::Error::other("index query exceeds the eval evidence byte cap"));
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
pub(super) struct Site {
    pub(super) caller: Pc,
    pub(super) caller_name: String,
    pub(super) call_pc: Pc,
    pub(super) args: Vec<CallSiteArg>,
    #[serde(default)]
    pub(super) call_args_truncated: bool,
}

#[derive(Clone, Copy, Serialize)]
struct EvidenceProvenance {
    declared: bool,
    proved_receipt: bool,
    linked_library: bool,
}

impl From<SdkEvidenceProvenance> for EvidenceProvenance {
    fn from(p: SdkEvidenceProvenance) -> Self {
        Self {
            declared: p.declared,
            proved_receipt: p.proved_receipt,
            linked_library: p.linked_library,
        }
    }
}

impl From<&PublishedSummary> for EvidenceProvenance {
    fn from(row: &PublishedSummary) -> Self {
        Self {
            declared: row.machine().declared,
            proved_receipt: row.local().proved_receipt,
            linked_library: row.local().linked_library,
        }
    }
}

impl ValidatedBatch {
    pub(crate) fn evaluate(
        self,
        image: &Image,
        index: &mut WorkspaceSession,
    ) -> Result<Value, String> {
        batch(image, index, self.0)
    }
}

fn batch(
    image: &Image,
    index: &mut WorkspaceSession,
    mut opts: BatchOptions,
) -> Result<Value, String> {
    let requested = Literal::Text(std::mem::take(&mut opts.target));
    image.check_index(index.header())?;
    let elf = cartridge_elf(image)?;
    let guest = Guest::new(image, elf.as_ref())?;
    let selected = guest.select(&requested, Some(index))?;
    let Literal::Text(requested) = requested else {
        unreachable!("batch target is a string");
    };
    let selector = Pc::from(selected).to_string();
    let target = match indexed_function(index, &selector) {
        Ok(row) => Some(row.function),
        Err(error) if error.ends_with(": no indexed body") => None,
        Err(error) => return Err(error),
    };
    let blockers = eligibility_blockers(target.as_ref());
    if !opts.force && !blockers.is_empty() {
        return Err(format!(
            "target {requested:?} is not eligible: {}; use --force to override indexed eligibility only",
            blockers.join(", ")
        ));
    }
    let sites: Sites = index_query(index, "--call-sites", &selector)?;
    if Pc::from(selected) != sites.target {
        return Err("indexed call-site target changed".into());
    }

    let total_found = sites.call_sites.len();
    let mut sorted_sites = sites.call_sites;
    sorted_sites.sort_by_key(|s| (s.caller, s.call_pc));
    let mut caller_cache: BTreeMap<Pc, SdkEvidenceProvenance> = BTreeMap::new();
    let mut sdk_sites = Vec::with_capacity(total_found.min(opts.max_sites));
    for s in sorted_sites.into_iter().take(opts.max_sites) {
        let prov = match caller_cache.entry(s.caller) {
            std::collections::btree_map::Entry::Occupied(slot) => *slot.get(),
            std::collections::btree_map::Entry::Vacant(slot) => {
                let caller = indexed_function(index, &s.caller.to_string())?;
                *slot.insert(SdkEvidenceProvenance::from(&caller.function))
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
        &SdkBatchOptions {
            max_steps: opts.max_steps,
            max_total_steps: opts.max_total_steps,
            max_sites: opts.max_sites,
            assume_default_mxcsr: opts.assume_default_mxcsr,
            include_initial_data: opts.include_initial_data,
            include_memory_snapshot: false,
        },
    )
    .map_err(|e| e.to_string())?;
    let omitted = total_found.saturating_sub(opts.max_sites).max(report.omitted);

    let cfg = guest.config(opts.max_steps, opts.assume_default_mxcsr, opts.include_initial_data)?;
    let contract = ir_sdk::eval::EvalContract {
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
    let mut contracts = render::render_contracts(&guest, &contract);
    contracts["caller_frame"] = json!({
        "initial_contents": "unknown",
        "bytes_after_last_pointer": FRAME_BUFFER,
        "max_bytes": MAX_BUFFER,
        "relative_offsets": "preserved",
        "coordinates": "re-lifted caller under the ABI frame contract",
    });
    contracts["declared_index_evidence"] =
        json!("conditional on indexed declarations; execution uses guest bytes");
    contracts["call_site_arguments"] =
        json!("constants and frame offsets re-verified from guest code and concrete immutable bytes");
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
                "caller_provenance": EvidenceProvenance::from(row.site.caller_provenance),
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
                    let bufs = render::render_buffers(&eval_res.buffers);
                    if let Some(buffer) = bufs.values().next() {
                        out["preview"] = buffer["preview"].clone();
                    }
                    out["buffers"] = json!(bufs);
                }
            }
            out
        })
        .collect();

    Ok(json!({
        "image_sha1": image.digest(),
        "entry": sites.target,
        "target": requested,
        "index_sha1": index.header().semantic_contract.sha1,
        "index_version": ir_index::CURRENT_SCHEMA_VERSION,
        "forced": opts.force,
        "target_provenance": target.as_ref().map(EvidenceProvenance::from),
        "blocking_effects": blockers,
        "contracts": contracts,
        "call_sites": rows,
        "grouped_results": render::grouped_results(&rows),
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
    }))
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
