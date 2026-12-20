use super::solve::report_queries;
use super::*;
use ir_image::ImageBytes;

const JSON_FORMAT: &str = "custom-ir-check-v3";

pub(crate) fn write_error<T: AsRef<str>>(args: &[T], out: &mut impl Write, reason: &str) -> Result<(), String> {
    write_json_error(
        out,
        reason,
        None,
        Some(json!(args.iter().map(AsRef::as_ref).collect::<Vec<_>>())),
    )
}

pub(crate) fn write_analysis_error(
    out: &mut impl Write,
    format: crate::format::TextFormat,
    reason: &AnalysisError,
) -> Result<(), String> {
    match format {
        crate::format::TextFormat::Json => {
            let refusal = match reason {
                AnalysisError::Receipt(r) => Some(r),
                AnalysisError::Message(_) => None,
            };
            write_json_error(out, &reason.to_string(), refusal, None)
        }
        crate::format::TextFormat::Text => write_text_error(out, &reason).map_err(|e| e.to_string()),
    }
}

pub(crate) fn write_text_error(out: &mut impl Write, reason: &dyn std::fmt::Display) -> std::io::Result<()> {
    writeln!(out, "custom-ir check: {reason}")
}

fn write_json_error(
    out: &mut impl Write,
    reason: &str,
    refusal: Option<&ir_sat::receipt::Refusal>,
    arguments: Option<Value>,
) -> Result<(), String> {
    let mut record = json!({"format":JSON_FORMAT,
        "verdict":"error","termination":"not_applicable","evidence_kind":"inconclusive","error":reason,"observations":[],
        "receipt_applications":[],"guards":[],"retained_calls":[]});
    record["refusal"] = crate::verify::evidence::refusal(refusal, reason);
    if let Some(arguments) = arguments {
        record["arguments"] = arguments;
    }
    serde_json::to_writer(&mut *out, &record).map_err(|e| e.to_string())?;
    writeln!(out).map_err(|e| e.to_string())
}

pub(super) fn report(
    out: &mut impl Write,
    options: &Options<'_>,
    subject: &Subject<'_, '_>,
) -> Result<ReportStatus, String> {
    let mut session;
    let premise = match options.caller_index {
        Some(CallerSource::Archive(path)) => {
            session = ir_index::WorkspaceSession::open(path)?;
            Some(caller_premise(session.report_snapshot()?, subject, &options.source)?)
        }
        Some(CallerSource::Bound(index)) => Some(caller_premise(index, subject, &options.source)?),
        None => None,
    };
    let ranges = premise.as_ref().map(|p| p.ranges);
    let mut extra_work = (0, 0);
    let mut seed = None;
    if !options.json {
        return Ok(report_queries(
            out,
            options,
            subject,
            ranges,
            solve::QueryOutput {
                records: None,
                guards: None,
                extra_work: &mut extra_work,
                seed: &mut seed,
            },
        )
        .map_or_else(ReportStatus::QueryError, |(outcome, summary)| {
            ReportStatus::Verdict(outcome, summary)
        }));
    }
    let mut observations = Vec::new();
    let mut detail = Vec::new();
    let mut guards = Vec::new();
    let result = report_queries(
        &mut detail,
        options,
        subject,
        ranges,
        solve::QueryOutput {
            records: Some(&mut observations),
            guards: Some(&mut guards),
            extra_work: &mut extra_work,
            seed: &mut seed,
        },
    );
    let (source, entry, isa) = report_source(options.source, subject)?;
    let view = if subject.uses_receipts() {
        "original_l1"
    } else if !subject.inlined.is_empty() {
        "inlined_l1"
    } else if matches!(options.source, Source::Ir) {
        "supplied_ir"
    } else {
        "canonical_l1"
    };
    let callee_summary = subject.uses_receipts() || options.summary_requested;
    let mut record = json!({"format":JSON_FORMAT,"subject":{"source":source,"label":subject.label,"entry":entry,
        "entry_address":subject.entry.map(ir_analysis::Pc::from),"isa":isa,"abi":options.source.abi().map(|abi|abi.name)},
        "view":view,
        "contract":{"bus":"ir_byte_addresses","readonly_tables":!subject.prepared.readonly().is_empty(),"private_stack":subject.prepared.frame().is_some(),
            "ordinary_ram":subject.prepared.ordinary_ram() || subject.prepared.frame().is_some(),
            "aligned_loads":options.source.aligned(),
            "assume_default_mxcsr":options.source.mxcsr(),
            "callee_summary":callee_summary},
        "limits":{"blocks":options.limits.max_blocks,"ops":options.limits.max_ops,"gates":options.limits.max_gates,
            "calls":options.limits.max_calls,"ticks":options.limits.max_ticks,"table_bytes":options.limits.max_table_cells,
            "replay_steps":options.replay_steps,"inline_depth":options.inline_depth},
        "solver_work":options.budget.map(|budget| {
            let (calls, ticks) = budget.work();
            json!({"calls":calls.saturating_add(extra_work.0),"ticks":ticks.saturating_add(extra_work.1)})
        }),
        "receipt_applications":guards,
        "guards":guards.iter().map(|g|json!({"block":g["block"],"required":g["required_guards"],
            "discharge":g["discharge"],"proof_scope":g["proof_scope"],"open_cfg_reason":g["open_cfg_reason"],
            "complement":g["complement"]})).collect::<Vec<_>>(), "retained_calls":subject.retained,
        "reachability_required":options.require_reachable,
        "observations":observations,"termination":"not_applicable",
        "verdict":match &result { Ok((Outcome::Holds,_))=>"holds", Ok((Outcome::Refuted,_))=>"refuted", Ok((Outcome::Unknown,_))=>"unknown", Err(_)=>"error" },
        "error":result.as_ref().err(),"report":String::from_utf8(detail).map_err(|e|e.to_string())?});
    if let Some(premise) = premise {
        let mut encoded = Vec::new();
        ir_index::display::write_address_json(&mut encoded, &premise).map_err(|e| e.to_string())?;
        record["contract"]["caller_ranges"] = serde_json::from_slice(&encoded).map_err(|e| e.to_string())?;
    }
    if let Some(seed) = seed {
        record["seed"] = seed;
    }
    serde_json::to_writer(&mut *out, &record).map_err(|e| e.to_string())?;
    writeln!(out).map_err(|e| e.to_string())?;
    Ok(result.map_or_else(ReportStatus::QueryError, |(outcome, summary)| {
        ReportStatus::Verdict(outcome, summary)
    }))
}

/// Printed IR with each register access annotated by its GBA name (`//` comments).
fn with_register_names(text: &str, arch: &dyn Lifter) -> String {
    let mut out = String::with_capacity(text.len() + text.len() / 4);
    for line in text.lines() {
        out.push_str(line);
        let name = ["read_reg[", "write_reg["]
            .iter()
            .find_map(|op| line.find(op).map(|at| &line[at + op.len()..]))
            .and_then(|rest| rest.split(|c: char| !c.is_ascii_digit()).next())
            .and_then(|digits| digits.parse().ok())
            .and_then(|id| arch.register(RegId(id)));
        if let Some(reg) = name {
            out.push_str("  // ");
            out.push_str(reg.name);
        }
        out.push('\n');
    }
    out
}

pub(super) fn write_subject(
    out: &mut impl Write,
    options: &Options<'_>,
    subject: &Subject<'_, '_>,
    ranges: Option<&ir_index::CallerRanges>,
) -> Result<(), String> {
    let claim::SubjectData {
        label,
        prepared,
        inlined,
        retained,
        ..
    } = &**subject;
    let (function, readonly, frame) = (prepared.function(), prepared.readonly(), prepared.frame());
    let w = |error: std::io::Error| error.to_string();
    writeln!(out, "Function: {label}, {} blocks", function.blocks.len()).map_err(w)?;
    if let Some(c) = ranges {
        writeln!(
            out,
            "Conditional premise: caller_ranges callers_closed={} sites={} {} {:?}",
            c.callers_closed,
            c.sites,
            if c.callers_closed {
                "closed_callers"
            } else {
                "observed_callers_only"
            },
            c.registers
        )
        .map_err(w)?;
    }
    let image = if readonly.is_empty() {
        "no immutable bytes"
    } else {
        "immutable bytes as ROM tables"
    };
    let stack = if frame.is_some() {
        "proved private frame (AbiPrivateLocals)"
    } else {
        "no private frame contract"
    };
    let calls = if subject.uses_receipts() || options.summary_requested {
        let count = subject.calls.as_ref().map_or(0, |p| p.sites().count());
        format!("checked applications: {count}; original calls retained")
    } else if inlined.is_empty() {
        "calls stay calls".to_owned()
    } else {
        format!("inlined callees: {}", inlined.join(", "))
    };
    let depends = options
        .queries
        .iter()
        .any(|query| matches!(query, CheckQuery::DependsOn { .. }));
    let ram = match (depends, prepared.ordinary_ram() || frame.is_some()) {
        (true, true) => "; dependence memory: ordinary byte RAM",
        (true, false) => "; dependence memory: reads may be device replies",
        (false, true) => "; memory: ordinary byte RAM",
        (false, false) => "",
    };
    writeln!(out, "Contracts: image: {image}; private stack: {stack}{ram}; {calls}").map_err(w)?;
    for call in retained {
        writeln!(out, "  {call}").map_err(w)?;
    }
    let arch = options.source.arch();
    if options.emit_ir {
        if let Some(lifter) = arch {
            write!(out, "{}", with_register_names(&function.to_string(), lifter)).map_err(w)?;
        } else {
            write!(out, "{function}").map_err(w)?;
        }
    }
    Ok(())
}

fn report_source(source: Source<'_>, subject: &Subject<'_, '_>) -> Result<(Value, Value, &'static str), String> {
    let Source::Bound { image, root, .. } = source else {
        return Ok((
            json!(crate::standalone::SOURCE),
            json!(subject.prepared.function().name),
            "ir",
        ));
    };
    let (kind, isa) = match image.bytes() {
        ImageBytes::Gba { .. } => ("cartridge", "gba"),
        ImageBytes::N64(_) => ("n64", "mips"),
        ImageBytes::Elf(_) => ("elf", "x86"),
        ImageBytes::Pe(_) => ("pe", "x86"),
    };
    let entry = match root.executable(image.abi())? {
        ElfRoot::Symbol(name) => json!(name),
        ElfRoot::Entry(_) => json!(subject.entry.map(|entry| format!("{:#x}", entry.pc))),
    };
    Ok((json!({"kind":kind,"sha1":image.digest()}), entry, isa))
}
