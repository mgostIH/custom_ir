use super::solve::report_queries;
use super::*;

const JSON_FORMAT: &str = "custom-ir-check-v3";

pub(crate) fn write_error<T: AsRef<str>>(args: &[T], out: &mut impl Write, reason: &str) -> Result<(), String> {
    write_json_error(out, reason, Some(json!(args.iter().map(AsRef::as_ref).collect::<Vec<_>>())))
}

pub(crate) fn write_analysis_error(
    out: &mut impl Write,
    format: crate::format::TextFormat,
    reason: &str,
) -> Result<(), String> {
    match format {
        crate::format::TextFormat::Json => write_json_error(out, reason, None),
        crate::format::TextFormat::Text => write_text_error(out, &reason).map_err(|e| e.to_string()),
    }
}

pub(crate) fn write_text_error(out: &mut impl Write, reason: &dyn std::fmt::Display) -> std::io::Result<()> {
    writeln!(out, "custom-ir check: {reason}")
}

fn write_json_error(out: &mut impl Write, reason: &str, arguments: Option<Value>) -> Result<(), String> {
    let mut record = json!({"format":JSON_FORMAT,
        "verdict":"error","termination":"not_applicable","evidence_kind":"inconclusive","error":reason,"observations":[],
        "receipt_applications":[],"guards":[],"retained_calls":[]});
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
            solve::QueryOutput { records: None, guards: None, extra_work: &mut extra_work, seed: &mut seed },
        )
        .map_or_else(ReportStatus::QueryError, ReportStatus::Verdict));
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
        "summary_l1"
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
        "receipt_applications":subject.summarized.iter().map(|c| json!({"name":c.callee, "entry":ir_analysis::Pc::from(c.entry),
            "pc":c.pc, "guarded":c.guarded, "fallback_blocks":c.fallbacks.iter().map(|b| b.0).collect::<Vec<_>>()})).collect::<Vec<_>>(),
        "receipts":subject.receipts,
        "guarded_receipt_calls":subject.guarded_calls().map(|(site, _)|site.0).collect::<Vec<_>>(),
        "guarded_receipts":subject.guarded_calls().map(|(site, call)| json!({
            "block":site.0, "pc":subject.provenance.get(&Site::Term(*site)).and_then(|b|b.last()).map(|i|ir_analysis::Pc::from(i.address)),
            "callee_entry":destination(&subject.prepared.function().blocks[site.0 as usize].term).map(ir_analysis::Pc::from),
            "result_register":call.result.0, "width":call.width.bits(), "entry_divisor_min":call.minimum,
            "claim":"unsigned_result_below_entry_divisor_on_normal_return", "witness":false
        })).collect::<Vec<_>>(),
        "guards":guards, "retained_calls":subject.retained,
        "reachability_required":options.require_reachable,
        "observations":observations,"termination":"not_applicable",
        "verdict":match &result { Ok(Outcome::Holds)=>"holds", Ok(Outcome::Refuted)=>"refuted", Ok(Outcome::Unknown)=>"unknown", Err(_)=>"error" },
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
    Ok(result.map_or_else(ReportStatus::QueryError, ReportStatus::Verdict))
}

pub(crate) fn tactic_steps(trace: &check::Synthesis, open: bool) -> Vec<Value> {
    trace
        .take()
        .into_iter()
        .map(|s| {
            json!({
                "goal":{"kind":s.goal,"block":s.at.0,"operands":s.operands}, "tactic":s.tactic,
                "budget":{"calls":s.budget.0,"ticks":s.budget.1}, "cost":{"calls":s.cost.0,"ticks":s.cost.1},
                "outcome":s.outcome, "contributed":s.contributed && (!open || s.outcome == "witnessed"),
                "invariants":s.invariants,
            })
        })
        .collect()
}

pub(crate) fn explain_steps(steps: &[Value]) -> String {
    let mut text = String::new();
    for step in steps {
        text += &format!(
            "\n  {}: {} ({} calls, {} ticks)",
            step["tactic"].as_str().expect("tactic"),
            step["outcome"].as_str().expect("outcome"),
            step["cost"]["calls"],
            step["cost"]["ticks"]
        );
        for clause in step["invariants"].as_array().expect("invariants") {
            text += "\n    ";
            text += clause.as_str().expect("checked invariant");
        }
    }
    text
}

pub(crate) fn witness_json(w: &Witness) -> Value {
    json!({"parameters":w.params.iter().map(hex).collect::<Vec<_>>(),
        "registers":w.registers.iter().map(|(r,b)| (r.0,hex(b))).collect::<Vec<_>>(),
        "memory":w.memory,"values":w.values.iter().map(hex).collect::<Vec<_>>(),
        "input_replies":w.inputs.iter().map(|r|json!({"block":r.site.0.0,"inst":r.site.1,"source":r.source,"value":hex(&r.value)})).collect::<Vec<_>>()})
}

pub(super) fn witness_entry(witness: &Witness, arch: Option<&dyn Lifter>) -> String {
    let params: Vec<String> = witness.params.iter().map(hex).collect();
    let registers: Vec<String> = witness
        .registers
        .iter()
        .map(|(r, v)| match arch.and_then(|isa| isa.register(*r)) {
            Some(desc) => format!("{}={}", desc.name, hex(v)),
            None => format!("reg{}={}", r.0, hex(v)),
        })
        .collect();
    let mut parts = Vec::new();
    if !params.is_empty() {
        parts.push(format!("params [{}]", params.join(", ")));
    }
    if !registers.is_empty() {
        parts.push(format!("entry registers {}", registers.join(" ")));
    }
    if !witness.memory.is_empty() {
        let bytes =
            witness.memory.iter().map(|(address, byte)| format!("{address:#x}={byte:#04x}")).collect::<Vec<_>>();
        parts.push(format!("entry memory {}", bytes.join(" ")));
    }
    // Replay completes the projection's free entry values with zeros.
    let state = if parts.is_empty() {
        "(entry state the projection leaves free, replayed as zero)".to_owned()
    } else {
        parts.join(", ")
    };
    if witness.inputs.is_empty() {
        return state;
    }
    let replies: Vec<String> = witness
        .inputs
        .iter()
        .map(|reply| format!("bb{}[{}] source {} = {}", reply.site.0.0, reply.site.1, reply.source, hex(&reply.value)))
        .collect();
    format!("{state}; input replies {}", replies.join(", "))
}

/// `0x`-prefixed hexadecimal of a value of any width.
pub(crate) fn hex(value: &Bits) -> String {
    let digits: String = value.to_le_bytes().iter().rev().map(|b| format!("{b:02x}")).collect();
    let digits = digits.trim_start_matches('0');
    format!("0x{}", if digits.is_empty() { "0" } else { digits })
}

pub(super) fn bounds(value: AbsVal) -> String {
    let (Some((ulo, uhi)), Some((slo, shi)), Some((zero, one))) =
        (value.unsigned(), value.signed(), value.known_bits())
    else {
        return format!("{} bits: no bounds", value.width().bits());
    };
    format!("unsigned [{ulo:#x}, {uhi:#x}], signed [{slo}, {shi}], known zero {zero:#x} one {one:#x}")
}

/// An assertion constant as written back: decimal for signed comparisons and for
/// negative values, otherwise hexadecimal.
pub(super) fn literal(cmp: Cmp, value: &BigInt) -> String {
    let signed = matches!(cmp, Cmp::Slt | Cmp::Sle | Cmp::Sgt | Cmp::Sge);
    if signed || *value < BigInt::from(0u8) { value.to_string() } else { format!("{value:#x}") }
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

/// `bbN`, followed by the label the query used if it differs.
pub(super) fn shown_block(at: BlockId, text: &str) -> String {
    let number = format!("bb{}", at.0);
    if text == number { number } else { format!("{number} ({text})") }
}

/// `%N`, followed by the name the query used if it differs.
pub(super) fn shown_value(value: ValueId, text: &str) -> String {
    let (number, text) = (format!("%{}", value.0), text.trim());
    if text == number { number } else { format!("{number} ({text})") }
}

pub(super) fn write_subject(
    out: &mut impl Write,
    options: &Options<'_>,
    subject: &Subject<'_, '_>,
    ranges: Option<&ir_index::CallerRanges>,
) -> Result<(), String> {
    let Subject { label, prepared, inlined, summarized, retained, .. } = subject;
    let (function, readonly, frame) = (prepared.function(), prepared.readonly(), prepared.frame());
    let w = |error: std::io::Error| error.to_string();
    writeln!(out, "Function: {label}, {} blocks", function.blocks.len()).map_err(w)?;
    if let Some(c) = ranges {
        writeln!(
            out,
            "Conditional premise: caller_ranges callers_closed={} sites={} {} {:?}",
            c.callers_closed,
            c.sites,
            if c.callers_closed { "closed_callers" } else { "observed_callers_only" },
            c.registers
        )
        .map_err(w)?;
    }
    let image = if readonly.is_empty() { "no immutable bytes" } else { "immutable bytes as ROM tables" };
    let stack = if frame.is_some() { "proved private frame (AbiPrivateLocals)" } else { "no private frame contract" };
    let calls = if subject.uses_receipts() || options.summary_requested {
        let mut calls = format!("callee summaries: {} applied, {} calls kept", summarized.len(), retained.len());
        if let Some(guarded) = &subject.guarded_calls {
            calls.push_str(&format!("; guarded receipt postconditions: {}", guarded.calls().len()));
        }
        calls
    } else if inlined.is_empty() {
        "calls stay calls".to_owned()
    } else {
        format!("inlined callees: {}", inlined.join(", "))
    };
    let depends = options.queries.iter().any(|query| matches!(query, CheckQuery::DependsOn { .. }));
    let ram = match (depends, prepared.ordinary_ram() || frame.is_some()) {
        (true, true) => "; dependence memory: ordinary byte RAM",
        (true, false) => "; dependence memory: reads may be device replies",
        (false, true) => "; memory: ordinary byte RAM",
        (false, false) => "",
    };
    writeln!(out, "Contracts: image: {image}; private stack: {stack}{ram}; {calls}").map_err(w)?;
    for call in summarized {
        writeln!(out, "  {}", call.line).map_err(w)?;
    }
    for (site, call) in subject.guarded_calls() {
        writeln!(out, "  proved-receipt at bb{}: normal-return register {} is below the entry divisor when the divisor is at least {}; no call witness",
            site.0, register_name(Some(&Gba), call.result), call.minimum).map_err(w)?;
    }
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
        return Ok((json!(crate::standalone::SOURCE), json!(subject.prepared.function().name), "ir"));
    };
    let (kind, isa) = match image {
        Image::Real { .. } => ("cartridge", "gba"),
        Image::N64 { .. } => ("n64", "mips"),
        Image::Elf(_) => ("elf", "x86"),
        Image::Pe(_) => ("pe", "x86"),
    };
    let entry = match root.executable(image.abi())? {
        ElfRoot::Symbol(name) => json!(name),
        ElfRoot::Entry(_) => json!(subject.entry.map(|entry| format!("{:#x}", entry.pc))),
    };
    Ok((json!({"kind":kind,"sha1":subject.image_sha1}), entry, isa))
}
