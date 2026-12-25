use super::*;
pub(super) struct QueryOutput<'a> {
    pub records: Option<&'a mut Vec<Value>>,
    pub guards: Option<&'a mut Vec<Value>>,
    pub extra_work: &'a mut (usize, u64),
    pub seed: &'a mut Option<Value>,
}

pub(super) fn report_queries(
    out: &mut impl Write,
    options: &Options<'_>,
    subject: &Subject<'_, '_>,
    ranges: Option<&ir_index::CallerRanges>,
    mut output: QueryOutput<'_>,
) -> Result<(Outcome, Option<claim::PropertySummary>), String> {
    let domains = claim::entry_domains(ranges)?;
    let limits = QueryLimits {
        limits: options.limits,
        budget: options.budget,
        replay_steps: options.replay_steps,
        require_reachable: options.require_reachable,
        synthesize: options.synthesize,
        smt_witness_only: options.seed.is_some(),
        ranges: &domains,
    };
    write_subject(out, options, subject, ranges)?;
    if let Some(machine) = subject.machine() {
        for row in receipts::binding_report(machine, limits, None)? {
            let binding = row["binding"].as_str().unwrap_or("?");
            let discharge = row["discharge"].as_str().unwrap_or("?");
            let scope = row["proof_scope"].as_str().unwrap_or("?");
            writeln!(out, "  application bb{}: {binding} ({discharge}; {scope})", row["block"])
                .map_err(|e| e.to_string())?;
            if let Some(guards) = output.guards.as_deref_mut() {
                guards.push(row);
            }
        }
    }
    let mut batch = QueryBatch::new(*subject, limits, options.queries.len());
    let mut telemetry = options
        .telemetry
        .map(std::fs::File::create_new)
        .transpose()
        .map_err(|e| format!("cannot create --tactic-telemetry file (use a new path): {e}"))?;
    let mut summary = None;
    for query in options.queries {
        let result = batch.check(query);
        *output.extra_work = batch.extra_work();
        let result = result?;
        let witness = match (options.seed, subject.machine(), query, result.decision()) {
            (Some(_), Some(_), CheckQuery::Reach { block }, Decision::Witnessed(claim)) => {
                Some((block, claim.witnesses()[0].clone()))
            }
            _ => None,
        };
        if let Some(file) = &mut telemetry {
            for step in result.telemetry().steps() {
                serde_json::to_writer(&mut *file, step).map_err(|e| e.to_string())?;
                writeln!(file).map_err(|e| e.to_string())?;
            }
        }
        writeln!(out, "{}", result.detail()).map_err(|e| e.to_string())?;
        if options.queries.len() == 1 {
            summary = Some(result.summary());
        }
        let record = result.into_record();
        if let (Some(seed), Some(machine), Some((block, w))) =
            (options.seed, subject.machine(), witness)
        {
            let seed_target = if *block == "return" {
                record.get("return_block").and_then(serde_json::Value::as_str).unwrap_or(block)
            } else {
                block
            };
            let payload = reach_seed(options, machine, seed_target, &w)?;
            if let SeedOutput::File(path) = seed {
                publish_seed(path, &payload)?;
            }
            *output.seed = Some(payload);
        }
        if let Some(rows) = output.records.as_deref_mut() {
            rows.push(record);
        }
    }
    Ok((batch.outcome(), summary))
}
