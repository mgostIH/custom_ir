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
            if let Some(guards) = output.guards.as_deref_mut() {
                writeln!(
                    out,
                    "  application {}: {} ({}; {})",
                    row["block"], row["binding"], row["discharge"], row["proof_scope"]
                )
                .map_err(|e| e.to_string())?;
                guards.push(row);
            } else {
                writeln!(out, "  application: {row}").map_err(|e| e.to_string())?;
            }
        }
    }
    let mut batch = QueryBatch::new(*subject, limits, options.queries.len());
    let mut telemetry = options
        .telemetry
        .map(std::fs::File::create_new)
        .transpose()
        .map_err(|e| format!("cannot create tactic telemetry: {e}"))?;
    let mut summary = None;
    for query in options.queries {
        let result = batch.check(query);
        *output.extra_work = batch.extra_work();
        let result = result?;
        if let (Some(seed), Some(machine), CheckQuery::Reach { block }, Decision::Witnessed(claim)) =
            (options.seed, subject.machine(), query, result.decision())
        {
            let payload = reach_seed(options, machine, block, &claim.witnesses()[0])?;
            if let SeedOutput::File(path) = seed {
                publish_seed(path, &payload)?;
            }
            *output.seed = Some(payload);
        }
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
        if let Some(rows) = output.records.as_deref_mut() {
            rows.push(result.into_record());
        }
    }
    Ok((batch.outcome(), summary))
}
