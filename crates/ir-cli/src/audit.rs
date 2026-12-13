//! Index-backed statistics and independent, budgeted branch proofs.
use std::{collections::BTreeSet, io::Write};

use ir_analysis::Pc;
use ir_core::{ast::{BlockId, Term}, provenance::{Address, Site}};
use ir_index::{WorkspaceSession, audit::outlier_callers};
use ir_sat::{check::Scope, path::{Limits, SolverBudget}, prune};
use serde::{Deserialize, Serialize};

use crate::{check::{self, BoundImage, BoundOptions}, format::TextFormat, guest, image_bytes::{self, Image, value}};

pub(super) const USAGE: &str = "\
Usage: custom-ir audit INDEX --outlier-callers [--min-majority P] [--min-callers N]
       custom-ir audit INDEX --arithmetic-anomalies (--elf|--pe|--real|--n64) PATH
                       [--function SELECTOR ...] [--max-functions N] [--max-ticks N]
Both: [--cache QIDX] [--max-results N] [--format text|json]

Outliers: narrowest inclusive unsigned interval covering P (default 0.85,
0.5 < P <= 1) of at least N (default 4) distinct known direct callers per
callee input register. Ties are joined. Only exact indexed constants give site
intervals; unknowns count in the denominator. This is not a precondition.

Arithmetic anomalies: dead conditional edges only. Re-lift the matching image
(--real DIR requires the matched cartridge ELF and ROM). No project receipts
or inferred entry premises. Skip declared bodies and open CFGs. Check up to
16 branches per function in context/PC order, default 16 functions (max 64),
2000000 SAT ticks across the request. No proof is not evidence of feasibility.
Both queries return up to 128 results by default (max 4096).";

pub(super) const MAX_FUNCTIONS: usize = 64;
pub(super) const MAX_RESULTS: usize = 4096;

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Mode { OutlierCallers, ArithmeticAnomalies }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    mode: Mode,
    #[serde(default)]
    format: TextFormat,
    #[serde(default, deserialize_with = "crate::mcp::present_number")]
    max_results: Option<usize>,
    #[serde(default, deserialize_with = "crate::mcp::present_number")]
    min_majority: Option<f64>,
    #[serde(default, deserialize_with = "crate::mcp::present_number")]
    min_callers: Option<usize>,
    #[serde(default)]
    pub functions: Vec<String>,
    #[serde(default, deserialize_with = "crate::mcp::present_number")]
    max_functions: Option<usize>,
    #[serde(default, deserialize_with = "crate::mcp::present_number")]
    max_ticks: Option<u64>,
}

impl Request {
    pub(super) fn validate(&self) -> Result<(), String> {
        if self.max_results.is_some_and(|n| !(1..=MAX_RESULTS).contains(&n)) {
            return Err(format!("max_results must be in 1..={MAX_RESULTS}"));
        }
        match self.mode {
            Mode::OutlierCallers => {
                if self.max_ticks.is_some() || self.max_functions.is_some() || !self.functions.is_empty() {
                    return Err("function selection and SAT budgets require --arithmetic-anomalies".into());
                }
                if self.min_callers.is_some_and(|n| n < 2) || self.min_majority.is_some_and(|p| !(p > 0.5 && p <= 1.0)) {
                    return Err("min_callers must be at least 2 and min_majority in (0.5, 1]".into());
                }
            }
            Mode::ArithmeticAnomalies => {
                if self.min_majority.is_some() || self.min_callers.is_some() {
                    return Err("majority thresholds require --outlier-callers".into());
                }
                let cap = self.max_functions.unwrap_or(16);
                if !(1..=MAX_FUNCTIONS).contains(&cap) || self.functions.len() > cap {
                    return Err(format!("max_functions must be in 1..={MAX_FUNCTIONS} and cover all selectors"));
                }
                let ticks = Limits::default().max_ticks;
                if self.max_ticks.is_some_and(|n| !(1..=ticks).contains(&n)) {
                    return Err(format!("max_ticks must be in 1..={ticks}"));
                }
            }
        }
        Ok(())
    }

    pub(super) fn execute(&self, session: &mut WorkspaceSession, bound: Option<&BoundImage<'_, '_>>, out: &mut impl Write)
        -> Result<(), String> {
        let limit = self.max_results.unwrap_or(128);
        match self.mode {
            Mode::OutlierCallers => {
                let report = outlier_callers(&session.report_snapshot()?.functions, self.min_callers.unwrap_or(4),
                    self.min_majority.unwrap_or(0.85), limit)?;
                if self.format == TextFormat::Json { return json(out, self.mode, &report); }
                writeln!(out, "Direct sites: {}; truncated callers: {}; majority groups: {}; outliers: {} (showing {})",
                    report.direct_sites, report.truncated_callers, report.groups_with_majority, report.outlier_count,
                    report.outliers.len()).map_err(|e| e.to_string())?;
                for r in report.outliers {
                    writeln!(out, "{} at {} -> {} reg{} site [{}, {}] outside majority [{}, {}] ({}/{} callers)",
                        r.caller, r.call_pc, r.callee, r.register, r.site_interval.0, r.site_interval.1,
                        r.majority_interval.0, r.majority_interval.1, r.supporting_callers, r.callers).map_err(|e| e.to_string())?;
                }
            }
            Mode::ArithmeticAnomalies => {
                let image = bound.ok_or("dead branch proofs require a matching guest image")?;
                image.image.check_index(session.header())?;
                if image.project_data.is_some() { return Err("dead branch audit requires an image without a project".into()); }
                if matches!(image.image, Image::Real { .. }) && image.cartridge.is_none() {
                    return Err("dead branch audit requires a matched cartridge ELF and ROM".into());
                }
                let report = branches(session, image, &self.functions, self.max_functions.unwrap_or(16),
                    self.max_ticks.unwrap_or(2_000_000), limit)?;
                if self.format == TextFormat::Json { return json(out, self.mode, &report); }
                writeln!(out, "Functions: {}/{}; skipped: {}; branches checked: {}; SAT calls: {}; ticks: {}/{}; dead edges: {} (showing {})",
                    report.visited, report.selected, report.skipped.len(), report.checked_branches, report.sat_calls,
                    report.ticks, report.max_ticks, report.dead_edge_count, report.dead_edges.len()).map_err(|e| e.to_string())?;
                for r in report.dead_edges {
                    write!(out, "{} bb{}", r.function, r.block).map_err(|e| e.to_string())?;
                    if let Some(pc) = r.pc { write!(out, " at {pc}").map_err(|e| e.to_string())?; }
                    writeln!(out, ": condition={} -> bb{} UNSAT", r.dead_condition, r.dead_target).map_err(|e| e.to_string())?;
                }
                for (pc, why) in report.skipped { writeln!(out, "Skipped {pc}: {why}").map_err(|e| e.to_string())?; }
            }
        }
        Ok(())
    }
}

fn json(out: &mut impl Write, mode: Mode, report: &impl Serialize) -> Result<(), String> {
    #[derive(Serialize)]
    struct Output<'a, T> { mode: Mode, #[serde(flatten)] report: &'a T }
    serde_json::to_writer(&mut *out, &Output { mode, report }).map_err(|e| e.to_string())?;
    writeln!(out).map_err(|e| e.to_string())
}

#[derive(Serialize)]
struct DeadEdge {
    function: Pc,
    block: u32,
    pc: Option<Pc>,
    dead_condition: bool,
    dead_target: u32,
}

#[derive(Default, Serialize)]
struct BranchReport {
    selected: usize,
    max_functions: usize,
    visited: usize,
    skipped: Vec<(Pc, String)>,
    max_ticks: u64,
    sat_calls: usize,
    ticks: u64,
    budget_exhausted: bool,
    checked_branches: usize,
    omitted_branches: usize,
    dead_edge_count: usize,
    dead_edges: Vec<DeadEdge>,
}

fn branches(session: &mut WorkspaceSession, image: &BoundImage<'_, '_>, selectors: &[String],
    max_functions: usize, max_ticks: u64, limit: usize) -> Result<BranchReport, String> {
    let selected = selectors.iter().map(|s| session.select_entry(s, None)).collect::<Result<BTreeSet<_>, _>>()?;
    let index = session.report_snapshot()?;
    let mut functions: Vec<_> = index.functions.iter().filter(|f| selected.is_empty() || selected.contains(&f.entry)).collect();
    functions.sort_unstable_by_key(|f| f.entry);
    if !selected.is_empty() && functions.len() != selected.len() { return Err("selector requires an indexed function body".into()); }
    let mut report = BranchReport { selected: functions.len(), max_functions, max_ticks, ..Default::default() };
    let budget = SolverBudget::new(Limits::default().max_calls, max_ticks);
    let exhausted = || matches!(budget.remaining(), (0, _) | (_, 0..=3));
    let policy = prune::Budget::default();
    for f in functions.into_iter().take(max_functions) {
        if exhausted() { break; }
        report.visited += 1;
        if f.declared || f.declared_here || f.failure.is_some() {
            report.skipped.push((f.entry, "declared or unavailable indexed body".into()));
            continue;
        }
        let address = Address::from(f.entry);
        let settings = BoundOptions { limits: policy.per_site, ..Default::default() };
        let result = image.with_budget(address, settings, &budget, |subject| {
            if subject.entry != Some(address) { return Err("lifted entry context does not match index".into()); }
            if let Some(open) = check::open_transfer(subject, image.abi())? { return Err(open.to_string()); }
            let scope = Scope::new(&subject.prepared, policy.per_site).with_solver_budget(&budget);
            let candidates = ordered_branches(scope.function(), &subject.provenance, policy.sites, &mut report);
            for (pc, at) in candidates {
                if exhausted() { report.omitted_branches += 1; continue; }
                report.checked_branches += 1;
                let Some(live) = prune::constant_branch(&scope, at)? else { continue; };
                report.dead_edge_count += 1;
                if report.dead_edges.len() < limit {
                    let Term::BranchIf { yes, no, .. } = &scope.function().blocks[at.0 as usize].term else { unreachable!() };
                    report.dead_edges.push(DeadEdge { function: f.entry, block: at.0, pc, dead_condition: !live,
                        dead_target: if live { no.block.0 } else { yes.block.0 } });
                }
            }
            Ok(())
        });
        if let Err(why) = result { report.skipped.push((f.entry, why)); }
    }
    report.budget_exhausted = exhausted();
    (report.sat_calls, report.ticks) = budget.work();
    Ok(report)
}

fn ordered_branches(f: &ir_core::ast::Function, source: &ir_core::provenance::Provenance,
    cap: usize, report: &mut BranchReport) -> Vec<(Option<Pc>, BlockId)> {
    let mut sites: Vec<_> = f.blocks.iter().enumerate().filter_map(|(i, b)| {
        if !matches!(b.term, Term::BranchIf { .. }) { return None; }
        let at = BlockId(i as u32);
        let pc = source.get(&Site::Term(at)).and_then(|b| b.last()).map(|inst| Pc::from(inst.address));
        Some((pc, at))
    }).collect();
    // Unknown sites come after machine sites, with block ID breaking ties.
    let key = |&(pc, at): &(Option<Pc>, BlockId)| (pc.is_none(), pc, at);
    if sites.len() > cap {
        report.omitted_branches += sites.len() - cap;
        sites.select_nth_unstable_by_key(cap, key);
        sites.truncate(cap);
    }
    sites.sort_unstable_by_key(key);
    sites
}

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let mut args = args.into_iter();
    let path = args.next().filter(|s| !s.starts_with('-')).ok_or(USAGE)?;
    let mut image = image_bytes::Options::default();
    let (mut cache, mut mode, mut format) = (None, None, None);
    let (mut max_results, mut min_callers, mut min_majority, mut max_functions, mut max_ticks) = (None, None, None, None, None);
    let mut functions = Vec::new();
    while let Some(flag) = args.next() {
        if image.take(&flag, &mut args)? { continue; }
        let mut next = || value(&flag, &mut args);
        let bad = |_| format!("invalid value for {flag}");
        let repeated = match flag.as_str() {
            "--outlier-callers" => mode.replace(Mode::OutlierCallers).is_some(),
            "--arithmetic-anomalies" => mode.replace(Mode::ArithmeticAnomalies).is_some(),
            "--cache" => cache.replace(next()?).is_some(),
            "--format" => format.replace(match next()?.as_str() {
                "text" => TextFormat::Text, "json" => TextFormat::Json, _ => return Err("--format expects text or json".into()),
            }).is_some(),
            "--function" => { functions.push(next()?); continue; }
            "--max-results" => max_results.replace(next()?.parse().map_err(bad)?).is_some(),
            "--min-callers" => min_callers.replace(next()?.parse().map_err(bad)?).is_some(),
            "--min-majority" => min_majority.replace(next()?.parse().map_err(|_| format!("invalid value for {flag}"))?).is_some(),
            "--max-functions" => max_functions.replace(next()?.parse().map_err(bad)?).is_some(),
            "--max-ticks" => max_ticks.replace(next()?.parse().map_err(bad)?).is_some(),
            _ => return Err(format!("unknown audit option {flag}")),
        };
        if repeated { return Err(format!("repeated or conflicting {flag}")); }
    }
    let request = Request { mode: mode.ok_or(USAGE)?, format: format.unwrap_or_default(), max_results,
        min_majority, min_callers, functions, max_functions, max_ticks };
    request.validate()?;
    if matches!(request.mode, Mode::OutlierCallers) && image.is_set() { return Err("--outlier-callers uses only the index".into()); }
    let mut session = crate::query::open(&path, cache.as_deref())?;
    match image.load()? {
        Some(image) => guest::with_image(&image, None, None, |bound| request.execute(&mut session, Some(bound), out)),
        None => request.execute(&mut session, None, out),
    }
}

#[cfg(test)]
#[test]
fn branch_allowance_prefers_machine_order_to_link_order() {
    use ir_core::{ast::ContextId, provenance::{Provenance, SourceInst}};
    let mut f = ir_core::text::parse("fn @f(%x:bv1) -> () { entry: br_if %x, yes, no\n yes: ret\n no: ret }").expect("branch");
    f.blocks = vec![f.blocks[0].clone(); 18];
    let mut source = Provenance::new();
    for i in 0..18 {
        let address = Address { context: ContextId(u32::from(i == 0)), pc: if i == 0 { 0 } else { (18 - i) as u64 / 2 } };
        source.insert(Site::Term(BlockId(i)), [SourceInst { address, bytes: Box::default() }].into());
    }
    let mut report = BranchReport::default();
    let sites = ordered_branches(&f, &source, 16, &mut report);
    assert_eq!(report.omitted_branches, 2);
    assert_eq!(sites.iter().map(|(_, b)| b.0).collect::<Vec<_>>(),
        [17,15,16,13,14,11,12,9,10,7,8,5,6,3,4,1]);
}
