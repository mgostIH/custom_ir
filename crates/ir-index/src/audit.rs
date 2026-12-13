//! Descriptive statistics over known direct calls, never callee preconditions.
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

use ir_analysis::Pc;
use serde::Serialize;

use crate::{CallArgValue, CallEdge, FunctionSummary};

const MAX_EDGES: usize = 1_000_000;

#[derive(Serialize)]
pub struct CallerReport {
    pub min_callers: usize,
    pub min_majority: f64,
    pub direct_sites: usize,
    pub truncated_callers: usize,
    pub groups_with_majority: usize,
    pub outlier_count: usize,
    pub outliers: Vec<Outlier>,
}

#[derive(Serialize)]
pub struct Outlier {
    pub callee: Pc,
    pub register: u16,
    pub callers: usize,
    pub supporting_callers: usize,
    pub majority_interval: (u64, u64),
    pub caller: Pc,
    pub call_pc: Pc,
    pub site_interval: (u64, u64),
}

// Sweep possible lower bounds from high to low. The kth smallest upper bound
// completes the narrowest interval covering k whole caller hulls at this low.
// Include all tied winners so a symmetric distribution doesn't pick a side.
fn majority(hulls: &mut [(u64, u64)], k: usize) -> Option<(u64, u64)> {
    if hulls.len() < k { return None; }
    hulls.sort_unstable();
    let mut highs = BinaryHeap::with_capacity(k);
    let mut best = None;
    for &(lo, hi) in hulls.iter().rev() {
        if highs.len() < k { highs.push(hi); }
        else if hi < highs.peek().copied()? { *highs.peek_mut()? = hi; }
        if highs.len() < k { continue; }
        let end = *highs.peek()?;
        let width = end - lo;
        best = Some(match best {
            Some((w, _, b)) if w == width => (w, lo, b),
            Some(old) if old.0 < width => old,
            _ => (width, lo, end),
        });
    }
    best.map(|(_, lo, hi)| (lo, hi))
}

// V21 stores an absolute interval only for exact constants. Frame addresses,
// forwarded parameters and loaded words are not the numeric offsets they carry.
fn constant(edge: &CallEdge, reg: u16) -> Option<u64> {
    let arg = edge.args.iter().find(|arg| arg.register == reg)?;
    let CallArgValue::Const { v } = arg.value else { return None; };
    Some(v)
}

/// One vote per distinct caller. Unknown sites prevent a vote but never reduce
/// the denominator. Cap examples only after computing the complete population.
pub fn outlier_callers(functions: &[FunctionSummary], min_callers: usize, min_majority: f64, limit: usize)
    -> Result<CallerReport, String> {
    if min_callers < 2 || !(min_majority > 0.5 && min_majority <= 1.0) {
        return Err("min_callers must be at least 2 and min_majority in (0.5, 1]".into());
    }
    let mut report = CallerReport { min_callers, min_majority, direct_sites: 0, truncated_callers: 0,
        groups_with_majority: 0, outlier_count: 0, outliers: Vec::new() };
    let mut incoming = BTreeMap::<Pc, Vec<(Pc, &CallEdge)>>::new();
    for f in functions {
        report.truncated_callers += usize::from(f.call_args_truncated);
        for edge in &f.calls {
            if !edge.kind.is_direct() { continue; }
            report.direct_sites += 1;
            if report.direct_sites > MAX_EDGES { return Err(format!("audit exceeds {MAX_EDGES} direct sites")); }
            incoming.entry(edge.target).or_default().push((f.entry, edge));
        }
    }
    let callees: BTreeMap<_, _> = functions.iter().filter(|f| f.failure.is_none() && incoming.contains_key(&f.entry))
        .map(|f| (f.entry, f)).collect();
    let mut hulls = Vec::new();
    for (callee, mut sites) in incoming {
        let Some(f) = callees.get(&callee) else { continue; };
        if sites.len() < min_callers { continue; }
        sites.sort_unstable_by_key(|&(caller, edge)| (caller, edge.source, edge.kind));
        let by_caller = || sites.chunk_by(|a, b| a.0 == b.0);
        let callers = by_caller().count();
        if callers < min_callers { continue; }
        // Compare ratios, not ceil(n*p): e.g. 0.55 * 100 rounds above 55.
        let floor = (callers as f64 * min_majority) as usize;
        let k = floor + usize::from(floor as f64 / (callers as f64) < min_majority);
        let registers: BTreeSet<_> = sites.iter().flat_map(|(_, edge)| &edge.args)
            .filter(|arg| matches!(arg.value, CallArgValue::Const { .. }))
            .map(|arg| arg.register).collect();
        for register in registers {
            if !f.inputs.contains(&register) { continue; }
            hulls.clear();
            hulls.extend(by_caller().filter_map(|group| group.iter().try_fold((u64::MAX, 0), |(lo, hi), (_, edge)| {
                let v = constant(edge, register)?;
                Some((lo.min(v), hi.max(v)))
            })));
            let Some((lo, hi)) = majority(&mut hulls, k) else { continue; };
            report.groups_with_majority += 1;
            let supporting_callers = hulls.iter().filter(|&&(a, b)| lo <= a && b <= hi).count();
            for &(caller, edge) in &sites {
                let Some(v) = constant(edge, register) else { continue; };
                if (lo..=hi).contains(&v) { continue; }
                report.outlier_count += 1;
                if report.outliers.len() < limit {
                    report.outliers.push(Outlier { callee, register, callers, supporting_callers,
                        majority_interval: (lo, hi), caller, call_pc: edge.source, site_interval: (v, v) });
                }
            }
        }
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CallSiteArg, EdgeKind};

    #[test]
    fn audit_majority_includes_whole_hulls_and_ties() {
        assert_eq!(majority(&mut [(4, 6), (5, 9), (0, 100), (7, 8)], 3), Some((4, 9)));
        assert_eq!(majority(&mut [(0, 0), (1, 1), (2, 2), (3, 3)], 3), Some((0, 3)));
        assert_eq!(majority(&mut [(0, u64::MAX), (0, 0)], 2), Some((0, u64::MAX)));
    }

    #[test]
    fn audit_counts_callers_not_sites_or_symbolic_offsets() -> Result<(), String> {
        let callee = Pc(1, 10);
        let mut rows = vec![FunctionSummary { entry: callee, inputs: vec![1], ..Default::default() }];
        for pc in 1..=4 {
            let v = if pc == 4 { 99 } else { pc };
            let calls = (0..if pc == 4 { 10 } else { 1 }).map(|i| CallEdge {
                target: callee, kind: EdgeKind::Direct, source: Pc(1, pc * 100 + i), reads: None, location: None,
                args: vec![CallSiteArg { register: 1, value: CallArgValue::Const { v } }],
            }).collect();
            rows.push(FunctionSummary { entry: Pc(1, pc), calls, ..Default::default() });
        }
        let report = outlier_callers(&rows, 4, 0.75, 1)?;
        assert_eq!((report.outlier_count, report.outliers.len()), (10, 1));
        assert_eq!(report.outliers[0].majority_interval, (1, 3));
        assert_eq!(report.outliers[0].call_pc, Pc(1, 400));
        assert_eq!(outlier_callers(&rows, 5, 0.75, 1)?.outlier_count, 0);
        rows[1].calls[0].args[0].value = CallArgValue::Frame { off: 1 };
        assert_eq!(outlier_callers(&rows, 4, 0.85, 1)?.groups_with_majority, 0);
        Ok(())
    }
}
