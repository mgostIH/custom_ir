//! Arithmetic proof scheduling and machine division evidence.
use ir_image::ImageBytes;
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
};

use arch_common::{Abi, Annotations, Lifted, MachineAnnotation};
use ir_analysis::{
    Pc,
    discover::{
        Discovery, EdgeEvidence, IndirectRequest, IndirectTargets, Limits as DiscoveryLimits, Tails,
        discover_scoped_observed,
    },
};
use ir_core::{
    ast::{Binary, Block, BlockId, Function, Inst, Op, Operand, Term, Width},
    provenance::{Address, Provenance, Site},
};
use ir_index::{CallerRanges, NumericRejection, WorkspaceSession};
use ir_sat::{
    check::{Cmp, Rhs, Scope, Verdict},
    path::{Limits, SolverBudget},
    prune,
};
use serde::Serialize;

use super::{
    AdmittedImage, BoundStatement, Decision, Evidence, MachineMemory, MachinePreparation, Premise, Property, Subject,
    assess_control, decide,
};

pub struct AuditRequest<'a> {
    pub functions: &'a [String],
    pub max_functions: Option<usize>,
    pub max_ticks: Option<u64>,
    pub per_function_ticks: Option<u64>,
    pub divisions_only: bool,
    pub include_trap_guards: bool,
}

#[derive(Serialize)]
pub struct DeadEdge {
    pub function: Pc,
    pub block: u32,
    pub pc: Option<Pc>,
    pub dead_condition: bool,
    pub dead_target: u32,
    pub callers_closed: Option<bool>,
}

#[derive(Serialize)]
pub struct ConditionalEdge {
    #[serde(flatten)]
    pub edge: DeadEdge,
    pub caller_ranges: bool,
    pub return_ranges: bool,
    pub private_stack: bool,
    pub normal_continuation_no_reentry: bool,
}

#[derive(Serialize)]
pub struct DivZero {
    pub matches_caller_ranges: Option<bool>,
    pub callers_closed: Option<bool>,
    pub function: Pc,
    pub block: u32,
    pub instruction: usize,
    pub pc: Option<Pc>,
    pub op: &'static str,
    pub replayed: bool,
    pub entry_registers: BTreeMap<String, String>,
    pub entry_memory: BTreeMap<String, u8>,
}

#[derive(Default, Serialize)]
pub struct BranchReport {
    pub selected: usize,
    pub max_functions: usize,
    pub visited: usize,
    pub inspected: Vec<Pc>,
    pub range_inspections: Vec<(Pc, bool)>,
    pub numeric_admitted: bool,
    pub numeric_rejection: Option<NumericRejection>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub boot_rodata: Vec<(u64, u64)>,
    pub conditional_edges: Vec<ConditionalEdge>,
    pub conditional_attempts: usize,
    pub conditional_edge_count: usize,
    pub conditional_omitted: usize,
    pub conditional_truncated: bool,
    pub return_ranges: Vec<(Pc, u32, Pc)>,
    pub lift_attempts: usize,
    pub max_lift_attempts: usize,
    pub lift_limit_reached: bool,
    pub prefiltered: usize,
    pub skipped_count: usize,
    pub skipped: Vec<(Pc, String)>,
    pub max_ticks: u64,
    pub per_function_ticks: u64,
    pub per_function_budget_hits: usize,
    pub skipped_trap_guards: usize,
    pub sat_calls: usize,
    pub max_calls: usize,
    pub ticks: u64,
    pub budget_exhausted: bool,
    pub calls_exhausted: bool,
    pub ticks_exhausted: bool,
    pub checked_branches: usize,
    pub omitted_branches: usize,
    pub dead_edge_count: usize,
    pub dead_edges: Vec<DeadEdge>,
    pub checked_divisions: usize,
    pub omitted_divisions: usize,
    pub div_zero_count: usize,
    pub div_zeros: Vec<DivZero>,
}

fn call_limit(max_functions: usize) -> usize {
    Limits::default()
        .max_calls
        .max(max_functions.saturating_mul(16))
        .min(16_384)
}

fn exhausted(budget: &SolverBudget) -> bool {
    matches!(budget.remaining(), (0, _) | (_, 0..=3))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum BranchQueryMode {
    GeneralOnly,
    CallerRangesOnly,
    GeneralThenCallerRanges,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum BranchScope {
    General,
    CallerRanges,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct BranchFact {
    live: bool,
    used_caller_ranges: bool,
}

impl BranchReport {
    fn charge(&mut self, calls: usize, ticks: u64) {
        self.sat_calls += calls;
        self.ticks = self.ticks.saturating_add(ticks);
        self.calls_exhausted = self.sat_calls >= self.max_calls;
        self.ticks_exhausted = self.max_ticks.saturating_sub(self.ticks) < 4;
        self.budget_exhausted = self.calls_exhausted || self.ticks_exhausted;
    }

    // A site is checked once, after its last required query completes.
    fn branch(
        &mut self,
        budget: &SolverBudget,
        mode: BranchQueryMode,
        solve: impl Fn(BranchScope) -> Result<prune::Constancy<bool>, String>,
    ) -> Result<Option<BranchFact>, String> {
        use prune::Constancy::*;
        let mut current = match mode {
            BranchQueryMode::CallerRangesOnly => BranchScope::CallerRanges,
            BranchQueryMode::GeneralOnly | BranchQueryMode::GeneralThenCallerRanges => {
                BranchScope::General
            }
        };
        let fallback_allowed = matches!(mode, BranchQueryMode::GeneralThenCallerRanges);
        loop {
            let conditional = current == BranchScope::CallerRanges;
            if exhausted(budget) {
                self.conditional_truncated |= conditional || fallback_allowed;
                self.omitted_branches += 1;
                return Ok(None);
            }
            if conditional {
                self.conditional_attempts += 1;
            }
            match solve(current)? {
                Constant(live) => {
                    self.checked_branches += 1;
                    return Ok(Some(BranchFact {
                        live,
                        used_caller_ranges: conditional,
                    }));
                }
                Interrupted(_) => {
                    self.conditional_truncated |= conditional || fallback_allowed;
                    self.omitted_branches += 1;
                    return Ok(None);
                }
                NotEstablished if !conditional && fallback_allowed => {
                    current = BranchScope::CallerRanges;
                }
                NotEstablished => {
                    self.checked_branches += 1;
                    return Ok(None);
                }
            }
        }
    }

    fn record_division(
        &mut self,
        seen: &mut BTreeMap<Pc, bool>,
        function: Pc,
        callers_closed: Option<bool>,
        division: DivisionWitness<'_>,
        limit: usize,
    ) {
        use std::collections::btree_map::Entry;
        let DivisionWitness {
            site,
            witness,
            matches_caller_ranges,
        } = division;
        let caller_compatible = matches_caller_ranges == Some(true);
        if let Some(pc) = site.pc {
            match seen.entry(pc) {
                Entry::Vacant(entry) => {
                    entry.insert(caller_compatible);
                    self.div_zero_count += 1;
                }
                Entry::Occupied(mut entry) if caller_compatible && !*entry.get() => {
                    entry.insert(true);
                    if let Some(i) = self.div_zeros.iter().position(|row| row.pc == Some(pc)) {
                        self.div_zeros.remove(i);
                    }
                }
                Entry::Occupied(_) => return,
            }
        } else {
            self.div_zero_count += 1;
        }
        if limit == 0 {
            return;
        }
        if self.dead_edges.len() + self.div_zeros.len() == limit {
            if !caller_compatible {
                return;
            }
            if self
                .div_zeros
                .last()
                .is_some_and(|row| row.matches_caller_ranges != Some(true))
            {
                self.div_zeros.pop();
            } else if self.dead_edges.pop().is_none() {
                return;
            }
        }
        let position = if caller_compatible {
            self.div_zeros
                .partition_point(|row| row.matches_caller_ranges == Some(true))
        } else {
            self.div_zeros.len()
        };
        self.div_zeros.insert(
            position,
            DivZero {
                function,
                block: site.at.0,
                instruction: site.idx,
                pc: site.pc,
                op: site.op_name,
                replayed: true,
                callers_closed,
                matches_caller_ranges,
                entry_registers: witness
                    .registers
                    .iter()
                    .map(|(r, v)| (format!("reg{}", r.0), super::hex(v)))
                    .collect(),
                entry_memory: witness
                    .memory
                    .iter()
                    .map(|(addr, &byte)| (format!("{addr:#x}"), byte))
                    .collect(),
            },
        );
    }
}

pub fn branches(
    session: &mut WorkspaceSession,
    image: &AdmittedImage,
    request: &AuditRequest<'_>,
    limit: usize,
) -> Result<BranchReport, String> {
    let selected = request
        .functions
        .iter()
        .map(|s| session.select_entry(s, None))
        .collect::<Result<BTreeSet<_>, _>>()?;
    let max_functions = request.max_functions.unwrap_or(16);
    let max_ticks = request.max_ticks.unwrap_or(2_000_000);
    let per_function_ticks = request
        .per_function_ticks
        .unwrap_or(if selected.is_empty() && max_functions > 1 {
            250_000
        } else {
            max_ticks
        })
        .min(max_ticks);
    let index = session.report_snapshot()?;
    let memory = MachineMemory::for_audit(image, index)?;
    let admission = memory.audit_admission(index);
    let numeric = admission.token();
    let by_entry: BTreeMap<_, _> = index.functions.iter().map(|f| (f.entry, f)).collect();
    let mut functions: Vec<_> = index
        .functions
        .iter()
        .filter(|f| selected.is_empty() || selected.contains(&f.entry))
        .collect();
    // A sub-budget bounds one outlier, but a prefix of large CFGs can still
    // consume the request. Prefer short jobs within each evidence class.
    let sweep = selected.is_empty() && max_functions > 1 && !request.divisions_only;
    functions.sort_unstable_by_key(|f| {
        (
            !f.local().arithmetic_candidate,
            numeric.and_then(|token| token.callers(f)).is_none(),
            sweep.then_some((f.blocks, f.ops)),
            f.entry,
        )
    });
    if !selected.is_empty() && functions.len() != selected.len() {
        return Err("selector requires an indexed function body".into());
    }
    let mut report = BranchReport {
        selected: functions.len(),
        max_functions,
        max_ticks,
        numeric_admitted: numeric.is_some(),
        numeric_rejection: admission.rejection(),
        boot_rodata: index.header.semantic_contract.boot_rodata.clone(),
        per_function_ticks,
        max_calls: call_limit(max_functions),
        max_lift_attempts: if request.divisions_only { 16 } else { 4 } * max_functions,
        ..Default::default()
    };
    report.charge(0, 0);
    let mut witnessed_divisions = BTreeMap::new();
    let policy = prune::Budget::default();
    // In division-only mode do not issue speculative indirect-target SAT
    // queries while discovering bodies which may have no obligations at all.
    let mut discovery = policy.per_site;
    if request.divisions_only {
        discovery.max_calls = 0;
    }
    let faults = if request.include_trap_guards {
        Faults::None
    } else {
        match image.bytes() {
            ImageBytes::N64(_) => Faults::Mips,
            ImageBytes::Elf(_) | ImageBytes::Pe(_) => Faults::X86,
            ImageBytes::Gba { .. } => Faults::None,
        }
    };
    for f in functions {
        let remaining = max_ticks.saturating_sub(report.ticks);
        if report.budget_exhausted || report.visited == max_functions {
            break;
        }
        if f.joined().declared_here
            || f.failure().is_some()
            || f.machine().local_unresolved
            || f.local().unmodeled_here
            || f.machine().effects.unknown_call
            || f.joined().calls.iter().any(|c| {
                c.kind == ir_index::EdgeKind::DirectExternal
                    || c.kind == ir_index::EdgeKind::Direct
                        && (request.divisions_only
                            || numeric
                                .and_then(|token| token.returns(by_entry.get(&c.target)?))
                                .is_none())
            })
            || matches!(image.bytes(), ImageBytes::Elf(elf) if elf.linkage_stub(f.entry.1))
        {
            report.prefiltered += 1;
            if !selected.is_empty() {
                report.skipped_count += 1;
                if report.skipped.len() < limit {
                    report.skipped.push((
                        f.entry,
                        "prefiltered: unavailable, open or ineligible indexed body".into(),
                    ));
                }
            }
            continue;
        }
        if report.lift_attempts == report.max_lift_attempts {
            report.lift_limit_reached = true;
            break;
        }
        report.lift_attempts += 1;
        let address = Address::from(f.entry);
        // A body with calls is eligible only for a conditional proof. A
        // matched return bounds the normal continuation, not intermediate
        // visits to this body by a callee or any of its descendants.
        let conditional_call = f.joined().calls.iter().any(|e| e.kind == ir_index::EdgeKind::Direct);
        let allowance = remaining.min(per_function_ticks);
        let omitted_before = report.omitted_branches + report.omitted_divisions;
        let budget = SolverBudget::new(report.max_calls - report.sat_calls, allowance);
        let entry = ir_index::GuestCodePc::resolve(
            image.abi(),
            ir_index::overlay::PcSelector {
                pc: address.pc,
                context: Some(address.context.0),
            },
        )?;
        let result = (|| -> Result<(), String> {
            let mut request_body = MachinePreparation::new(&memory.0, entry.address());
            request_body.private_stack = conditional_call;
            request_body.solver = Some((discovery, &budget));
            let mut divisions = DivisionAudit::default();
            let mut subject =
                super::prepare::prepare(&request_body, Some(&mut divisions)).map_err(|e| e.to_string())?;
            let divisions = &divisions;
            if subject.entry != Some(address) {
                return Err("lifted entry context does not match index".into());
            }
            if !conditional_call && subject.prepared.frame().is_some() {
                return Err("unconditional audit requires flat memory".into());
            }
            if conditional_call {
                subject.premises.push(Premise::PrivateStack);
                let body = subject.body.prepared.function();
                let tokens = ir_analysis::extract::CallTokens::collect(body, image.abi());
                for (n, b) in body.blocks.iter().enumerate() {
                    let block = BlockId(n as u32);
                    let Some(linked) = ir_analysis::extract::destination(&b.term) else {
                        continue;
                    };
                    let Some(call) = subject.call_site(block, linked) else {
                        continue;
                    };
                    let target = Pc::from(linked);
                    let Some(callee) = by_entry.get(&target) else { continue };
                    let Some(range) = numeric.and_then(|token| token.returns(callee)) else {
                        continue;
                    };
                    let Some(source) = subject
                        .provenance
                        .get(&Site::Term(block))
                        .and_then(|b| b.last())
                        .map(|i| Pc::from(i.address))
                    else {
                        continue;
                    };
                    if callee.machine().declared
                        || callee.local().proved_receipt
                        || callee.local().linked_library
                        || target == f.entry
                        || range.link_mode.is_some_and(|mode| tokens.bit(&b.term) != Some(mode))
                        || !f
                            .joined().calls
                            .iter()
                            .any(|e| e.kind == ir_index::EdgeKind::Direct && e.target == target && e.source == source)
                    {
                        continue;
                    }
                    let returns = range
                        .registers
                        .iter()
                        .filter_map(|fact| Some((ir_core::ast::RegId(fact.register), fact.domain()?)))
                        .collect();
                    subject.premises.push(Premise::MatchedCallee { block, call, returns });
                }
            }
            let control = assess_control(&subject);
            if let Some(issue) = control.issue() {
                return Err(issue.to_string());
            }
            let body = subject.prepared.function();
            let mut returns = Vec::new();
            let mut premises = Vec::new();
            for premise in &subject.premises {
                if let Premise::MatchedCallee {
                    block,
                    call,
                    returns: domains,
                } = premise
                {
                    returns.extend(domains.iter().map(|&(reg, domain)| (*block, reg, domain)));
                    premises.push((f.entry, block.0, Pc::from(call.linked_target)));
                }
            }
            let div_sites = if conditional_call {
                Vec::new()
            } else {
                ordered_divisions(body, &subject.provenance, divisions, policy.sites, &mut report)
            };
            if request.divisions_only && div_sites.is_empty() {
                return Ok(());
            }
            let has_returns = !premises.is_empty();
            report.return_ranges.extend(premises);
            let scope = Scope::new(&subject.prepared, policy.per_site).with_solver_budget(&budget);
            let caller_ranges = numeric.and_then(|token| token.callers(f));
            let callers_closed = caller_ranges.map(|c| c.callers_closed);
            let ranges = super::entry_domains(caller_ranges)?;
            let constrained = scope.with_entry_ranges(&ranges)?;
            let candidates = if request.divisions_only {
                Vec::new()
            } else {
                ordered_branches(
                    body,
                    &subject.provenance,
                    divisions,
                    policy.sites,
                    faults,
                    conditional_call || !ranges.is_empty(),
                    &mut report,
                )
            };
            let phase = if div_sites
                .iter()
                .any(|site| !matches!(site.probe, DivisionProbe::Instruction))
            {
                let (function, _) = divisions.phase.as_ref().expect("phase for machine division checks");
                let prepared = ir_analysis::view::PreparedFunction::new(
                    Cow::Borrowed(function),
                    subject.prepared.readonly(),
                    None,
                    subject.prepared.ordinary_ram(),
                )?;
                Some(prepared)
            } else {
                None
            };
            let phase_scopes = phase
                .as_ref()
                .map(|prepared| {
                    let plain = Scope::new(prepared, policy.per_site).with_solver_budget(&budget);
                    Ok::<_, String>([plain, plain.with_entry_ranges(&ranges)?])
                })
                .transpose()?;
            // A closed fallback may have no obligations after re-lifting.
            // Count the inspection but never report it as a solver check.
            report.visited += 1;
            if report.inspected.len() < limit {
                report.inspected.push(f.entry);
            }
            if let Some(closed) = callers_closed
                && report.range_inspections.len() < limit
            {
                report.range_inspections.push((f.entry, closed));
            }
            for (pc, at) in candidates {
                let mode = if conditional_call {
                    BranchQueryMode::CallerRangesOnly
                } else if !ranges.is_empty() {
                    BranchQueryMode::GeneralThenCallerRanges
                } else {
                    BranchQueryMode::GeneralOnly
                };
                let Some(fact) = report.branch(&budget, mode, |query_scope| match query_scope {
                    BranchScope::CallerRanges => prune::excluded_branch(&constrained, at, &returns),
                    BranchScope::General => prune::excluded_branch(&scope, at, &[]),
                })?
                else {
                    continue;
                };
                let live = fact.live;
                let stmt = BoundStatement::bind(
                    Subject::Machine(&subject),
                    format!("exclude branch bb{}", at.0),
                    vec![Site::Term(at)],
                    Property::ExcludedBranch,
                    if fact.used_caller_ranges { &ranges } else { &[] },
                );
                let decision = decide(
                    stmt,
                    "unsat_alternative",
                    serde_json::json!({"live":live}),
                    Evidence::Universal(Property::ExcludedBranch),
                    &control,
                )?;
                let conditional = match decision {
                    Decision::Conditional(_) => true,
                    Decision::Machine(_) => false,
                    Decision::Lifted(_) | Decision::Witnessed(_) | Decision::Unknown(_) => continue,
                };
                if conditional {
                    report.conditional_edge_count += 1;
                    if report.conditional_edges.len() == limit {
                        report.conditional_omitted += 1;
                        report.conditional_truncated = true;
                        continue;
                    }
                } else {
                    report.dead_edge_count += 1;
                }
                let Term::BranchIf { yes, no, .. } = &scope.function().blocks[at.0 as usize].term else {
                    unreachable!()
                };
                let edge = DeadEdge {
                    function: f.entry,
                    block: at.0,
                    pc,
                    dead_condition: !live,
                    callers_closed,
                    dead_target: if live { no.block.0 } else { yes.block.0 },
                };
                if conditional {
                    report.conditional_edges.push(ConditionalEdge {
                        edge,
                        caller_ranges: !ranges.is_empty(),
                        return_ranges: has_returns,
                        private_stack: conditional_call,
                        normal_continuation_no_reentry: has_returns,
                    });
                } else if report.dead_edges.len() + report.div_zeros.len() < limit {
                    report.dead_edges.push(edge);
                }
            }
            for sites in div_sites.chunk_by(|a, b| a.pc.is_some() && a.pc == b.pc) {
                let Some(witness) =
                    division_witness(&mut report, &budget, sites, caller_ranges, |site, restricted| {
                        let scope = match &site.probe {
                            DivisionProbe::Instruction => [scope, constrained][usize::from(restricted)],
                            DivisionProbe::Guard { .. } | DivisionProbe::AlwaysZero => phase_scopes
                                .expect("machine division sites come from the phase body")[usize::from(restricted)],
                        };
                        let DivisionSite { at, idx, probe, .. } = site;
                        match probe {
                            DivisionProbe::Instruction => check_division_zero(&scope, *at, *idx),
                            DivisionProbe::Guard { divisor } => {
                                ir_sat::check::assert(&scope, *at, divisor, Cmp::Ne, Rhs::constant(0))
                            }
                            DivisionProbe::AlwaysZero => {
                                ir_sat::check::reach_site(&scope, Site::Inst(*at, *idx)).map(|(verdict, _)| verdict)
                            }
                        }
                    })?
                else {
                    continue;
                };
                report.record_division(&mut witnessed_divisions, f.entry, callers_closed, witness, limit);
            }
            Ok(())
        })();
        // The backend charges at term boundaries. Account for the actual
        // work (even an overrun or failed lift), never the reserved allowance.
        let (calls, ticks) = budget.work();
        report.charge(calls, ticks);
        // An allowance below one gate can prevent the first query. It
        // should not turn an obligation-free lift into a budget hit.
        if allowance == per_function_ticks
            && budget.remaining().1 < 4
            && (calls != 0 || report.omitted_branches + report.omitted_divisions > omitted_before)
        {
            report.per_function_budget_hits += 1;
        }
        if let Err(why) = result {
            report.skipped_count += 1;
            if report.skipped.len() < limit {
                report.skipped.push((f.entry, why));
            }
        }
    }
    Ok(report)
}

fn is_zero_operand(f: &Function, op: &Operand) -> bool {
    let literal = match op {
        Operand::Imm(bits) => Some(bits),
        Operand::Value(_) => {
            definition(f, op).and_then(|i| if let Op::Const(bits) = &i.op { Some(bits) } else { None })
        }
    };
    literal.is_some_and(|bits| bits.as_biguint().map_or_else(|| bits.low_u64() == 0, |n| n.bits() == 0))
}

fn division_fault(op: &Op) -> bool {
    matches!(op, Op::Trap(_) | Op::ReadInput(arch_mips::UNPREDICTABLE_HI, Width::B64))
}

fn is_zero_div_trap_block(b: &Block) -> bool {
    matches!(b.term, Term::TrapExit(_)) || b.insts.iter().any(|i| division_fault(&i.op))
}

fn operand_matches_divisor(
    f: &ir_core::ast::Function,
    candidate: &ir_core::ast::Operand,
    divisor: &ir_core::ast::Operand,
    depth: usize,
) -> bool {
    if candidate == divisor {
        return true;
    }
    if depth == 0 {
        return false;
    }
    let ir_core::ast::Operand::Value(div_id) = *divisor else {
        return false;
    };
    for b in &f.blocks {
        for inst in &b.insts {
            if inst.results.iter().any(|r| r.id == div_id) {
                // Only zero-preserving extensions preserve `x == 0 <=> ext(x) == 0`.
                return matches!(inst.op, Op::ZExt(_) | Op::SExt(_))
                    && inst
                        .args
                        .first()
                        .is_some_and(|a| operand_matches_divisor(f, candidate, a, depth - 1));
            }
        }
    }
    false
}

fn zero_comparison<'a>(f: &'a Function, cond: &Operand, op: Binary) -> Option<&'a Operand> {
    let inst = definition(f, cond)?;
    if inst.op != Op::Binary(op) {
        return None;
    }
    match inst.args.as_slice() {
        [a, b] if is_zero_operand(f, b) => Some(a),
        [a, b] if is_zero_operand(f, a) => Some(b),
        _ => None,
    }
}

fn or_zero_eq_operand<'a>(f: &'a Function, cond: &Operand) -> impl Iterator<Item = &'a Operand> {
    definition(f, cond)
        .filter(|i| i.op == Op::Binary(Binary::Or))
        .into_iter()
        .flat_map(|i| &i.args)
        .filter_map(|arg| zero_comparison(f, arg, Binary::Eq))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum GuardKind {
    Equal,
    NotEqual,
    Combined,
}

impl GuardKind {
    fn fault(self, f: &Function, at: BlockId) -> Option<(BlockId, &Operand)> {
        let Term::BranchIf { cond, yes, no } = &f.blocks[at.0 as usize].term else {
            return None;
        };
        let (alt, raw) = match self {
            Self::Equal => (yes.block, zero_comparison(f, cond, Binary::Eq)?),
            Self::NotEqual => (no.block, zero_comparison(f, cond, Binary::Ne)?),
            Self::Combined => (
                yes.block,
                or_zero_eq_operand(f, cond)
                    .next()
                    .or_else(|| zero_comparison(f, cond, Binary::Eq))?,
            ),
        };
        is_zero_div_trap_block(&f.blocks[alt.0 as usize]).then_some((alt, raw))
    }
}

struct ExtractedCheck<'a> {
    branch: BlockId,
    operation: Site,
    instruction: &'a Inst,
    signed: bool,
    kind: GuardKind,
    raw: &'a Operand,
}

/// Find the exact arm while the lifted divisor and guard still have their original SSA IDs.
fn division_checks(unit: &Lifted) -> Vec<ExtractedCheck<'_>> {
    let f = &unit.function;
    let mut checks = Vec::new();
    let mut handled = BTreeSet::new();
    for (bi, b) in f.blocks.iter().enumerate() {
        let at = BlockId(bi as u32);
        let Some((idx, instruction, signed)) = b.insts.iter().enumerate().find_map(|(i, inst)| {
            let signed = matches!(inst.op, Op::Binary(Binary::SDiv | Binary::SRem));
            if !signed && !matches!(inst.op, Op::Binary(Binary::UDiv | Binary::URem)) {
                return None;
            }
            Some((i, inst, signed))
        }) else {
            continue;
        };
        let divisor = &instruction.args[1];
        for (pi, pb) in f.blocks.iter().enumerate() {
            let branch = BlockId(pi as u32);
            let Term::BranchIf { yes, no, cond } = &pb.term else {
                continue;
            };
            if handled.contains(&branch) {
                continue;
            }
            let candidate = if yes.block == at && is_zero_div_trap_block(&f.blocks[no.block.0 as usize]) {
                zero_comparison(f, cond, Binary::Ne).map(|raw| (GuardKind::NotEqual, raw))
            } else if no.block == at && is_zero_div_trap_block(&f.blocks[yes.block.0 as usize]) {
                zero_comparison(f, cond, Binary::Eq)
                    .map(|raw| (GuardKind::Equal, raw))
                    .or_else(|| {
                        if !signed || !f.blocks[yes.block.0 as usize].params.is_empty() {
                            return None;
                        }
                        or_zero_eq_operand(f, cond)
                            .find(|raw| operand_matches_divisor(f, raw, divisor, 3))
                            .map(|raw| (GuardKind::Combined, raw))
                    })
            } else {
                None
            };
            if let Some((kind, raw)) = candidate
                && operand_matches_divisor(f, raw, divisor, 3)
            {
                checks.push(ExtractedCheck {
                    branch,
                    operation: Site::Inst(at, idx),
                    instruction,
                    signed,
                    kind,
                    raw,
                });
                handled.insert(branch);
                break;
            }
        }
    }
    checks
}

#[derive(Clone, Copy, Debug)]
struct MachineDivision {
    signed: bool,
    kind: GuardKind,
    literal_zero: bool,
}

#[derive(Debug, Default)]
pub(super) struct DivisionAudit {
    sites: BTreeMap<Pc, MachineDivision>,
    phase: Option<(Function, Provenance)>,
}

impl DivisionAudit {
    pub(super) fn collect(&mut self, unit: &mut Lifted, address: Address) {
        let mut annotations = Annotations::new();
        for check in division_checks(unit) {
            let pc = origin_pc(&unit.provenance, check.operation)
                .or_else(|| origin_pc(&unit.provenance, Site::Term(check.branch)))
                .unwrap_or_else(|| address.into());
            let [dividend, divisor] = check.instruction.args.as_slice() else {
                unreachable!("division arity")
            };
            // Immediate divisors have no SSA binding; their machine site is still audited.
            if let Operand::Value(divisor) = *divisor {
                annotations
                    .entry(check.operation)
                    .or_default()
                    .push(MachineAnnotation::DivisionCheck {
                        signed: check.signed,
                        divisor,
                        dividend: match *dividend {
                            Operand::Value(id) => Some(id),
                            Operand::Imm(_) => None,
                        },
                        width: check.instruction.results[0].width,
                    });
            }
            // MIPS $zero can be a literal (or a truncation of one).
            let literal_zero = is_zero_operand(&unit.function, check.raw)
                || matches!(definition(&unit.function, check.raw),
                    Some(i) if matches!(i.op, Op::Trunc(_)) && is_zero_operand(&unit.function, &i.args[0]));
            self.sites.entry(pc).or_insert(MachineDivision {
                signed: check.signed,
                kind: check.kind,
                literal_zero,
            });
        }
        for (site, facts) in annotations {
            unit.annotations.entry(site).or_default().extend(facts);
        }
    }

    /// Without cross-window register promotion, even a constant producer in
    /// an earlier instruction cannot erase the divide's cause-specific test.
    /// Restrict this view to the machine windows admitted by canonical discovery.
    pub(super) fn retain_phase(
        &mut self,
        root: Address,
        abi: &Abi<'_>,
        readonly: &[(u64, &[u8])],
        limits: DiscoveryLimits,
        canonical: &Discovery,
        mut decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    ) -> Result<(), String> {
        if self.sites.is_empty() {
            return Ok(());
        }
        let windows = canonical.admitted_windows(root);
        let mut targets = BTreeMap::<Address, BTreeSet<Address>>::new();
        for jump in canonical.indirect_jumps(root) {
            if let Some(resolved) = &jump.exhaustive_targets {
                targets
                    .entry(jump.source.unwrap_or(jump.window))
                    .or_default()
                    .extend(resolved);
            }
        }
        // A folded guard can remove the computed terminator before discovery
        // records a closed jump. Its machine edge still names the destination.
        for edge in canonical.edges() {
            if edge.function == root
                && matches!(
                    edge.evidence,
                    EdgeEvidence::RomStatic { .. }
                        | EdgeEvidence::SatExhaustive
                        | EdgeEvidence::ExternallyResolved { .. }
                )
            {
                targets.entry(edge.source).or_default().insert(edge.target);
            }
        }
        // Seed the phase view with canonical destinations. Do not close its
        // residuals by PC: different lifted occurrences may share that PC.
        let mut resolver = |request: IndirectRequest<'_>| {
            Ok(IndirectTargets {
                targets: targets.get(&request.source).into_iter().flatten().copied().collect(),
                ..Default::default()
            })
        };
        let mut phase = discover_scoped_observed(
            &[root],
            abi,
            readonly,
            limits,
            |scope, at| {
                let i = windows.partition_point(|&(start, _)| start <= at);
                if i == 0 || windows[i - 1].0.context != at.context || at.pc > windows[i - 1].1 {
                    return Ok(None);
                }
                decode(scope, at)
            },
            Some(&mut resolver),
            Tails::REFUSED,
            &ir_analysis::view::INSTRUCTION,
        )?;
        if let Some(body) = phase.bodies.remove(&root) {
            self.phase = Some(ir_analysis::CanonicalBody::unwrap_parts(body));
        }
        Ok(())
    }
}

fn origin_pc(source: &Provenance, site: Site) -> Option<Pc> {
    source.get(&site).and_then(|b| b.last()).map(|i| Pc::from(i.address))
}

fn definition<'a>(f: &'a Function, operand: &Operand) -> Option<&'a Inst> {
    let Operand::Value(id) = *operand else { return None };
    f.blocks
        .iter()
        .flat_map(|b| &b.insts)
        .find(|i| i.results.iter().any(|r| r.id == id))
}

fn division_guard_pred<'a>(
    f: &'a ir_core::ast::Function,
    at: BlockId,
    divisor: &ir_core::ast::Operand,
) -> Option<(BlockId, &'a ir_core::ast::Operand)> {
    for (bi, b) in f.blocks.iter().enumerate() {
        let pred = BlockId(bi as u32);
        let Term::BranchIf { cond, yes, no } = &b.term else {
            continue;
        };
        let accept = |raw: &&Operand| operand_matches_divisor(f, raw, divisor, 3);
        let raw = if yes.block == at && is_zero_div_trap_block(&f.blocks[no.block.0 as usize]) {
            zero_comparison(f, cond, Binary::Ne).filter(accept)
        } else if no.block == at && is_zero_div_trap_block(&f.blocks[yes.block.0 as usize]) {
            zero_comparison(f, cond, Binary::Eq)
                .filter(accept)
                .or_else(|| or_zero_eq_operand(f, cond).find(accept))
        } else {
            None
        };
        if let Some(raw_divisor) = raw {
            return Some((pred, raw_divisor));
        }
    }
    None
}

/// Check whether a division/remainder instruction can execute with a zero divisor.
/// Lifters (e.g. x86 `div`/`idiv`, MIPS `div`/`divu`) emit an internal
/// zero-divisor guard branch to a trap/unpredictable block immediately before
/// the `udiv`/`sdiv` block; when present and tied directly to the divisor operand,
/// assert `divisor != 0` at that guard terminator.
fn check_division_zero(scope: &Scope<'_, '_>, at: BlockId, idx: usize) -> Result<Verdict, String> {
    let f = scope.function();
    let divisor = &f.blocks[at.0 as usize].insts[idx].args[1];
    if let Some((pred, raw_divisor)) = division_guard_pred(f, at, divisor) {
        return ir_sat::check::assert(scope, pred, raw_divisor, Cmp::Ne, Rhs::constant(0));
    }
    ir_sat::check::assert_before(scope, Site::Inst(at, idx), divisor, Cmp::Ne, Rhs::constant(0))
}

enum DivisionProbe {
    Instruction,
    Guard { divisor: Operand },
    AlwaysZero,
}

struct DivisionSite {
    pc: Option<Pc>,
    at: BlockId,
    idx: usize,
    op_name: &'static str,
    probe: DivisionProbe,
}

struct DivisionWitness<'a> {
    site: &'a DivisionSite,
    witness: ir_sat::check::Witness,
    matches_caller_ranges: Option<bool>,
}

fn division_witness<'a>(
    report: &mut BranchReport,
    budget: &SolverBudget,
    sites: &'a [DivisionSite],
    callers: Option<&CallerRanges>,
    solve: impl Fn(&DivisionSite, bool) -> Result<Verdict, String>,
) -> Result<Option<DivisionWitness<'a>>, String> {
    let mut restricted = callers.is_some_and(|c| !c.registers.is_empty());
    loop {
        let (mut checked, mut omitted) = (0, 0);
        let mut best = None;
        for (i, site) in sites.iter().enumerate() {
            if exhausted(budget) {
                omitted += sites.len() - i;
                break;
            }
            match solve(site, restricted)? {
                Verdict::Witnessed(witness) => {
                    checked += 1;
                    let matches_caller_ranges = callers.and_then(|c| {
                        c.matches(|r| witness.registers.get(&ir_core::ast::RegId(r)).map(|v| v.low_u64()))
                    });
                    let candidate = DivisionWitness {
                        site,
                        witness: witness.into_candidate(),
                        matches_caller_ranges,
                    };
                    if !restricted || matches_caller_ranges == Some(true) {
                        best = Some(candidate);
                        break;
                    }
                    if best.is_none() {
                        best = Some(candidate);
                    }
                }
                Verdict::Unknown(ir_sat::path::Unknown::Budget(_)) => omitted += 1,
                Verdict::Unknown(_) | Verdict::Proved => checked += 1,
            }
        }
        if best.is_some() || !restricted {
            report.checked_divisions += checked;
            report.omitted_divisions += omitted;
            return Ok(best);
        }
        // No caller-constrained occurrence yielded a witness. Count each
        // obligation only after its full-domain check, not in both phases.
        restricted = false;
    }
}

fn ordered_divisions(
    f: &Function,
    source: &Provenance,
    divisions: &DivisionAudit,
    cap: usize,
    report: &mut BranchReport,
) -> Vec<DivisionSite> {
    let mut sites = Vec::new();
    let mut phase_pcs = BTreeSet::new();
    // Prove the original predicate against an instruction-phase body. In the
    // canonical body zero and signed overflow can fold to the same fault arm.
    if let Some((phase, origins)) = &divisions.phase {
        for &site in origins.keys() {
            let Some(pc) = origin_pc(origins, site) else { continue };
            let Some(check) = divisions.sites.get(&pc) else {
                continue;
            };
            let (at, idx, probe) = match site {
                Site::Term(at) => {
                    let Some((alt, raw)) = check.kind.fault(phase, at) else {
                        continue;
                    };
                    if !fault_from_pc(phase, origins, alt, pc) {
                        continue;
                    }
                    let block = &phase.blocks[at.0 as usize];
                    let Term::BranchIf {
                        cond: Operand::Value(cond),
                        ..
                    } = block.term
                    else {
                        continue;
                    };
                    let Some(idx) = block.insts.iter().position(|i| i.results.iter().any(|r| r.id == cond)) else {
                        continue;
                    };
                    (at, idx, DivisionProbe::Guard { divisor: raw.clone() })
                }
                Site::Inst(at, idx)
                    if check.literal_zero && division_fault(&phase.blocks[at.0 as usize].insts[idx].op) =>
                {
                    (at, idx, DivisionProbe::AlwaysZero)
                }
                Site::Inst(..) => continue,
            };
            phase_pcs.insert(pc);
            let op_name = if check.signed { "sdiv" } else { "udiv" };
            sites.push(DivisionSite {
                pc: Some(pc),
                at,
                idx,
                op_name,
                probe,
            });
        }
    }
    // Fallback for unguarded/standalone IR divisions.
    for (bi, b) in f.blocks.iter().enumerate() {
        let at = BlockId(bi as u32);
        for (ii, inst) in b.insts.iter().enumerate() {
            let op_name = match inst.op {
                Op::Binary(Binary::UDiv) => "udiv",
                Op::Binary(Binary::SDiv) => "sdiv",
                Op::Binary(Binary::URem) => "urem",
                Op::Binary(Binary::SRem) => "srem",
                Op::Const(_)
                | Op::Unary(_)
                | Op::Binary(_)
                | Op::Adc
                | Op::Sbb
                | Op::Select
                | Op::Extract { .. }
                | Op::Concat
                | Op::ZExt(_)
                | Op::SExt(_)
                | Op::Trunc(_)
                | Op::LaneMap { .. }
                | Op::ByteSelect
                | Op::Fp(_)
                | Op::ReadReg(..)
                | Op::WriteReg(..)
                | Op::ReadMem(_)
                | Op::WriteMem(_)
                | Op::ReadInput(..)
                | Op::Havoc(_)
                | Op::Observe(_)
                | Op::Trap(_)
                | Op::Barrier(_)
                | Op::DeviceRead(..)
                | Op::DeviceWrite(..) => continue,
            };
            let pc = source
                .get(&Site::Inst(at, ii))
                .or_else(|| {
                    division_guard_pred(f, at, &inst.args[1]).and_then(|(pred, _)| source.get(&Site::Term(pred)))
                })
                .or_else(|| source.get(&Site::Term(at)))
                .and_then(|s| s.last())
                .map(|i| Pc::from(i.address));
            if pc.is_some_and(|pc| phase_pcs.contains(&pc)) {
                continue;
            }
            sites.push(DivisionSite {
                pc,
                at,
                idx: ii,
                op_name,
                probe: DivisionProbe::Instruction,
            });
        }
    }
    let key = |site: &DivisionSite| (site.pc.is_none(), site.pc, site.at, site.idx);
    if sites.len() > cap {
        report.omitted_divisions += sites.len() - cap;
        sites.select_nth_unstable_by_key(cap, key);
        sites.truncate(cap);
    }
    sites.sort_unstable_by_key(key);
    sites
}

// Trap numbers are ISA-specific (e.g. 4 is a breakpoint on x86).
#[derive(Clone, Copy)]
enum Faults {
    None,
    Mips,
    X86,
}

impl Faults {
    fn pure(self, b: &Block) -> bool {
        let Term::TrapExit(reason) = b.term else { return false };
        matches!(
            (self, reason),
            (Self::Mips, ir_core::ast::TrapReason::Arch(4 | 5)) | (Self::X86, arch_x86::GP | arch_x86::SS)
        ) && b.insts.iter().all(|i| i.op == Op::Trap(reason))
    }
}

// A fault number alone is not evidence of a data access: e.g. x86 also
// raises #GP for a noncanonical jump target or a privileged instruction.
// Follow only guards from this very instruction (first byte, last byte,
// optional vector alignment), never a successor guest instruction.
fn memory_guard(
    f: &ir_core::ast::Function,
    source: &ir_core::provenance::Provenance,
    faults: Faults,
    mut at: BlockId,
) -> bool {
    let origin = |site| source.get(&site).and_then(|b| b.last()).map(|i| i.address);
    let Some(pc) = origin(Site::Term(at)) else { return false };
    for _ in 0..3 {
        let Term::BranchIf { yes, no, .. } = &f.blocks[at.0 as usize].term else {
            break;
        };
        at = if faults.pure(&f.blocks[yes.block.0 as usize]) {
            no.block
        } else if faults.pure(&f.blocks[no.block.0 as usize]) {
            yes.block
        } else {
            break;
        };
        if f.blocks[at.0 as usize].insts.iter().enumerate().any(|(i, inst)| {
            matches!(inst.op, Op::ReadMem(_) | Op::WriteMem(_)) && origin(Site::Inst(at, i)) == Some(pc)
        }) {
            return true;
        }
        if origin(Site::Term(at)) != Some(pc) {
            break;
        }
    }
    false
}

fn fault_from_pc(f: &Function, source: &Provenance, at: BlockId, pc: Pc) -> bool {
    let block = &f.blocks[at.0 as usize];
    matches!(block.term, Term::TrapExit(_)) && origin_pc(source, Site::Term(at)) == Some(pc)
        || block
            .insts
            .iter()
            .enumerate()
            .any(|(i, inst)| division_fault(&inst.op) && origin_pc(source, Site::Inst(at, i)) == Some(pc))
}

fn ordered_branches(
    f: &Function,
    source: &Provenance,
    divisions: &DivisionAudit,
    cap: usize,
    faults: Faults,
    has_conditional: bool,
    report: &mut BranchReport,
) -> Vec<(Option<Pc>, BlockId)> {
    let mut sites: Vec<_> = f
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(i, b)| {
            let Term::BranchIf { yes, no, .. } = &b.term else {
                return None;
            };
            let yes = &f.blocks[yes.block.0 as usize];
            let no = &f.blocks[no.block.0 as usize];
            let at = BlockId(i as u32);
            let pc = origin_pc(source, Site::Term(at));
            // A zero-only guard is a division obligation, not a skipped memory
            // fault. A combined MIPS guard can also take its arm for overflow.
            if let Some(pc) = pc
                && let Some(check) = divisions.sites.get(&pc)
                && check
                    .kind
                    .fault(f, at)
                    .is_some_and(|(alt, _)| fault_from_pc(f, source, alt, pc))
            {
                return (check.kind == GuardKind::Combined).then_some((Some(pc), at));
            }
            if !matches!(faults, Faults::None)
                && memory_guard(f, source, faults, at)
                && !yes.insts.iter().chain(&no.insts).any(|i| {
                    matches!(
                        i.op,
                        Op::Binary(Binary::UDiv | Binary::SDiv | Binary::URem | Binary::SRem)
                    )
                })
            {
                report.skipped_trap_guards += 1;
                return None;
            }
            Some((pc, at))
        })
        .collect();
    // Unknown sites come after machine sites, with block ID breaking ties.
    let key = |&(pc, at): &(Option<Pc>, BlockId)| (pc.is_none(), pc, at);
    if sites.len() > cap {
        report.omitted_branches += sites.len() - cap;
        report.conditional_truncated |= has_conditional;
        sites.select_nth_unstable_by_key(cap, key);
        sites.truncate(cap);
    }
    sites.sort_unstable_by_key(key);
    sites
}

#[cfg(test)]
#[test]
fn branch_allowance_prefers_machine_order_to_link_order() {
    use ir_core::{
        ast::ContextId,
        provenance::{Provenance, SourceInst},
    };
    let mut f =
        ir_core::text::parse("fn @f(%x:bv1) -> () { entry: br_if %x, yes, no\n yes: ret\n no: ret }").expect("branch");
    f.blocks = vec![f.blocks[0].clone(); 18];
    let mut source = Provenance::new();
    for i in 0..18 {
        let address = Address {
            context: ContextId(u32::from(i == 0)),
            pc: if i == 0 { 0 } else { (18 - i) as u64 / 2 },
        };
        source.insert(
            Site::Term(BlockId(i)),
            [SourceInst {
                address,
                bytes: Box::default(),
            }]
            .into(),
        );
    }
    let mut report = BranchReport::default();
    let sites = ordered_branches(
        &f,
        &source,
        &DivisionAudit::default(),
        16,
        Faults::Mips,
        true,
        &mut report,
    );
    assert_eq!(report.omitted_branches, 2);
    assert!(report.conditional_truncated);
    assert_eq!(
        sites.iter().map(|(_, b)| b.0).collect::<Vec<_>>(),
        [17, 15, 16, 13, 14, 11, 12, 9, 10, 7, 8, 5, 6, 3, 4, 1]
    );
}

#[test]
fn guarded_divisions_need_no_input_channels() -> Result<(), String> {
    use ir_core::ast::{Bits, Width};

    let address = Address::from(Pc(0, 0x1000));
    for (op, guard, arms, signed, combined) in [
        ("udiv", "%z:bv1 = eq %d, 0:bv8", "fault, normal", false, false),
        ("sdiv", "%z:bv1 = ne %d, 0:bv8", "normal, fault", true, false),
        (
            "sdiv",
            "%zero:bv1 = eq %d, 0:bv8\n %min:bv1 = eq %n, 128:bv8\n \
                  %neg1:bv1 = eq %d, 255:bv8\n %ov:bv1 = and %min, %neg1\n %z:bv1 = or %zero, %ov",
            "fault, normal",
            true,
            true,
        ),
    ] {
        let function = ir_core::text::parse(&format!(
            "fn @f(%n:bv8, %d:bv8) -> (bv8) {{
            entry: {guard}
            br_if %z, {arms}
            fault: trap_exit[4]
            normal: %q:bv8 = {op} %n, %d
            ret %q }}"
        ))?;
        let bundle: ir_core::provenance::Bundle = [ir_core::provenance::SourceInst {
            address,
            bytes: Box::default(),
        }]
        .into();
        let source = [0, 1, 2]
            .into_iter()
            .map(|b| (Site::Term(BlockId(b)), bundle.clone()))
            .collect();
        let mut unit = Lifted::new(function.clone(), source, 4);
        let original_provenance = unit.provenance.clone();
        let mut checks = DivisionAudit::default();
        checks.collect(&mut unit, address);
        assert_eq!(unit.function, function);
        assert_eq!(unit.provenance, original_provenance);
        assert_eq!(
            unit.annotations,
            [(
                Site::Inst(BlockId(2), 0),
                vec![MachineAnnotation::DivisionCheck {
                    signed,
                    divisor: function.params[1].id,
                    dividend: Some(function.params[0].id),
                    width: Width::B8,
                }]
            )]
            .into()
        );
        assert!(
            !unit
                .function
                .blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(|i| matches!(i.op, Op::ReadInput(..)))
        );
        let executable = ir_eval::Executable::new(&unit.function)?;
        for (n, d, expected) in [(12, 3, 4), (0, 0, 0), (128, 255, 0)] {
            if n == 128 && !combined {
                continue;
            }
            let bits = |n| Bits::from_u64(Width::B8, n);
            let exit = executable
                .start(&[bits(n), bits(d)])?
                .run(&mut ir_eval::memory::Ram::default(), 32)?;
            assert_eq!(
                exit,
                if n == 12 {
                    ir_eval::Exit::Return(vec![bits(expected)])
                } else {
                    ir_eval::Exit::Trap(ir_core::ast::TrapReason::Arch(4))
                }
            );
        }
        checks.phase = Some((function.clone(), unit.provenance.clone()));
        let mut report = BranchReport::default();
        assert_eq!(
            ordered_branches(
                &function,
                &unit.provenance,
                &checks,
                16,
                Faults::Mips,
                false,
                &mut report
            )
            .len(),
            usize::from(combined)
        );
        assert_eq!(report.skipped_trap_guards, 0);
        let sites = ordered_divisions(&function, &unit.provenance, &checks, 16, &mut report);
        assert!(
            matches!(sites.as_slice(), [DivisionSite { probe: DivisionProbe::Guard { divisor: Operand::Value(id) }, op_name, .. }]
            if *op_name == op && *id == function.params[1].id)
        );
    }
    Ok(())
}

#[test]
fn native_guards_preserve_only_architectural_inputs() -> Result<(), String> {
    use arch_common::{Lifter, Window};
    use ir_core::ast::{Bits, RegId, TrapReason, Width};
    use ir_eval::{Event, Exit, MachineEnv, memory::Ram};

    struct TrapHost(Ram);
    impl MachineEnv for TrapHost {
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
            if matches!(event, Event::Trap(arch_x86::DE)) {
                return Ok(None);
            }
            self.0.event(event)
        }
    }

    for (signed, modrm) in [(false, 0xf7), (true, 0xff)] {
        let address = Address {
            context: arch_common::registers::x86::LONG,
            pc: 0x1000,
        };
        let mut unit = arch_x86::X86.lift(Window {
            address,
            bytes: &[0xf7, modrm],
        })?;
        let original = unit.function.clone();
        let mut checks = DivisionAudit::default();
        checks.collect(&mut unit, address);
        assert_eq!(unit.function, original);
        let extracted = division_checks(&unit);
        let [check] = extracted.as_slice() else {
            return Err("expected one x86 guard".into());
        };
        let [Operand::Value(dividend), Operand::Value(divisor)] = check.instruction.args.as_slice() else {
            return Err("expected x86 SSA operands".into());
        };
        assert_eq!(
            unit.annotations[&check.operation],
            [MachineAnnotation::DivisionCheck {
                signed,
                divisor: *divisor,
                dividend: Some(*dividend),
                width: Width::B64,
            }]
        );
        let inputs = |unit: &Lifted| {
            unit.function
                .blocks
                .iter()
                .flat_map(|b| &b.insts)
                .filter_map(|i| {
                    if let Op::ReadInput(channel, width) = i.op {
                        Some((channel, width))
                    } else {
                        None
                    }
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(inputs(&unit), [(arch_x86::UNDEFINED_FLAGS, Width::B16)]);
        let mut host = TrapHost(Ram::default());
        host.0.regs.insert(RegId(7), Bits::from_u64(Width::B64, 0));
        assert_eq!(
            ir_eval::Executable::new(&unit.function)?
                .start(&[])?
                .run(&mut host, 64)?,
            Exit::Trap(TrapReason::Arch(6))
        );
    }

    let address = Address {
        context: arch_common::registers::mips::MIPS,
        pc: 0x1000,
    };
    for (word, signed) in [(0x0022_001bu32, false), (0x0022_001a, true)] {
        let mut unit = arch_mips::Vr4300.lift(Window {
            address,
            bytes: &word.to_be_bytes(),
        })?;
        let original = unit.function.clone();
        let mut checks = DivisionAudit::default();
        checks.collect(&mut unit, address);
        let extracted = division_checks(&unit);
        let [check] = extracted.as_slice() else {
            return Err("expected one MIPS guard".into());
        };
        let [Operand::Value(dividend), Operand::Value(divisor)] = check.instruction.args.as_slice() else {
            return Err("expected MIPS SSA operands".into());
        };
        assert_eq!(
            unit.annotations[&check.operation],
            [MachineAnnotation::DivisionCheck {
                signed,
                divisor: *divisor,
                dividend: Some(*dividend),
                width: Width::B32,
            }]
        );
        assert_eq!(
            checks.sites[&Pc::from(address)].kind,
            if signed { GuardKind::Combined } else { GuardKind::Equal }
        );
        assert_eq!(unit.function, original);
        let mut ram = Ram::default();
        for (reg, value) in [(1, 13), (2, 4)] {
            ram.regs.insert(RegId(reg), Bits::from_u64(Width::B64, value));
        }
        let exit = ir_eval::Executable::new(&unit.function)?
            .start(&[])?
            .run(&mut ram, 64)?;
        assert_eq!(exit, Exit::IndirectJump(Address { pc: 0x1004, ..address }));
        assert_eq!(ram.regs[&arch_common::registers::mips::LO].low_u64(), 3);
        assert_eq!(ram.regs[&arch_common::registers::mips::HI].low_u64(), 1);
    }
    Ok(())
}

#[test]
fn mips_signed_fault_reports_zero_but_not_overflow_after_cleanup() -> Result<(), String> {
    use arch_common::{Lifter, Window};
    use ir_analysis::{value::AbsVal, view::PreparedFunction};
    use ir_core::ast::{RegId, Width};

    let address = Address {
        context: arch_common::registers::mips::MIPS,
        pc: 0xffff_ffff_8000_1000,
    };
    // div $1,$2; jr $ra; nop
    let bytes = [0x00, 0x22, 0x00, 0x1a, 0x03, 0xe0, 0x00, 0x08, 0, 0, 0, 0];
    let decode = |_: Address, at: Address| {
        let offset = at.pc.wrapping_sub(address.pc);
        if at.context != address.context || !matches!(offset, 0 | 4) {
            return Ok(None);
        }
        arch_mips::Vr4300
            .lift(Window {
                address: at,
                bytes: &bytes[offset as usize..],
            })
            .map(Some)
    };
    let abi = &arch_common::abi::O32;
    let limits = DiscoveryLimits::default();
    let mut checks = DivisionAudit::default();
    let canonical = ir_analysis::discover::discover_scoped(
        &[address],
        abi,
        &[],
        limits,
        |root, at| {
            let mut unit = decode(root, at)?;
            if let Some(unit) = &mut unit {
                checks.collect(unit, at);
            }
            Ok(unit)
        },
        None,
        Tails::REFUSED,
    )?;
    checks.retain_phase(address, abi, &[], limits, &canonical, decode)?;
    assert!(!canonical.admitted_windows(address).is_empty());
    let sites = ordered_divisions(
        canonical.bodies[&address].function(),
        canonical.bodies[&address].provenance(),
        &checks,
        16,
        &mut BranchReport::default(),
    );
    let [
        DivisionSite {
            probe: DivisionProbe::Guard { divisor },
            at,
            op_name: "sdiv",
            ..
        },
    ] = sites.as_slice()
    else {
        return Err("expected exactly one signed zero-divisor obligation".into());
    };
    let phase = &checks.phase.as_ref().expect("phase proof body").0;
    let image = ir_passes::ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(phase), &image, None, false)?;
    for (rhs, zero) in [(0x1_0000_0000, true), (u64::MAX, false)] {
        let ranges = [
            (RegId(1), AbsVal::constant(Width::B64, 0x8000_0000)),
            (RegId(2), AbsVal::constant(Width::B64, rhs)),
        ];
        let scope = Scope::new(&prepared, Limits::default()).with_entry_ranges(&ranges)?;
        let verdict = ir_sat::check::assert(&scope, *at, divisor, Cmp::Ne, Rhs::constant(0))?;
        assert!(
            if zero {
                matches!(verdict, Verdict::Witnessed(_))
            } else {
                matches!(verdict, Verdict::Proved)
            },
            "{verdict:?}"
        );
    }
    Ok(())
}

#[test]
fn literal_mips_zero_tracks_the_real_fault_after_the_guard_folds() -> Result<(), String> {
    use arch_common::{Lifter, Window};
    let address = Address {
        context: arch_common::registers::mips::MIPS,
        pc: 0xffff_ffff_8000_1000,
    };
    // ddivu $1,$zero has no SSA ID for the immediate divisor.
    let mut unit = arch_mips::Vr4300.lift(Window {
        address,
        bytes: &[0x00, 0x20, 0x00, 0x1f],
    })?;
    let mut checks = DivisionAudit::default();
    checks.collect(&mut unit, address);
    let input = ir_passes::VerifiedBody::canonical(unit.function, unit.provenance)?;
    let pass = ir_passes::TransformedBody::simplify(&input)?;
    assert!(
        !pass.body
            .function()
            .blocks
            .iter()
            .any(|b| matches!(b.term, Term::BranchIf { .. }))
    );
    checks.phase = Some(pass.body.into_parts());
    let (function, source) = checks.phase.as_ref().expect("phase proof body");
    let sites = ordered_divisions(function, source, &checks, 16, &mut BranchReport::default());
    let [
        DivisionSite {
            probe: DivisionProbe::AlwaysZero,
            at,
            idx,
            op_name: "udiv",
            ..
        },
    ] = sites.as_slice()
    else {
        return Err("expected the folded zero-divisor obligation".into());
    };
    let image = ir_passes::ReadOnlyImage::new(&[])?;
    let prepared = ir_analysis::view::PreparedFunction::new(Cow::Borrowed(function), &image, None, false)?;
    let (verdict, _) = ir_sat::check::reach_site(&Scope::new(&prepared, Limits::default()), Site::Inst(*at, *idx))?;
    assert!(matches!(verdict, Verdict::Witnessed(_)), "{verdict:?}");
    Ok(())
}

#[test]
fn call_limited_sweep_reports_its_stop_even_with_ticks_left() {
    let mut report = BranchReport {
        max_ticks: 2_000_000,
        max_calls: call_limit(128),
        ..Default::default()
    };
    for _ in 0..128 {
        report.charge(16, 100);
    }
    assert!(report.budget_exhausted && report.calls_exhausted && !report.ticks_exhausted);
    assert_eq!(report.sat_calls, report.max_calls);
    assert!(report.max_calls > Limits::default().max_calls);
}

#[test]
fn budget_interruptions_are_not_completed_obligations() -> Result<(), String> {
    use ir_sat::path::{Budget, Unknown};
    let mut report = BranchReport::default();
    let budget = SolverBudget::new(1, 4);
    let sites = [DivisionSite {
        pc: None,
        at: BlockId(0),
        idx: 0,
        op_name: "udiv",
        probe: DivisionProbe::Instruction,
    }];
    division_witness(&mut report, &budget, &sites, None, |_, _| {
        Ok(Verdict::Unknown(Unknown::Budget(Budget::Ticks)))
    })?;
    report.branch(&budget, BranchQueryMode::GeneralOnly, |_| {
        Ok(prune::Constancy::Interrupted(Budget::Calls))
    })?;
    report.branch(
        &SolverBudget::new(0, 1000),
        BranchQueryMode::CallerRangesOnly,
        |_| panic!("no calls left"),
    )?;
    assert_eq!((report.checked_divisions, report.checked_branches), (0, 0));
    assert_eq!((report.omitted_divisions, report.omitted_branches), (1, 2));
    assert!(report.conditional_truncated);
    Ok(())
}

#[test]
fn repeated_division_pc_prioritizes_caller_constraints_with_two_solver_calls() -> Result<(), String> {
    use ir_analysis::{value::AbsVal, view::PreparedFunction};
    use ir_core::ast::RegId;

    let f = ir_core::text::parse(
        "fn @repeated() -> () {
        entry:
            %a:bv64 = read_reg[5, bv64]
            %first:bv64 = udiv 8:bv64, %a
            %b:bv64 = xor %a, 1:bv64
            %second:bv64 = udiv 8:bv64, %b
            ret
    }",
    )?;
    let image = ir_passes::ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let reg = RegId(5);
    let range = AbsVal::top(Width::B64).restrict_unsigned(1, 2).expect("caller values");
    let entry = [(reg, range)];
    let callers = CallerRanges {
        callers_closed: true,
        sites: 1,
        registers: vec![ir_index::RegisterFact::new(reg.0, range).expect("constant fact")],
    };
    let pc = Some(Pc(0, 0x1000));
    let sites = [1, 3].map(|idx| DivisionSite {
        pc,
        at: BlockId(0),
        idx,
        op_name: "udiv",
        probe: DivisionProbe::Instruction,
    });
    let run = |budget: &SolverBudget, sites| {
        let plain = Scope::new(&prepared, Limits::default()).with_solver_budget(budget);
        let constrained = plain.with_entry_ranges(&entry)?;
        division_witness(
            &mut BranchReport::default(),
            budget,
            sites,
            Some(&callers),
            |site, restricted| check_division_zero(if restricted { &constrained } else { &plain }, site.at, site.idx),
        )
    };
    let fallback_budget = SolverBudget::new(2, 100_000);
    let first = run(&fallback_budget, &sites[..1])?.expect("first has a fallback");
    assert_eq!(first.matches_caller_ranges, Some(false));
    assert_eq!(fallback_budget.work().0, 2);

    let budget = SolverBudget::new(2, 100_000);
    let best = run(&budget, &sites)?.expect("later caller witness");
    assert_eq!(budget.work().0, 2);
    assert_eq!(best.site.idx, 3);
    assert_eq!(best.matches_caller_ranges, Some(true));
    assert_eq!(best.witness.registers[&reg].low_u64(), 1);
    Ok(())
}

#[test]
fn report_keeps_only_the_strongest_witness_per_contextual_pc() {
    let mut report = BranchReport::default();
    let mut seen = BTreeMap::new();
    let site = |context| DivisionSite {
        pc: Some(Pc(context, 0x1000)),
        at: BlockId(1),
        idx: 0,
        op_name: "udiv",
        probe: DivisionProbe::Instruction,
    };
    let (shared, other_context) = (site(0), site(1));
    let witness = |site, matches_caller_ranges| DivisionWitness {
        site,
        matches_caller_ranges,
        witness: ir_sat::check::Witness::default(),
    };
    let (first, later, other) = (Pc(0, 0x800), Pc(0, 0xc00), Pc(1, 0x900));
    report.record_division(&mut seen, first, Some(false), witness(&shared, Some(false)), 2);
    report.record_division(&mut seen, later, Some(true), witness(&shared, Some(true)), 2);
    report.record_division(&mut seen, other, None, witness(&other_context, None), 2);

    assert_eq!(report.div_zero_count, 2);
    assert_eq!(
        report
            .div_zeros
            .iter()
            .map(|row| (row.function, row.pc, row.matches_caller_ranges, row.callers_closed))
            .collect::<Vec<_>>(),
        [
            (later, shared.pc, Some(true), Some(true)),
            (other, other_context.pc, None, None)
        ]
    );
}

#[test]
fn noncanonical_jump_target_is_not_a_memory_guard() -> Result<(), String> {
    let f = ir_core::text::parse(
        "fn @f(%x:bv1) -> () {
        entry: br_if %x, bad_target, fallthrough
        bad_target: trap_exit[2]
        fallthrough: indirect_jump 0:bv32, 4096:bv64 }",
    )?;
    let mut report = BranchReport::default();
    let mut source = ir_core::provenance::Provenance::new();
    let bundle: ir_core::provenance::Bundle = [ir_core::provenance::SourceInst {
        address: Address::from(Pc(0, 4094)),
        bytes: Box::default(),
    }]
    .into();
    for i in 0..3 {
        source.insert(Site::Term(BlockId(i)), bundle.clone());
    }
    assert_eq!(
        ordered_branches(
            &f,
            &source,
            &DivisionAudit::default(),
            16,
            Faults::X86,
            false,
            &mut report
        )
        .len(),
        1
    );
    assert_eq!(report.skipped_trap_guards, 0);
    Ok(())
}

#[test]
fn only_pure_memory_fault_arms_are_filtered() -> Result<(), String> {
    let mut source = ir_core::provenance::Provenance::new();
    let bundle: ir_core::provenance::Bundle = [ir_core::provenance::SourceInst {
        address: Address::from(Pc(0, 4096)),
        bytes: Box::default(),
    }]
    .into();
    source.insert(Site::Term(BlockId(0)), bundle.clone());
    source.insert(Site::Inst(BlockId(2), 0), bundle);
    for (before, normal, skipped) in [
        ("", "", true),
        ("write_reg[1, bv8] 1:bv8", "", false),
        ("write_mem[bv8, le, align=1] 16:bv32, 1:bv8", "", false),
        ("", "%q:bv8 = urem 3:bv8, %x", false),
    ] {
        let f = ir_core::text::parse(&format!(
            "fn @f(%x:bv8) -> () {{
            entry: %z:bv1 = eq %x, 0:bv8
            br_if %z, fault, normal
            fault: {before}
            trap_exit[4]
            normal: %load:bv32 = read_mem[bv32, le, align=4] 16:bv32
            {normal}
            ret }}"
        ))?;
        let mut report = BranchReport::default();
        let divisions = DivisionAudit::default();
        assert_eq!(
            ordered_branches(&f, &source, &divisions, 16, Faults::Mips, false, &mut report).is_empty(),
            skipped
        );
        assert_eq!(report.skipped_trap_guards, usize::from(skipped));
        assert_eq!(
            ordered_branches(&f, &source, &divisions, 16, Faults::None, false, &mut report).len(),
            1
        );
        assert_eq!(
            ordered_branches(&f, &source, &divisions, 16, Faults::X86, false, &mut report).len(),
            1
        );
    }
    Ok(())
}
