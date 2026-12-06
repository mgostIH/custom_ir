//! Backward slices and bounded queries at architectural sinks.
use std::{borrow::Cow, collections::BTreeMap};

use ir_analysis::slice::{MemoryPolicy, Seed, SliceGraph};
use ir_core::{
    ast::{Bits, BlockId, Op, Operand, RegId, Term, TrapReason, Width},
    provenance::Site,
};
use ir_eval::Executable;
use sat_smt::{Model, Term as Expr};

use crate::{
    check::{Budget, Imprecision, Scope, Unknown, Witness, entry_witness, imprecision, register_at_terminator, replay},
    path::{self, Encode, Loss, Projection, query::{Answer, Queries}},
    word,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Selector {
    Trap,
    Device,
    Indirect,
    Block(BlockId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Report {
    pub site: Site,
    pub kind: Cow<'static, str>,
    /// Number of influencing instructions, excluding the sink itself.
    pub slice_ops: Option<usize>,
    pub total_ops: usize,
    pub result: Verdict,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Verdict {
    Reachable { witness: Witness, operands: Vec<(Cow<'static, str>, Values)> },
    Unreachable,
    Unknown(Unknown),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Values {
    Constants(Vec<Bits>),
    Unsigned { min: Bits, max: Bits },
    Unknown(Unknown),
}

struct Sink<'a> {
    site: Site,
    kind: Kind<'a>,
    operands: Vec<(&'static str, Cow<'a, Operand>)>,
}

enum Kind<'a> {
    Explicit(&'static str),
    Trampoline { reg: RegId, name: &'a str },
}

fn literal(name: &'static str, value: u32) -> (&'static str, Cow<'static, Operand>) {
    (name, Cow::Owned(Operand::Imm(Bits::from_u64(Width::B32, u64::from(value)))))
}

fn trap(reason: TrapReason) -> Vec<(&'static str, Cow<'static, Operand>)> {
    match reason {
        TrapReason::Arch(code) => vec![literal("code", code)],
        TrapReason::Unimplemented | TrapReason::FpSubnormal | TrapReason::FpRoundingMode => Vec::new(),
    }
}

fn terminator(term: &Term) -> (&'static str, Vec<(&'static str, Cow<'_, Operand>)>) {
    let named = |name, op| (name, Cow::Borrowed(op));
    let (kind, mut operands) = match term {
        Term::Jump(_) => ("jump", Vec::new()),
        Term::BranchIf { cond, .. } => ("branch", vec![named("condition", cond)]),
        Term::IndirectJump { context, target } => ("indirect jump", vec![named("target", target), named("context", context)]),
        Term::Call { context, target, .. } => ("call", vec![named("target", target), named("context", context)]),
        Term::Return(values) => ("return", values.iter().map(|value| named("return value", value)).collect()),
        Term::TrapExit(reason) => ("trap exit", trap(*reason)),
    };
    for edge in term.edges() {
        operands.extend(edge.args.iter().map(|value| named("edge argument", value)));
    }
    (kind, operands)
}

/// Enumerate sinks in IR order. For `Indirect`, `trampolines` maps direct call
/// blocks to their recognized callee's input register and display name, and
/// `is_machine_return` excludes indirect jumps proved to be machine returns.
/// The reported trampoline target is the raw register value before the call.
pub fn analyze(
    scope: &Scope<'_, '_>,
    selector: Selector,
    trampolines: &BTreeMap<BlockId, (RegId, String)>,
    is_machine_return: impl Fn(BlockId) -> bool,
) -> Result<Vec<Report>, String> {
    let f = scope.function();
    if let Selector::Block(at) = selector && f.blocks.get(at.0 as usize).is_none() {
        return Err(format!("block {} does not exist", at.0));
    }
    let mut sinks = Vec::new();
    let total_ops = f.blocks.iter().map(|body| body.insts.len()).sum();
    for (index, body) in f.blocks.iter().enumerate() {
        let at = BlockId(index as u32);
        if matches!(selector, Selector::Trap | Selector::Device) {
            for (i, inst) in body.insts.iter().enumerate() {
                let (kind, operands) = match (selector, &inst.op) {
                    (Selector::Trap, Op::Trap(reason)) => ("trap", trap(*reason)),
                    (Selector::Device, Op::DeviceRead(id, _)) => ("device read", vec![literal("device", *id)]),
                    (Selector::Device, Op::DeviceWrite(id, _)) => {
                        ("device write", vec![literal("device", *id), ("value", Cow::Borrowed(&inst.args[0]))])
                    }
                    _ => continue,
                };
                sinks.push(Sink { site: Site::Inst(at, i), kind: Kind::Explicit(kind), operands });
            }
        }
        if selector == Selector::Indirect
            && matches!(body.term, Term::Call { context: Operand::Imm(_), target: Operand::Imm(_), .. })
            && let Some((reg, name)) = trampolines.get(&at)
        {
            let operands = register_at_terminator(f, at, *reg).ok().into_iter()
                .map(|value| ("target", Cow::Owned(value))).collect();
            sinks.push(Sink { site: Site::Term(at), kind: Kind::Trampoline { reg: *reg, name }, operands });
            continue;
        }
        if selector == Selector::Block(at)
            || (selector == Selector::Trap && matches!(body.term, Term::TrapExit(_)))
            || (selector == Selector::Indirect
                && (matches!(body.term, Term::Call { target: Operand::Value(_), .. } | Term::Call { context: Operand::Value(_), .. })
                    || (matches!(body.term, Term::IndirectJump { .. }) && !is_machine_return(at))))
        {
            let (kind, operands) = terminator(&body.term);
            sinks.push(Sink { site: Site::Term(at), kind: Kind::Explicit(kind), operands });
        }
    }
    if sinks.is_empty() { return Ok(Vec::new()); }
    let policy = scope.frame().map_or(MemoryPolicy::Generic, |frame| MemoryPolicy::PlainRam { frame: Some(frame) });
    let limits = scope.limits();
    let graph_work = limits.max_ops.saturating_mul(128).saturating_add(limits.max_blocks.saturating_mul(64));
    let graph = SliceGraph::build_bounded(f, policy, graph_work).ok();
    let executable = Executable::new(f)?;
    sinks.into_iter().map(|sink| {
        // Reported edge arguments flow to the destination's parameters, not to the site:
        // seed the operands too, in one walk, within the op budget.
        let seeds = std::iter::once(Seed::Site(sink.site)).chain(sink.operands.iter().map(|(_, operand)| Seed::Operand(operand)));
        let slice_ops = graph.as_ref().filter(|_| sink.operands.len() <= limits.max_ops).map(|graph| {
            let sites = graph.backward_all(seeds)?.sites;
            Ok::<_, String>(sites.iter().filter(|&&site| site != sink.site && matches!(site, Site::Inst(..))).count())
        }).transpose()?;
        let mut result = if slice_ops.is_some() {
            decide(scope, &executable, &sink)?
        } else {
            Verdict::Unknown(Unknown::Budget(Budget::Ops))
        };
        let kind = match sink.kind {
            Kind::Explicit(kind) => Cow::Borrowed(kind),
            Kind::Trampoline { reg, name } => {
                if let Verdict::Reachable { operands, .. } = &mut result {
                    let label = Cow::Owned(format!("target (r{})", reg.0));
                    if let Some((target, _)) = operands.first_mut() {
                        *target = label;
                    } else {
                        // Reachability was witnessed without resolving a target operand.
                        operands.push((label, Values::Unknown(Unknown::Unsupported)));
                    }
                }
                Cow::Owned(format!("indirect call via trampoline {name} (r{})", reg.0))
            }
        };
        Ok(Report { site: sink.site, kind, slice_ops, total_ops, result })
    }).collect()
}

struct Observation<'a, 'f, 'i> {
    scope: &'a Scope<'f, 'i>,
    executable: &'a Executable<'f>,
    site: Site,
    operands: &'a [&'a Operand],
    entry: &'a [(ir_core::ast::RegId, Expr)],
    inputs: &'a [((BlockId, usize), u32, Expr)],
    memory: &'a std::collections::BTreeMap<u64, Expr>,
    params: &'a [Expr],
    words: &'a [Expr],
}

impl Observation<'_, '_, '_> {
    fn validate(&self, q: &Queries, model: &Model) -> Result<Witness, Unknown> {
        let witness = entry_witness(q, model, self.entry, self.inputs, self.memory, self.params, self.words)
            .map_err(Unknown::Replay)?;
        replay::at(self.scope, self.executable, self.site, self.operands, &witness).map_err(Unknown::Replay)?;
        Ok(witness)
    }
}

fn decide(scope: &Scope<'_, '_>, executable: &Executable<'_>, sink: &Sink<'_>) -> Result<Verdict, String> {
    if let Site::Term(at) = sink.site && !scope.facts().reachable(at) {
        return Ok(Verdict::Unreachable);
    }
    let params: Vec<_> = scope.function().params.iter().map(|p| Operand::Value(p.id)).collect();
    let outputs: Vec<_> = params.iter().chain(sink.operands.iter().map(|(_, operand)| operand.as_ref())).collect();
    let encoded = path::encode_site(scope, sink.site, &outputs, false, None)?;
    let Encode::Projected(p) = encoded else {
        return Ok(Verdict::Unknown(encoded.unknown().expect("encoding failure has a reason")));
    };
    let Projection { solver, query_budget, guard, outputs: words, exact, imprecise, capped, uncapped, entry, inputs, entry_memory, losses } = *p;
    let (params, words) = words.split_at(params.len());
    let observation = Observation { scope, executable, site: sink.site, operands: &outputs[params.len()..],
        entry: &entry, inputs: &inputs, memory: &entry_memory, params, words };
    let mut q = Queries::from_budget(solver, query_budget);
    let mut goal = vec![guard];
    if !exact { goal.push(q.terms().not(imprecise)); }
    let first = match q.solve(&goal)? {
        Answer::Sat(model) => match observation.validate(&q, &model) {
            Ok(witness) => witness,
            Err(why) => return Ok(Verdict::Unknown(why)),
        },
        Answer::Unsat if exact => return Ok(Verdict::Unreachable),
        Answer::Unsat => return Ok(match q.solve(&[imprecise])? {
            Answer::Unsat => Verdict::Unreachable,
            Answer::Unknown(why) => Verdict::Unknown(why),
            Answer::Sat(model) => Verdict::Unknown(imprecise_reason(&mut q, &model, imprecise, capped, uncapped, &losses)?),
        }),
        Answer::Unknown(why) => return Ok(Verdict::Unknown(why)),
    };
    let stop = if exact || words.is_empty() { None } else {
        match q.solve(&[imprecise])? {
            Answer::Unsat => None,
            Answer::Unknown(why) => Some(why),
            Answer::Sat(model) => Some(imprecise_reason(&mut q, &model, imprecise, capped, uncapped, &losses)?),
        }
    };
    let mut operands = Vec::with_capacity(words.len());
    for (i, ((name, _), &word)) in sink.operands.iter().zip(words).enumerate() {
        let values = match &stop {
            Some(why) => Values::Unknown(why.clone()),
            None => values(&mut q, &observation, guard, word, i, &first.values[i])?,
        };
        operands.push((Cow::Borrowed(*name), values));
    }
    Ok(Verdict::Reachable { witness: first, operands })
}

fn imprecise_reason(
    q: &mut Queries, model: &Model, imprecise: Expr, capped: Expr, uncapped: Expr, losses: &[(Expr, Loss)],
) -> Result<Unknown, String> {
    Ok(match imprecision(q, model, &[imprecise], capped, uncapped, losses)? {
        Imprecision::Independent(loss) => Unknown::Imprecise(loss),
        Imprecision::Capped => Unknown::Budget(Budget::TableBytes),
        Imprecision::Unknown(why) => why,
    })
}

fn sort_values(values: &mut [Bits]) {
    values.sort_unstable_by(|a, b| a.as_biguint().zip(b.as_biguint())
        .map_or_else(|| a.low_u64().cmp(&b.low_u64()), |(a, b)| a.cmp(b)));
}

fn values(q: &mut Queries, obs: &Observation<'_, '_, '_>, guard: Expr, word: Expr, index: usize, first: &Bits) -> Result<Values, String> {
    const MAX_CONSTANTS: usize = 8;
    if q.terms().bv_value(word).is_some() {
        return Ok(Values::Constants(vec![first.clone()]));
    }
    let mut seen = vec![first.clone()];
    let mut assumptions = Vec::with_capacity(1 + MAX_CONSTANTS);
    assumptions.push(guard);
    while seen.len() <= MAX_CONSTANTS {
        let t = q.terms();
        let constant = word::constant(t, seen.last().expect("known first value"));
        let same = t.eq(word, constant);
        assumptions.push(t.not(same));
        match q.solve(&assumptions)? {
            Answer::Unsat => {
                sort_values(&mut seen);
                return Ok(Values::Constants(seen));
            }
            Answer::Unknown(why) => return Ok(Values::Unknown(why)),
            Answer::Sat(model) => match obs.validate(q, &model) {
                Ok(witness) => seen.push(witness.values.into_iter().nth(index).expect("operand value")),
                Err(why) => return Ok(Values::Unknown(why)),
            },
        }
    }
    sort_values(&mut seen);
    let extrema = |q: &mut Queries, seed: Bits, maximum| -> Result<Result<Bits, Unknown>, String> {
        // Improve a witnessed endpoint from the most significant bit down. A
        // failed preferred prefix proves that the current prefix is optimal.
        let mut best = word::bv_of(&seed);
        let width = best.width();
        for bit in (0..width).rev() {
            if best.bit(bit) == maximum { continue; }
            let t = q.terms();
            let prefix = t.extract(word, width - 1, bit);
            let wanted = t.bv(best.extract(width - 1, bit));
            let flip = t.bv_u64(1, width - bit);
            let wanted = t.bvxor(wanted, flip);
            let better = t.eq(prefix, wanted);
            match q.solve(&[guard, better])? {
                Answer::Unsat => (),
                Answer::Unknown(why) => return Ok(Err(why)),
                Answer::Sat(model) => match obs.validate(q, &model) {
                    Ok(witness) => best = word::bv_of(&witness.values[index]),
                    Err(why) => return Ok(Err(why)),
                },
            }
        }
        Ok(Ok(word::bits_of(&best)?))
    };
    let maximum = seen.pop().expect("maximum candidate");
    let min = match extrema(q, seen.swap_remove(0), false)? {
        Ok(value) => value,
        Err(why) => return Ok(Values::Unknown(why)),
    };
    Ok(match extrema(q, maximum, true)? {
        Ok(max) => Values::Unsigned { min, max },
        Err(why) => Values::Unknown(why),
    })
}
