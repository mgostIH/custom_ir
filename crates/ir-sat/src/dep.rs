//! Bounded self-composition: compare two normal executions that both reach one
//! observation, keeping their other entry inputs equal.
use std::collections::BTreeMap;

use ir_core::{ast::{BlockId, Op, Operand, RegId, Term as Terminator, ValueId, Width}, provenance::Site};
use ir_eval::Executable;
use sat_smt::{Model, Term, Terms};

use crate::{
    check::{self, Budget, Imprecision, Loss, Scope, Unknown, Witness, replay},
    path::{self, Encode, Projection, query::{Answer, Queries}},
};

/// The sole entry input allowed to vary. A register or parameter range is
/// `(least significant bit, bit count)`; bits outside the range stay equal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Input {
    Register(RegId, Option<(u16, u16)>),
    Parameter(ValueId, Option<(u16, u16)>),
    /// Address and size of an ordinary byte-RAM cell, in bytes.
    Memory { address: u64, bytes: u8 },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Verdict {
    /// No two executions that both reach the observation (and agree on every other
    /// entry input) see different values there.
    Independent,
    /// There is no local or opaque read of the input on a reachable block.
    UnreadRegister,
    /// No execution reaches the observation: there is no value to compare (whether
    /// the input decides reaching it is a different question).
    Unreachable,
    Dependent { first: Witness, second: Box<Witness> },
    Unknown(Unknown),
}

struct Run {
    guard: Term,
    precise: Term,
    capped: Term,
    uncapped: Term,
    outputs: Vec<Term>,
    entry: Vec<(RegId, Term)>,
    inputs: Vec<((BlockId, usize), u32, Term)>,
    memory: BTreeMap<u64, Term>,
    losses: Vec<(Term, Loss)>,
}

impl Run {
    fn split(p: Projection<'_>) -> (Self, sat_smt::Solver, path::query::QueryBudget<'_>) {
        let Projection { mut solver, query_budget, guard, outputs, imprecise, capped, uncapped, entry, inputs, entry_memory, losses, .. } = p;
        let precise = solver.not(imprecise);
        (Self { guard, precise, capped, uncapped, outputs, entry, inputs, memory: entry_memory, losses }, solver, query_budget)
    }

    fn word(&self) -> Term {
        *self.outputs.last().expect("dependence observation")
    }

    fn params(&self) -> &[Term] {
        &self.outputs[..self.outputs.len() - 1]
    }

    fn witness(&self, q: &Queries, model: &Model) -> Result<Witness, String> {
        check::entry_witness(q, model, &self.entry, &self.inputs, &self.memory, self.params(), &[self.word()])
    }
}

/// Check a value at a terminator. An UNSAT counterexample query is safe even
/// over a conservative overapproximation. SAT requires two concrete replays
/// under the same initial state except for the given input. Paths through an
/// unmodeled loop, device, memory effect, or call do not supply witnesses.
pub fn analyze(scope: &Scope<'_, '_>, at: BlockId, output: &Operand, input: Input) -> Result<Verdict, String> {
    analyze_with_register_width(scope, at, output, input, None)
}

/// A physical register's declared width also validates bit selections when the
/// register has no access in the IR.
pub fn analyze_with_register_width(
    scope: &Scope<'_, '_>, at: BlockId, output: &Operand, input: Input, register_width: Option<Width>,
) -> Result<Verdict, String> {
    let f = scope.function();
    if ir_core::verify::width_at_terminator(f, output, at)?.is_none() {
        return Err(format!("output is not in scope at the terminator of bb{}", at.0));
    }
    let input = match input {
        Input::Register(reg, bits) => {
            let mut observed_width = None;
            let mut may_read = false;
            for (n, block) in f.blocks.iter().enumerate() {
                let reachable = scope.facts().reachable(BlockId(n as u32));
                may_read |= reachable && matches!(block.term, Terminator::Call { .. });
                for inst in &block.insts {
                    if let Op::ReadReg(id, width) | Op::WriteReg(id, width) = inst.op && id == reg {
                        observed_width = Some(width);
                        may_read |= reachable && matches!(inst.op, Op::ReadReg(..));
                    }
                    may_read |= reachable && matches!(inst.op,
                        Op::ReadInput(..) | Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Barrier(_) | Op::Trap(_));
                }
            }
            let width = observed_width.or(register_width);
            let selection = match (width, bits) {
                (Some(width), _) => range(width, bits)?,
                (None, Some(_)) => return Err(format!("reg{} has no known width for a bit selection", reg.0)),
                // Used only when opaque effects prevent the fast path. Such a
                // register has no term to vary, but opaque effects stay inexact.
                (None, None) => (0, 1),
            };
            if !scope.facts().reachable(at) { return Ok(Verdict::Unreachable); }
            if !may_read {
                return Ok(match check::reach(scope, at)? {
                    check::Verdict::Proved => Verdict::Unreachable,
                    check::Verdict::Witnessed(_) => Verdict::UnreadRegister,
                    check::Verdict::Unknown(why) => Verdict::Unknown(why),
                });
            }
            Selected::Register(reg, selection)
        }
        Input::Parameter(id, bits) => {
            let (index, binding) = f.params.iter().enumerate().find(|(_, p)| p.id == id)
                .ok_or_else(|| format!("%{} is not a function parameter", id.0))?;
            Selected::Parameter(index, range(binding.width, bits)?)
        }
        Input::Memory { address, bytes } => {
            if !matches!(bytes, 1 | 2 | 4 | 8) { return Err("memory input width must be 1, 2, 4 or 8 bytes".into()); }
            let end = address.checked_add(u64::from(bytes) - 1).ok_or("memory input crosses the address space")?;
            Selected::Memory(address..=end)
        }
    };
    if !scope.facts().reachable(at) { return Ok(Verdict::Unreachable); }
    let site = Site::Term(at);
    let params: Vec<_> = f.params.iter().map(|p| Operand::Value(p.id)).collect();
    let outputs: Vec<_> = params.iter().chain(std::iter::once(output)).collect();
    let left = path::encode_site(scope, site, &outputs, true, None)?;
    let Encode::Projected(left) = left else {
        return Ok(Verdict::Unknown(left.unknown().expect("encoding failure has a reason")));
    };
    let (a, solver, budget) = Run::split(*left);
    let right = path::encode_site(scope, site, &outputs, true, Some((solver, budget)))?;
    let Encode::Projected(right) = right else {
        return Ok(Verdict::Unknown(right.unknown().expect("encoding failure has a reason")));
    };
    let (b, solver, budget) = Run::split(*right);
    let mut q = Queries::from_budget(solver, budget);
    let t = q.terms();
    let same_output = t.eq(a.word(), b.word());
    let mut goal = vec![a.guard, b.guard, t.not(same_output)];
    if !couple(t, &a, &b, &input, &mut goal) {
        return Ok(Verdict::Unknown(Unknown::Unsupported));
    }
    let base = goal.len();
    goal.extend([a.precise, b.precise]);
    let concrete = match q.solve(&goal)? {
        Answer::Sat(model) => Some(model),
        Answer::Unknown(why) => return Ok(Verdict::Unknown(why)),
        Answer::Unsat if q.terms().bool_value(a.precise) == Some(true) && q.terms().bool_value(b.precise) == Some(true) => {
            return independent(&mut q, a.guard);
        }
        Answer::Unsat => None,
    };
    let Some(model) = concrete else {
        goal.truncate(base);
        return Ok(match q.solve(&goal)? {
            Answer::Unsat => independent(&mut q, a.guard)?,
            Answer::Unknown(why) => Verdict::Unknown(why),
            Answer::Sat(model) => {
                let t = q.terms();
                let capped = t.or2(a.capped, b.capped);
                let uncapped = t.or2(a.uncapped, b.uncapped);
                let losses: Vec<_> = a.losses.iter().chain(&b.losses).cloned().collect();
                let why = match check::imprecision(&mut q, &model, &goal, capped, uncapped, &losses)? {
                    Imprecision::Independent(loss) => Unknown::Imprecise(loss),
                    Imprecision::Capped => Unknown::Budget(Budget::TableBytes),
                    Imprecision::Unknown(why) => why,
                };
                Verdict::Unknown(why)
            }
        });
    };
    // Ordered ReadInput replies are independent overapproximations in the proof
    // (paths may execute different sites). Do not use such replies to manufacture
    // different outputs for the same external input stream.
    if !a.inputs.is_empty() || !b.inputs.is_empty() {
        return Ok(Verdict::Unknown(Unknown::Unsupported));
    }
    let (first, second) = match a.witness(&q, &model).and_then(|first| Ok((first, b.witness(&q, &model)?))) {
        Ok(pair) => pair,
        Err(why) => return Ok(Verdict::Unknown(Unknown::Replay(why))),
    };
    let executable = Executable::new(f)?;
    if !input.differs(&first, &second) || first.values == second.values {
        return Ok(Verdict::Unknown(Unknown::Replay("model does not distinguish the selected input and output".into())));
    }
    for witness in [&first, &second] {
        if let Err(why) = replay::at(scope, &executable, site, &[output], witness) {
            return Ok(Verdict::Unknown(Unknown::Replay(why)));
        }
    }
    Ok(Verdict::Dependent { first, second: Box::new(second) })
}

/// An UNSAT dependence query: `Unreachable` when no run reaches the observation at all
/// (`guard` is UNSAT), else `Independent` (also when reachability stays undecided).
fn independent(q: &mut Queries, guard: Term) -> Result<Verdict, String> {
    Ok(match q.solve(&[guard])? {
        Answer::Unsat => Verdict::Unreachable,
        Answer::Sat(_) | Answer::Unknown(_) => Verdict::Independent,
    })
}

fn range(width: Width, selection: Option<(u16, u16)>) -> Result<(u32, u32), String> {
    let (lo, count) = selection.unwrap_or((0, width.bits()));
    if count == 0 || u32::from(lo) + u32::from(count) > u32::from(width.bits()) {
        return Err(format!("input bit range [{lo}+{count}] exceeds {width}"));
    }
    Ok((u32::from(lo), u32::from(count)))
}

enum Selected {
    Register(RegId, (u32, u32)),
    Parameter(usize, (u32, u32)),
    Memory(std::ops::RangeInclusive<u64>),
}

impl Selected {
    fn differs(&self, a: &Witness, b: &Witness) -> bool {
        let part = |a: &ir_core::ast::Bits, b: &ir_core::ast::Bits, (lo, count): (u32, u32)| {
            let a = crate::word::bv_of(a);
            let b = crate::word::bv_of(b);
            a.extract(lo + count - 1, lo) != b.extract(lo + count - 1, lo)
        };
        match self {
            Self::Register(reg, bits) => a.registers.get(reg).zip(b.registers.get(reg)).is_some_and(|(a, b)| part(a, b, *bits)),
            Self::Parameter(i, bits) => part(&a.params[*i], &b.params[*i], *bits),
            Self::Memory(range) => range.clone().any(|addr| a.memory.get(&addr) != b.memory.get(&addr)),
        }
    }
}

fn couple(t: &mut Terms, a: &Run, b: &Run, input: &Selected, goal: &mut Vec<Term>) -> bool {
    if !a.entry.iter().map(|(r, _)| r).eq(b.entry.iter().map(|(r, _)| r)) || !a.memory.keys().eq(b.memory.keys()) {
        return false;
    }
    for (i, (&a, &b)) in a.params().iter().zip(b.params()).enumerate() {
        if let Selected::Parameter(index, bits) = input && *index == i {
            except(t, a, b, *bits, goal);
        } else {
            goal.push(t.eq(a, b));
        }
    }
    for (&(reg, a), &(_, b)) in a.entry.iter().zip(&b.entry) {
        if let Selected::Register(selected, bits) = input && *selected == reg {
            except(t, a, b, *bits, goal);
        } else {
            goal.push(t.eq(a, b));
        }
    }
    let mut same_bytes = Vec::new();
    for ((&addr, &a), (_, &b)) in a.memory.iter().zip(&b.memory) {
        let equal = t.eq(a, b);
        if matches!(input, Selected::Memory(range) if range.contains(&addr)) {
            same_bytes.push(equal);
        } else {
            goal.push(equal);
        }
    }
    // With only part of the selected memory modeled, the missing byte(s) may
    // differ. Requiring a modeled byte to vary in that case would underapproximate.
    if let Selected::Memory(range) = input && same_bytes.len() == (*range.end() - *range.start() + 1) as usize {
        let same = t.and(&same_bytes);
        goal.push(t.not(same));
    }
    true
}

fn except(t: &mut Terms, a: Term, b: Term, (lo, count): (u32, u32), goal: &mut Vec<Term>) {
    let hi = lo + count;
    let width = t.width(a);
    if lo > 0 {
        let low_a = t.extract(a, lo - 1, 0);
        let low_b = t.extract(b, lo - 1, 0);
        goal.push(t.eq(low_a, low_b));
    }
    if hi < width {
        let high_a = t.extract(a, width - 1, hi);
        let high_b = t.extract(b, width - 1, hi);
        goal.push(t.eq(high_a, high_b));
    }
    let selected_a = t.extract(a, hi - 1, lo);
    let selected_b = t.extract(b, hi - 1, lo);
    let same = t.eq(selected_a, selected_b);
    goal.push(t.not(same));
}
