//! Bounded self-composition: compare values and site execution while holding
//! all entry inputs except the selected one equal.
use std::collections::BTreeMap;

use ir_core::{ast::{BlockId, Function, Op, Operand, RegId, Term as Terminator, TrapReason, ValueId, Width}, provenance::Site};
use ir_eval::Executable;
use sat_smt::{Model, Term, Terms};

use crate::{
    check::{self, Budget, Cause, Imprecision, Loss, Scope, Unknown, Witness, ReplayedWitness, replay},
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
    /// The input changes neither the value on jointly reaching runs nor
    /// whether a run reaches the observation instead of returning without it.
    Independent,
    /// There is no local or opaque read of the input on a reachable block,
    /// and no unresolved transfer can affect the observation.
    UnreadRegister,
    /// No execution reaches the observation.
    Unreachable,
    ValueDependent { first: ReplayedWitness, second: Box<ReplayedWitness> },
    ExecutionDependent { reaches: ReplayedWitness, exits: Box<ReplayedWitness> },
    Unknown(Unknown),
}

struct Run {
    guard: Term,
    precise: Term,
    capped: Term,
    uncapped: Term,
    params: Vec<Term>,
    word: Option<Term>,
    entry: Vec<(RegId, Term)>,
    inputs: Vec<path::InputTerm>,
    array: Option<Term>,
    reads: Vec<(Term,Term)>,
    memory: BTreeMap<u64, Term>,
    losses: Vec<(Term, Loss)>,
}

impl Run {
    fn split(p: Projection<'_>, observes: bool) -> (Self, sat_smt::Solver, path::query::QueryBudget<'_>) {
        let Projection { mut solver, query_budget, guard, mut outputs, imprecise, capped, uncapped, entry, inputs, entry_memory, initial_array, ram_reads, losses, .. } = p;
        let precise = solver.not(imprecise);
        let word = if observes { outputs.pop() } else { None };
        (Self { guard, precise, capped, uncapped, params: outputs, word, entry, inputs, memory: entry_memory, array: initial_array, reads: ram_reads, losses }, solver, query_budget)
    }

    fn word(&self) -> Term {
        self.word.expect("dependence observation")
    }

    fn witness(&self, scope: &Scope<'_, '_>, q: &Queries, model: &Model) -> Result<Witness, String> {
        let mut witness = check::entry_witness(q, model, &self.entry, &self.inputs, &self.memory, &self.params, self.word.as_slice())?;
        for &(at, byte) in &self.reads {
            let address = q.value(model, at);
            if replay::mutable_byte(scope, address) { witness.memory.insert(address, q.value(model, byte) as u8); }
        }
        Ok(witness)
    }
}

/// Check a terminator's value and execution. UNSAT is safe over a conservative
/// overapproximation. A witness requires two concrete replays, one of which
/// must reach this terminator. To witness execution dependence, the other run
/// must return normally without reaching it.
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
    let mut selected_register = None;
    let has_unresolved = || at != BlockId(0) && f.blocks.iter().enumerate().any(|(i, body)| {
        // A certified ABI return exits this invocation, even though its target
        // address is not known to the concrete replay.
        let block = BlockId(i as u32);
        block != at && path::unresolved_exit(&body.term, block, scope.calls).is_some()
            && !path::machine_return(scope.frame(), block) && scope.facts().reachable(block)
    });
    let synthetic = unresolved_notification(f, at);
    let input = match input {
        Input::Register(reg, bits) => {
            let mut observed_width = scope.calls.and_then(|plan| plan.registers().get(&reg).copied());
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
            selected_register = width.map(|width| (reg, width));
            let selection = match (width, bits) {
                (Some(width), _) => range(width, bits)?,
                (None, Some(_)) => return Err(format!("reg{} has no known width for a bit selection", reg.0)),
                // Used only when opaque effects prevent the fast path. Such a
                // register has no term to vary, but opaque effects stay inexact.
                (None, None) => (0, 1),
            };
            if !may_read && synthetic.is_none() && !has_unresolved() {
                if !scope.facts().reachable(at) { return Ok(Verdict::Unreachable); }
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
    let reachable = scope.facts().reachable(at);
    if !reachable {
        if let Some(loss) = synthetic {
            return Ok(Verdict::Unknown(Unknown::Imprecise(Some(loss))));
        }
        if !has_unresolved() { return Ok(Verdict::Unreachable); }
    }
    let params: Vec<_> = f.params.iter().map(|p| Operand::Value(p.id)).collect();
    let outputs: Vec<_> = params.iter().chain(std::iter::once(output)).collect();
    if !reachable {
        let bypass = path::encode_dependence(scope, at, &outputs[..params.len()], true, selected_register, None)?;
        let Encode::Projected(bypass) = bypass else {
            return Ok(Verdict::Unknown(bypass.unknown().expect("encoding failure has a reason")));
        };
        let (exits, solver, budget) = Run::split(*bypass, false);
        let mut q = Queries::from_budget(solver, budget);
        return Ok(unresolved(scope, &mut q, &exits)?.map_or(Verdict::Unreachable, Verdict::Unknown));
    }
    let left = path::encode_dependence(scope, at, &outputs, false, selected_register, None)?;
    let Encode::Projected(left) = left else {
        return Ok(Verdict::Unknown(left.unknown().expect("encoding failure has a reason")));
    };
    let (a, solver, budget) = Run::split(*left, true);
    let never = solver.bool_value(a.guard) == Some(false);
    if never && !has_unresolved() {
        return Ok(synthetic.map_or(Verdict::Unreachable, |loss| Verdict::Unknown(Unknown::Imprecise(Some(loss)))));
    }
    let mut q;
    let mut undecided = None;
    if never {
        q = Queries::from_budget(solver, budget);
    } else {
        let right = path::encode_dependence(scope, at, &outputs, false, selected_register, Some((solver, budget)))?;
        let Encode::Projected(right) = right else {
            return Ok(Verdict::Unknown(right.unknown().expect("encoding failure has a reason")));
        };
        let (b, solver, budget) = Run::split(*right, true);
        q = Queries::from_budget(solver, budget);
        let t = q.terms();
        let same_output = t.eq(a.word(), b.word());
        let mut goal = vec![a.guard, b.guard, t.not(same_output)];
        couple(t, &a, &b, &input, &mut goal);
        undecided = match pair(&mut q, goal, &a, &b)? {
            Answer::Sat(model) => match witnesses(scope, at, output, &q, &model, &a, &b, &input) {
                Ok((first, second)) => return Ok(Verdict::ValueDependent { first, second: Box::new(second) }),
                Err(why) => Some(why),
            },
            Answer::Unsat => None,
            Answer::Unknown(why) => Some(why),
        };
    }
    // At entry there is no return or unresolved transfer that avoids the site.
    if at != BlockId(0) {
        let bypass = path::encode_dependence(scope, at, &outputs[..params.len()], true, selected_register, Some(q.into_parts()))?;
        let Encode::Projected(bypass) = bypass else {
            return Ok(Verdict::Unknown(undecided.unwrap_or_else(|| bypass.unknown().expect("encoding failure has a reason"))));
        };
        let (exits, solver, budget) = Run::split(*bypass, false);
        q = Queries::from_budget(solver, budget);
        if !never && q.terms().bool_value(exits.guard) != Some(false) {
            let mut goal = vec![a.guard, exits.guard];
            couple(q.terms(), &a, &exits, &input, &mut goal);
            let why = match pair(&mut q, goal, &a, &exits)? {
                Answer::Sat(model) => match witnesses(scope, at, output, &q, &model, &a, &exits, &input) {
                    Ok((reaches, exits)) => return Ok(Verdict::ExecutionDependent { reaches, exits: Box::new(exits) }),
                    Err(why) => Some(why),
                },
                Answer::Unknown(why) => Some(why),
                Answer::Unsat => None,
            };
            undecided = undecided.or(why);
        }
        // An unresolved transfer can yield either outcome, including on an
        // arm determined by an unchanged input. Check it without paired guards.
        if let Some(why) = unresolved(scope, &mut q, &exits)? {
            return Ok(Verdict::Unknown(why));
        }
    }
    if let Some(loss) = synthetic {
        return Ok(Verdict::Unknown(Unknown::Imprecise(Some(loss))));
    }
    if never { return Ok(Verdict::Unreachable); }
    Ok(match q.solve(&[a.guard])? {
        Answer::Unsat => Verdict::Unreachable,
        Answer::Sat(_) => undecided.map_or(Verdict::Independent, Verdict::Unknown),
        Answer::Unknown(why) => Verdict::Unknown(undecided.unwrap_or(why)),
    })
}

fn unresolved(scope: &Scope<'_, '_>, q: &mut Queries, run: &Run) -> Result<Option<Unknown>, String> {
    let losses = || run.losses.iter().filter(|(_, loss)| match (loss.site, loss.cause) {
        (Site::Term(_), Cause::Call | Cause::Event | Cause::OriginalResidual | Cause::NormalRelation) => true,
        (Site::Term(block), Cause::IndirectExit) => !path::machine_return(scope.frame(), block),
        _ => false,
    });
    let t = q.terms();
    let guard = losses().fold(t.ff(), |guard, &(reach, _)| t.or2(guard, reach));
    if t.bool_value(guard) == Some(false) { return Ok(None); }
    Ok(match q.solve(&[guard])? {
        Answer::Unsat => None,
        Answer::Unknown(why) => Some(why),
        Answer::Sat(model) => {
            let loss = losses().find_map(|&(reach, ref loss)| {
                (model.eval_bool(q.terms(), reach) == Some(true)).then(|| loss.clone())
            });
            Some(Unknown::Imprecise(loss))
        }
    })
}

/// A synthetic notification may stand for omitted semantics at any instruction
/// in a pre-observation prefix, not merely at the end of a block. Without those
/// semantics even a syntactically continuing block can divert or re-enter.
fn unresolved_notification(f: &Function, at: BlockId) -> Option<Loss> {
    let synthetic = |op: &Op| matches!(op, Op::Trap(reason) if !matches!(reason, TrapReason::Arch(_)));
    if !f.blocks.iter().flat_map(|b| &b.insts).any(|i| synthetic(&i.op)) {
        return None;
    }
    let mut seen = vec![false; f.blocks.len()];
    let mut work = vec![BlockId(0)];
    seen[0] = true;
    while let Some(block) = work.pop() {
        let body = &f.blocks[block.0 as usize];
        if let Some(index) = body.insts.iter().position(|i| synthetic(&i.op)) {
            return Some(Loss { site: Site::Inst(block, index), cause: Cause::Event });
        }
        if block == at { continue; }
        for edge in body.term.edges() {
            if !std::mem::replace(&mut seen[edge.block.0 as usize], true) {
                work.push(edge.block);
            }
        }
    }
    None
}

/// Prefer a precise counterexample, but prove independence only on the entire
/// overapproximation.
fn pair(q: &mut Queries, mut goal: Vec<Term>, a: &Run, b: &Run) -> Result<Answer, String> {
    let base = goal.len();
    goal.extend([a.precise, b.precise]);
    match q.solve(&goal)? {
        answer @ (Answer::Sat(_) | Answer::Unknown(_)) => return Ok(answer),
        Answer::Unsat if q.terms().bool_value(a.precise) == Some(true) && q.terms().bool_value(b.precise) == Some(true) => {
            return Ok(Answer::Unsat);
        }
        Answer::Unsat => {}
    }
    goal.truncate(base);
    Ok(match q.solve(&goal)? {
        Answer::Sat(model) => {
            let t = q.terms();
            let capped = t.or2(a.capped, b.capped);
            let uncapped = t.or2(a.uncapped, b.uncapped);
            let losses: Vec<_> = a.losses.iter().chain(&b.losses).cloned().collect();
            Answer::Unknown(match check::imprecision(q, &model, &goal, capped, uncapped, &losses)? {
                Imprecision::Independent(loss) => Unknown::Imprecise(loss),
                Imprecision::Capped => Unknown::Budget(Budget::TableBytes),
                Imprecision::Unknown(why) => why,
            })
        }
        answer @ (Answer::Unsat | Answer::Unknown(_)) => answer,
    })
}

#[allow(clippy::too_many_arguments)]
fn witnesses(
    scope: &Scope<'_, '_>, at: BlockId, output: &Operand, q: &Queries, model: &Model, a: &Run, b: &Run, input: &Selected,
) -> Result<(ReplayedWitness, ReplayedWitness), Unknown> {
    let mut first = a.witness(scope, q, model).map_err(Unknown::Replay)?;
    let mut second = b.witness(scope, q, model).map_err(Unknown::Replay)?;
    input.complete_pair(&mut first, &mut second);
    replay::complete_stack(scope, &mut first);
    replay::complete_stack(scope, &mut second);
    let executable = Executable::new(scope.function()).map_err(Unknown::Replay)?;
    let site = Site::Term(at);
    let value_pair = b.word.is_some();
    replay::at(scope, &executable, site, &[output], &mut first, value_pair).map_err(Unknown::Replay)?;
    if value_pair {
        replay::at(scope, &executable, site, &[output], &mut second, true)
    } else {
        replay::returns_without(scope, &executable, site, &mut second)
    }.map_err(Unknown::Replay)?;
    if !crate::receipt::coupled_draws(
        first.inputs.iter().map(|r| (r.source, &r.value, true)),
        second.inputs.iter().map(|r| (r.source, &r.value, true)),
    ) {
        return Err(Unknown::Replay("different values for a shared input draw".into()));
    }
    // Both replays use the same zero initialization for registers absent from
    // both projections. Publish every such entry choice in both witnesses.
    complete(&mut first.registers, &mut second.registers, |_, bits| bits.clone());
    complete(&mut first.memory, &mut second.memory, |_, byte| *byte);
    if !input.only_varies(&first, &second) || (b.word.is_some() && first.values == second.values) {
        return Err(Unknown::Replay("model does not distinguish the selected input and behavior".into()));
    }
    replay::validated_pair(scope,&executable,site,output,first,second,value_pair)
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
    fn complete_pair(&self, a: &mut Witness, b: &mut Witness) {
        // A byte or register absent on one side did not contribute to that
        // projection. Give both replays the same values for unselected inputs,
        // including ones a dead instruction may still read in replay.
        complete(&mut a.registers, &mut b.registers, |_, bits| bits.clone());
        let needs_difference = matches!(self, Self::Memory(range) if range.clone().all(|address| {
            a.memory.get(&address).zip(b.memory.get(&address)).is_none_or(|(a, b)| a == b)
        }));
        let mut varied = false;
        complete(&mut a.memory, &mut b.memory, |address, &byte| {
            if needs_difference && !varied && matches!(self, Self::Memory(range) if range.contains(address)) {
                varied = true;
                !byte
            } else {
                byte
            }
        });
    }

    fn only_varies(&self, a: &Witness, b: &Witness) -> bool {
        let part = |a: &ir_core::ast::Bits, b: &ir_core::ast::Bits, (lo, count): (u32, u32)| {
            let width = u32::from(a.width().bits());
            if a.width() != b.width() { return false; }
            let a = crate::word::bv_of(a);
            let b = crate::word::bv_of(b);
            let hi = lo + count;
            a.extract(hi - 1, lo) != b.extract(hi - 1, lo)
                && (lo == 0 || a.extract(lo - 1, 0) == b.extract(lo - 1, 0))
                && (hi == width || a.extract(width - 1, hi) == b.extract(width - 1, hi))
        };
        let selected = match self {
            Self::Register(reg, bits) => a.registers.get(reg).zip(b.registers.get(reg)).is_some_and(|(a, b)| part(a, b, *bits)),
            Self::Parameter(i, bits) => part(&a.params[*i], &b.params[*i], *bits),
            Self::Memory(range) => range.clone().any(|addr| a.memory.get(&addr) != b.memory.get(&addr)),
        };
        selected
            && a.params.iter().zip(&b.params).enumerate().all(|(i, (a, b))| {
                a == b || matches!(self, Self::Parameter(index, _) if *index == i)
            })
            && a.registers.iter().zip(&b.registers).all(|((reg, a), (_, b))| {
                a == b || matches!(self, Self::Register(selected, _) if selected == reg)
            })
            && a.memory.iter().zip(&b.memory).all(|((address, a), (_, b))| {
                a == b || matches!(self, Self::Memory(range) if range.contains(address))
            })
    }
}

fn complete<K: Copy + Ord, V>(a: &mut BTreeMap<K, V>, b: &mut BTreeMap<K, V>, mut assign: impl FnMut(&K, &V) -> V) {
    for (key, value) in a.iter() {
        b.entry(*key).or_insert_with(|| assign(key, value));
    }
    for (key, value) in b.iter() {
        a.entry(*key).or_insert_with(|| assign(key, value));
    }
}

fn couple(t: &mut Terms, a: &Run, b: &Run, input: &Selected, goal: &mut Vec<Term>) {
    for (i, (&a, &b)) in a.params.iter().zip(&b.params).enumerate() {
        if let Selected::Parameter(index, bits) = input && *index == i {
            except(t, a, b, *bits, goal);
        } else {
            goal.push(t.eq(a, b));
        }
    }
    for &(reg, word) in &a.entry {
        let Ok(i) = b.entry.binary_search_by_key(&reg, |&(reg, _)| reg) else { continue };
        let (a, b) = (word, b.entry[i].1);
        if let Selected::Register(selected, bits) = input && *selected == reg {
            except(t, a, b, *bits, goal);
        } else {
            goal.push(t.eq(a, b));
        }
    }
    if let (Some(left), Some(right)) = (a.array, b.array) {
        // The union of the two read sets suffices, including symbolic aliasing:
        // neither execution can observe an initial byte outside this union.
        for &(at, _) in a.reads.iter().chain(&b.reads) {
            let x = t.select(left, at);
            let y = t.select(right, at);
            let mut equal = t.eq(x, y);
            if let Selected::Memory(range) = input {
                let lo = t.bv_u64(*range.start(),64);
                let hi = t.bv_u64(*range.end(),64);
                let l = t.bvule(lo,at);
                let h = t.bvule(at,hi);
                let selected = t.and2(l,h);
                equal = t.or2(selected,equal);
            }
            goal.push(equal);
        }
    }
    let mut same_bytes = Vec::new();
    for (&addr, &a) in &a.memory {
        let Some(&b) = b.memory.get(&addr) else { continue };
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
