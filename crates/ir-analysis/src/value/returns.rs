//! Register values and scoped remainder claims at modeled returns.

use super::analysis::{RegisterValue, State, ValueAnalysis, is_top};
use super::branches::NO_FACTS;
use super::{AbsVal, RemainderBasis, RemainderClaim, ScopedRemainder};
use arch_common::Abi;
use crate::fx::FxHashMap;
use ir_core::MemoryContract;
use ir_core::ast::{Binary, BlockId, Function, Op, Operand, RegId, Term, TrapReason, ValueId, Width};
use ir_core::memory::RegisterEffect;

/// Register values at every modeled return of one function to its caller, for
/// any entry state. An absent register is unconstrained. These are facts of the
/// value and frame analyses that produced them, under the same contracts; they
/// say nothing about executions that leave through a trap or never return.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ReturnValues {
    /// Set when some return is an exit only for this incoming link-mode bit:
    /// the values then hold only at a call site that establishes it.
    mode: Option<bool>,
    /// Sorted by register; never Top.
    values: Vec<(RegId, AbsVal)>,
    /// Validated scoped claims, sorted by result register.
    pub(super) remainders: Vec<RemainderClaim>,
    /// No path leaves the function: it has no reachable return, trap exit or
    /// unresolved transfer, and no unmodeled instruction. A caller's
    /// continuation after a call to it is unreachable.
    never: bool,
}

impl ReturnValues {
    pub fn is_empty(&self) -> bool {
        self.values.is_empty() && self.remainders.is_empty() && !self.never
    }

    /// Whether no call of the function ever comes back (see the field).
    pub fn never(&self) -> bool {
        self.never
    }

    pub fn mode(&self) -> Option<bool> {
        self.mode
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = (RegId, AbsVal)> + '_ {
        self.values.iter().copied()
    }

    pub fn get(&self, reg: RegId) -> Option<AbsVal> {
        let at = self.values.binary_search_by_key(&reg, |&(r, _)| r).ok()?;
        Some(self.values[at].1)
    }

    pub fn remainder_claims(&self) -> impl ExactSizeIterator<Item = &RemainderClaim> {
        self.remainders.iter()
    }

    pub(super) fn remainder_claim(&self, reg: RegId) -> Option<&RemainderClaim> {
        let at = self.remainders.binary_search_by_key(&reg.0, |claim| claim.register).ok()?;
        Some(&self.remainders[at])
    }

    /// Whether the summary holds at a call whose link write establishes `token`.
    pub fn applies(&self, token: Option<bool>) -> bool {
        self.mode.is_none_or(|bit| token == Some(bit))
    }

    /// A summary from its parts, as another image's index exports it: the
    /// values sorted by register, and no Top among them.
    pub(crate) fn from_parts(mode: Option<bool>, mut values: Vec<(RegId, AbsVal)>, remainders: Vec<RemainderClaim>, never: bool) -> Self {
        values.retain(|&(_, value)| value != AbsVal::top(value.width()));
        values.sort_unstable_by_key(|&(reg, _)| reg);
        values.dedup_by_key(|&mut (reg, _)| reg);
        Self { mode, values, remainders, never }
    }
}

/// Summarize what every modeled return of `f` to its caller leaves in the
/// registers. `mode` is the link bit a mode-fixed exit requires, if the function's
/// returning paths are closed only under it. Nothing is exported while a reachable
/// transfer is neither a proved return nor proved dead: such an exit could still
/// reach the caller's continuation with any register state. The stack pointer
/// and program counter are never exported (a return may adjust them).
pub(crate) fn return_values(
    f: &Function,
    ranges: &ValueAnalysis,
    frame: &crate::frame::Frame,
    abi: &Abi<'_>,
    mode: Option<bool>,
    basis: RemainderBasis,
    dead: impl Fn(BlockId) -> bool,
) -> ReturnValues {
    let mut joined: Option<std::collections::BTreeMap<RegId, AbsVal>> = None;
    let mut remainders: Option<Vec<(RegId, RegId, Width)>> = None;
    let mut trapped = false;
    // A call whose continuation is taken may come back, or leave through a
    // transfer of the callee's own that is not a return. One to a callee
    // that never comes back takes no continuation.
    let mut called = false;
    let divisors = remainder_divisors(f);
    for (n, body) in f.blocks.iter().enumerate() {
        let block = BlockId(n as u32);
        let Some(state) = ranges.exits[n].as_ref() else { continue };
        // The machine continues past an instruction the lifter did not model.
        if matches!(body.term, Term::TrapExit(TrapReason::Unimplemented))
            || body.insts.iter().any(|inst| matches!(inst.op, Op::Trap(TrapReason::Unimplemented)))
        {
            return ReturnValues::default();
        }
        match body.term {
            Term::Return(_) => {}
            Term::IndirectJump { .. } => {
                let fixed = frame.fixed_returns.get(&block);
                if !frame.machine_returns.contains_key(&block) && !fixed.is_some_and(|&bit| mode == Some(bit)) {
                    if fixed.is_some() || !dead(block) {
                        return ReturnValues::default();
                    }
                    continue;
                }
            }
            Term::TrapExit(_) => {
                trapped = true;
                continue;
            }
            Term::Call { .. } => {
                called |= ranges.reachable_edge(f, block, 0);
                continue;
            }
            Term::Jump(_) | Term::BranchIf { .. } => continue,
        }
        // Every return must agree; once two disagree, nothing is left to find.
        if remainders.as_ref().is_none_or(|prior| !prior.is_empty()) {
            let found = remainders_at(&divisors, abi, state);
            remainders = Some(match remainders {
                Some(prior) => prior.into_iter().filter(|pair| found.contains(pair)).collect(),
                None => found,
            });
        }
        let at_exit = |value: RegisterValue| ranges.register_value(&state.values, value, &NO_FACTS);
        if let Some(prior) = &mut joined {
            prior.retain(|reg, value| {
                let Some(next) = state.registers.get(reg).map(|&next| at_exit(next))
                    .filter(|next| next.width() == value.width()) else { return false };
                *value = value.join(next);
                !is_top(*value)
            });
        } else {
            joined = Some(state.registers.iter()
                .filter(|&(&reg, _)| reg != abi.stack_pointer && Some(reg) != abi.program_counter)
                .map(|(&reg, &value)| (reg, at_exit(value)))
                .filter(|&(_, value)| !is_top(value) && value.width().bits() <= 64)
                .collect());
        }
    }
    // No reachable return proves nothing about a continuation: export no
    // value. With no trap exit either, and no call that may come back,
    // nothing comes back at all.
    let never = joined.is_none() && !trapped && !called;
    let remainders = remainders.unwrap_or_default().into_iter()
        .map(|(register, divisor, width)| RemainderClaim {
            register: register.0, divisor: divisor.0, scoped: ScopedRemainder::new(width, mode, basis.clone()),
        }).collect();
    ReturnValues { mode, values: joined.unwrap_or_default().into_iter().collect(), remainders, never }
}

/// The unsigned remainders `f` computes by the entry value of a register:
/// each `urem` result, with the register whose entry value is its divisor.
/// An entry value is a read in the entry block (which nothing re-enters)
/// before anything there writes or clobbers that register.
fn remainder_divisors(f: &Function) -> FxHashMap<ValueId, RegId> {
    let mut divisors = FxHashMap::default();
    let mut urems = f.blocks.iter().flat_map(|b| &b.insts).filter(|inst| inst.op == Op::Binary(Binary::URem)).peekable();
    // The entry block runs once, before anything else: nothing transfers back to it.
    let reentered = || f.blocks.iter().any(|b| match &b.term {
        Term::Jump(target) => target.block == BlockId(0),
        Term::BranchIf { yes, no, .. } => yes.block == BlockId(0) || no.block == BlockId(0),
        Term::Call { continuation, .. } => continuation.block == BlockId(0),
        Term::Return(_) | Term::IndirectJump { .. } | Term::TrapExit(_) => false,
    });
    if urems.peek().is_none() || reentered() {
        return divisors;
    }
    let mut entry_reads = FxHashMap::default();
    let mut written = std::collections::BTreeSet::new();
    for inst in &f.blocks[0].insts {
        if let Op::ReadReg(reg, _) = inst.op {
            if !written.contains(&reg) { entry_reads.insert(inst.results[0].id, reg); }
        } else if let Op::WriteReg(reg, _) = inst.op {
            written.insert(reg);
        } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
            break;
        }
    }
    for inst in urems {
        if let (Some(result), Operand::Value(divisor)) = (inst.results.first(), &inst.args[1])
            && let Some(&reg) = entry_reads.get(divisor)
        {
            divisors.insert(result.id, reg);
        }
    }
    divisors
}

/// The registers that hold, where `state` leaves a block, one of the
/// remainders `divisors` describes, sorted by result register.
fn remainders_at(divisors: &FxHashMap<ValueId, RegId>, abi: &Abi<'_>, state: &State) -> Vec<(RegId, RegId, Width)> {
    if divisors.is_empty() {
        return Vec::new();
    }
    let mut found: Vec<_> = state.registers.iter()
        .filter(|&(&reg, held)| reg != abi.stack_pointer && Some(reg) != abi.program_counter && held.value.width().bits() <= 64)
        .filter_map(|(&reg, value)| Some((reg, *divisors.get(&value.alias?)?, value.value.width())))
        .collect();
    found.sort_unstable();
    found
}
