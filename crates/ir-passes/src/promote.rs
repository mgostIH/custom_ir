//! Promote an architectural register only when every incoming path supplies its value.
//! Ordinary memory is never a register clobber. Commit dirty values only at observation points.
//! A register a join would drop because one path has not touched it since entry is read
//! once at entry where a block then observes it (see [`entry_live`]).
use ir_core::ast::*;
use ir_core::{memory::RegisterEffect, observation::{CommitPoint, ObservationContract, ReadPolicy, StatusBinding}};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

// Only available cells are present. A true bit means at least one path has an uncommitted write.
type Facts = BTreeMap<RegId, bool>;

const MAX_PROMOTED_ROWS: usize = 1_000_000;

enum RegisterOp {
    Read(RegId, Width),
    Fallible(RegId),
    Write(RegId, Width),
    Status(RegId),
    Other(RegisterEffect),
}

fn register_op(op: &Op, contract: &ObservationContract) -> RegisterOp {
    match *op {
        // A read may fail even when its value is dead or cached. Never
        // replace it, and expose the current bank before asking the host.
        Op::ReadReg(r, _) if contract.reads() == ReadPolicy::Fallible => RegisterOp::Fallible(r),
        Op::Observe(ObservationOp::WriteStatus(slot)) => RegisterOp::Status(
            contract.layout().and_then(|l| l.carrier(slot)).expect("verified status slot")),
        Op::Observe(_) => RegisterOp::Other(RegisterEffect::Observe),
        Op::ReadReg(r, w) => RegisterOp::Read(r, w),
        Op::WriteReg(r, w) => RegisterOp::Write(r, w),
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
        | Op::ReadMem(_)
        | Op::WriteMem(_)
        | Op::ReadInput(..)
        | Op::Havoc(_)
        | Op::Trap(_)
        | Op::Barrier(_)
        | Op::DeviceRead(..)
        | Op::DeviceWrite(..) => RegisterOp::Other(contract.memory().register_effect(op)),
    }
}

fn transfer(b: &Block, known: &mut Facts, contract: &ObservationContract) {
    for i in &b.insts {
        match register_op(&i.op, contract) {
            RegisterOp::Read(r, _) => {
                known.entry(r).or_insert(false);
            }
            RegisterOp::Write(r, _) => {
                known.insert(r, true);
            }
            RegisterOp::Status(reg) | RegisterOp::Fallible(reg) => {
                known.insert(reg, false);
                known.values_mut().for_each(|dirty| *dirty = false);
            }
            RegisterOp::Other(RegisterEffect::Preserve) => {}
            RegisterOp::Other(RegisterEffect::Observe) => {
                known.values_mut().for_each(|dirty| *dirty = false);
            }
            RegisterOp::Other(RegisterEffect::Clobber) => known.clear(),
        }
    }
    // A terminator observer needs the reaching definition at *each* join,
    // not only in its predecessors. Carry written values through local edges
    // so the materialized write names the header phi on every visit.
    match b.term {
        Term::Call { .. } => known.clear(),
        Term::Jump(_)
        | Term::BranchIf { .. }
        | Term::IndirectJump { .. }
        | Term::Return(_)
        | Term::TrapExit(_) => {}
    }
}
/// A missing predecessor has not been visited yet (not bottom). Meet known cells by intersection,
/// dirty bits by union. Entry always has an additional incoming edge from the external caller.
/// `entry` lists registers the entry block reads before anything else.
fn carried(f: &Function, contract: &ObservationContract, limit: usize, entry: &BTreeSet<RegId>) -> Result<Vec<Facts>, String> {
    // Each carried cell needs one parameter and an argument on every incoming edge.
    let mut row_cost = vec![1usize; f.blocks.len()];
    for edge in f.blocks.iter().flat_map(|b| b.term.edges()) {
        row_cost[edge.block.0 as usize] += 1;
    }
    let mut remaining = limit;
    let mut ins = vec![None; f.blocks.len()];
    ins[0] = Some(Facts::new());
    let mut work = VecDeque::from([0]);
    let mut queued = vec![false; f.blocks.len()];
    while let Some(i) = work.pop_front() {
        queued[i] = false;
        let mut out = ins[i].as_ref().expect("reachable block").clone();
        if i == 0 {
            out.extend(entry.iter().map(|&r| (r, false)));
        }
        transfer(&f.blocks[i], &mut out, contract);
        for edge in f.blocks[i].term.edges() {
            let dest = edge.block.0 as usize;
            if dest == 0 {
                continue;
            }
            let changed = if let Some(current) = &mut ins[dest] {
                let before = current.len();
                let mut changed = false;
                current.retain(|r, dirty| {
                    if let Some(&d) = out.get(r) {
                        if d && !*dirty {
                            *dirty = true;
                            changed = true;
                        }
                        true
                    } else {
                        changed = true;
                        false
                    }
                });
                remaining += (before - current.len()) * row_cost[dest];
                changed
            } else {
                let cost = out.len().saturating_mul(row_cost[dest]);
                remaining = remaining.checked_sub(cost).ok_or_else(|| {
                    format!("register promotion exceeds the {limit} block parameter and edge argument budget")
                })?;
                ins[dest] = Some(out.clone());
                true
            };
            if changed && !queued[dest] {
                work.push_back(dest);
                queued[dest] = true;
            }
        }
    }
    Ok(ins.into_iter()
        .map(|s| s.expect("verified CFG is reachable"))
        .collect())
}

/// Whether the first register operation of `b` that decides `r` is a read
/// whose result something uses: the block observes the value `r` enters with.
fn observes_incoming(b: &Block, r: RegId, contract: &ObservationContract, used: &HashSet<ValueId>) -> bool {
    for i in &b.insts {
        match register_op(&i.op, contract) {
            RegisterOp::Read(read, _) if read == r => return used.contains(&i.results[0].id),
            RegisterOp::Write(written, _) | RegisterOp::Status(written) if written == r => return false,
            RegisterOp::Other(RegisterEffect::Clobber) => return false,
            RegisterOp::Read(..) | RegisterOp::Fallible(_) | RegisterOp::Write(..) | RegisterOp::Status(_)
            | RegisterOp::Other(RegisterEffect::Preserve | RegisterEffect::Observe) => {}
        }
    }
    false
}

/// Registers worth reading once at entry. A register no path has touched yet
/// is not available, so a join drops it even when another incoming path
/// carries a value: a loop header then rereads on every iteration a register
/// its backedge writes, and nothing sees the recurrence. Reading the register
/// at entry supplies the missing incoming value. That is done only where a
/// block then receives a register it did not, and reads it before deciding
/// it, with a used result: on the path that had not touched the register that
/// read already observed the entry value, so the function gains no register
/// input and no speculative read (registers are initialized, infallible cells).
///
/// The read sits in the entry block, so it runs on every path. Where cleanup
/// removes the paths that needed it, cleanup drops the unused read too; where
/// only a later value analysis proves those paths infeasible, it stays, and
/// effect summaries report the register as read although no feasible path
/// of the original body read it: an extra input, never a missing one.
/// Reading on the incoming edges that lack the register instead would avoid
/// that, at the cost of a different canonical body (and hash) for every
/// function seeded here.
fn entry_live(f: &Function, contract: &ObservationContract, plain: &[Facts]) -> BTreeSet<RegId> {
    let mut dropped = BTreeSet::new();
    for (b, facts) in f.blocks.iter().zip(plain) {
        if b.term.edges().next().is_none() {
            continue;
        }
        let mut out = facts.clone();
        transfer(b, &mut out, contract);
        for edge in b.term.edges().filter(|edge| edge.block.0 != 0) {
            let target = &plain[edge.block.0 as usize];
            dropped.extend(out.keys().filter(|r| !target.contains_key(r)));
        }
    }
    if dropped.is_empty() {
        return dropped;
    }
    // Over the row budget the function keeps its unseeded promotion.
    let Ok(seeded) = carried(f, contract, MAX_PROMOTED_ROWS, &dropped) else {
        return BTreeSet::new();
    };
    let mut used = HashSet::new();
    for b in &f.blocks {
        let mut note = |arg: &Operand| {
            if let Operand::Value(id) = arg {
                used.insert(*id);
            }
        };
        b.insts.iter().flat_map(|i| &i.args).for_each(&mut note);
        b.term.visit_operands(note);
    }
    dropped.retain(|&r| {
        f.blocks.iter().enumerate().skip(1).any(|(i, b)| {
            seeded[i].contains_key(&r) && !plain[i].contains_key(&r) && observes_incoming(b, r, contract, &used)
        })
    });
    dropped
}

#[derive(Clone)]
struct Cell {
    value: Operand,
    dirty: bool,
    width: Width,
}
type Cache = BTreeMap<RegId, Cell>;
fn flush(cache: &Cache, out: &mut Vec<Inst>, need: impl Fn(RegId) -> bool) {
    for (&r, cell) in cache {
        if cell.dirty && need(r) {
            out.push(Inst {
                results: vec![],
                op: Op::WriteReg(r, cell.width),
                args: vec![cell.value.clone()],
            });
        }
    }
}

fn observe(cache: &mut Cache, out: &mut Vec<Inst>) {
    flush(cache, out, |_| true);
    for cell in cache.values_mut() { cell.dirty = false; }
}

/// Remove unused, infallible register reads. After cleanup this
/// removes the reads of an idiom that ignores its operand (`xor eax, eax`),
/// and promotion's entry reads where cleanup removed the paths that needed
/// them; a read left behind would be a register input the function never had.
pub(crate) fn drop_unused_reads(f: &mut Function, contract: &ObservationContract) {
    if contract.reads() == ReadPolicy::Fallible { return; }
    let mut used = HashSet::new();
    let mut note = |operand: &Operand| {
        if let Operand::Value(id) = operand {
            used.insert(*id);
        }
    };
    for b in &f.blocks {
        b.insts.iter().flat_map(|i| &i.args).for_each(&mut note);
        b.term.visit_operands(&mut note);
    }
    for b in &mut f.blocks {
        b.insts.retain(|i| !matches!(register_op(&i.op, contract), RegisterOp::Read(..))
            || i.results.iter().any(|r| used.contains(&r.id)));
    }
}

/// The caller has verified the SSA namespace. Allocate in the gaps rather than trusting a
/// possibly huge `max_id+1`; `%4294967295` is legal text.
pub(crate) fn registers(f: &mut Function, contract: &ObservationContract) -> Result<(), String> {
    let mut widths = BTreeMap::new();
    for b in &f.blocks {
        for i in &b.insts {
            if let Op::ReadReg(r, w) | Op::WriteReg(r, w) = i.op {
                widths.insert(r, w);
            } else if let RegisterOp::Status(r) = register_op(&i.op, contract) {
                widths.insert(r, StatusBinding::WIDTH);
            }
        }
    }
    if widths.is_empty() {
        return Ok(());
    }
    let mut incoming = carried(f, contract, MAX_PROMOTED_ROWS, &BTreeSet::new())?;
    let used: HashSet<_> = f
        .params
        .iter()
        .chain(f.blocks.iter().flat_map(|b| {
            b.params
                .iter()
                .chain(b.insts.iter().flat_map(|i| &i.results))
        }))
        .map(|p| p.id)
        .collect();
    let mut candidate = 0u64;
    // Executable replay may leave even general registers unbound. Never
    // move a read to a path that need not execute it.
    if contract.reads() == ReadPolicy::Total
        && let mut seeds = entry_live(f, contract, &incoming)
        && {
            if let Some(layout) = contract.layout() {
                seeds.retain(|&r| layout.slot(r).is_none());
            }
            !seeds.is_empty()
        }
        && let Ok(seeded) = carried(f, contract, MAX_PROMOTED_ROWS, &seeds)
    {
        let mut reads = Vec::with_capacity(seeds.len());
        for &r in &seeds {
            let id = loop {
                let id = ValueId(u32::try_from(candidate).map_err(|_| "SSA identifier space exhausted")?);
                candidate += 1;
                if !used.contains(&id) {
                    break id;
                }
            };
            let width = widths[&r];
            reads.push(Inst { results: vec![Binding { id, width }], op: Op::ReadReg(r, width), args: vec![] });
        }
        f.blocks[0].insts.splice(0..0, reads);
        incoming = seeded;
    }
    let mut aliases = HashMap::new();
    for (idx, b) in f.blocks.iter_mut().enumerate() {
        let mut cache = Cache::new();
        for (&r, &dirty) in &incoming[idx] {
            let id = loop {
                let id = ValueId(
                    u32::try_from(candidate).map_err(|_| "SSA identifier space exhausted")?,
                );
                candidate += 1;
                if !used.contains(&id) {
                    break id;
                }
            };
            let width = widths[&r];
            b.params.push(Binding { id, width });
            cache.insert(
                r,
                Cell {
                    value: Operand::Value(id),
                    dirty,
                    width,
                },
            );
        }
        let mut insts = Vec::with_capacity(b.insts.len());
        for mut i in std::mem::take(&mut b.insts) {
            match register_op(&i.op, contract) {
                RegisterOp::Fallible(r) => {
                    // A known cell proves the value on success, not success
                    // itself. Retain every read at its original site.
                    observe(&mut cache, &mut insts);
                    let result = i.results[0];
                    if let Some(cell) = cache.get(&r) {
                        aliases.insert(result.id, cell.value.clone());
                    } else {
                        cache.insert(r, Cell { value: Operand::Value(result.id), dirty: false, width: result.width });
                    }
                    insts.push(i);
                }
                RegisterOp::Read(r, width) => {
                    let id = i.results[0].id;
                    if let Some(cell) = cache.get(&r) {
                        aliases.insert(id, cell.value.clone());
                    } else {
                        cache.insert(
                            r,
                            Cell {
                                value: Operand::Value(id),
                                dirty: false,
                                width,
                            },
                        );
                        insts.push(i);
                    }
                }
                RegisterOp::Write(r, width) => {
                    cache.insert(
                        r,
                        Cell {
                            value: i.args.pop().expect("verified register write"),
                            dirty: true,
                            width,
                        },
                    );
                }
                RegisterOp::Status(reg) => {
                    observe(&mut cache, &mut insts);
                    // Invalid carriers cannot be used: the independent
                    // RequireValid effect remains ahead of any later read.
                    cache.insert(reg, Cell { value: i.args[0].clone(), dirty: false, width: StatusBinding::WIDTH });
                    insts.push(i);
                }
                RegisterOp::Other(effect) => {
                    match effect {
                        RegisterEffect::Preserve => {}
                        RegisterEffect::Observe => observe(&mut cache, &mut insts),
                        RegisterEffect::Clobber => {
                            flush(&cache, &mut insts, |_| true);
                            cache.clear();
                        }
                    }
                    insts.push(i);
                }
            }
        }
        // If a successor cannot carry a register (a join with an uninitialized path), spill it
        // on this predecessor. No read is speculated on the other incoming path.
        // Check sites also observe the register bank before taking a local edge.
        // Keep the carried SSA value for joins and backedges, but commit it here too.
        let escapes = match b.term {
            Term::Jump(_) | Term::BranchIf { .. } => false,
            Term::IndirectJump { .. } | Term::Call { .. } | Term::Return(_) | Term::TrapExit(_) => {
                true
            }
        };
        flush(&cache, &mut insts, |r| {
            contract.commits() == CommitPoint::Terminator || escapes
                || b.term
                    .edges()
                    .any(|e| !incoming[e.block.0 as usize].contains_key(&r))
        });
        for edge in b.term.edges_mut() {
            edge.args.extend(
                incoming[edge.block.0 as usize]
                    .keys()
                    .map(|r| cache[r].value.clone()),
            );
        }
        b.insts = insts;
    }
    // Resolve replacements after all blocks: numbering need not be topological. Block parameters
    // break loop-carried cycles. Compress paths so a chain of read/write copies stays linear.
    let ids: Vec<_> = aliases.keys().copied().collect();
    let mut path = Vec::new();
    for id in ids {
        let mut value = &aliases[&id];
        while let Operand::Value(next) = value
            && let Some(v) = aliases.get(next)
        {
            path.push(*next);
            value = v;
        }
        if !path.is_empty() {
            let value = value.clone();
            aliases.insert(id, value.clone());
            for k in path.drain(..) {
                aliases.insert(k, value.clone());
            }
        }
    }
    let replace = |o: &mut Operand| {
        if let Operand::Value(id) = o
            && let Some(v) = aliases.get(id)
        {
            *o = v.clone();
        }
    };
    for b in &mut f.blocks {
        for i in &mut b.insts {
            i.args.iter_mut().for_each(replace);
        }
        b.term.visit_operands_mut(replace);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn promotion_preflight_counts_parameters_and_all_incoming_arguments() -> Result<(), String> {
        let f = ir_core::text::parse("fn @diamond(%cond: bv1) -> bv8 {
            entry:
                write_reg[0, bv8] 1:bv8
                br_if %cond, left, right
            left:
                jump join
            right:
                jump join
            join:
                %out: bv8 = read_reg[0, bv8]
                ret %out
        }")?;
        let err = carried(&f, &crate::CANONICAL, 6, &BTreeSet::new()).expect_err("a join parameter needs two arguments");
        assert!(err.contains("block parameter and edge argument budget"));
        let bounded = carried(&f, &crate::CANONICAL, 7, &BTreeSet::new())?;
        assert!(bounded[1..].iter().all(|cells| cells.len() == 1));
        Ok(())
    }
}
