//! Register transfer over verified bodies. Recursion is solved over finite
//! witnesses (reads, opaque observations, and returns that carry the entry
//! value), never by assuming a recursive call returns or kills anything.
use std::{collections::BTreeSet, ops::Range};

use ir_core::{ast::*, memory::{MemoryContract, RegisterEffect}};

use super::{Effects, summarize::Work};
use crate::{frame::Frame, module::components::callee_first, value::ValueAnalysis};

const MAX_WORK: usize = 2_000_000;

#[derive(Clone, Copy)]
pub(crate) enum Target<'a> {
    Resident(usize),
    Imported(&'a Effects),
    Footprint(&'a Effects),
    Unknown,
}

#[derive(Clone, Copy)]
enum End<'a> {
    Edges,
    NormalExit,
    OpaqueExit,
    Call(Target<'a>),
}

#[derive(Clone, Copy)]
enum Access {
    Read(RegId, bool),
    Write(RegId),
    Observe,
}

struct Block<'a> {
    predecessors: Option<usize>,
    successors: [Option<usize>; 2],
    accesses: Range<usize>,
    end: End<'a>,
}

#[derive(Default)]
pub(crate) struct Graph<'a> {
    blocks: Vec<Block<'a>>,
    accesses: Vec<Access>,
    entries: Vec<usize>,
    predecessors: Vec<(usize, Option<usize>)>,
    bank: BTreeSet<RegId>,
    scanned: usize,
}

#[derive(Default)]
pub(crate) struct Summary {
    pub(crate) inputs: BTreeSet<RegId>,
    pub(crate) raw_inputs: BTreeSet<RegId>,
    pub(crate) kills: BTreeSet<RegId>,
    pub(crate) opaque_overwritten: BTreeSet<RegId>,
    pub(crate) can_return: bool,
    pub(crate) opaque: bool,
}

#[derive(Clone, Copy, Default)]
struct Control {
    can_return: bool,
    opaque: bool,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Witnesses {
    reads: u64,
    unwritten: u64,
    opaque: u64,
}

struct Local {
    raw_reads: u64,
    reported_reads: u64,
    opaque: u64,
    pass: u64,
    external_raw_reads: u64,
    external_reported_reads: u64,
    external_pass: u64,
    external_opaque: u64,
}

struct Schedule {
    components: Vec<Vec<usize>>,
    owner: Vec<usize>,
}

fn mask(set: &BTreeSet<RegId>, slab: &[RegId]) -> u64 {
    set.range(slab[0]..=slab[slab.len() - 1]).fold(0, |bits, reg| {
        bits | (1 << slab.binary_search(reg).expect("register bank includes external facts"))
    })
}

/// What discovery established about one function's transfers.
#[derive(Clone, Copy)]
pub(crate) struct Exits<'d> {
    /// The function has unresolved local transfers.
    pub incomplete: bool,
    /// Indirect terminators proved to have no feasible target (unreachable).
    pub dead: &'d dyn Fn(BlockId) -> bool,
}

impl<'a> Graph<'a> {
    pub(crate) fn track(&mut self, regs: impl Iterator<Item = RegId>) {
        self.bank.extend(regs);
    }

    pub(crate) fn add(
        &mut self, f: &Function, ranges: Option<&ValueAnalysis>, frame: Option<&Frame>,
        memory: MemoryContract, exits: Exits<'_>, mut target: impl FnMut(BlockId) -> Target<'a>,
    ) {
        if self.scanned > MAX_WORK { return; }
        self.scanned = f.blocks.iter().fold(self.scanned, |n, b| n.saturating_add(1 + b.insts.len()));
        let Some(mut remaining) = MAX_WORK.checked_sub(self.scanned) else { return; };
        let entry = self.blocks.len();
        self.entries.push(entry);
        for (i, block) in f.blocks.iter().enumerate() {
            let id = BlockId(i as u32);
            let start = self.accesses.len();
            if i == 0 && exits.incomplete { self.accesses.push(Access::Observe); }
            for (j, inst) in block.insts.iter().enumerate() {
                let access = match inst.op {
                    Op::ReadReg(r, _) => Access::Read(r, frame.is_some_and(|frame| {
                        frame.save_reads.contains(&ir_core::provenance::Site::Inst(id, j))
                    })),
                    Op::WriteReg(r, _) => Access::Write(r),
                    Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
                    | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
                    | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadMem(_)
                    | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Trap(_) | Op::Barrier(_)
                    | Op::DeviceRead(..) | Op::DeviceWrite(..) => {
                        if memory.register_effect(&inst.op) == RegisterEffect::Preserve { continue; }
                        Access::Observe
                    }
                };
                if let Access::Read(r, _) | Access::Write(r) = access { self.bank.insert(r); }
                self.accesses.push(access);
            }
            let end = match &block.term {
                Term::Return(_) => End::NormalExit,
                Term::IndirectJump { .. } if frame.is_some_and(|frame| frame.machine_returns.contains_key(&id)) => End::NormalExit,
                // A transfer proved to have no feasible target is never taken: no exit.
                Term::IndirectJump { .. } if (exits.dead)(id) => End::Edges,
                Term::IndirectJump { .. } | Term::TrapExit(_) => End::OpaqueExit,
                Term::Call { .. } => {
                    let callee = target(id);
                    if let Target::Imported(e) | Target::Footprint(e) = callee {
                        self.bank.extend(&e.register_inputs);
                        self.bank.extend(&e.raw_register_inputs);
                        self.bank.extend(&e.must_write_regs);
                        self.bank.extend(&e.opaque_overwritten_regs);
                    }
                    End::Call(callee)
                }
                Term::BranchIf { .. } | Term::Jump(_) => End::Edges,
            };
            let taken = match &block.term {
                Term::BranchIf { cond: Operand::Imm(bits), .. } => Some(usize::from(bits.low_u64() == 0)),
                Term::BranchIf { .. } | Term::Jump(_) | Term::Call { .. } | Term::Return(_)
                | Term::IndirectJump { .. } | Term::TrapExit(_) => None,
            };
            let mut successors = [None; 2];
            for (which, edge) in block.term.edges().enumerate() {
                let reachable = if let Some(ranges) = ranges {
                    let metered = remaining.checked_sub(1 + edge.args.len()).and_then(|left| {
                        remaining = left;
                        ranges.reachable_edge_metered(f, id, which, &mut remaining)
                    });
                    let Some(reachable) = metered else {
                        // The partial graph must never be used to prove an overwrite.
                        self.scanned = MAX_WORK + 1;
                        return;
                    };
                    reachable
                } else {
                    taken.is_none_or(|taken| which == taken)
                };
                if reachable {
                    successors[which] = Some(entry + edge.block.0 as usize);
                }
            }
            self.blocks.push(Block { predecessors: None, successors, accesses: start..self.accesses.len(), end });
        }
        self.scanned = MAX_WORK - remaining;
    }

    fn predecessor(&mut self, node: usize, predecessor: usize) {
        let next = self.blocks[node].predecessors.replace(self.predecessors.len());
        self.predecessors.push((predecessor, next));
    }

    fn body_blocks(&self, body: usize) -> Range<usize> {
        self.entries[body]..self.entries.get(body + 1).copied().unwrap_or(self.blocks.len())
    }

    fn schedule(&self) -> Schedule {
        let edges: Vec<Vec<_>> = (0..self.entries.len()).map(|body| {
            self.body_blocks(body).filter_map(|n| match self.blocks[n].end {
                End::Call(Target::Resident(callee)) => Some(callee),
                End::Call(Target::Imported(_) | Target::Footprint(_) | Target::Unknown)
                | End::NormalExit | End::OpaqueExit | End::Edges => None,
            }).collect()
        }).collect();
        let components = callee_first(&edges);
        let mut owner = vec![0; self.blocks.len()];
        for (i, bodies) in components.iter().enumerate() {
            for &body in bodies { owner[self.body_blocks(body)].fill(i); }
        }
        Schedule { components, owner }
    }

    /// In may-effects reporting opaque observations are flags, not invented
    /// explicit reads. For L3 they are uses of the complete tracked bank.
    pub(crate) fn solve(mut self, opaque_reads: bool) -> Option<Vec<Summary>> {
        let mut budget = MAX_WORK.checked_sub(self.scanned)?;
        let size = self.blocks.len();
        for n in 0..size {
            for next in self.blocks[n].successors.into_iter().flatten() { self.predecessor(next, n); }
            if let End::Call(Target::Resident(callee)) = self.blocks[n].end {
                self.predecessor(self.entries[callee], n);
            }
        }
        let mut work = Work::new(size);
        let schedule = self.schedule();
        let mut control = vec![Control::default(); size];
        self.propagate(&schedule, &mut work, &mut budget, |n, b| {
            let mut value = Control::default();
            for s in b.successors.into_iter().flatten() {
                value.can_return |= control[s].can_return;
                value.opaque |= control[s].opaque;
            }
            match b.end {
                End::NormalExit => value.can_return = true,
                End::OpaqueExit => value.opaque = true,
                End::Call(Target::Resident(callee)) => {
                    let child = control[self.entries[callee]];
                    value.can_return &= child.can_return;
                    value.opaque = child.opaque || (child.can_return && value.opaque);
                }
                End::Call(Target::Imported(e)) => {
                    value.can_return &= e.can_return;
                    value.opaque = !e.register_transfer_safe() || (e.can_return && value.opaque);
                }
                End::Call(Target::Unknown | Target::Footprint(_)) => value.opaque = true,
                End::Edges => {}
            }
            value.opaque |= self.accesses[b.accesses.clone()].iter().any(|a| matches!(a, Access::Observe));
            let old = std::mem::replace(&mut control[n], value);
            old.can_return != value.can_return || old.opaque != value.opaque
        })?;
        let mut summaries: Vec<_> = self.entries.iter().map(|&entry| {
            Summary { can_return: control[entry].can_return, opaque: control[entry].opaque, ..Summary::default() }
        }).collect();
        let bank: Vec<_> = self.bank.iter().copied().collect();
        let mut raw = vec![Witnesses::default(); size];
        let mut reported = vec![0; size];
        let mut local = Vec::with_capacity(size);
        let mut kills = vec![0; self.entries.len()];
        for slab in bank.chunks(u64::BITS as usize) {
            let all = u64::MAX >> (u64::BITS as usize - slab.len());
            let opaque_bank = if opaque_reads { 0 } else { all };
            let bit = |reg| slab.binary_search(&reg).map_or(0, |i| 1u64 << i);
            budget = budget.checked_sub(self.accesses.len() + size)?;
            local.clear();
            for b in &self.blocks {
                let (mut reads, mut report, mut written, mut opaque) = (0, 0, 0, 0);
                for access in &self.accesses[b.accesses.clone()] {
                    match *access {
                        Access::Read(reg, bookkeeping) => {
                            let demand = bit(reg) & !written;
                            reads |= demand;
                            if !bookkeeping || opaque_reads { report |= demand; }
                        }
                        Access::Write(reg) => written |= bit(reg),
                        Access::Observe => opaque |= all & !written,
                    }
                }
                let (call_raw, call_report, call_pass, call_opaque) = match b.end {
                    End::Call(Target::Imported(e)) => {
                        let safe = e.register_transfer_safe();
                        (mask(&e.raw_register_inputs, slab), mask(&e.register_inputs, slab),
                         if safe { all & !mask(&e.must_write_regs, slab) } else { all },
                         if opaque_reads || safe { 0 } else { all & !mask(&e.opaque_overwritten_regs, slab) })
                    }
                    End::Call(Target::Footprint(e)) => (all, mask(&e.register_inputs, slab), all, opaque_bank),
                    End::OpaqueExit | End::Call(Target::Unknown) => {
                        let reads = if opaque_reads { all } else { 0 };
                        (reads, reads, all, opaque_bank)
                    }
                    End::Call(Target::Resident(_)) | End::NormalExit | End::Edges => (0, 0, all, 0),
                };
                local.push(Local {
                    raw_reads: reads, reported_reads: report | if opaque_reads { opaque } else { 0 },
                    pass: all & !written, opaque,
                    external_raw_reads: call_raw, external_reported_reads: call_report,
                    external_pass: call_pass, external_opaque: call_opaque,
                });
            }
            // Reads and opaque observations can occur on diverging paths.
            // Only a returning path without an overwrite carries the entry
            // value to the continuation. All witnesses grow from empty;
            // an unmodeled return carrying the value is already witnessed at
            // the opaque point itself.
            raw.fill(Witnesses::default());
            self.propagate(&schedule, &mut work, &mut budget, |n, b| {
                let local = &local[n];
                let mut next = Witnesses {
                    unwritten: if matches!(b.end, End::NormalExit) { all } else { 0 },
                    ..Witnesses::default()
                };
                for s in b.successors.into_iter().flatten() {
                    next.reads |= raw[s].reads;
                    next.unwritten |= raw[s].unwritten;
                    if !opaque_reads { next.opaque |= raw[s].opaque; }
                }
                let child = match b.end {
                    End::Call(Target::Resident(callee)) => raw[self.entries[callee]],
                    End::Call(Target::Imported(_) | Target::Footprint(_) | Target::Unknown)
                    | End::NormalExit | End::OpaqueExit | End::Edges => Witnesses {
                        reads: local.external_raw_reads,
                        unwritten: if matches!(b.end, End::Call(Target::Imported(e)) if !e.can_return) {
                            0
                        } else { local.external_pass },
                        opaque: local.external_opaque,
                    },
                };
                let value = Witnesses {
                    reads: local.raw_reads | (local.pass & (child.reads | (child.unwritten & next.reads))),
                    unwritten: local.pass & child.unwritten & next.unwritten,
                    opaque: if opaque_reads { 0 } else {
                        local.opaque | (local.pass & (child.opaque | (child.unwritten & next.opaque)))
                    },
                };
                std::mem::replace(&mut raw[n], value) != value
            })?;
            for (i, &entry) in self.entries.iter().enumerate() {
                let c = control[entry];
                kills[i] = if c.can_return && !c.opaque { all & !(raw[entry].reads | raw[entry].unwritten) } else { 0 };
            }
            // Reported reads omit recognized frame bookkeeping, but that cannot
            // create a proof of an overwrite-before-read, including through calls.
            reported.fill(0);
            self.propagate(&schedule, &mut work, &mut budget, |n, b| {
                let local = &local[n];
                let next = b.successors.into_iter().flatten().fold(0, |acc, s| acc | reported[s]);
                let (child_read, child_pass) = if let End::Call(Target::Resident(callee)) = b.end {
                    (reported[self.entries[callee]], all & !kills[callee])
                } else {
                    (local.external_reported_reads, local.external_pass)
                };
                let value = local.reported_reads | (local.pass & (child_read | (child_pass & next)));
                std::mem::replace(&mut reported[n], value) != value
            })?;
            for (i, &entry) in self.entries.iter().enumerate() {
                let regs = |bits| slab.iter().enumerate().filter_map(move |(j, &reg)| (bits & (1u64 << j) != 0).then_some(reg));
                if !opaque_reads && summaries[i].opaque {
                    summaries[i].opaque_overwritten.extend(regs(all & !raw[entry].opaque));
                }
                summaries[i].inputs.extend(regs(reported[entry]));
                summaries[i].raw_inputs.extend(regs(raw[entry].reads));
                summaries[i].kills.extend(regs(kills[i]));
            }
        }
        Some(summaries)
    }

    fn propagate(
        &self, schedule: &Schedule, work: &mut Work, budget: &mut usize,
        mut update: impl FnMut(usize, &Block<'_>) -> bool,
    ) -> Option<()> {
        for (i, bodies) in schedule.components.iter().enumerate() {
            for &body in bodies {
                for n in self.body_blocks(body).rev() { work.push(n); }
            }
            while let Some(n) = work.pop() {
                *budget = budget.checked_sub(1)?;
                let block = &self.blocks[n];
                if !update(n, block) { continue; }
                let mut pred = block.predecessors;
                while let Some(p) = pred {
                    *budget = budget.checked_sub(1)?;
                    let (parent, next) = self.predecessors[p];
                    if schedule.owner[parent] == i { work.push(parent); }
                    pred = next;
                }
            }
        }
        Some(())
    }
}

#[cfg(test)]
#[test]
fn l3_keeps_local_opaque_demand_with_a_budget_that_excludes_opaque_proof_propagation() -> Result<(), String> {
    let f = ir_core::text::parse("fn @observer() -> () {
        entry: write_reg[0, bv32] 7:bv32
            jump watch
        watch: %word: bv32 = read_mem[bv32, le, align=4] 0:bv32
            jump watch
    }")?;
    let mut graph = Graph::default();
    graph.track([RegId(0), RegId(1)].into_iter());
    graph.add(&f, None, None, MemoryContract::PreciseFaults, Exits { incomplete: false, dead: &|_| false },
        |_| Target::Unknown);
    // At this budget there is room for the control, raw and reported passes,
    // but not for propagating the additional opaque witness around the loop.
    graph.scanned = MAX_WORK - 18;
    let summaries = graph.solve(true).ok_or("register demand exhausted its remaining work budget")?;
    let e = &summaries[0];
    assert!(e.opaque && !e.can_return);
    assert_eq!(e.inputs, BTreeSet::from([RegId(1)]));
    assert!(e.kills.is_empty() && e.opaque_overwritten.is_empty());
    Ok(())
}

#[cfg(test)]
#[test]
fn edge_budget_exhaustion_abandons_the_register_proof() -> Result<(), String> {
    let f = ir_core::text::parse("fn @branch() -> () {
        entry: jump done(0:bv32, 1:bv32, 2:bv32, 3:bv32, 4:bv32)
        done(%a: bv32, %b: bv32, %c: bv32, %d: bv32, %e: bv32): ret
    }")?;
    let ranges = crate::value::analyze_verified_with_image(&f, None)?;
    let mut graph = Graph { scanned: MAX_WORK - 7, ..Graph::default() };
    graph.add(&f, Some(&ranges), None, MemoryContract::Normal, Exits { incomplete: false, dead: &|_| false },
        |_| Target::Unknown);
    assert!(graph.solve(false).is_none());
    Ok(())
}
