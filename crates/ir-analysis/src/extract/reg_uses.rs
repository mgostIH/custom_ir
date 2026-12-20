//! Bit-level entry demand for register self-splices: retained bits of a physical
//! FP/vector register are not evidence of a separate parameter read.
//! This refines signature liveness and full-definition kills, not raw effects.
use super::opaque;
use ir_core::{ast::*, provenance::Site};
use std::collections::{BTreeMap, HashMap};

const MAX_SNAPSHOT_EDGES: usize = 250_000;

#[derive(Default)]
pub(super) struct RegUses {
    reads: BTreeMap<Site, u128>,
    writes: BTreeMap<Site, u128>,
}

fn low_mask(bits: u16) -> u128 {
    u128::MAX >> (128 - bits.min(128))
}

#[derive(Clone, Copy)]
enum Source<'a> {
    Inst(Site, &'a Inst),
    Param(usize, usize),
}

#[derive(Clone, Copy)]
struct Definition<'a> {
    width: Width,
    source: Option<Source<'a>>,
    demanded: u128,
}

impl<'a> Definition<'a> {
    fn inst(self) -> Option<(Site, &'a Inst)> {
        let Some(Source::Inst(site, inst)) = self.source else { return None };
        Some((site, inst))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Snapshot {
    site: Site,
    reg: RegId,
    width: Width,
    lo: u16,
}

impl Snapshot {
    fn matches(self, operand: &Operand, bits: u16, defs: &HashMap<ValueId, Definition<'_>>) -> bool {
        slice_read(defs, operand, self.lo, bits) == Some(self)
    }
}

fn narrow_plumbing(inst: &Inst) -> bool {
    matches!(inst.op, Op::ReadReg(..) | Op::Concat | Op::Extract { .. } | Op::Trunc(_) | Op::SExt(_) | Op::ZExt(_))
        && inst.results[0].width.bits() <= 128
}

fn demand(defs: &mut HashMap<ValueId, Definition<'_>>, work: &mut Vec<(ValueId, u128)>, operand: &Operand, bits: u128) {
    if let Operand::Value(id) = operand
        && let Some(def) = defs.get_mut(id)
        && def.source.is_some()
    {
        let more = (bits & low_mask(def.width.bits())) & !def.demanded;
        if more != 0 {
            def.demanded |= more;
            work.push((*id, more));
        }
    }
}

#[derive(Default)]
struct Predecessors<'a> {
    incoming: Vec<Vec<(usize, &'a Edge)>>,
    // Position just after the last write/opaque operation in a block.
    written: HashMap<(usize, RegId), usize>,
    opaque: Vec<usize>,
    seen: Vec<usize>,
    stack: Vec<usize>,
    next_stamp: usize,
    remaining: usize,
}

impl<'a> Predecessors<'a> {
    fn new(f: &'a Function) -> Self {
        let len = f.blocks.len();
        let mut cfg = Self {
            incoming: vec![Vec::new(); len],
            opaque: vec![0; len],
            seen: vec![0; len],
            remaining: MAX_SNAPSHOT_EDGES,
            ..Self::default()
        };
        for (n, b) in f.blocks.iter().enumerate() {
            for (j, i) in b.insts.iter().enumerate() {
                if let Op::WriteReg(reg, _) = i.op { cfg.written.insert((n, reg), j + 1); }
                if opaque(&i.op) { cfg.opaque[n] = j + 1; }
            }
            if matches!(b.term, Term::Call { .. }) { cfg.opaque[n] = usize::MAX; }
            for edge in b.term.edges() { cfg.incoming[edge.block.0 as usize].push((n, edge)); }
        }
        cfg
    }

    fn freshness(&mut self, snapshot: Snapshot, bits: u16, to: usize, f: &Function, defs: &HashMap<ValueId, Definition<'_>>) -> bool {
        let Site::Inst(from, read) = snapshot.site else { unreachable!("register read") };
        let from = from.0 as usize;
        if self.remaining == 0 { return false; }
        // SSA dominance proves the read executes on reaching the write. A
        // reverse walk checks every path since the *last* execution of the
        // read, including possible loop backedges after the write itself.
        self.next_stamp += 1;
        self.stack.clear();
        self.stack.push(to);
        while let Some(block) = self.stack.pop() {
            for &(p, _) in &self.incoming[block] {
                let Some(remaining) = self.remaining.checked_sub(1) else { return false };
                self.remaining = remaining;
                if self.seen[p] == self.next_stamp { continue; }
                let write = self.written.get(&(p, snapshot.reg)).copied().unwrap_or(0);
                let host = self.opaque[p];
                if p == from && read >= write.max(host) { continue; }
                if write > host && snapshot.matches(&f.blocks[p].insts[write - 1].args[0], bits, defs) {
                    // A previously committed copy of these exact SSA bits is
                    // also an authoritative snapshot, even after other writes.
                    continue;
                }
                if p == from || p == 0 || write.max(host) != 0 { return false; }
                self.seen[p] = self.next_stamp;
                self.stack.push(p);
            }
        }
        true
    }
}

fn operand_width(defs: &HashMap<ValueId, Definition<'_>>, operand: &Operand) -> Width {
    match operand {
        Operand::Imm(bits) => bits.width(),
        Operand::Value(id) => defs[id].width,
    }
}

// Follow a whole fragment to a register read without changing its bit order.
// A slice that crosses a concat boundary is not a single fragment.
fn slice_read<'a>(
    defs: &HashMap<ValueId, Definition<'a>>, mut operand: &'a Operand, mut lo: u16, bits: u16,
) -> Option<Snapshot> {
    for _ in 0..32 {
        let Operand::Value(id) = operand else { return None };
        let (site, inst) = defs[id].inst()?;
        match inst.op {
            Op::ReadReg(reg, width) => return Some(Snapshot { site, reg, width, lo }),
            Op::Extract { lo: at, .. } => lo += at,
            Op::Trunc(_) => (),
            Op::ZExt(_) | Op::SExt(_) => {
                if lo + bits > operand_width(defs, &inst.args[0]).bits() { return None; }
            }
            Op::Concat => {
                let low = operand_width(defs, &inst.args[1]).bits();
                if lo + bits <= low {
                    operand = &inst.args[1];
                    continue;
                }
                if lo < low { return None; }
                lo -= low;
            }
            Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
            | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::WriteReg(..)
            | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Observe(_) | Op::Trap(_)
            | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => return None,
        }
        operand = &inst.args[0];
    }
    None
}

impl RegUses {
    pub(super) fn find(f: &Function) -> Self {
        if !f.blocks.iter().flat_map(|b| &b.insts).any(|i| i.op == Op::Concat) {
            return Self::default();
        }
        let entry = |width| Definition { width, source: None, demanded: 0 };
        let mut defs: HashMap<_, _> = f.params.iter().map(|p| (p.id, entry(p.width))).collect();
        for (n, b) in f.blocks.iter().enumerate() {
            defs.extend(b.params.iter().enumerate().map(|(i, p)| (p.id, Definition {
                source: Some(Source::Param(n, i)),
                ..entry(p.width)
            })));
            for (j, i) in b.insts.iter().enumerate() {
                let source = narrow_plumbing(i).then_some(Source::Inst(Site::Inst(BlockId(n as u32), j), i));
                for result in &i.results {
                    defs.insert(result.id, Definition { source, ..entry(result.width) });
                }
            }
        }
        let producer = |operand: &Operand| match operand {
            Operand::Value(id) => defs[id].inst(),
            Operand::Imm(_) => None,
        };
        let mut info = Self::default();
        let mut predecessors = None;
        for (n, b) in f.blocks.iter().enumerate() {
            let block = BlockId(n as u32);
            let mut last_write = HashMap::new();
            let mut after_host = 0;
            for (j, i) in b.insts.iter().enumerate() {
                if opaque(&i.op) { after_host = j + 1; }
                let Op::WriteReg(reg, width) = i.op else { continue };
                let after_write = last_write.insert(reg, j + 1).unwrap_or(0);
                let Some((_, concat)) = producer(&i.args[0]).filter(|(_, i)| i.op == Op::Concat) else { continue };
                let mut retained = 0;
                for (part, operand) in concat.args.iter().enumerate() {
                    let bits = operand_width(&defs, operand).bits();
                    let Some(snapshot) = slice_read(&defs, operand, 0, bits) else { continue };
                    let Site::Inst(from, read) = snapshot.site else { unreachable!("register read") };
                    let at = if part == 0 { width.bits() - bits } else { 0 };
                    let after = after_host.max(after_write);
                    if snapshot.lo == at && snapshot.reg == reg && snapshot.width == width
                        && (from == block && read >= after
                            || after_write > after_host
                                && snapshot.matches(&b.insts[after_write - 1].args[0], bits, &defs)
                            || from != block && after == 0
                                && predecessors.get_or_insert_with(|| Predecessors::new(f))
                                    .freshness(snapshot, bits, n, f, &defs))
                    {
                        retained |= low_mask(bits) << at;
                    }
                }
                if retained != 0 { info.writes.insert(Site::Inst(block, j), !retained); }
            }
        }
        // Canonicalization can send a splice's SSA value to both its register
        // write and to other users. Follow the actual bits each user consumes,
        // so a low-word consumer does not demand the retained high word.
        let mut work = Vec::new();
        for (n, b) in f.blocks.iter().enumerate() {
            for (j, i) in b.insts.iter().enumerate() {
                if narrow_plumbing(i) { continue; }
                let bits = if matches!(i.op, Op::WriteReg(..)) {
                    info.write(Site::Inst(BlockId(n as u32), j))
                } else {
                    u128::MAX
                };
                for arg in &i.args { demand(&mut defs, &mut work, arg, bits); }
            }
            // Edge operands carry only the demand on their target block
            // parameter, not all the bits of every forwarded SSA value.
            let mut used = |arg: &Operand| demand(&mut defs, &mut work, arg, u128::MAX);
            match &b.term {
                Term::Return(args) => args.iter().for_each(used),
                Term::BranchIf { cond, .. } => used(cond),
                Term::IndirectJump { context, target } | Term::Call { context, target, .. } => {
                    used(context);
                    used(target);
                }
                Term::Jump(_) | Term::TrapExit(_) => (),
            }
        }
        while let Some((id, bits)) = work.pop() {
            let inst = match defs[&id].source.expect("tracked producer") {
                Source::Inst(_, inst) => inst,
                Source::Param(block, param) => {
                    for &(_, edge) in &predecessors.get_or_insert_with(|| Predecessors::new(f)).incoming[block] {
                        demand(&mut defs, &mut work, &edge.args[param], bits);
                    }
                    continue;
                }
            };
            let demands = match inst.op {
                Op::ReadReg(..) => continue,
                Op::Concat => {
                    let low = operand_width(&defs, &inst.args[1]).bits();
                    [bits >> low, bits & low_mask(low)]
                }
                Op::Extract { lo, .. } => [bits.checked_shl(lo.into()).unwrap_or(0), 0],
                Op::Trunc(_) | Op::ZExt(_) => [bits, 0],
                Op::SExt(_) => {
                    let source = operand_width(&defs, &inst.args[0]).bits();
                    let mask = low_mask(source);
                    let sign = if bits & !mask != 0 { 1 << (source - 1) } else { 0 };
                    [(bits & mask) | sign, 0]
                }
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
                | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::WriteReg(..)
                | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Observe(_) | Op::Trap(_)
                | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => {
                    unreachable!("tracked plumbing")
                }
            };
            for (arg, bits) in inst.args.iter().zip(demands) { demand(&mut defs, &mut work, arg, bits); }
        }
        for def in defs.into_values() {
            if let Some((site, inst)) = def.inst() && matches!(inst.op, Op::ReadReg(..)) {
                info.reads.insert(site, def.demanded);
            }
        }
        info
    }

    pub(super) fn read(&self, site: Site) -> u128 {
        self.reads.get(&site).copied().unwrap_or(u128::MAX)
    }

    pub(super) fn write(&self, site: Site) -> u128 {
        self.writes.get(&site).copied().unwrap_or(u128::MAX)
    }
}
