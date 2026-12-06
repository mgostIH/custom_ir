//! Bit-level entry demand for register self-splices, such as a COP1 word
//! transfer which writes one half of a physical FPR cell. This changes only
//! signature liveness; it does not change the IR or prove call preservation.
use super::opaque;
use ir_core::{ast::*, provenance::Site};
use std::collections::{BTreeMap, HashMap};

#[derive(Default)]
pub(super) struct RegUses {
    reads: BTreeMap<Site, u64>,
    writes: BTreeMap<Site, u64>,
}

fn low_mask(bits: u16) -> u64 {
    u64::MAX >> (64 - bits.min(64))
}

#[derive(Clone, Copy)]
struct Definition<'a> {
    width: Width,
    source: Option<(Site, &'a Inst)>,
    demanded: u64,
}

fn narrow_plumbing(inst: &Inst) -> bool {
    matches!(inst.op, Op::ReadReg(..) | Op::Concat | Op::Extract { .. } | Op::Trunc(_) | Op::SExt(_) | Op::ZExt(_))
        && inst.results[0].width.bits() <= 64
}

fn demand(defs: &mut HashMap<ValueId, Definition<'_>>, work: &mut Vec<(ValueId, u64)>, operand: &Operand, bits: u64) {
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

fn operand_width(defs: &HashMap<ValueId, Definition<'_>>, operand: &Operand) -> Width {
    match operand {
        Operand::Imm(bits) => bits.width(),
        Operand::Value(id) => defs[id].width,
    }
}

impl RegUses {
    pub(super) fn find(f: &Function) -> Self {
        if !f.blocks.iter().flat_map(|b| &b.insts).any(|i| i.op == Op::Concat) {
            return Self::default();
        }
        let entry = |width| Definition { width, source: None, demanded: 0 };
        let mut defs: HashMap<_, _> = f.params.iter().map(|p| (p.id, entry(p.width))).collect();
        for (n, b) in f.blocks.iter().enumerate() {
            defs.extend(b.params.iter().map(|p| (p.id, entry(p.width))));
            for (j, i) in b.insts.iter().enumerate() {
                let source = narrow_plumbing(i).then_some((Site::Inst(BlockId(n as u32), j), i));
                for result in &i.results {
                    defs.insert(result.id, Definition { source, ..entry(result.width) });
                }
            }
        }
        let producer = |operand: &Operand| match operand {
            Operand::Value(id) => defs[id].source,
            Operand::Imm(_) => None,
        };
        let mut info = Self::default();
        for (n, b) in f.blocks.iter().enumerate() {
            if !b.insts.iter().any(|i| i.op == Op::Concat) { continue; }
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
                    let Some((_, extract)) = producer(operand) else { continue };
                    let (lo, part_width) = if let Op::Extract { lo, width } = extract.op {
                        (lo, width)
                    } else if let Op::Trunc(width) = extract.op {
                        (0, width)
                    } else {
                        continue;
                    };
                    let at = if part == 0 { width.bits() - part_width.bits() } else { 0 };
                    if lo == at
                        && let Some((Site::Inst(from, read), source)) = producer(&extract.args[0])
                        && source.op == Op::ReadReg(reg, width)
                        && from == block && read >= after_host.max(after_write)
                    {
                        retained |= low_mask(part_width.bits()) << lo;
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
                    u64::MAX
                };
                for arg in &i.args { demand(&mut defs, &mut work, arg, bits); }
            }
            b.term.visit_operands(|arg| demand(&mut defs, &mut work, arg, u64::MAX));
        }
        while let Some((id, bits)) = work.pop() {
            let (_, inst) = defs[&id].source.expect("tracked producer");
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
                | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) | Op::Trap(_)
                | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => {
                    unreachable!("tracked plumbing")
                }
            };
            for (arg, bits) in inst.args.iter().zip(demands) { demand(&mut defs, &mut work, arg, bits); }
        }
        for def in defs.into_values() {
            if let Some((site, inst)) = def.source && matches!(inst.op, Op::ReadReg(..)) {
                info.reads.insert(site, def.demanded);
            }
        }
        info
    }

    pub(super) fn read(&self, site: Site) -> u64 {
        self.reads.get(&site).copied().unwrap_or(u64::MAX)
    }

    pub(super) fn write(&self, site: Site) -> u64 {
        self.writes.get(&site).copied().unwrap_or(u64::MAX)
    }
}
