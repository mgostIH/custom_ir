//! Physical bounds are proposals, not assumptions. Every executed transfer is
//! checked against them in the same success path as the original instruction.
use super::*;
use crate::spec::{AddressRule, Base, ByteSpan};
use arch_common::call::{ReturnStorage, TokenRule};
use physical::{add, represented};

#[derive(Default)]
pub(crate) struct Bounds {
    pub reads: Vec<ByteSpan>,
    pub writes: Vec<ByteSpan>,
    pub permitted_union: bool,
}

/// Track simple entry pointers while proposing footprints. No derived span is
/// trusted: coverage is checked against the actual, possibly aligned address.
fn relative_access(c: &Contract, reg: RegId, displacement: i64, len: u64) -> Option<ByteSpan> {
    let stack = c.machine.as_ref().and_then(|p| p.machine_body()).map(|b| b.sp);
    // On GBA, multi-byte accesses (len > 1, power of 2) align down to a multiple of `len`.
    // Without proved alignment on the effective address, propose the conservative covering
    // interval `[disp - (len - 1), disp + len)`; if that escapes the contract region (e.g.
    // Mutant #8 touching a preceding protected byte), return None so the full region check
    // applies unchanged.
    let (eff_disp, eff_len) = if c.binary_bus == Bus::Gba && len > 1 {
        if !len.is_power_of_two() || len > 8 {
            return None;
        }
        let mask = len - 1;
        let known_aligned = match c.registers.get(&reg) {
            Some(crate::spec::WordInit::Fixed(bits)) if bits.width().bits() <= 64 => {
                bits.low_u64().wrapping_add(displacement as u64) & mask == 0
            }
            _ => false,
        };
        if known_aligned {
            (displacement, len)
        } else {
            (displacement.checked_sub(mask as i64)?, len.checked_add(mask)?)
        }
    } else {
        (displacement, len)
    };
    for r in &c.regions {
        let same = r.span.base == Base::EntryReg(reg) || (r.span.base == Base::EntrySp && stack == Some(reg));
        let delta = i128::from(eff_disp) - i128::from(r.span.displacement);
        if same && delta >= 0 && delta + i128::from(eff_len) <= i128::from(r.span.len.get()) {
            return Some(ByteSpan { base: r.span.base, displacement: eff_disp, len: eff_len.try_into().ok()? });
        }
    }
    None
}

fn cfg_reachable(f: &Function) -> Vec<bool> {
    let mut reach = vec![false; f.blocks.len()];
    if f.blocks.is_empty() { return reach; }
    reach[0] = true;
    let mut work = vec![0usize];
    while let Some(i) = work.pop() {
        for edge in f.blocks[i].term.edges() {
            let target = edge.block.0 as usize;
            if let Some(slot) = reach.get_mut(target) && !*slot {
                *slot = true;
                work.push(target);
            }
        }
    }
    reach
}

/// Resolve direct, constant-propagated, and entry-pointer-relative accesses.
/// No derived span is trusted: every actual transfer is checked against these
/// proposed bounds in SMT by `covers`.
pub(crate) fn producer_bounds(binary: &Function, c: &Contract) -> Result<Bounds, String> {
    #[derive(Clone, Copy, Eq, PartialEq)]
    enum Track {
        Entry(RegId, i64),
        Const(u64, ast::Width),
    }
    let mut bounds = Bounds::default();
    let mut dynamic = [false; 2];
    let mut forwarded: BTreeMap<u64, BTreeMap<RegId, Track>> = BTreeMap::new();
    let mut poisoned_indirect_call = false;
    let children: Vec<_> = c.calls.iter().flat_map(|plan| plan.bodies.programs().iter()
        .filter(|(at, _)| **at != plan.root()).map(|(at, p)| (Some(at.pc), p.original().function()))).collect();
    let funcs: Vec<_> = std::iter::once((None, binary)).chain(children).collect();
    // Phase 1: reachability-gated worklist meeting all direct call-site facts to a
    // fixed point before emitting bounds, so unvisited callees never seed empty maps
    // and child footprints never depend on address ordering. Any indirect call poisons all.
    let pc_to_idx: BTreeMap<u64, usize> = funcs.iter().enumerate()
        .filter_map(|(i, &(pc, _))| pc.map(|pc| (pc, i)))
        .collect();
    let mut reached = vec![false; funcs.len()];
    reached[0] = true;
    let max_rounds = funcs.len().saturating_mul(funcs.len()).saturating_add(2);
    let mut converged = false;
    for _ in 0..max_rounds {
        let mut changed = false;
        for (func_idx, &(entry_pc, f)) in funcs.iter().enumerate() {
            if !reached[func_idx] {
                continue;
            }
            let is_root = entry_pc.is_none();
            let n = f.blocks.len();
            let mut backedge = vec![false; n];
            for (i, b) in f.blocks.iter().enumerate() {
                for edge in b.term.edges() {
                    let target = edge.block.0 as usize;
                    if target <= i {
                        backedge[target] = true;
                    }
                }
            }
            let mut reg_in: Vec<Option<BTreeMap<RegId, Track>>> = vec![None; n];
            let mut val_in: Vec<Option<HashMap<ValueId, Track>>> = vec![None; n];
            if is_root && !backedge[0] {
                let mut init = BTreeMap::new();
                for &r in c.registers.keys() {
                    init.insert(r, Track::Entry(r, 0));
                }
                reg_in[0] = Some(init);
                val_in[0] = Some(HashMap::new());
            } else if let Some(pc) = entry_pc && !backedge[0] && !poisoned_indirect_call
                && let Some(init) = forwarded.get(&pc)
            {
                reg_in[0] = Some(init.clone());
                val_in[0] = Some(HashMap::new());
            }
            let reach = cfg_reachable(f);
            for block_idx in 0..n {
                if !reach[block_idx] {
                    continue;
                }
                let b = &f.blocks[block_idx];
                if backedge[block_idx] || reg_in[block_idx].is_none() {
                    if let ast::Term::Call { target, .. } = &b.term {
                        match target {
                            Operand::Imm(bits) if bits.width().bits() <= 64 && !poisoned_indirect_call => {
                                let callee_pc = bits.low_u64();
                                if let Some(&callee_idx) = pc_to_idx.get(&callee_pc) && !reached[callee_idx] {
                                    reached[callee_idx] = true;
                                    changed = true;
                                }
                                match forwarded.get_mut(&callee_pc) {
                                    Some(prev) if !prev.is_empty() => {
                                        prev.clear();
                                        changed = true;
                                    }
                                    None => {
                                        forwarded.insert(callee_pc, BTreeMap::new());
                                        changed = true;
                                    }
                                    _ => {}
                                }
                            }
                            Operand::Value(_) | Operand::Imm(_) => {
                                if !poisoned_indirect_call {
                                    poisoned_indirect_call = true;
                                    forwarded.clear();
                                    changed = true;
                                }
                            }
                        }
                    }
                    for edge in b.term.edges() {
                        let target = edge.block.0 as usize;
                        if target <= block_idx || backedge[target] {
                            continue;
                        }
                        match &mut reg_in[target] {
                            None => { reg_in[target] = Some(BTreeMap::new()); changed = true; }
                            Some(existing) if !existing.is_empty() => { existing.clear(); changed = true; }
                            _ => {}
                        }
                        match &mut val_in[target] {
                            None => { val_in[target] = Some(HashMap::new()); changed = true; }
                            Some(existing) if !existing.is_empty() => { existing.clear(); changed = true; }
                            _ => {}
                        }
                    }
                    continue;
                }
                let mut regs = reg_in[block_idx].clone().unwrap_or_default();
                let mut vals = val_in[block_idx].clone().unwrap_or_default();
                for inst in &b.insts {
                    match &inst.op {
                        Op::WriteReg(r, _) => {
                            let next = match inst.args.first() {
                                Some(Operand::Imm(bits)) if bits.width().bits() <= 64 => {
                                    Some(Track::Const(bits.low_u64(), bits.width()))
                                }
                                Some(Operand::Value(id)) => vals.get(id).copied(),
                                _ => None,
                            };
                            match next {
                                Some(t) => { regs.insert(*r, t); }
                                None => { regs.remove(r); }
                            }
                        }
                        Op::ReadReg(r, _) => {
                            if let [res] = inst.results.as_slice()
                                && let Some(&t) = regs.get(r)
                            {
                                vals.insert(res.id, t);
                            }
                        }
                        Op::Const(bits) if bits.width().bits() <= 64 => {
                            if let [res] = inst.results.as_slice() {
                                vals.insert(res.id, Track::Const(bits.low_u64(), bits.width()));
                            }
                        }
                        Op::Binary(op @ (Binary::Add | Binary::Sub)) => {
                            if let [res] = inst.results.as_slice()
                                && let [lhs, rhs] = inst.args.as_slice()
                            {
                                let rhs_const = match rhs {
                                    Operand::Imm(bits) if matches!(bits.width(), ast::Width::B32 | ast::Width::B64) => {
                                        Some(if bits.width() == ast::Width::B32 {
                                            i64::from(bits.low_u64() as i32)
                                        } else {
                                            bits.low_u64() as i64
                                        })
                                    }
                                    Operand::Value(id) => match vals.get(id) {
                                        Some(Track::Const(k, w)) if matches!(*w, ast::Width::B32 | ast::Width::B64) => {
                                            Some(if *w == ast::Width::B32 {
                                                i64::from(*k as i32)
                                            } else {
                                                *k as i64
                                            })
                                        }
                                        Some(Track::Const(k, _)) => Some(*k as i64),
                                        _ => None,
                                    },
                                    _ => None,
                                };
                                let lhs_track = match lhs {
                                    Operand::Value(id) => vals.get(id).copied(),
                                    Operand::Imm(bits) if bits.width().bits() <= 64 => {
                                        Some(Track::Const(bits.low_u64(), bits.width()))
                                    }
                                    _ => None,
                                };
                                if let (Some(lt), Some(delta)) = (lhs_track, rhs_const) {
                                    let derived = match lt {
                                        Track::Entry(r, old) => {
                                            let next = if *op == Binary::Add { old.checked_add(delta) } else { old.checked_sub(delta) };
                                            next.map(|d| Track::Entry(r, d))
                                        }
                                        Track::Const(base, w) => {
                                            let next = if *op == Binary::Add {
                                                base.wrapping_add(delta as u64)
                                            } else {
                                                base.wrapping_sub(delta as u64)
                                            };
                                            let masked = ir_core::ast::Bits::from_u64(w, next).low_u64();
                                            Some(Track::Const(masked, w))
                                        }
                                    };
                                    if let Some(t) = derived {
                                        vals.insert(res.id, t);
                                    }
                                }
                            }
                        }
                        Op::ReadMem(_) | Op::WriteMem(_) | Op::Observe(_) | Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
                        | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_)
                        | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_)
                        | Op::ReadInput(..) | Op::Havoc(_) | Op::Trap(_) | Op::Barrier(_)
                        | Op::DeviceRead(..) | Op::DeviceWrite(..) => {}
                    }
                }
                if let ast::Term::Call { target, .. } = &b.term {
                    match target {
                        Operand::Imm(bits) if bits.width().bits() <= 64 && !poisoned_indirect_call => {
                            let callee_pc = bits.low_u64();
                            if let Some(&callee_idx) = pc_to_idx.get(&callee_pc) && !reached[callee_idx] {
                                reached[callee_idx] = true;
                                changed = true;
                            }
                            match forwarded.get_mut(&callee_pc) {
                                Some(prev) => {
                                    let before = prev.len();
                                    prev.retain(|k, v| regs.get(k) == Some(v));
                                    changed |= prev.len() != before;
                                }
                                None => {
                                    forwarded.insert(callee_pc, regs.clone());
                                    changed = true;
                                }
                            }
                        }
                        Operand::Value(_) | Operand::Imm(_) => {
                            if !poisoned_indirect_call {
                                poisoned_indirect_call = true;
                                forwarded.clear();
                                changed = true;
                            }
                        }
                    }
                }
                let empty = BTreeMap::new();
                let empty_vals = HashMap::new();
                let out_regs = if matches!(b.term, ast::Term::Call { .. }) { &empty } else { &regs };
                let out_vals = if matches!(b.term, ast::Term::Call { .. }) { &empty_vals } else { &vals };
                for edge in b.term.edges() {
                    let target = edge.block.0 as usize;
                    if target <= block_idx || backedge[target] {
                        continue;
                    }
                    match &mut reg_in[target] {
                        None => reg_in[target] = Some(out_regs.clone()),
                        Some(existing) => existing.retain(|k, v| out_regs.get(k) == Some(v)),
                    }
                    match &mut val_in[target] {
                        None => val_in[target] = Some(out_vals.clone()),
                        Some(existing) => existing.retain(|k, v| out_vals.get(k) == Some(v)),
                    }
                }
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }
    if !converged {
        poisoned_indirect_call = true;
        forwarded.clear();
    }
    // Phase 2: emit proposed footprint bounds using the converged forwarded facts.
    for &(entry_pc, f) in &funcs {
        let emit = true;
        {
        let is_root = entry_pc.is_none();
        let n = f.blocks.len();
        let mut backedge = vec![false; n];
        for (i, b) in f.blocks.iter().enumerate() {
            for edge in b.term.edges() {
                let target = edge.block.0 as usize;
                if target <= i {
                    backedge[target] = true;
                }
            }
        }
        let mut reg_in: Vec<Option<BTreeMap<RegId, Track>>> = vec![None; n];
        let mut val_in: Vec<Option<HashMap<ValueId, Track>>> = vec![None; n];
        if is_root && !backedge[0] {
            let mut init = BTreeMap::new();
            for &r in c.registers.keys() {
                init.insert(r, Track::Entry(r, 0));
            }
            reg_in[0] = Some(init);
            val_in[0] = Some(HashMap::new());
        } else if let Some(pc) = entry_pc && !backedge[0] && !poisoned_indirect_call
            && let Some(init) = forwarded.get(&pc)
        {
            reg_in[0] = Some(init.clone());
            val_in[0] = Some(HashMap::new());
        }
        for block_idx in 0..n {
            let b = &f.blocks[block_idx];
            let mut regs = if !backedge[block_idx] && let Some(incoming) = &reg_in[block_idx] {
                incoming.clone()
            } else {
                BTreeMap::new()
            };
            let mut vals = if !backedge[block_idx] && let Some(incoming) = &val_in[block_idx] {
                incoming.clone()
            } else {
                HashMap::new()
            };
            for inst in &b.insts {
                match &inst.op {
                    Op::WriteReg(r, _) => {
                        let next = match inst.args.first() {
                            Some(Operand::Imm(bits)) if bits.width().bits() <= 64 => {
                                Some(Track::Const(bits.low_u64(), bits.width()))
                            }
                            Some(Operand::Value(id)) => vals.get(id).copied(),
                            _ => None,
                        };
                        match next {
                            Some(t) => { regs.insert(*r, t); }
                            None => { regs.remove(r); }
                        }
                    }
                    Op::ReadReg(r, _) => {
                        if let [res] = inst.results.as_slice()
                            && let Some(&t) = regs.get(r)
                        {
                            vals.insert(res.id, t);
                        }
                    }
                    Op::Const(bits) if bits.width().bits() <= 64 => {
                        if let [res] = inst.results.as_slice() {
                            vals.insert(res.id, Track::Const(bits.low_u64(), bits.width()));
                        }
                    }
                    Op::Binary(op @ (Binary::Add | Binary::Sub)) => {
                        if let [res] = inst.results.as_slice()
                            && let [lhs, rhs] = inst.args.as_slice()
                        {
                            let rhs_const = match rhs {
                                Operand::Imm(bits) if matches!(bits.width(), ast::Width::B32 | ast::Width::B64) => {
                                    Some(if bits.width() == ast::Width::B32 {
                                        i64::from(bits.low_u64() as i32)
                                    } else {
                                        bits.low_u64() as i64
                                    })
                                }
                                Operand::Value(id) => match vals.get(id) {
                                    Some(Track::Const(k, w)) if matches!(*w, ast::Width::B32 | ast::Width::B64) => {
                                        Some(if *w == ast::Width::B32 {
                                            i64::from(*k as i32)
                                        } else {
                                            *k as i64
                                        })
                                    }
                                    Some(Track::Const(k, _)) => Some(*k as i64),
                                    _ => None,
                                },
                                _ => None,
                            };
                            let lhs_track = match lhs {
                                Operand::Value(id) => vals.get(id).copied(),
                                Operand::Imm(bits) if bits.width().bits() <= 64 => {
                                    Some(Track::Const(bits.low_u64(), bits.width()))
                                }
                                _ => None,
                            };
                            if let (Some(lt), Some(delta)) = (lhs_track, rhs_const) {
                                let derived = match lt {
                                    Track::Entry(r, old) => {
                                        let next = if *op == Binary::Add { old.checked_add(delta) } else { old.checked_sub(delta) };
                                        next.map(|d| Track::Entry(r, d))
                                    }
                                    Track::Const(base, w) => {
                                        let next = if *op == Binary::Add {
                                            base.wrapping_add(delta as u64)
                                        } else {
                                            base.wrapping_sub(delta as u64)
                                        };
                                        let masked = ir_core::ast::Bits::from_u64(w, next).low_u64();
                                        Some(Track::Const(masked, w))
                                    }
                                };
                                if let Some(t) = derived {
                                    vals.insert(res.id, t);
                                }
                            }
                        }
                    }
                    Op::ReadMem(access) | Op::WriteMem(access) if emit => {
                        let write = matches!(inst.op, Op::WriteMem(_));
                        let len = u64::from(access.width.bits() / 8);
                        let addr_track = match &inst.args[0] {
                            Operand::Value(id) => vals.get(id).copied(),
                            Operand::Imm(bits) if bits.width().bits() <= 64 => {
                                Some(Track::Const(bits.low_u64(), bits.width()))
                            }
                            _ => None,
                        };
                        match addr_track {
                            Some(Track::Entry(reg, off)) => {
                                if let Some(span) = relative_access(c, reg, off, len) {
                                    if write { bounds.writes.push(span); } else { bounds.reads.push(span); }
                                } else {
                                    dynamic[usize::from(write)] = true;
                                }
                            }
                            Some(Track::Const(val, w)) => {
                                let bits = ir_core::ast::Bits::from_u64(w, val);
                                let raw = crate::spec::cpu_address(c.address_rule(), &bits);
                                if let Ok(p) = c.binary_bus.physical(raw, *access)
                                    && let Ok(span) = ByteSpan::absolute(p, len)
                                {
                                    if write { bounds.writes.push(span); } else { bounds.reads.push(span); }
                                } else {
                                    dynamic[usize::from(write)] = true;
                                }
                            }
                            None => dynamic[usize::from(write)] = true,
                        }
                    }
                    Op::ReadMem(_) | Op::WriteMem(_) | Op::Observe(_) | Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
                    | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_)
                    | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_)
                    | Op::ReadInput(..) | Op::Havoc(_) | Op::Trap(_) | Op::Barrier(_)
                    | Op::DeviceRead(..) | Op::DeviceWrite(..) => {}
                }
            }
            let empty = BTreeMap::new();
            let empty_vals = HashMap::new();
            let out_regs = if matches!(b.term, ast::Term::Call { .. }) { &empty } else { &regs };
            let out_vals = if matches!(b.term, ast::Term::Call { .. }) { &empty_vals } else { &vals };
            for edge in b.term.edges() {
                let target = edge.block.0 as usize;
                // Only propagate forward to higher-indexed blocks without backedges.
                if target <= block_idx || backedge[target] {
                    continue;
                }
                match &mut reg_in[target] {
                    None => reg_in[target] = Some(out_regs.clone()),
                    Some(existing) => existing.retain(|k, v| out_regs.get(k) == Some(v)),
                }
                match &mut val_in[target] {
                    None => val_in[target] = Some(out_vals.clone()),
                    Some(existing) => existing.retain(|k, v| out_vals.get(k) == Some(v)),
                }
            }
        }
    }
    }
    for (write, spans) in [(false, &mut bounds.reads), (true, &mut bounds.writes)] {
        if dynamic[usize::from(write)] {
            bounds.permitted_union = true;
            spans.clear();
            for r in &c.regions {
                if matches!((write, r.kind), (true, RegionKind::ReadOnly) | (false, RegionKind::MmioWrite)) { continue; }
                let mut span = r.span;
                if matches!(span.base, Base::Absolute(_)) {
                    span = ByteSpan::absolute(c.resolve(&BTreeMap::new(), span)?, span.len.get())?;
                }
                if write && span.base == Base::EntrySp && c.binary_exit == BinaryExit::MachineReturn
                    && c.machine.as_ref().and_then(|p| p.stack_abi()).is_some() {
                    let start = i128::from(span.displacement);
                    let end = start + i128::from(span.len.get());
                    for (lo, hi) in [(start, end.min(0)), (start.max(8), end)] {
                        if lo < hi {
                            spans.push(ByteSpan { displacement: lo as i64, len: ((hi - lo) as u64).try_into().map_err(|_| "empty stack interval")?, ..span });
                        }
                    }
                } else { spans.push(span); }
            }
        }
        spans.sort_unstable();
        spans.dedup();
    }
    Ok(bounds)
}

pub(super) struct Frame {
    reads: Vec<(Term, u64)>,
    writes: Vec<(Term, u64)>,
    witness: Term,
    pub(super) after_cut: bool,
}

pub(super) fn contains(s: &mut Terms, spans: &[(Term, u64)], x: Term) -> Term {
    let mut in_set = s.ff();
    for &(base, len) in spans {
        let d = s.bvsub(x, base);
        let n = s.bv_u64(len, 64);
        let hit = s.bvult(d, n);
        in_set = s.or2(in_set, hit);
    }
    in_set
}

impl Engine<'_> {
    pub(super) fn prepare_frame(&mut self, binary: &Function, entry: &Entry) -> Result<(), String> {
        let bounds = producer_bounds(binary, self.contract)?;
        let mut freeze = |spans: Vec<ByteSpan>| spans.into_iter().map(|span| {
            let p = self.address(&entry.registers, span)?;
            Ok::<_, String>((self.coordinates.index(&mut self.s, p), span.len.get()))
        }).collect::<Result<Vec<_>, _>>();
        let reads = freeze(bounds.reads)?;
        let writes = freeze(bounds.writes)?;
        let witness = self.s.declare_bv("physical_frame_byte", 64);
        self.frame = Some(Frame { reads, writes, witness, after_cut: false });
        Ok(())
    }

    // Instantiate the universally preserved-byte relation at actual reads
    // as well. A single skolem witness alone does not constrain a different
    // address picked by the solver at a fresh cut.
    pub(super) fn cut_read(&mut self, ram: Term, p: Term, n: usize, endian: Endian) -> Term {
        let s = &mut self.s;
        let initial = self.entry_ram.expect("entry RAM");
        let Some(frame) = self.frame.as_ref().filter(|f| f.after_cut && ram != initial) else {
            return read_bytes(s, ram, p, n, endian);
        };
        let mut result = None;
        for i in 0..n {
            let index = if endian == Endian::Little { n - i - 1 } else { i };
            let x = add(s, p, index as u64);
            let mutable = contains(s, &frame.writes, x);
            let now = s.select(ram, x);
            let before = s.select(initial, x);
            let b = s.ite(mutable, now, before);
            result = Some(match result { Some(hi) => s.concat(hi, b), None => b });
        }
        result.expect("nonempty read")
    }

    pub(super) fn covers(&mut self, p: Term, n: usize, write: bool) -> Term {
        let s = &mut self.s;
        let Some(frame) = &self.frame else { return s.tt() };
        let spans = if write { &frame.writes } else { &frame.reads };
        let mut covered = s.tt();
        for i in 0..n {
            let x = add(s, p, i as u64);
            let hit = contains(s, spans, x);
            covered = s.and2(covered, hit);
        }
        covered
    }

    /// The very same arbitrary x and frozen W are used at every segment
    /// boundary. The slot is additionally carried as a whole token so that
    /// reads of it (not just the witness byte) remain precise after a cut.
    pub(super) fn frame_holds(&mut self, entry: &Entry, ram: Term) -> Term {
        let s = &mut self.s;
        let Some(frame) = &self.frame else { return s.tt() };
        if ram == entry.memory { return s.tt(); }
        let written = contains(s, &frame.writes, frame.witness);
        let before = s.select(entry.memory, frame.witness);
        let after = s.select(ram, frame.witness);
        let same = s.eq(before, after);
        let mut valid = s.or2(written, same);
        if let (Some(&sp), Some(raw)) = (self.protected.first(), entry.token) {
            let index = self.coordinates.index(s, sp);
            let slot = read_bytes(s, ram, index, 8, Endian::Little);
            let intact = s.eq(raw, slot);
            valid = s.and2(valid, intact);
        }
        valid
    }

    pub(super) fn capture_return(&mut self, regs: &Registers, ram: Term, domain: &mut Term) -> Result<Option<Term>, String> {
        if self.contract.binary_exit != BinaryExit::MachineReturn { return Ok(None); }
        let p = self.contract.machine.as_ref().ok_or("missing live machine program")?;
        let body = p.machine_body().ok_or("missing machine provenance")?;
        let boundary = p.boundary().ok_or("missing machine return boundary")?;
        let sp = *regs.get(&body.sp).ok_or("missing machine SP")?;
        let s = &mut self.s;
        let width = s.width(sp);
        let modulus = s.bv_u64(u64::from(body.stack.modulus), width);
        let residue = s.bvurem(sp, modulus);
        let aligned = equals_u64(s, residue, u64::from(body.stack.residue));
        *domain = s.and2(*domain, aligned);
        let raw = match boundary.storage() {
            ReturnStorage::Stack { adjust: 8, .. } => {
                let room = crate::receipt::stack_range_valid(s, sp, body.home.into());
                let index = self.coordinates.index(s, sp);
                let raw = read_bytes(s, ram, index, 8, Endian::Little);
                let canonical = represented(s, raw, AddressRule::X86Canonical48);
                let mapped = self.stack_mapped(sp, 8 + u32::from(body.home))?;
                *domain = self.s.and(&[*domain, room, canonical, mapped]);
                self.protected.push(sp);
                raw
            }
            ReturnStorage::Stack { .. } => return Err("unsupported machine return slot".into()),
            ReturnStorage::Link { reg } => {
                let raw = *regs.get(&reg).ok_or("missing machine link register")?;
                if matches!(boundary.rule(), TokenRule::Exact { .. }) {
                    let sp_ok = represented(s, sp, AddressRule::MipsSignExtended32);
                    // JR consumes all 64 bits, unlike an O32 data pointer.
                    let aligned = s.aligned(raw, 4);
                    *domain = s.and(&[*domain, sp_ok, aligned]);
                }
                raw
            }
        };
        Ok(Some(raw))
    }

    pub(super) fn machine_return(&mut self, entry: &Entry, state: &State, block: BlockId,
        context: &Operand, target: &Operand) -> Result<Term, String> {
        let p = self.contract.machine.as_ref().ok_or("missing machine program")?;
        let body = p.machine_body().ok_or("missing machine provenance")?;
        let boundary = p.boundary().ok_or("missing return boundary")?;
        let s = &mut self.s;
        let Some(actual) = crate::receipt::return_operand(p, block) else { return Ok(s.ff()); };
        let raw = entry.token.ok_or("missing captured token")?;
        let consumed = state.operand(s, actual);
        let pc = state.operand(s, target);
        let mode = state.operand(s, context);
        if s.width(consumed) != s.width(raw) || s.width(pc) != s.width(raw) { return Ok(s.ff()); }
        let mut valid = s.eq(raw, consumed);
        let sp = entry.registers[&body.sp];
        let after = *state.registers.get(&body.sp).ok_or("undefined return SP")?;
        let next = match boundary.storage() {
            ReturnStorage::Stack { adjust, .. } => {
                let index = self.coordinates.index(s, sp);
                let slot = read_bytes(s, state.memory, index, 8, Endian::Little);
                let intact = s.eq(slot, raw);
                valid = s.and2(valid, intact);
                add(s, sp, adjust.into())
            }
            ReturnStorage::Link { .. } => sp,
        };
        let restored = s.eq(next, after);
        let matching = match boundary.rule() {
            TokenRule::Exact { context } => {
                let context_ok = equals_u64(s, mode, context.0.into());
                let pc_ok = s.eq(pc, raw);
                s.and2(context_ok, pc_ok)
            }
            TokenRule::Interwork { arm, thumb, tag_bit, arm_mask, thumb_mask } => {
                let tag = s.extract(raw, tag_bit.into(), tag_bit.into());
                let thumb_mode = equals_u64(s, tag, 1);
                let mut matches = |ctx: ast::ContextId, mask| {
                    let mask = s.bv_u64(mask, 32);
                    let addr = s.bvand(raw, mask);
                    let pc_ok = s.eq(pc, addr);
                    let mode_ok = equals_u64(s, mode, ctx.0.into());
                    s.and2(pc_ok, mode_ok)
                };
                let a = matches(arm, arm_mask);
                let t = matches(thumb, thumb_mask);
                s.ite(thumb_mode, t, a)
            }
        };
        Ok(s.and(&[valid, restored, matching]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spec::{Byte, Region, WordInit};

    /// Phase 56.6 regression: forward Const + EntryReg propagation in `producer_bounds`
    /// matches multi-block L0 patterns like MIPS `lui` in bb1 + `sb` in bb2 while
    /// keeping loop-header blocks conservative.
    #[test]
    fn producer_bounds_propagates_constants_across_acyclic_blocks_only() -> Result<(), String> {
        let f = ir_core::text::parse(
            "fn @lui_sb() -> () {
                bb0: jump bb1
                bb1: write_reg[1,bv64] 0xffffffff80340000:bv64
                     jump bb2
                bb2: %b:bv64 = read_reg[1,bv64]
                     %a:bv64 = add %b, 0xffffffffffffc5a0:bv64
                     write_mem[bv8,be,align=1] %a, 9:bv8
                     ret
            }",
        )?;
        let c = Contract {
            regions: vec![Region::absolute(0xffffffff8033c5a0, vec![Byte::ANY], RegionKind::Ram)?],
            ..Default::default()
        };
        let bounds = producer_bounds(&f, &c)?;
        assert!(!bounds.permitted_union, "acyclic lui+sb must stay precise");
        assert_eq!(bounds.writes, vec![ByteSpan::absolute(0xffffffff8033c5a0, 1)?]);

        let looped = ir_core::text::parse(
            "fn @loop_store() -> () {
                bb0: jump bb1
                bb1: %p:bv64 = read_reg[0,bv64]
                     write_mem[bv8,le,align=1] %p, 1:bv8
                     %n:bv64 = add %p, 1:bv64
                     write_reg[0,bv64] %n
                     jump bb1
            }",
        )?;
        let lc = Contract {
            registers: [(RegId(0), WordInit::Fixed(ir_core::ast::Bits::from_u64(ast::Width::B64, 16)))].into(),
            regions: vec![Region {
                span: ByteSpan {
                    base: Base::EntryReg(RegId(0)),
                    displacement: 0,
                    len: std::num::NonZeroU64::new(2).expect("len"),
                },
                bytes: vec![Byte::ANY; 2],
                kind: RegionKind::Ram,
            }],
            ..Default::default()
        };
        let lbounds = producer_bounds(&looped, &lc)?;
        assert!(lbounds.permitted_union, "backedge-targeted block must stay conservative");
        Ok(())
    }

    #[test]
    fn producer_bounds_merges_unknown_across_call_continuation() -> Result<(), String> {
        let f = ir_core::text::parse(
            "fn @diamond_call(%cond:bv1) -> () {
                bb0: write_reg[0,bv64] 0x1000:bv64
                     br_if %cond, bb1, bb2
                bb1: call 0:bv32, 0x2000:bv64, bb3
                bb2: jump bb3
                bb3: %p:bv64 = read_reg[0,bv64]
                     write_mem[bv8,le,align=1] %p, 1:bv8
                     ret
            }",
        )?;
        let c = Contract {
            regions: vec![
                Region::absolute(0x1000, vec![Byte::ANY], RegionKind::Ram)?,
                Region::absolute(0x2000, vec![Byte::ANY], RegionKind::Ram)?,
            ],
            ..Default::default()
        };
        let bounds = producer_bounds(&f, &c)?;
        assert!(bounds.permitted_union, "call edge must poison bypass constant at join");
        assert!(bounds.writes.iter().any(|s| s.base == Base::Absolute(0x2000)));
        Ok(())
    }

    #[test]
    fn producer_bounds_wraps_constants_at_ir_width() -> Result<(), String> {
        let f = ir_core::text::parse(
            "fn @wrap32() -> () {
                bb0: write_reg[0,bv32] 0xffffffff:bv32
                     jump bb1
                bb1: %b:bv32 = read_reg[0,bv32]
                     %a:bv32 = add %b, 1:bv32
                     write_mem[bv8,le,align=1] %a, 7:bv8
                     ret
            }",
        )?;
        let c = Contract {
            regions: vec![Region::absolute(0, vec![Byte::ANY], RegionKind::Ram)?],
            ..Default::default()
        };
        let bounds = producer_bounds(&f, &c)?;
        assert!(!bounds.permitted_union, "bv32 0xffffffff + 1 must wrap to 0");
        assert_eq!(bounds.writes, vec![ByteSpan::absolute(0, 1)?]);
        Ok(())
    }

    #[test]
    fn producer_bounds_gba_multibyte_aligned_down_interval() -> Result<(), String> {
        let f = ir_core::text::parse(
            "fn @gba_halfword() -> () {
                bb0: %p:bv32 = read_reg[0,bv32]
                     %a:bv32 = add %p, 2:bv32
                     write_mem[bv16,le,align=1] %a, 7:bv16
                     ret
            }",
        )?;
        let c = Contract {
            binary_bus: Bus::Gba,
            registers: [(RegId(0), WordInit::Full(ast::Width::B32))].into(),
            regions: vec![Region {
                span: ByteSpan {
                    base: Base::EntryReg(RegId(0)),
                    displacement: 0,
                    len: std::num::NonZeroU64::new(8).expect("len"),
                },
                bytes: vec![Byte::ANY; 8],
                kind: RegionKind::Ram,
            }],
            ..Default::default()
        };
        let bounds = producer_bounds(&f, &c)?;
        assert!(!bounds.permitted_union, "in-region GBA halfword should stay precise");
        assert_eq!(
            bounds.writes,
            vec![ByteSpan {
                base: Base::EntryReg(RegId(0)),
                displacement: 1,
                len: std::num::NonZeroU64::new(3).expect("len"),
            }]
        );
        // Unaligned access at displacement 0 may align down into byte -1 -> must bail out.
        let edge = ir_core::text::parse(
            "fn @gba_edge() -> () {
                bb0: %p:bv32 = read_reg[0,bv32]
                     write_mem[bv32,le,align=1] %p, 7:bv32
                     ret
            }",
        )?;
        let edge_bounds = producer_bounds(&edge, &c)?;
        assert!(edge_bounds.permitted_union, "displacement 0 len 4 could align below region start");
        Ok(())
    }

    #[test]
    fn producer_bounds_propagates_ssa_values_across_guard_blocks() -> Result<(), String> {
        let f = ir_core::text::parse(
            "fn @guarded_ret() -> () {
                bb0:
                    %sp: bv64 = read_reg[4, bv64]
                    %ok: bv1 = eq %sp, %sp
                    br_if %ok, bb2, bb1
                bb1:
                    trap[3]
                    trap_exit[3]
                bb2:
                    %ret: bv64 = read_mem[bv64, le, align=1] %sp
                    ret
            }",
        )?;
        let c = Contract {
            registers: [(RegId(4), WordInit::Full(ast::Width::B64))].into(),
            regions: vec![Region {
                span: ByteSpan {
                    base: Base::EntryReg(RegId(4)),
                    displacement: 0,
                    len: 8.try_into().map_err(|_| "len")?,
                },
                bytes: vec![Byte::ANY; 8],
                kind: RegionKind::Ram,
            }],
            ..Default::default()
        };
        let bounds = producer_bounds(&f, &c)?;
        assert!(!bounds.permitted_union, "entry-SP SSA value crossing canonical guard must stay precise");
        assert_eq!(bounds.reads.len(), 1);
        assert_eq!(bounds.reads[0].base, Base::EntryReg(RegId(4)));
        assert_eq!(bounds.reads[0].displacement, 0);
        assert_eq!(bounds.reads[0].len.get(), 8);
        Ok(())
    }

    #[test]
    fn producer_bounds_meets_skipped_backedge_predecessor_before_forwarding() -> Result<(), String> {
        let root = ir_core::text::parse(
            "fn @root() -> () {
                bb0:
                    %sel: bv1 = read_reg[1, bv1]
                    br_if %sel, bb1, bb5
                bb1:
                    write_reg[0, bv64] 0x1000:bv64
                    jump bb3
                bb2:
                    write_reg[0, bv64] 0x2000:bv64
                    jump bb3
                bb3:
                    %p: bv64 = read_reg[0, bv64]
                    write_reg[0, bv64] %p
                    call 0:bv32, 0x4000:bv64, bb4
                bb4:
                    ret
                bb5:
                    jump bb2
            }",
        )?;
        let callee = ir_core::text::parse(
            "fn @callee() -> () {
                bb0:
                    %p: bv64 = read_reg[0, bv64]
                    %v: bv8 = read_mem[bv8, le, align=1] %p
                    write_reg[0, bv64] 0:bv64
                    ret
            }",
        )?;
        let callee_prog = crate::receipt::Program::supplied(
            Address { context: ast::ContextId(0), pc: 0x4000 },
            crate::receipt::MachineKind::X86SysVElf64,
            &arch_common::abi::SYSV,
            callee,
        )?;
        let root_prog = crate::receipt::Program::supplied(
            Address { context: ast::ContextId(0), pc: 0x1000 },
            crate::receipt::MachineKind::X86SysVElf64,
            &arch_common::abi::SYSV,
            root.clone(),
        )?;
        let r1 = crate::receipt::Request::verification(
            callee_prog,
            ir_core::text::parse("fn @s() -> bv64 { entry: ret 0:bv64 }")?,
            Contract {
                registers: [(
                    RegId(0),
                    WordInit::Range {
                        lo: ir_core::ast::Bits::from_u64(ast::Width::B64, 0x1000),
                        hi: ir_core::ast::Bits::from_u64(ast::Width::B64, 0x2000),
                    },
                )].into(),
                regions: vec![
                    Region::absolute(0x1000, vec![Byte::ANY; 0x1001], RegionKind::Ram)?,
                ],
                outputs: vec![(crate::spec::Output::Register(RegId(0)), crate::spec::Output::Return(0))],
                symbolic_undefined_flags: true,
                ..Default::default()
            },
            crate::receipt::ExactMethod::ExactSmtUnsat,
        ).map_err(|e| format!("{e:?}"))?;
        let mut dir = std::env::temp_dir();
        dir.push(format!("r58-prod-meet-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        crate::receipt::publish(&dir, std::slice::from_ref(&r1)).map_err(|e| format!("{e:?}"))?;
        let plan = crate::receipt::session(&dir, |_| Ok(r1.program.clone())).map_err(|e| format!("{e:?}"))?;
        let mut c = Contract {
            registers: [
                (RegId(0), WordInit::Full(ast::Width::B64)),
                (RegId(1), WordInit::Full(ast::Width::B1)),
            ].into(),
            regions: vec![
                Region::absolute(0x1000, vec![Byte::ANY], RegionKind::Ram)?,
                Region::absolute(0x2000, vec![Byte::ANY], RegionKind::Ram)?,
            ],
            symbolic_undefined_flags: true,
            ..Default::default()
        };
        c.calls = Some(std::sync::Arc::new(plan.calls(&root_prog, &c).map_err(|e| format!("{e:?}"))?));
        let bounds = producer_bounds(&root, &c)?;
        let _ = std::fs::remove_dir_all(&dir);
        assert!(bounds.permitted_union, "skipped bb2 (0x2000) must poison bb1 (0x1000) before forwarding to callee");
        Ok(())
    }
}
