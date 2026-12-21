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
    if c.binary_bus == Bus::Gba && len != 1 { return None; }
    let stack = c.machine.as_ref().and_then(|p| p.machine_body()).map(|b| b.sp);
    for r in &c.regions {
        let same = r.span.base == Base::EntryReg(reg) || (r.span.base == Base::EntrySp && stack == Some(reg));
        let delta = i128::from(displacement) - i128::from(r.span.displacement);
        if same && delta >= 0 && delta + i128::from(len) <= i128::from(r.span.len.get()) {
            return Some(ByteSpan { base: r.span.base, displacement, len: len.try_into().ok()? });
        }
    }
    None
}

/// Resolve direct accesses exactly. For computed addresses use the mapped
/// windows of the relevant class. Absence of stores proves an empty write
/// footprint even when the caller provides writable memory.
pub(crate) fn producer_bounds(binary: &Function, c: &Contract) -> Result<Bounds, String> {
    let mut bounds = Bounds::default();
    let mut dynamic = [false; 2];
    let children = c.calls.iter().flat_map(|plan| plan.bodies.programs().iter()
        .filter(|(at, _)| **at != plan.root()).map(|(_, p)| p.original().function()));
    for f in std::iter::once(binary).chain(children) {
        let entry_once = std::ptr::eq(f, binary) && !f.blocks.iter()
            .flat_map(|b| b.term.edges()).any(|edge| edge.block == BlockId(0));
        let mut pointers = HashMap::new();
        let mut changed = std::collections::BTreeSet::new();
        for (index, inst) in f.blocks.iter().enumerate().flat_map(|(i,b)| b.insts.iter().map(move |inst| (i,inst))) {
            if index == 0 && entry_once {
                if let Op::WriteReg(r, _) = inst.op { changed.insert(r); }
                if let [value] = inst.results.as_slice() {
                    if let Op::ReadReg(r, _) = inst.op && !changed.contains(&r) {
                        pointers.insert(value.id, (r, 0i64));
                    } else if let Op::Binary(op @ (Binary::Add | Binary::Sub)) = inst.op
                        && let [Operand::Value(base), Operand::Imm(offset)] = inst.args.as_slice()
                        && let Some(&(r, old)) = pointers.get(base)
                        && matches!(offset.width(), ast::Width::B32 | ast::Width::B64) {
                        let delta = if offset.width() == ast::Width::B32 { i64::from(offset.low_u64() as i32) } else { offset.low_u64() as i64 };
                        let next = if op == Binary::Add { old.checked_add(delta) } else { old.checked_sub(delta) };
                        if let Some(displacement) = next { pointers.insert(value.id, (r, displacement)); }
                    }
                }
            }
            let (Op::ReadMem(access) | Op::WriteMem(access)) = inst.op else { continue };
            let write = matches!(inst.op, Op::WriteMem(_));
            if let Operand::Value(id) = &inst.args[0] && let Some(&(reg, off)) = pointers.get(id)
                && let Some(span) = relative_access(c, reg, off, u64::from(access.width.bits() / 8)) {
                if write { bounds.writes.push(span); } else { bounds.reads.push(span); }
                continue;
            }
            if let Operand::Imm(bits) = &inst.args[0]
                && let Ok(p) = c.binary_bus.physical(crate::spec::cpu_address(c.address_rule(), bits), access)
                && let Ok(span) = ByteSpan::absolute(p, u64::from(access.width.bits() / 8))
            {
                if write { bounds.writes.push(span); } else { bounds.reads.push(span); }
                continue;
            }
            dynamic[usize::from(write)] = true;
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
