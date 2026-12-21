//! The frame is a trace judgment plus an independent extensional check. Never
//! infer no-write, no-capture or generation stability from equal final arrays.
use super::*;
use crate::word;
use ir_core::ast::{Op, Operand, Term as ExitTerm};
use sat_smt::{Term, Terms};
use transition::{
    Engine, Outcome, State, Stop, low,
    memory::{add, fits, inside, read},
};

mod preservation;
pub use preservation::*;
pub use super::host::Preservation;

type Span = (Term, u64);
fn overlaps(s: &mut Terms, (a, n): Span, (b, m): Span) -> Term {
    let x = inside(s, a, b, m);
    let y = inside(s, b, a, n);
    s.or2(x, y)
}
fn member(s: &mut Terms, x: Term, bounds: &[Span]) -> Term {
    let mut result = s.ff();
    for &(b, n) in bounds {
        let hit = inside(s, x, b, n);
        result = s.or2(result, hit);
    }
    result
}

/// Static relative coordinates are mathematical integers, not guest words.
/// The half-open upper bound may be exactly 2^64.
pub fn checked_interval(
    base: i128,
    displacement: i128,
    len: u64,
    bits: u32,
) -> Result<std::ops::Range<i128>, Refusal> {
    let error = Refusal::MappingMismatch;
    if !(1..=64).contains(&bits) || len == 0 {
        return Err(error);
    }
    let lo = base.checked_add(displacement).ok_or(error.clone())?;
    let end = lo.checked_add(i128::from(len)).ok_or(error.clone())?;
    if lo < 0 || end > 1i128 << bits {
        return Err(error);
    }
    Ok(lo..end)
}

impl Engine<'_> {
    fn base(&mut self, entry: &State, base: Base) -> Result<Term, Refusal> {
        let b = self.plan.bodies;
        let reg = match base {
            Base::Absolute(a) => return Ok(self.s.bv_u64(a, 64)),
            Base::EntryReg(r) => r,
            Base::EntrySp => {
                b.programs[&b.entry]
                    .machine_body()
                    .ok_or(Refusal::AbiMismatch)?
                    .sp
            }
        };
        let v = *entry.regs.get(&reg).ok_or(Refusal::UnprovedGuard)?;
        if self.s.width(v) > 64 {
            return Err(Refusal::AbiMismatch);
        }
        Ok(low(&mut self.s, v, 64))
    }
    /// Modular ABI displacement followed by representation extension. Static
    /// footprint users additionally discharge `valid` at the entry snapshot.
    fn span(&mut self, entry: &State, span: ByteSpan) -> Result<(Span, Term), Refusal> {
        let b = self.plan.bodies;
        let root = &b.programs[&b.entry];
        let h = &b.observation.host;
        let a = self.base(entry, span.base)?;
        let s = &mut self.s;
        let n = span.len.get();
        let abi = match (root.machine_body(), root.machine()) {
            (Some(_), MachineKind::MipsO32N64) => AddressRule::MipsSignExtended32,
            (Some(_), MachineKind::GbaAapcs) => AddressRule::GbaPhysical,
            _ => h.address,
        };
        let word = matches!(
            abi,
            AddressRule::GbaPhysical | AddressRule::MipsSignExtended32
        );
        let bits = if word { 32 } else { 64 };
        let x = low(s, a, bits);
        let d = span.displacement;
        let v = add(s, x, d as u64);
        let p = if abi == AddressRule::MipsSignExtended32 {
            s.sext(v, 32)
        } else {
            low(s, v, 64)
        };
        let max = if word { u64::from(u32::MAX) } else { u64::MAX };
        let lower = d.unsigned_abs() * u64::from(d < 0);
        let upper = i128::from(max) - i128::from(d) - i128::from(n - 1);
        if lower > max || upper < 0 {
            return Ok(((p, n), s.ff()));
        }
        let lo = s.bv_u64(lower, bits);
        let hi = s.bv_u64(upper.min(i128::from(max)) as u64, bits);
        let (l, r) = (s.bvuge(x, lo), s.bvule(x, hi));
        let room = fits(s, p, n);
        let mut valid = s.and(&[l, r, room]);
        if word {
            let z = s.zext(x, 32);
            let zero = s.eq(z, a);
            let valid_base = if abi == AddressRule::MipsSignExtended32 {
                let sign = s.sext(x, 32);
                let signed = s.eq(sign, a);
                if matches!(span.base, Base::Absolute(_)) { s.or2(signed, zero) } else { signed }
            } else {
                zero
            };
            valid = s.and2(valid, valid_base);
        }
        if matches!(
            abi,
            AddressRule::MipsSignExtended32 | AddressRule::X86Canonical48
        ) {
            let bit = if abi == AddressRule::X86Canonical48 {
                47
            } else {
                31
            };
            let last = add(s, p, n - 1);
            let sign = s.extract(x, bit, bit);
            for v in [p, last] {
                let top = s.extract(v, 63, bit);
                let expected = s.sext(sign, 63 - bit);
                let same = s.eq(top, expected);
                valid = s.and2(valid, same);
            }
        }
        Ok(((p, n), valid))
    }
    fn bounds(&mut self, entry: &State, spans: &[ByteSpan]) -> Result<Vec<Span>, Refusal> {
        spans
            .iter()
            .map(|&span| {
                let (range, ok) = self.span(entry, span)?;
                self.require(entry.path, ok, Refusal::MappingMismatch)?;
                Ok(range)
            })
            .collect()
    }
    pub fn assumptions(&mut self, st: &State, p: &Precondition) -> Result<Term, Refusal> {
        let mut g = self.s.tt();
        for req in &p.conjuncts {
            let holds = match req {
                Requirement::Predicate(p) => self.predicate(st, None, p)?,
                Requirement::Aligned { base, alignment } if alignment.is_power_of_two() => {
                    let a = self.base(st, *base)?;
                    self.s.aligned(a, alignment.get())
                }
                Requirement::NonWrapping(span) => self.span(st, *span)?.1,
                Requirement::Mapped { range, write } => {
                    let ((a, n), ok) = self.span(st, *range)?;
                    let mapped = self.mapped(a, n, *write);
                    self.s.and2(ok, mapped)
                }
                Requirement::Disjoint(a, b) => {
                    let (a, va) = self.span(st, *a)?;
                    let (b, vb) = self.span(st, *b)?;
                    let hit = overlaps(&mut self.s, a, b);
                    let disjoint = self.s.not(hit);
                    self.s.and(&[va, vb, disjoint])
                }
                Requirement::StackCongruent | Requirement::ValidReturnToken => {
                    use arch_common::call::{ReturnStorage, TokenRule};
                    let b = self.plan.bodies;
                    let program = &b.programs[&b.entry];
                    let body = program.machine_body().ok_or(Refusal::AbiMismatch)?;
                    let sp = *st.regs.get(&body.sp).ok_or(Refusal::AbiMismatch)?;
                    if matches!(req, Requirement::StackCongruent) {
                        let width = self.s.width(sp);
                        let modulus = self.s.bv_u64(u64::from(body.stack.modulus), width);
                        let rem = self.s.bvurem(sp, modulus);
                        let ok = transition::eq64(&mut self.s, rem, body.stack.residue.into());
                        if program.machine() == MachineKind::MipsO32N64 {
                            let word = self.s.extract(sp, 31, 0);
                            let full = self.s.sext(word, 32);
                            let signed = self.s.eq(full, sp);
                            self.s.and2(ok, signed)
                        } else { ok }
                    } else {
                        let boundary = program.boundary().ok_or(Refusal::AbiMismatch)?;
                        match boundary.storage() {
                            ReturnStorage::Stack { adjust: 8, .. } => {
                                let valid = stack_range_valid(&mut self.s, sp, body.home.into());
                                let raw = read(&mut self.s, st.ram, sp, 8, ir_core::ast::Endian::Little);
                                let short = self.s.extract(raw, 47, 0);
                                let long = self.s.sext(short, 16);
                                let canonical = self.s.eq(raw, long);
                                self.s.and2(valid, canonical)
                            }
                            ReturnStorage::Stack { .. } => return Err(Refusal::AbiMismatch),
                            ReturnStorage::Link { reg } => {
                                let raw = *st.regs.get(&reg).ok_or(Refusal::AbiMismatch)?;
                                match boundary.rule() {
                                    TokenRule::Exact { .. } => self.s.aligned(raw, 4),
                                    TokenRule::Interwork { .. } => self.s.tt(),
                                }
                            }
                        }
                    }
                }
                Requirement::Immutable { range, content } => {
                    let ((a, n), ok) = self.span(st, *range)?;
                    self.spend(usize::try_from(n).map_err(|_| Refusal::Budget("immutable bytes"))?)?;
                    let Base::Absolute(start) = range.base else { return Err(Refusal::UnsupportedOperation); };
                    let start = start.checked_add_signed(range.displacement).ok_or(Refusal::MappingMismatch)?;
                    let (i, off) = self.map.locate(start, n as usize).ok_or(Refusal::MappingMismatch)?;
                    let r = &self.map.regions[i];
                    let bytes = &r.bytes[off..off+n as usize];
                    if r.kind != crate::spec::RegionKind::ReadOnly || bytes.iter().any(|b| b.free != 0)
                        || immutable_key(&bytes.iter().map(|b| b.value).collect::<Vec<_>>()) != *content {
                        return Err(Refusal::UnprovedGuard);
                    }
                    let same = transition::eq64(&mut self.s, a, start);
                    self.s.and2(ok, same)
                }
                Requirement::Aligned { .. } => return Err(Refusal::UnsupportedOperation),
            };
            g = self.s.and2(g, holds);
        }
        Ok(g)
    }
    pub(super) fn predicate(
        &mut self,
        entry: &State,
        post: Option<&State>,
        p: &Predicate,
    ) -> Result<Term, Refusal> {
        let state = |when| match when {
            Moment::Entry => Ok(entry),
            Moment::Exit => post.ok_or(Refusal::UnprovedGuard),
        };
        let mut args = Vec::new();
        for src in p.arguments() {
            args.push(match src {
                ValueSource::Register { when, reg } => {
                    *state(*when)?.regs.get(reg).ok_or(Refusal::UnprovedGuard)?
                }
                ValueSource::Constant(v) => word::constant(&mut self.s, v),
                ValueSource::Bytes {
                    when,
                    range,
                    endian,
                } => {
                    let ((a, n), valid) = self.span(entry, *range)?;
                    let mapped = self.mapped(a, n, false);
                    let ok = self.s.and2(valid, mapped);
                    self.require(entry.path, ok, Refusal::UnprovedGuard)?;
                    read(&mut self.s, state(*when)?.ram, a, n, *endian)
                }
                ValueSource::Parameter(_) => return Err(Refusal::UnsupportedOperation),
            });
        }
        let paths = self.run(
            self.plan.bodies.entry,
            p.body().function(),
            entry.clone(),
            BlockId(0),
            &args,
        )?;
        self.cover(entry, &paths)?;
        let mut yes = self.s.ff();
        for end in paths {
            let Stop::Return(vs) = end.stop else {
                return Err(Refusal::UnprovedGuard);
            };
            let flag = word::is_set(&mut self.s, vs[0]);
            let hit = self.s.and2(end.state.path, flag);
            yes = self.s.or2(yes, hit);
        }
        Ok(yes)
    }
    /// One fresh post-array per invocation, never per lookup. Bounded writes
    /// materialize select(U, address) even for bytes never previously read.
    pub fn may_write(&mut self, st: &mut State, w: &ByteFootprint) -> Result<(), Refusal> {
        if *w == ByteFootprint::Empty {
            return Ok(());
        }
        self.fresh += 1;
        let u = self
            .s
            .declare_array(&format!("unknown_ram_{}", self.fresh), 64, 8);
        let before = st.ram;
        if let ByteFootprint::Bounded(spans) = w {
            for (p, n) in self.bounds(st, spans)? {
                self.spend(usize::try_from(n).map_err(|_| Refusal::Budget("relation footprint"))?)?;
                for i in 0..n {
                    let at = add(&mut self.s, p, i);
                    let byte = self.s.select(u, at);
                    st.ram = self.s.store(st.ram, at, byte);
                }
            }
        } else {
            st.ram = u;
        }
        // A relation never gets permission to replace the host's immutable
        // overlay. Reinstall those bytes from the pre-call snapshot.
        for i in 0..self.map.regions.len() {
            if self.map.regions[i].kind != crate::spec::RegionKind::ReadOnly {
                continue;
            }
            let n = self.map.regions[i].bytes.len();
            self.spend(n)?;
            for j in 0..n {
                let p = self.s.bv_u64(self.map.regions[i].absolute_base()? + j as u64, 64);
                let old = self.s.select(before, p);
                st.ram = self.s.store(st.ram, p, old);
            }
        }
        Ok(())
    }
    fn stack_separation(
        &mut self,
        entry: &State,
        sp: RegId,
        n: u64,
        cells: &[ByteSpan],
    ) -> Result<(), Refusal> {
        let start = self.base(entry, Base::EntryReg(sp))?;
        let room = fits(&mut self.s, start, n);
        self.require(entry.path, room, Refusal::MappingMismatch)?;
        let mapped = self.mapped(start, n, true);
        self.require(entry.path, mapped, Refusal::MappingMismatch)?;
        for cell in self.bounds(entry, cells)? {
            let hit = overlaps(&mut self.s, (start, n), cell);
            let separated = self.s.not(hit);
            self.require(entry.path, separated, Refusal::Overlap)?;
        }
        Ok(())
    }
    fn frame(&mut self, entry: &State, ends: &[Outcome], w: &ByteFootprint) -> Result<(), Refusal> {
        let bounds = match w {
            ByteFootprint::All => return Ok(()),
            ByteFootprint::Empty => vec![],
            ByteFootprint::Bounded(v) => self.bounds(entry, v)?,
        };
        let x = self.s.declare_bv("arbitrary_frame_byte", 64);
        let in_frame = member(&mut self.s, x, &bounds);
        let outside = self.s.not(in_frame);
        let original = self.s.select(entry.ram, x);
        for end in ends {
            let st = &end.state;
            self.spend(bounds.len().saturating_mul(st.accesses.len()))?;
            for touch in st.accesses.iter().filter(|t| t.write) {
                let hit = member(&mut self.s, touch.at, &bounds);
                let g = self.s.and2(st.path, touch.committed);
                self.require(g, hit, Refusal::Overlap)?;
            }
            let after = self.s.select(st.ram, x);
            let equal = self.s.eq(original, after);
            let path = self.s.and2(st.path, outside);
            self.require(path, equal, Refusal::Overlap)?;
        }
        Ok(())
    }
}

impl Transition<'_> {
    /// Verify that the post-setup stack reservation is ordinary mapped RAM
    /// and is disjoint from each live cell. This is a prerequisite, *not* a
    /// substitute for the callee trace or generation proof.
    pub fn check_stack_separation(&self, protected: &[ByteSpan]) -> Result<(), Refusal> {
        let mut e = Engine::new(self)?;
        let st = e.entry()?;
        let p = &self.bodies.programs[&self.bodies.entry];
        let body = p.machine_body().ok_or(Refusal::AbiMismatch)?;
        let arch_common::call::ReturnStorage::Stack { sp, adjust, .. } = p.boundary().ok_or(Refusal::AbiMismatch)?.storage() else {
            return Err(Refusal::AbiMismatch);
        };
        e.stack_separation(&st, sp, u64::from(adjust) + u64::from(body.home), protected)
    }
    /// Includes temporary stores, nested original bodies, and fault prefixes.
    pub fn check_frame(&self, w: &ByteFootprint) -> Result<(), Refusal> {
        let mut e = Engine::new(self)?;
        let st = e.entry()?;
        let ends = e.original(&st)?;
        e.closed(&st, &ends)?;
        e.frame(&st, &ends, w)
    }
}
fn structural(p: &Program) -> Result<(), Refusal> {
    if p.machine_body().is_some() {
        return preservation::leaf(p);
    }
    // Deliberately restrictive first generation rule: no implicit publication
    // via branches, store operands, returned aliases, or changing register roots.
    for block in &p.original().function().blocks {
        match &block.term {
            ExitTerm::Return(v) if v.is_empty() => (),
            ExitTerm::Jump(_) => (),
            ExitTerm::Call { .. } | ExitTerm::IndirectJump { .. } => {
                return Err(Refusal::OpenControl);
            }
            ExitTerm::BranchIf { .. } | ExitTerm::Return(_) | ExitTerm::TrapExit(_) => {
                return Err(Refusal::Capture);
            }
        }
        for i in &block.insts {
            match i.op {
                Op::WriteMem(_) if i.args.iter().all(|v| matches!(v, Operand::Imm(_))) => (),
                Op::ReadReg(..) | Op::ReadMem(_) => (),
                Op::Barrier(_) | Op::DeviceWrite(..) | Op::DeviceRead(..) | Op::ReadInput(..) => {
                    return Err(Refusal::Retirement);
                }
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
                | Op::ByteSelect => (),
                Op::Fp(_) | Op::WriteReg(..) | Op::WriteMem(_) | Op::Havoc(_) | Op::Observe(_) | Op::Trap(_) => {
                    return Err(Refusal::Capture);
                }
            }
        }
    }
    Ok(())
}
impl Plan {
    fn closed_source(&self, at: Address) -> Result<&Checked<Executable, Closed>, Refusal> {
        let Some(Admission::Closed(c)) = self.receipt(at) else {
            return Err(Refusal::UnavailableProof);
        };
        if c.statement().claim().exits.termination != Termination::Total {
            return Err(Refusal::OpenControl);
        }
        Ok(c)
    }
    pub fn byte_frame(
        &self,
        at: Address,
        writes: ByteFootprint,
    ) -> Result<Checked<ByteFrame, Closed>, Refusal> {
        let c = self.closed_source(at)?;
        let old = c.statement();
        // A producer theorem already checked the frame and authentic closure
        // in the original miter, including every inductive segment. Projection
        // needs no loop-free re-execution and grants no capture/lifetime facts.
        let proved = &old.claim().effects;
        if matches!(proved.control, ControlEffect::Closed(_))
            && old.claim().exits.termination == Termination::Total
            && proved.writes == writes.clone().into()
        {
            let mut effects = proved.clone();
            effects.registers.entries.retain(|_, v| *v == RegisterEffect::Preserve);
            effects.validate(false)?;
            let stmt = Statement::frame(old.subject().clone(), old.domain().clone(),
                ByteFrame { effects, exits: old.claim().exits.clone() });
            return Ok(evidence::project(c, stmt, &[ObligationKind::Projection, ObligationKind::Frame,
                ObligationKind::Trace, ObligationKind::Control, ObligationKind::Exit]));
        }
        let b = self.originals(at)?;
        let transition = Transition::new(&b);
        let mut e = Engine::new(&transition)?;
        let entry = e.entry()?;
        let ends = e.original(&entry)?;
        e.closed(&entry, &ends)?;
        e.frame(&entry, &ends, &writes)?;
        let mut effects = old.claim().effects.clone();
        effects.writes = writes.into();
        effects.registers.entries.clear();
        for (&r, &v) in &entry.regs {
            let mut preserved = true;
            for end in &ends {
                let same = e.s.eq(v, end.state.regs[&r]);
                let diff = e.s.not(same);
                let bad = e.s.and2(end.state.path, diff);
                if e.feasible(bad)? {
                    preserved = false;
                    break;
                }
            }
            if preserved {
                effects
                    .registers
                    .entries
                    .insert(r, RegisterEffect::Preserve);
            }
        }
        // Enumerate the visited machine extent, not just its entry point.
        let mut visited = e.visited.clone();
        visited.insert(at);
        for addr in visited.clone() {
            if let Origin::Machine(m) = b.programs[&addr].origin() {
                for extent in &m.extents {
                    e.spend(extent.bytes.get() as usize)?;
                    for i in 0..extent.bytes.get() {
                        visited.insert(Address {
                            context: extent.start.context,
                            pc: extent
                                .start
                                .pc
                                .checked_add(i)
                                .ok_or(Refusal::MappingMismatch)?,
                        });
                    }
                }
            }
        }
        effects.control = ControlEffect::Closed(visited.into_iter().collect());
        let mut kinds = vec![
            ObligationKind::Projection,
            ObligationKind::Frame,
            ObligationKind::Trace,
            ObligationKind::Control,
        ];
        if structural(&b.programs[&at]).is_ok()
            && !b
                .domain
                .regions
                .iter()
                .any(|r| r.kind == wire::RegionKind::MmioWrite)
        {
            effects.escape = EscapeEffect::None;
            effects.lifetime = LifetimeEffect::PreservesGeneration;
            kinds.extend([ObligationKind::Capture, ObligationKind::Lifetime]);
        }
        effects.validate(false)?;
        let stmt = Statement::frame(
            old.subject().clone(),
            old.domain().clone(),
            ByteFrame {
                effects,
                exits: old.claim().exits.clone(),
            },
        );
        Ok(evidence::project(c, stmt, &kinds))
    }
    pub fn normal_returns(
        &self,
        at: Address,
        predicate: Predicate,
    ) -> Result<Checked<NormalReturns, Closed>, Refusal> {
        let c = self.closed_source(at)?;
        let old = c.statement();
        let b = self.originals(at)?;
        let t = Transition::new(&b);
        let mut e = Engine::new(&t)?;
        let st = e.entry()?;
        let ends = e.original(&st)?;
        e.closed(&st, &ends)?;
        for end in &ends {
            if matches!(end.stop, Stop::Return(_) | Stop::Indirect(..)) {
                let holds = e.predicate(&st, Some(&end.state), &predicate)?;
                e.require(end.state.path, holds, Refusal::UnavailableProof)?;
            }
        }
        let mut effects = old.claim().effects.clone();
        effects.registers.entries.clear();
        effects.validate(false)?;
        let stmt = Statement::relation(
            old.subject().clone(),
            old.domain().clone(),
            NormalReturns {
                predicate,
                effects,
                exits: old.claim().exits.clone(),
            },
        );
        Ok(evidence::project(
            c,
            stmt,
            &[
                ObligationKind::Projection,
                ObligationKind::Postcondition,
                ObligationKind::Exit,
            ],
        ))
    }
    /// Scope: live ordinary RAM in the admitted single-threaded contract. An
    /// application on only the true guard arm is insufficient for preservation.
    pub fn preserve(
        &self,
        caller: Address,
        block: BlockId,
        at: Address,
        frame: &Checked<ByteFrame, Closed>,
        protected: Box<[ByteSpan]>,
    ) -> Result<Preservation, Refusal> {
        let c = self.closed_source(at)?;
        if protected.is_empty()
            || frame.statement().subject().id() != c.statement().subject().id()
            || frame.evidence().dependencies().first().map(|d| d.proof) != Some(c.evidence().root())
        {
            return Err(Refusal::BodyMismatch);
        }
        let b = self.originals(caller)?;
        let inv = b.invocation(caller, block, at)?;
        let decision = Transition::new(&b).with_plan(self).check()?;
        let mut visits = decision
            .decisions()
            .iter()
            .filter(|d| d.invocation == inv.id())
            .peekable();
        if visits.peek().is_none()
            || !visits.all(|d| d.discharged && d.applied == Some(c.statement().id()))
        {
            return Err(Refusal::UnprovedGuard);
        }
        let effects = &frame.statement().claim().effects;
        if !matches!(effects.control, ControlEffect::Closed(_)) {
            return Err(Refusal::OpenControl);
        }
        if effects.escape != EscapeEffect::None {
            return Err(Refusal::Capture);
        }
        if effects.lifetime != LifetimeEffect::PreservesGeneration {
            return Err(Refusal::Retirement);
        }
        let child = self.originals(at)?;
        let t = Transition::new(&child);
        let mut e = Engine::new(&t)?;
        let entry = e.entry()?;
        let bounds = match &effects.writes {
            WriteEffect::Preserve => vec![],
            WriteEffect::MayWrite(ByteFootprint::Bounded(w)) => e.bounds(&entry, w)?,
            _ => return Err(Refusal::Overlap),
        };
        if let Some(arch_common::call::ReturnStorage::Stack { sp, adjust, .. }) =
            inv.boundary().return_boundary.map(|b| b.storage())
        {
            let home = child.programs[&at]
                .machine_body()
                .ok_or(Refusal::AbiMismatch)?
                .home;
            e.stack_separation(&entry, sp, u64::from(adjust) + u64::from(home), &protected)?;
        }
        for &span in &protected {
            if let Base::EntryReg(r) = span.base
                && effects.registers.effect(r) != RegisterEffect::Preserve
            {
                return Err(Refusal::Capture);
            }
            let (cell, ok) = e.span(&entry, span)?;
            e.require(entry.path, ok, Refusal::MappingMismatch)?;
            let mapped = e.mapped(cell.0, cell.1, true);
            e.require(entry.path, mapped, Refusal::MappingMismatch)?;
            for &w in &bounds {
                let hit = overlaps(&mut e.s, w, cell);
                let disjoint = e.s.not(hit);
                e.require(entry.path, disjoint, Refusal::Overlap)?;
            }
        }
        Ok(Preservation {
            invocation: inv.id(),
            frame: frame.statement().id(),
            basis: preservation_key(inv.id(), frame.evidence().root(), &protected),
            crossing: None,
            protected,
        })
    }
}
