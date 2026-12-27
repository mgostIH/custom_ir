//! Lower a checked invocation without executing or rewriting the guest. The
//! complement and every unresolved physical byte belong to the owning miter.
use super::*;
use crate::receipt::{Elimination, Moment, Requirement, ValueSource};
use crate::spec::{AddressRule, ByteSpan, WordInit};
use physical::{add, gba_window, inside};
use std::collections::BTreeSet;

type SiteId = (Address, BlockId);
#[derive(Default)]
pub(super) struct Planner {
    pub rejected: BTreeSet<SiteId>,
    speculative: BTreeSet<SiteId>,
    pub retry: bool,
}
impl Planner {
    // Never use a SAT model for a speculative omission as a guest witness.
    // Rebuild the arena, including all split queries, with those sites disabled.
    pub fn next(&mut self) -> Option<Self> {
        self.retry.then(|| Self { rejected: std::mem::take(&mut self.rejected), ..Self::default() })
    }
    pub fn reject(&mut self) {
        self.rejected.append(&mut self.speculative);
        self.retry = true;
    }
}

impl Summary {
    pub(super) fn observe_pending(&mut self, s: &mut Terms, state: &State, hit: Option<Term>) {
        if is_false(s, state.pending) { return; }
        let pending = s.and2(state.path, state.pending);
        let bad = if let Some(hit) = hit { s.and2(pending, hit) } else { pending };
        self.bad_plan = s.or2(self.bad_plan, bad);
    }
}

pub(super) struct Projection {
    path: Term,
    regs: Vec<(RegId, Term)>,
    ram: Term,
    pending: Term,
}
impl Projection {
    pub fn commit(self, s: &mut Terms, state: &mut State) {
        state.path = self.path;
        state.registers.extend(self.regs);
        state.memory = self.ram;
        state.pending = s.or2(state.pending, self.pending);
    }
}

impl Engine<'_> {
    // The parent's frozen map is never consulted for a child coordinate.
    // Only the backing physical RAM and its index translation are shared.
    fn child_span(&mut self, e: &Elimination<'_>, span: ByteSpan, guard: &mut Term) -> Result<Term, String> {
        let (p, valid) = self.resolve_span(e.contract(), e.entry.regs, span)?;
        *guard = self.s.and2(*guard, valid);
        Ok(p)
    }

    fn child_word(&mut self, e: &Elimination<'_>, word: MemoryWord, guard: &mut Term) -> Result<Term, String> {
        let p = self.child_span(e, word.span, guard)?;
        Ok(self.read(e.entry.ram, p, word.span.len.get() as usize, word.endian))
    }

    fn child_guard(&mut self, e: &Elimination<'_>) -> Result<Term, ExactError> {
        let c = e.contract();
        let mut guard = self.s.tt();
        for (reg, init) in &c.registers {
            if matches!(init, WordInit::Full(_)) { continue; }
            let v = e.entry.regs[reg];
            let s = &mut self.s;
            let ok = match init {
                WordInit::Full(_) => unreachable!("skipped above"),
                WordInit::Fixed(bits) => { let k = word::constant(s, bits); s.eq(v, k) }
                WordInit::Range { lo, hi } => {
                    let lo = word::constant(s, lo);
                    let hi = word::constant(s, hi);
                    let a = s.bvule(lo, v);
                    let b = s.bvule(v, hi);
                    s.and2(a, b)
                }
            };
            guard = s.and2(guard, ok);
        }
        for r in &c.regions {
            self.spend(r.bytes.len() + self.windows.len())?;
            let base = self.child_span(e, r.span, &mut guard)?;
            let n = r.span.len.get();
            let s = &mut self.s;
            if c.address_rule() == AddressRule::GbaPhysical {
                let last = add(s, base, n - 1);
                let ok = gba_window(s, base, last, r.kind);
                guard = s.and2(guard, ok);
            }
            // Containment in a single compatible parent window also preserves
            // the no-straddling rule for every successful child transfer.
            let mut mapped = s.ff();
            let index = self.coordinates.index(s, base);
            for (window, parent) in self.windows.iter().zip(&self.contract.regions) {
                if parent.kind != r.kind { continue; }
                if let Some(room) = parent.span.len.get().checked_sub(n) {
                    let hit = inside(s, index, window.index, room + 1);
                    mapped = s.or2(mapped, hit);
                }
            }
            guard = s.and2(guard, mapped);
            for (i, b) in r.bytes.iter().enumerate().filter(|(_, b)| b.free != 255) {
                let p = add(&mut self.s, base, i as u64);
                let byte = self.read(e.entry.ram, p, 1, Endian::Little);
                let mask = self.s.bv_u64(u64::from(!b.free), 8);
                let fixed = self.s.bvand(byte, mask);
                let ok = equals_u64(&mut self.s, fixed, u64::from(b.value));
                guard = self.s.and2(guard, ok);
            }
        }
        if let Some(pre) = &c.requires {
            for req in &pre.conjuncts {
                let Requirement::Predicate(p) = req else { return Err("unsupported child premise".into()) };
                let mut args = Vec::with_capacity(p.arguments().len());
                for arg in p.arguments() {
                    args.push(match arg {
                        ValueSource::Constant(bits) => word::constant(&mut self.s, bits),
                        ValueSource::Register { when: Moment::Entry, reg } => e.entry.regs[reg],
                        ValueSource::Bytes { when: Moment::Entry, range, endian } =>
                            self.child_word(e, MemoryWord { span: *range, endian: *endian }, &mut guard)?,
                        ValueSource::Register { when: Moment::Exit, .. } | ValueSource::Bytes { when: Moment::Exit, .. }
                        | ValueSource::Parameter(_) => return Err("unbound child premise".into()),
                    });
                }
                let bit = inductive::apply(&mut self.s, p.body().function(), &args)?[0];
                let ok = is_set(&mut self.s, bit);
                guard = self.s.and2(guard, ok);
            }
        }
        Ok(guard)
    }

    pub(super) fn project_call(&mut self, e: Elimination<'_>, id: SiteId, summary: &mut Summary)
        -> Result<Option<Projection>, ExactError> {
        let mut guard = self.child_guard(&e)?;
        let mut writes = Vec::new();
        for write in [false, true] {
            for &span in e.footprint(write) {
                let p = self.child_span(&e, span, &mut guard)?;
                let index = self.coordinates.index(&mut self.s, p);
                let n = span.len.get();
                self.spend((n as usize).saturating_mul(1 + self.windows.len() + self.protected.len()))?;
                let covered = self.covers(index, n as usize, write);
                guard = self.s.and2(guard, covered);
                if !write { continue; }
                writes.push((index, n));
                // ObservedRam may overlap ordinary RAM. A proof with a hidden
                // store cannot cover the host event at that prefix.
                let s = &mut self.s;
                let mut exclude = |base, len| {
                    let left = inside(s, index, base, len);
                    let right = inside(s, base, index, n);
                    let overlap = s.or2(left, right);
                    let safe = s.not(overlap);
                    guard = s.and2(guard, safe);
                };
                for (w, region) in self.windows.iter().zip(&self.contract.regions) {
                    if region.kind != RegionKind::Ram { exclude(w.index, region.span.len.get()); }
                }
                for &slot in &self.protected {
                    let at = self.coordinates.index(&mut self.s, slot);
                    let left = inside(&mut self.s, index, at, 8);
                    let right = inside(&mut self.s, at, index, n);
                    let overlap = self.s.or2(left, right);
                    let safe = self.s.not(overlap);
                    guard = self.s.and2(guard, safe);
                }
            }
        }
        if is_false(&self.s, guard) {
            self.applications.push(e.describe(id.0, id.1, crate::receipt::GuardStatus::Unsatisfiable, true));
            return Ok(None);
        }
        let mut args = Vec::with_capacity(e.contract().spec_args.len());
        for src in &e.contract().spec_args {
            args.push(match src {
                Source::Constant(bits) => word::constant(&mut self.s, bits),
                Source::Register(r) => e.entry.regs[r],
                Source::Memory(w) => self.child_word(&e, *w, &mut guard)?,
            });
        }
        let outputs = e.evaluate(&mut self.s, &args)?;
        let mut regs = Vec::new();
        let mut ram = e.entry.ram;
        let mut exact = Vec::new();
        for (out, value) in outputs {
            match out {
                Output::Register(r) => regs.push((r, value)),
                Output::Memory(word) => {
                    let p = self.child_span(&e, word.span, &mut guard)?;
                    let len = word.span.len.get();
                    self.spend((len as usize).saturating_mul(1 + writes.len() + exact.len()))?;
                    let start = self.coordinates.index(&mut self.s, p);
                    for &(prev, prev_len) in &exact {
                        let left = inside(&mut self.s, start, prev, prev_len);
                        let right = inside(&mut self.s, prev, start, len);
                        let overlap = self.s.or2(left, right);
                        if !is_false(&self.s, overlap) {
                            let safe = self.s.not(overlap);
                            guard = self.s.and2(guard, safe);
                        }
                    }
                    let s = &mut self.s;
                    exact.push((start, len));
                    for i in 0..len {
                        let x = add(s, start, i);
                        let in_frame = producer::contains(s, &writes, x);
                        if is_false(s, in_frame) { continue; }
                        let shift = byte_shift(word.endian, len as usize, i as usize);
                        let byte = s.extract(value, shift + 7, shift);
                        let next = s.store(ram, x, byte);
                        ram = s.ite(in_frame, next, ram);
                        self.telemetry.array_stores = self.telemetry.array_stores.saturating_add(1);
                        self.telemetry.physical_store_bytes = self.telemetry.physical_store_bytes.saturating_add(1);
                    }
                }
                Output::Return(_) => unreachable!("call has no SSA results"),
            }
        }
        let s = &mut self.s;
        let path = s.and2(e.entry.path, guard);
        if is_false(s, path) {
            self.applications.push(e.describe(id.0, id.1, crate::receipt::GuardStatus::Unsatisfiable, true));
            return Ok(None);
        }
        let missing = s.not(guard);
        let missing = s.and2(e.entry.path, missing);
        summary.bad_plan = s.or2(summary.bad_plan, missing);
        let pending = if writes.iter().all(|w| exact.contains(w)) { s.ff() } else {
            let x = *self.pending_byte.get_or_insert_with(|| s.declare_bv("pending_byte", 64));
            let w = producer::contains(s, &writes, x);
            let done = producer::contains(s, &exact, x);
            let omitted = s.not(done);
            s.and2(w, omitted)
        };
        let is_unconditional = is_false(s, pending) && is_false(s, missing);
        if !is_unconditional {
            self.planning.as_mut().expect("owning query").speculative.insert(id);
        }
        let guard_status = if is_unconditional {
            crate::receipt::GuardStatus::AlwaysSatisfied
        } else {
            crate::receipt::GuardStatus::Guarded
        };
        self.applications.push(e.describe(id.0, id.1, guard_status, false));
        Ok(Some(Projection { path, regs, ram, pending }))
    }
}
