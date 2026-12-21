use super::*;

pub(in crate::receipt) fn add(s: &mut Terms, x: Term, d: u64) -> Term {
    let delta = s.bv_u64(d, s.width(x));
    s.bvadd(x, delta)
}
pub(in crate::receipt) fn fits(s: &mut Terms, x: Term, n: u64) -> Term {
    let limit = s.bv_u64(u64::MAX - (n - 1), 64);
    s.bvule(x, limit)
}
pub(in crate::receipt) fn inside(s: &mut Terms, x: Term, start: Term, n: u64) -> Term {
    let offset = s.bvsub(x, start);
    let length = s.bv_u64(n, 64);
    s.bvult(offset, length)
}
pub(in crate::receipt) fn read(s: &mut Terms, ram: Term, p: Term, n: u64, endian: Endian) -> Term {
    let mut value = None;
    for i in 0..n {
        let at = add(
            s,
            p,
            if endian == Endian::Little {
                n - 1 - i
            } else {
                i
            },
        );
        let byte = s.select(ram, at);
        value = Some(match value {
            None => byte,
            Some(high) => s.concat(high, byte),
        });
    }
    value.expect("nonempty verified access")
}
fn region_hit(s: &mut Terms, region: &spec::Region, p: Term, n: u64) -> Term {
    let Some(last) = (region.bytes.len() as u64).checked_sub(n) else {
        return s.ff();
    };
    let start = s.bv_u64(region.absolute_base().expect("resolved physical map"), 64);
    inside(s, p, start, last + 1)
}
fn canonical(s: &mut Terms, x: Term) -> Term {
    let bits = s.extract(x, 47, 0);
    let full = s.sext(bits, 16);
    s.eq(x, full)
}
fn mips(s: &mut Terms, x: Term) -> (Term, Term) {
    let word = s.extract(x, 31, 0);
    let p = s.sext(word, 32);
    (p, s.eq(p, x))
}

/// The four guards partition the CPU request. Unsupported / outside the
/// stated contract are checked independently, never folded into a guest fault.
struct Dispatch {
    p: Term,
    complete: Term,
    fault: Term,
    outside: Term,
    unsupported: Term,
    mmio: Term,
    observed: Term,
}
impl Engine<'_> {
    fn immutable(&mut self, at: Term) -> Term {
        let s = &mut self.s;
        let mut hit = s.ff();
        if let Some(host) = &self.path_host {
            for &(base, bytes) in host.readonly {
                let start = s.bv_u64(base, 64);
                let here = inside(s, at, start, bytes.len() as u64);
                hit = s.or2(hit, here);
            }
        }
        for r in &self.map.regions {
            if r.kind == RegionKind::ReadOnly {
                let here = region_hit(s, r, at, 1);
                hit = s.or2(hit, here);
            }
        }
        hit
    }
    pub fn mapped(&mut self, p: Term, n: u64, write: bool) -> Term {
        let s = &mut self.s;
        let mut ok = s.ff();
        for r in &self.map.regions {
            if r.kind != RegionKind::MmioWrite && (!write || r.kind != RegionKind::ReadOnly) {
                let hit = region_hit(s, r, p, n);
                ok = s.or2(ok, hit);
            }
        }
        ok
    }
    fn dispatch(&mut self, a: Term, access: Access, write: bool) -> Result<Dispatch, Refusal> {
        let h = &self.plan.bodies.observation.host;
        let n = u64::from(access.width.bits() / 8);
        if !access.width.bits().is_multiple_of(8) || !access.align.is_power_of_two() {
            return Err(Refusal::UnsupportedOperation);
        }
        self.spend((n as usize).saturating_mul(8 + self.map.regions.len()))?;
        let s = &mut self.s;
        let aligned = s.aligned(a, u64::from(access.align));
        let mut unsupported = if self.map.binary_bus.physical(0, access).is_err() {
            aligned
        } else {
            s.ff()
        };
        let mut p = a;
        if h.address == AddressRule::GbaPhysical {
            let mask = s.bv_u64(!(n - 1), 64);
            p = s.bvand(a, mask);
        }
        let nowrap = fits(s, p, n);
        let last = add(s, p, n - 1);
        let valid = match h.address {
            AddressRule::Flat64 => s.tt(),
            AddressRule::GbaPhysical => {
                let top = s.bv_u64(u32::MAX.into(), 64);
                s.bvule(a, top)
            }
            AddressRule::X86Canonical48 => {
                let (lo, hi) = (canonical(s, p), canonical(s, last));
                s.and2(lo, hi)
            }
            AddressRule::MipsSignExtended32 => {
                let (start, a) = mips(s, p);
                let (end, b) = mips(s, last);
                p = start;
                let expected = add(s, p, n - 1);
                let contiguous = s.eq(end, expected);
                let room = fits(s, p, n);
                s.and(&[a, b, contiguous, room])
            }
        };
        let ok = s.and2(aligned, nowrap);
        let mut fault = s.not(ok);
        let invalid = s.not(valid);
        let mut outside = s.and2(ok, invalid);
        let mut permitted = s.tt();
        let mut mmio = s.ff();
        let mut observed = s.ff();
        for i in 0..n {
            let at = add(s, p, i);
            let mut covered = s.ff();
            for r in &self.map.regions {
                let hit = region_hit(s, r, at, 1);
                if matches!(r.kind, RegionKind::ObservedRam | RegionKind::MmioWrite) {
                    observed = s.or2(observed, hit);
                }
                if r.kind == RegionKind::MmioWrite { mmio = s.or2(mmio, hit); }
                if !matches!((write, r.kind), (true, RegionKind::ReadOnly) | (false, RegionKind::MmioWrite)) {
                    let pair = region_hit(s, r, at, 1 + u64::from(i + 1 < n));
                    covered = s.or2(covered, pair);
                }
            }
            permitted = s.and2(permitted, covered);
        }
        if h.immutable_write == ImmutableWrite::RejectContractViolation {
            let rejected = s.not(permitted);
            let denied = s.and2(ok, rejected);
            if h.address == AddressRule::GbaPhysical {
                unsupported = s.or2(unsupported, denied)
            } else {
                outside = s.or2(outside, denied)
            }
        } else if write && h.immutable_write == ImmutableWrite::FaultWholeAccess {
            for i in 0..n {
                let at = add(&mut self.s, p, i);
                let hit = self.immutable(at);
                let bad = self.s.and2(valid, hit);
                fault = self.s.or2(fault, bad);
            }
        }
        let s = &mut self.s;
        let failure = s.or(&[outside, unsupported, fault]);
        let complete = s.not(failure);
        Ok(Dispatch {
            p,
            complete,
            fault,
            outside,
            unsupported,
            mmio,
            observed,
        })
    }
    pub(super) fn transfer(
        &mut self,
        st: &mut State,
        access: Access,
        raw: Term,
        value: Option<Term>,
        site: Site,
        out: &mut Vec<Outcome>,
    ) -> Result<(Option<Term>, Option<Term>), Refusal> {
        let h = &self.plan.bodies.observation.host;
        let a = if h.address == AddressRule::MipsSignExtended32 && self.s.width(raw) == 32 {
            self.s.sext(raw, 32)
        } else { low(&mut self.s, raw, 64) };
        let write = value.is_some();
        let d = self.dispatch(a, access, write)?;
        let unsupported = self.s.and2(st.path, d.unsupported);
        if self.feasible(unsupported)? {
            return Err(Refusal::UnsupportedOperation);
        }
        let outside = self.s.and2(st.path, d.outside);
        if self.feasible(outside)? {
            return Err(Refusal::MappingMismatch);
        }
        let fault = self.s.and2(st.path, d.fault);
        if self.feasible(fault)? {
            if self.path_host.is_none() && !matches!(
                h.fault,
                FaultPolicy::ObservableKind | FaultPolicy::ObservableFirstAccess
            ) {
                return Err(Refusal::HostMismatch);
            }
            let mut failed = st.clone();
            failed.path = fault;
            out.push(Outcome {
                state: failed,
                stop: Stop::Fault(a, access, write),
                site,
                locals: BTreeMap::new(),
            });
        }
        st.path = self.s.and2(st.path, d.complete);
        let n = u64::from(access.width.bits() / 8);
        let mut next = st.ram;
        let ordinary = self.s.not(d.mmio);
        for i in 0..n {
            let at = add(&mut self.s, d.p, i);
            let mut commit = ordinary;
            if let Some(v) = value {
                if h.immutable_write == ImmutableWrite::IgnoreCoveredBytes {
                    let rom = self.immutable(at);
                    let mutable = self.s.not(rom);
                    commit = self.s.and2(commit, mutable);
                }
                let shift = 8
                    * (if access.endian == Endian::Little {
                        i
                    } else {
                        n - 1 - i
                    }) as u32;
                let byte = self.s.extract(v, shift + 7, shift);
                let stored = self.s.store(next, at, byte);
                next = self.s.ite(commit, stored, next);
            }
            st.accesses.push(Touch {
                at,
                committed: commit,
                write,
            });
        }
        if let Some(v) = value {
            st.ram = self.s.ite(st.path, next, st.ram);
            if h.events == EventPolicy::OrderedStores
                && self.s.bool_value(d.observed) != Some(false)
            {
                st.events.push(Event {
                    kind: Kind::Store(access),
                    data: vec![a, v],
                    memory: None,
                });
                return Ok((None, Some(d.observed)));
            }
            Ok((None, None))
        } else {
            let mut value = read(&mut self.s, st.ram, d.p, n, access.endian);
            if self.path_host.is_some() {
                let mut overlay = None;
                for i in 0..n {
                    let j = if access.endian == Endian::Little { n - i - 1 } else { i };
                    let at = add(&mut self.s, d.p, j);
                    let hit = self.immutable(at);
                    let host = self.path_host.as_mut().expect("path host");
                    host.reads.push(at);
                    let mut byte = self.s.select(st.ram, at);
                    if self.s.bool_value(hit) != Some(false) {
                        if let Some(address) = self.s.bv_value(at).map(|v| v.low_u64()) {
                            if let Some(&v) = host.readonly.iter().find_map(|&(base, bytes)| bytes.get(address.checked_sub(base)? as usize)) {
                                byte = self.s.bv_u64(u64::from(v), 8);
                            }
                        } else {
                            host.losses.push((self.s.and2(st.path, hit),crate::path::Cause::Load));
                            let unknown = self.s.declare_bv("immutable_overlay", 8);
                            byte = self.s.ite(hit, unknown, byte);
                        }
                    }
                    overlay = Some(overlay.map_or(byte, |hi| self.s.concat(hi, byte)));
                }
                value = overlay.ok_or(Refusal::UnsupportedOperation)?;
            }
            Ok((Some(value), None))
        }
    }
}
