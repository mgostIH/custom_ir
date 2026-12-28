use super::*;
use crate::proof::{CoupledReplay, ReplayService};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InputCoupling {
    /// Both ledgers must end at the requested observation.
    Exact,
    /// An input-only suffix is allowed iff it is actually consumed by the
    /// other run of this pair. There is no single-run relaxed mode.
    SharedStream,
}

/// Each run validates its own sites and invocation keys. Across runs only the
/// channel and dynamic draw ordinal identify an input. An unused draw must
/// correspond to an actual consumption, not to another unused suffix.
pub(crate) fn coupled_draws<'a, K: Ord + Copy>(
    left: impl Iterator<Item = (K, &'a Bits, bool)>,
    right: impl Iterator<Item = (K, &'a Bits, bool)>,
) -> bool {
    let mut draws = BTreeMap::<K, Vec<(&Bits, bool)>>::new();
    for (source, value, used) in left {
        draws.entry(source).or_default().push((value, used));
    }
    let mut next = BTreeMap::<K, usize>::new();
    for (source, value, used) in right {
        let index = next.entry(source).or_default();
        match draws.get(&source).and_then(|v| v.get(*index)) {
            Some(&(other, consumed)) if other != value || !(consumed || used) => return false,
            None if !used => return false,
            _ => (),
        }
        *index += 1;
    }
    draws.iter().all(|(source, values)| values.iter().skip(next.get(source).copied().unwrap_or(0)).all(|v| v.1))
}

fn coupled_replies(a: &ReplayedRun, b: &ReplayedRun, host: &HostContract) -> bool {
    fn opaque(run: &ReplayedRun) -> impl Iterator<Item = &Reply> {
        run.witness.replies[..run.consumed].iter().map(|r| &r.reply).filter(|r| !matches!(r, Reply::Input { .. }))
    }
    fn draws_by_ordinal(run: &ReplayedRun) -> impl Iterator<Item = ((u64, Width), &Bits, bool)> {
        let consumed = run.consumed;
        run.witness.replies.iter().enumerate().filter_map(move |(i, r)| {
            if let Reply::Input { value, .. } = &r.reply {
                Some(((r.key.ordinal, value.width()), value, i < consumed))
            } else {
                None
            }
        })
    }
    fn draws_by_source(run: &ReplayedRun) -> impl Iterator<Item = (u32, &Bits, bool)> {
        let consumed = run.consumed;
        run.witness.replies.iter().enumerate().filter_map(move |(i, r)| {
            if let Reply::Input { source, value } = &r.reply {
                Some((*source, value, i < consumed))
            } else {
                None
            }
        })
    }
    let inputs_ok = if matches!(host.events, EventPolicy::TrapNotifications | EventPolicy::HiddenHost) {
        coupled_draws(draws_by_ordinal(a), draws_by_ordinal(b))
    } else {
        coupled_draws(draws_by_source(a), draws_by_source(b))
    };
    [a, b].iter().all(|r| r.witness.replies[r.consumed..].iter().all(|r| matches!(r.reply, Reply::Input { .. })))
        && opaque(a).eq(opaque(b))
        && inputs_ok
}

fn allowed(varied: &BTreeMap<Dimension, Bits>, d: Dimension, a: &Bits, b: &Bits) -> bool {
    if a.width() != b.width() {
        return false;
    }
    if a == b {
        return true;
    }
    let Some(mask) = varied.get(&d).filter(|m| m.width() == a.width()) else {
        return false;
    };
    a.to_le_bytes()
        .into_iter()
        .zip(b.to_le_bytes())
        .zip(mask.to_le_bytes())
        .all(|((x, y), mask)| (x ^ y) & !mask == 0)
}
fn byte(m: &BTreeMap<u64, u8>, a: u64, default: Option<u8>) -> Option<u8> {
    m.get(&a).copied().or(default)
}
fn same_ram(a: &BTreeMap<u64, u8>, b: &BTreeMap<u64, u8>, default: Option<u8>) -> bool {
    a.keys()
        .chain(b.keys())
        .all(|&p| byte(a, p, default) == byte(b, p, default))
}
fn observable_difference(
    a: &ConcreteObservation,
    b: &ConcreteObservation,
    host: &HostContract,
    default: Option<u8>,
) -> bool {
    let exits_differ = match (&a.exit, &b.exit) {
        (Some(Exit::Fault(x)), Some(Exit::Fault(y))) => {
            host.fault == FaultPolicy::ObservableFirstAccess && x != y
        }
        _ => a.exit != b.exit,
    };
    exits_differ
        || a.target != b.target
        || a.registers != b.registers
        || a.returned != b.returned
        || a.stores != b.stores
        || !same_ram(&a.memory, &b.memory, default)
        || a.events.len() != b.events.len()
        || a.events.iter().zip(&b.events).any(|(x, y)| {
            // Source coordinates certify each run, but are not an externally
            // observable difference between two implementations.
            x.request != y.request
                || x.key.ordinal != y.key.ordinal
                || x.payload != y.payload
                || x.registers != y.registers
                || !same_ram(&x.memory, &y.memory, default)
        })
}
impl ReplayedRun {
    /// The exact dynamic prefix, excluding any shared-stream suffix.
    pub fn consumed_replies(&self) -> &[RecordedReply] {
        &self.witness.replies[..self.consumed]
    }
}

impl ReplayService {
    /// `point` selects a particular visit in an original invocation, never
    /// an independently supplied cut state.
    pub fn entry(
        bodies: &OriginalBodies,
        witness: Witness,
        point: Option<ReplayPoint>,
        limits: ReplayLimits,
    ) -> Result<ReplayedRun, Refusal> {
        bodies.check_requested_domain()?;
        bodies.replay(witness, point, limits)
    }

    /// Equal observations are also a useful experiment, not evidence for a
    /// universal equivalence. Both runs must actually finish.
    pub fn coupled(
        left: &OriginalBodies,
        right: &OriginalBodies,
        witnesses: [Witness; 2],
        coupling: InputCoupling,
        limits: ReplayLimits,
    ) -> Result<CoupledReplay, Refusal> {
        let claim = ReplayClaim::Equivalent(right.subject());
        let (first, second) = left.execute_pair(right, witnesses, &claim, coupling, limits)?;
        let differs = observable_difference(first.observation(), second.observation(),
            &left.observation.host, first.witness.initial.default_byte);
        Ok(CoupledReplay { first, second, differs })
    }
}

impl OriginalBodies {
    // Only *fixed* overlay bytes can differ between implementations without
    // varying an input. An immutable region can still have free entry bits.
    fn fixed_overlay(&self, a: u64) -> bool {
        self.domain.regions.iter().any(|r| {
            r.kind == wire::RegionKind::ReadOnly
                && r.absolute_base()
                    .ok()
                    .and_then(|base| environment::physical(self.observation.host.address, base).ok())
                    .and_then(|base| a.checked_sub(base))
                    .and_then(|n| r.bytes.get(n as usize))
                    .is_some_and(|&(_, free)| free == 0)
        })
    }

    fn share_unspecified(&self, other: &Self, dest: &mut InitialState, source: &InitialState) {
        if self.binary_args.is_empty() && dest.params.len() < source.params.len() {
            let mut params = std::mem::take(&mut dest.params).into_vec();
            params.extend_from_slice(&source.params[params.len()..]);
            dest.params = params.into();
        }
        for (&reg, value) in &source.registers {
            dest.registers.entry(reg).or_insert_with(|| value.clone());
        }
        if dest.default_byte.is_none() {
            for (&a, &value) in &source.memory {
                if !self.fixed_overlay(a) && !other.fixed_overlay(a) {
                    dest.memory.entry(a).or_insert(value);
                }
            }
            dest.default_byte = source.default_byte;
        }
    }

    fn coupled_inputs(
        &self,
        other: &Self,
        a: &InitialState,
        b: &InitialState,
        varied: &BTreeMap<Dimension, Bits>,
    ) -> bool {
        if a.params.len() != b.params.len()
            || a.registers.len() != b.registers.len()
            || a.default_byte != b.default_byte
        {
            return false;
        }
        for (i, (x, y)) in a.params.iter().zip(&b.params).enumerate() {
            if !allowed(varied, Dimension::Parameter(i as u32), x, y) {
                return false;
            }
        }
        for (&r, x) in &a.registers {
            if !b
                .registers
                .get(&r)
                .is_some_and(|y| allowed(varied, Dimension::Register(r), x, y))
            {
                return false;
            }
        }
        for &p in a.memory.keys().chain(b.memory.keys()) {
            if self.fixed_overlay(p) || other.fixed_overlay(p) {
                continue;
            }
            let (Some(x), Some(y)) = (
                byte(&a.memory, p, a.default_byte),
                byte(&b.memory, p, b.default_byte),
            ) else {
                return false;
            };
            if x != y
                && !allowed(
                    varied,
                    Dimension::Byte(p),
                    &Bits::from_u64(Width::B8, x.into()),
                    &Bits::from_u64(Width::B8, y.into()),
                )
            {
                return false;
            }
        }
        true
    }

    /// Recompute dependence or relational divergence from two original entries.
    pub fn refute_pair(
        &self,
        other: &Self,
        witnesses: [Witness; 2],
        claim: &ReplayClaim,
        coupling: InputCoupling,
        limits: ReplayLimits,
    ) -> Answer<()> {
        match self.pair(other, witnesses, claim, coupling, limits) {
            Ok(c) => Answer::Refuted(Box::new(c)),
            Err(e) => Answer::Inconclusive(e),
        }
    }
    // A wire predicate without its actual bound body is not an executable
    // guard. `execute` checks every conjunct of the live precondition.
    fn check_requested_domain(&self) -> Result<(), Refusal> {
        if let Some(requested) = &self.domain.requires
            && &interface::precondition_record(&self.premises)? != requested
        {
            return Err(Refusal::UnprovedGuard);
        }
        Ok(())
    }

    fn execute_pair(
        &self,
        other: &Self,
        witnesses: [Witness; 2],
        claim: &ReplayClaim,
        coupling: InputCoupling,
        limits: ReplayLimits,
    ) -> Result<(ReplayedRun, ReplayedRun), Refusal> {
        self.check_requested_domain()?;
        other.check_requested_domain()?;
        let none = BTreeMap::new();
        let (point, varied) = match claim {
            ReplayClaim::Independent { point, varied, .. } if self.subject() == other.subject() => {
                (Some(*point), varied)
            }
            ReplayClaim::Equivalent(id) if *id == other.subject() => {
                let mut aligned = other.observation.clone();
                aligned.host.mapping = self.observation.host.mapping;
                if aligned.id() != self.observation.id()
                    || self.programs[&self.entry].abi() != other.programs[&other.entry].abi()
                    || self.domain.target != other.domain.target
                {
                    return Err(Refusal::HostMismatch);
                }
                (None, &none)
            }
            ReplayClaim::Equals { .. }
            | ReplayClaim::Independent { .. }
            | ReplayClaim::Equivalent(_) => return Err(Refusal::BodyMismatch),
        };
        let [mut a, mut b] = witnesses;
        self.share_unspecified(other, &mut a.initial, &b.initial);
        other.share_unspecified(self, &mut b.initial, &a.initial);
        let shared = coupling == InputCoupling::SharedStream;
        let first = self.execute(a, point, limits, shared, u64::MAX)?;
        let second = other.execute(b, point, limits, shared, u64::MAX)?;
        if !coupled_replies(&first, &second, &self.observation.host)
            || !self.coupled_inputs(
                other,
                &first.witness.initial,
                &second.witness.initial,
                varied,
            )
        {
            return Err(Refusal::HostMismatch);
        }
        Ok((first, second))
    }

    fn pair(
        &self,
        other: &Self,
        witnesses: [Witness; 2],
        claim: &ReplayClaim,
        coupling: InputCoupling,
        limits: ReplayLimits,
    ) -> Result<ReplayedCounterexample, Refusal> {
        let (first, second) = self.execute_pair(other, witnesses, claim, coupling, limits)?;
        let (l, r) = (&first.observation, &second.observation);
        let violation = match claim {
            ReplayClaim::Independent { probe, .. } if l.point.is_some() && r.point.is_some() => {
                let (Some(x), Some(y)) = (l.value(*probe), r.value(*probe)) else {
                    return Err(Refusal::UnsupportedObservation);
                };
                if x.width() != y.width() || x == y {
                    return Err(Refusal::UnsupportedObservation);
                }
                Violation::ValueDependence
            }
            ReplayClaim::Independent { .. }
                if l.point.is_some() && r.exit == Some(Exit::Returned)
                    || r.point.is_some() && l.exit == Some(Exit::Returned) =>
            {
                Violation::ExecutionDependence
            }
            ReplayClaim::Equivalent(_)
                if observable_difference(
                    l,
                    r,
                    &self.observation.host,
                    first.witness.initial.default_byte,
                ) =>
            {
                Violation::Observations
            }
            ReplayClaim::Independent { .. }
            | ReplayClaim::Equivalent(_)
            | ReplayClaim::Equals { .. } => return Err(Refusal::UnsupportedObservation),
        };
        Ok(ReplayedCounterexample {
            claim: claim.id(self.subject()),
            first,
            second: Some(second),
            violation,
        })
    }
}
