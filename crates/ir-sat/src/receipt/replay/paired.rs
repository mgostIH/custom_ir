use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InputCoupling {
    /// Both ledgers must end at the requested observation.
    Exact,
    /// An input-only suffix is allowed iff it is actually consumed by the
    /// other run of this pair. There is no single-run relaxed mode.
    SharedStream,
}

fn coupled_replies(a: &ReplayedRun, b: &ReplayedRun) -> bool {
    let (left, right) = (&a.witness.replies, &b.witness.replies);
    for (short, long) in [(a, b), (b, a)] {
        if short.consumed < short.witness.replies.len() {
            let end = short.witness.replies.len();
            if end != long.consumed
                || short.witness.replies[short.consumed..]
                    .iter()
                    .any(|r| !matches!(r.reply, Reply::Input { .. }))
                || short.witness.replies[short.consumed..]
                    != long.witness.replies[short.consumed..end]
            {
                return false;
            }
        }
    }
    // Input draws synchronize by (channel, dynamic draw), not static site.
    // Device/barrier post-states must be identical at matching requests.
    let mut draws = BTreeMap::<u32, Vec<&Bits>>::new();
    let mut next = BTreeMap::<u32, usize>::new();
    for record in &left[..a.consumed] {
        if let Reply::Input { source, value } = &record.reply {
            draws.entry(*source).or_default().push(value);
        }
    }
    // An extra input draw must neither shift a device response onto an input
    // nor leave an opaque post-state unpaired.
    let opaque = |record: &&RecordedReply| !matches!(record.reply, Reply::Input { .. });
    let mut requests = left[..a.consumed].iter().filter(opaque);
    for record in &right[..b.consumed] {
        if let Reply::Input { source, value } = &record.reply {
            let index = next.entry(*source).or_default();
            if draws
                .get(source)
                .and_then(|v| v.get(*index))
                .is_some_and(|v| *v != value)
            {
                return false;
            }
            *index += 1;
        } else if requests.next().is_none_or(|l| l.reply != record.reply) {
            return false;
        }
    }
    requests.next().is_none()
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
                || x.payload != y.payload
                || x.registers != y.registers
                || !same_ram(&x.memory, &y.memory, default)
        })
}
impl OriginalBodies {
    // Only *fixed* overlay bytes can differ between implementations without
    // varying an input. An immutable region can still have free entry bits.
    fn fixed_overlay(&self, a: u64) -> bool {
        self.domain.regions.iter().any(|r| {
            r.kind == wire::RegionKind::ReadOnly
                && environment::physical(self.observation.host.address, r.base)
                    .ok()
                    .and_then(|base| a.checked_sub(base))
                    .and_then(|n| r.bytes.get(n as usize))
                    .is_some_and(|&(_, free)| free == 0)
        })
    }

    fn share_unspecified(&self, other: &Self, dest: &mut InitialState, source: &InitialState) {
        if dest.params.len() < source.params.len() {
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
    fn pair(
        &self,
        other: &Self,
        witnesses: [Witness; 2],
        claim: &ReplayClaim,
        coupling: InputCoupling,
        limits: ReplayLimits,
    ) -> Result<ReplayedCounterexample, Refusal> {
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
        let first = self.execute(a, point, limits, shared)?;
        let second = other.execute(b, point, limits, shared)?;
        if !coupled_replies(&first, &second)
            || !self.coupled_inputs(
                other,
                &first.witness.initial,
                &second.witness.initial,
                varied,
            )
        {
            return Err(Refusal::HostMismatch);
        }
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
