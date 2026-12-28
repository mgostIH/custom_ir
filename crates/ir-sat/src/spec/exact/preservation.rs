//! Two independent obligations over the original program. A frame compares
//! RAM only at normal exits. Exclusion watches every successful store prefix,
//! even if the suffix restores RAM, faults, calls out or exceeds a bound.
//! No receipt, projected callee, or immutable overlay is used for either.

use super::{
    Choices, Engine, ExactError, Side, State, Summary, check_entry, decode_choices, inconclusive,
    is_false, physical, solver_config,
};
use crate::{
    footprint::{ByteRange, Commit, EffectSite, FirstBadStep, Footprint, OriginalEffect, symbolic},
    spec::{
        Base, Bus, Case, ChoiceEntry, Contract, ExactLimits, RegionKind, cpu_address,
        entry_requires_hold, native,
    },
};
use ir_core::{
    ast::{Access, Bits, Function, Op, Operand},
    provenance::Site,
};
use sat_smt::{Model, SolveResult, Solver, Term, Terms};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FramePreservation {
    Proved,
    Changed { address: u64 },
    Unknown(String),
}

/// Keep the cause of an open prefix available to snapshot callers. In
/// particular, an unknown callee is not a failed replay or a resource limit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Incomplete {
    UnknownCallee,
    Execution,
    Budget(String),
    Replay(String),
}

impl Incomplete {
    pub fn detail(&self) -> &str {
        match self {
            Self::UnknownCallee => "unknown callee",
            Self::Execution => {
                "incomplete original execution: fault, unsupported effect or unresolved exit"
            }
            Self::Budget(why) | Self::Replay(why) => why,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TemporalExclusion {
    Proved,
    Violated(Box<Violation>),
    Unknown(Incomplete),
}

/// The replayed prefix ends immediately after the first committed overlap.
/// It need not have a terminating suffix. No solver term escapes this value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Violation {
    pub inputs: Case,
    pub undef_flags: Vec<ChoiceEntry>,
    pub first: FirstBadStep,
}

/// A solver result, not a proof token. A snapshot owner must additionally
/// bind the actual bytes, placement, entry, lift, origin and input domain.
#[must_use]
#[derive(Debug)]
pub enum Report {
    Checked {
        frame: FramePreservation,
        temporal: TemporalExclusion,
    },
    Refused(String),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Outcome<'a> {
    Preserved,
    Violated(&'a Violation),
    Unknown(&'a str),
    Refused(&'a str),
}

impl Report {
    pub fn unknown(reason: Incomplete) -> Self {
        Self::Checked {
            frame: FramePreservation::Unknown(reason.detail().into()),
            temporal: TemporalExclusion::Unknown(reason),
        }
    }

    pub fn outcome(&self) -> Outcome<'_> {
        let (frame, temporal) = match self {
            Self::Checked { frame, temporal } => (frame, temporal),
            Self::Refused(why) => return Outcome::Refused(why),
        };
        match temporal {
            TemporalExclusion::Violated(witness) => Outcome::Violated(witness),
            TemporalExclusion::Unknown(why) => Outcome::Unknown(why.detail()),
            TemporalExclusion::Proved => match frame {
                FramePreservation::Proved => Outcome::Preserved,
                FramePreservation::Unknown(why) => Outcome::Unknown(why),
                FramePreservation::Changed { .. } => {
                    Outcome::Unknown("inconsistent frame and exclusion results")
                }
            },
        }
    }
}

/// Installed only by `check`. `index` is the RAM coordinate of one arbitrary
/// physical byte. The frame may change anything *outside* the protected set.
pub(super) struct Observer<'a> {
    protected: &'a [ByteRange],
    index: Term,
    outside: Term,
    frame_bad: Term,
    touched: Term,
    prefixes: Vec<(Term, Choices)>,
}

impl Observer<'_> {
    pub(super) fn exit(&mut self, s: &mut Terms, entry: Term, state: &State) {
        let same = symbolic::frame_at(s, entry, state.memory, self.index, self.outside);
        let changed = s.not(same);
        let bad = s.and2(state.path, changed);
        self.frame_bad = s.or2(self.frame_bad, bad);
    }
}

impl Engine<'_> {
    /// `state.path` already includes successful original transfer, including
    /// alignment, mapping, permission and non-wrap checks for *all* lanes.
    pub(super) fn observe_store(
        &mut self,
        state: &State,
        physical: Term,
        access: Access,
    ) -> Result<(), ExactError> {
        let ranges = self.observer.as_ref().expect("active observer").protected;
        self.spend(
            ranges
                .len()
                .saturating_mul(usize::from(access.width.bits() / 8)),
        )?;
        let lanes = Footprint::new(access, Commit::Uniform(state.path))?;
        let hit = symbolic::modular_overlap(&mut self.s, physical, &lanes, ranges)?;
        if !is_false(&self.s, hit) {
            self.spend(state.undef_flags.len())?;
            let observer = self.observer.as_mut().expect("active observer");
            observer.touched = self.s.or2(observer.touched, hit);
            // Exit summaries cannot supply choices on a faulting or open suffix.
            observer.prefixes.push((hit, state.undef_flags.clone()));
        }
        Ok(())
    }
}

fn operand<'a>(machine: &'a ir_eval::Machine<'_>, value: &'a Operand) -> Result<&'a Bits, String> {
    match value {
        Operand::Imm(bits) => Ok(bits),
        Operand::Value(id) => machine
            .value(*id)
            .ok_or_else(|| "missing original store operand".into()),
    }
}

fn first_overlap(
    binary: &Function,
    c: &Contract,
    protected: &[ByteRange],
    inputs: &Case,
    choices: &[ChoiceEntry],
    max_blocks: usize,
) -> Result<(FirstBadStep, Vec<ChoiceEntry>), String> {
    native::replay_prefix(
        binary,
        c,
        inputs,
        choices,
        max_blocks,
        |step, site, machine| {
            let Site::Inst(block, index) = site else {
                return Ok(None);
            };
            let inst = &binary.blocks[block.0 as usize].insts[index];
            let Op::WriteMem(access) = inst.op else {
                return Ok(None);
            };
            let address = cpu_address(c.address_rule(), operand(machine, &inst.args[0])?);
            let start = c.binary_bus.physical(address, access)?;
            let physical = ByteRange::checked(start, u64::from(access.width.bits() / 8))?;
            if !protected.iter().any(|d| d.overlaps(physical)) {
                return Ok(None);
            }
            let pc = if let Some(program) = &c.machine {
                let body = program.machine_body().ok_or("missing machine provenance")?;
                let source = body
                    .provenance
                    .get(&site)
                    .and_then(|b| b.first())
                    .ok_or("unattributed original store")?;
                Some(source.address)
            } else {
                None
            };
            let effect = OriginalEffect::new(
                EffectSite { step, site, pc },
                address,
                physical,
                Footprint::new(access, Commit::Uniform(true))?,
                operand(machine, &inst.args[1])?.clone(),
            )?;
            Ok(FirstBadStep::find([effect], protected))
        },
    )
}

fn validate(binary: &Function, c: &Contract, protected: &[ByteRange]) -> Result<(), String> {
    if protected.is_empty() {
        return Err("empty protected byte set".into());
    }
    if c.calls.is_some()
        || c.site_axioms.is_some()
        || !c.loops.is_empty()
        || c.postcondition.is_some()
    {
        return Err(
            "preservation requires original bounded execution without projections or summaries"
                .into(),
        );
    }
    if let Some(program) = &c.machine {
        // This report cannot discharge instruction-local lift premises.
        if program.specialized() {
            return Err("preservation requires a lossless lift without aligned-load, canonical-address or default MXCSR assumptions".into());
        }
        if (program.machine() == crate::receipt::MachineKind::GbaAapcs)
            != (c.binary_bus == Bus::Gba)
        {
            return Err("preservation bus does not match the machine".into());
        }
    }
    if c.regions.iter().any(|r| r.kind == RegionKind::MmioWrite) {
        return Err("cannot infer RAM commits from a device or partial effect".into());
    }
    c.validate_binary(binary)?;
    if c.binary_bus == Bus::Gba || c.spec_bus == Bus::Gba {
        // GbaWindow already rejects RAM mirrors. The two higher Game Pak
        // wait-state banks alias the first 32 MiB, but RAM indices do not.
        // Require the whole declared range, including a register-relative
        // window's greatest endpoint, to stay below the first mirror.
        const ROM_END: u64 = 0x0a00_0000;
        for r in c.regions.iter().filter(|r| r.kind == RegionKind::ReadOnly) {
            let mut span = c.bound_span(r.span)?;
            if let Base::EntryReg(reg) = span.base {
                let (_, high) = c.registers[&reg]
                    .to_u64_bounds()
                    .expect("validated base register");
                span.base = Base::Absolute(high);
            }
            let start = c.resolve(&Default::default(), span)?;
            if start >= ROM_END || span.len.get() > ROM_END - start {
                return Err("unmodeled GBA ROM wait-state alias".into());
            }
        }
    }
    Ok(())
}

/// Re-execute with the explicit dynamic choice tape. Neither a later matching
/// store nor a forged site, byte mask, value, PC or extra choice is accepted.
pub fn replay(
    binary: &Function,
    c: &Contract,
    protected: &[ByteRange],
    witness: &Violation,
    max_blocks: usize,
) -> Result<(), String> {
    validate(binary, c, protected)?;
    c.validate_case(&witness.inputs)?;
    if !entry_requires_hold(c, &witness.inputs)? {
        return Err("invalid preservation entry".into());
    }
    let (first, used) = first_overlap(
        binary,
        c,
        protected,
        &witness.inputs,
        &witness.undef_flags,
        max_blocks,
    )?;
    if first != witness.first || used != witness.undef_flags {
        return Err("original first overlapping effect did not match the witness".into());
    }
    Ok(())
}

fn model(s: &mut Solver, domain: Term, bad: Term) -> Result<Option<Model>, ExactError> {
    match s.check_sat_assuming(&[domain, bad]) {
        SolveResult::Unsat(_) => Ok(None),
        SolveResult::Sat(m) => Ok(Some(m)),
        SolveResult::Unknown(reason) => Err(inconclusive(reason)),
    }
}

fn incomplete_reason(
    s: &mut Solver,
    domain: Term,
    summary: &Summary,
) -> Result<Option<Incomplete>, ExactError> {
    let unsuccessful = s.not(summary.success);
    match model(s, domain, unsuccessful) {
        Ok(None) => Ok(None),
        Ok(Some(m)) if m.eval_bool(s, summary.clipped) == Some(true) => {
            Ok(Some(Incomplete::Budget("block or state budget exhausted".into())))
        }
        Ok(Some(m))
            if summary
                .calls
                .iter()
                .any(|&(_, _, p)| m.eval_bool(s, p) == Some(true)) =>
        {
            Ok(Some(Incomplete::UnknownCallee))
        }
        Ok(Some(_)) => Ok(Some(Incomplete::Execution)),
        Err(ExactError::Budget(why)) => Ok(Some(Incomplete::Budget(why))),
        Err(error @ ExactError::Invalid(_)) => Err(error),
    }
}

/// `protected` is a query, never a restriction on store permissions or on the
/// entry domain. All protected bytes must already have readable physical backing.
pub fn check(
    binary: &Function,
    c: &Contract,
    protected: &[ByteRange],
    limits: ExactLimits,
) -> Report {
    match analyze(binary, c, protected, limits) {
        Ok(report) => report,
        Err(ExactError::Budget(why)) => Report::unknown(Incomplete::Budget(why)),
        Err(ExactError::Invalid(why)) => Report::Refused(why),
    }
}

fn analyze(
    binary: &Function,
    c: &Contract,
    protected: &[ByteRange],
    limits: ExactLimits,
) -> Result<Report, ExactError> {
    if limits.drat {
        return Err("preservation does not issue DRAT certificates".into());
    }
    if c.regions
        .iter()
        .try_fold(0usize, |n, r| n.checked_add(r.bytes.len()))
        .is_none_or(|n| n > limits.max_bytes)
    {
        return Err(ExactError::Budget(
            "preservation mapped byte budget exhausted".into(),
        ));
    }
    validate(binary, c, protected)?;
    let config = solver_config(limits);
    check_entry(c, &config)?;
    let mut engine = Engine::new(Solver::with_config(config), c, None, true);
    let (entry, domain) = engine.entry()?;
    engine.spend(protected.len())?;
    let s = &mut engine.s;
    let byte = s.declare_bv("protected_physical_byte", 64);
    let inside = symbolic::contains(s, byte, protected);
    let mut mapped = s.ff();
    for (window, region) in engine.windows.iter().zip(&c.regions) {
        let hit = physical::inside(s, byte, window.base, region.span.len.get());
        mapped = s.or2(mapped, hit);
    }
    let missing = s.not(mapped);
    let uncovered = s.and2(inside, missing);
    match model(s, domain, uncovered) {
        Ok(None) => {}
        Ok(Some(_)) => {
            return Err("protected bytes are not mapped throughout the entry domain".into());
        }
        Err(error) => return Err(error),
    }
    // The ordinary producer proof forbids writes to the return slot. That
    // proof guard must not convert an original store into a fault here. RET
    // still independently checks the actual live token at the normal exit.
    engine.protected.clear();
    engine.observer = Some(Observer {
        protected,
        index: engine.coordinates.index(s, byte),
        outside: s.not(inside),
        frame_bad: s.ff(),
        touched: s.ff(),
        prefixes: Vec::new(),
    });
    // Work exhaustion can abort the walker without a summary. It forbids
    // either proof, but does not invalidate already observed store prefixes.
    let incomplete = match engine.run(binary, &entry, Side::Binary, limits) {
        Ok(summary) => incomplete_reason(&mut engine.s, domain, &summary)?,
        Err(ExactError::Budget(why)) => Some(Incomplete::Budget(why)),
        Err(error) => return Err(error),
    };
    let observer = engine.observer.take().expect("active observer");
    let s = &mut engine.s;
    let frame = match model(s, domain, observer.frame_bad) {
        Ok(Some(m)) => match m.eval_bv(s, byte) {
            Some(address) => FramePreservation::Changed {
                address: address.low_u64(),
            },
            None => FramePreservation::Unknown("missing frame byte in model".into()),
        },
        Ok(None) => incomplete
            .as_ref()
            .map_or(FramePreservation::Proved, |why| {
                FramePreservation::Unknown(why.detail().into())
            }),
        Err(ExactError::Budget(why)) => FramePreservation::Unknown(why),
        Err(error) => return Err(error),
    };
    let temporal = match model(s, domain, observer.touched) {
        Ok(None) => incomplete.map_or(TemporalExclusion::Proved, TemporalExclusion::Unknown),
        Err(ExactError::Budget(why)) => TemporalExclusion::Unknown(Incomplete::Budget(why)),
        Err(error) => return Err(error),
        Ok(Some(m)) => {
            let witness = || -> Result<Violation, String> {
                let (_, choices) = observer
                    .prefixes
                    .iter()
                    .find(|(hit, _)| m.eval_bool(s, *hit) == Some(true))
                    .ok_or("missing successful store prefix in model")?;
                let inputs = entry.decode(s, &m, c)?;
                let choices: Vec<_> = decode_choices(s, &m, choices)
                    .into_iter()
                    .map(|(key, v)| key.to_entry(v))
                    .collect();
                let (first, undef_flags) =
                    first_overlap(binary, c, protected, &inputs, &choices, limits.max_blocks)?;
                Ok(Violation {
                    inputs,
                    undef_flags,
                    first,
                })
            };
            match witness() {
                Ok(w) => TemporalExclusion::Violated(Box::new(w)),
                Err(why) => TemporalExclusion::Unknown(Incomplete::Replay(why)),
            }
        }
    };
    Ok(Report::Checked { frame, temporal })
}
