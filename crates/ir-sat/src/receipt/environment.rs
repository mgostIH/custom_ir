//! Environmental premises and response streams. The chronological event index
//! and the per-source (or shared-channel) draw index are different clocks.
use super::*;
use arch_common::call::ReturnBoundary;
use ir_core::ast::Width;
use sat_smt::{Term, Terms};

impl PremiseId {
    pub fn declaration(a: &Axiom) -> Self {
        Self(premise_key(a))
    }
    pub fn additional(a: AdditionalAxiom) -> Self {
        Self(a.key())
    }
}

/// The argument registers and public RAM are observed before each external
/// request. An unlisted register is unknown, never implicitly preserved.
pub fn external(
    id: SymbolId,
    arguments: impl IntoIterator<Item = RegId>,
    preserved: impl IntoIterator<Item = RegId>,
    coupling: Coupling,
) -> ExternalTransition {
    ExternalTransition {
        id,
        arguments: arguments.into_iter().collect(),
        coupling,
        effects: Effects {
            reads: ByteFootprint::All,
            writes: WriteEffect::MayWrite(ByteFootprint::All),
            registers: RegisterEffects {
                entries: preserved
                    .into_iter()
                    .map(|r| (r, RegisterEffect::Preserve))
                    .collect(),
            },
            escape: EscapeEffect::MayCapture,
            lifetime: LifetimeEffect::MayRetire,
            control: ControlEffect::Open,
        },
        exits: ExitContract {
            boundary: ReturnBoundary::IrReturn,
            finite: [FiniteExit::Return].into(),
            termination: Termination::Total,
        },
    }
}

pub(crate) fn external_premise(t: &ExternalTransition) -> Result<PremiseId, Refusal> {
    t.effects.validate(false)?;
    if t.exits.boundary != ReturnBoundary::IrReturn
        || t.exits.termination != Termination::Total
        || t.exits.finite != [FiniteExit::Return].into()
        || t.effects.reads != ByteFootprint::All
        || !matches!(
            t.effects.writes,
            WriteEffect::Preserve | WriteEffect::MayWrite(ByteFootprint::All)
        )
        || !t.arguments.is_sorted_by(|a, b| a < b)
    {
        return Err(Refusal::UnsupportedOperation);
    }
    Ok(PremiseId::declaration(&Axiom::External(t.clone())))
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum Stream {
    Independent(usize, SymbolId),
    Shared(u32),
}
impl Stream {
    pub fn new(run: usize, source: SymbolId, coupling: Coupling) -> Self {
        match coupling {
            Coupling::Independent => Self::Independent(run, source),
            Coupling::SharedChannel(ChannelId(id)) => Self::Shared(id),
        }
    }
}

pub(crate) type Bank = BTreeMap<RegId, Term>;
#[derive(Default)]
pub(crate) struct Responses {
    pub reads: BTreeMap<(usize, Width), Term>,
    pub registers: BTreeMap<usize, Bank>,
    external: BTreeMap<(Stream, usize), (Bank, Option<Term>)>,
    step: bool,
}
impl Responses {
    pub fn reset_cut(&mut self) {
        self.step = true;
        self.reads.clear();
        self.registers.clear();
        self.external.clear();
    }
    fn prefix(&self) -> &'static str {
        if self.step { "step" } else { "host" }
    }
    pub fn read(&mut self, s: &mut Terms, ordinal: usize, width: Width) -> Term {
        let prefix = self.prefix();
        *self.reads.entry((ordinal, width)).or_insert_with(|| {
            s.declare_bv(
                &format!("{prefix}{ordinal}_{}", width.bits()),
                width.bits().into(),
            )
        })
    }
    pub fn replace(&mut self, s: &mut Terms, ordinal: usize, initial: &Bank) -> &Bank {
        let prefix = self.prefix();
        self.registers.entry(ordinal).or_insert_with(|| {
            initial
                .iter()
                .map(|(&id, &r)| {
                    (
                        id,
                        s.declare_bv(&format!("{prefix}{ordinal}_r{}", id.0), s.width(r)),
                    )
                })
                .collect()
        })
    }
    pub fn transition(
        &mut self,
        s: &mut Terms,
        t: &ExternalTransition,
        run: usize,
        ordinal: usize,
        bank: &mut Bank,
        ram: Term,
    ) -> Term {
        let key = (Stream::new(run, t.id, t.coupling), ordinal);
        let next = self.external.len();
        let prefix = self.prefix();
        let (after, memory) = self.external.entry(key).or_insert_with(|| {
            let name = format!("{prefix}_external{next}");
            let regs = bank
                .iter()
                .filter(|(id, _)| t.effects.registers.effect(**id) != RegisterEffect::Preserve)
                .map(|(&id, &v)| (id, s.declare_bv(&format!("{name}_r{}", id.0), s.width(v))))
                .collect();
            let ram = (t.effects.writes != WriteEffect::Preserve)
                .then(|| s.declare_array(&format!("{name}_ram"), 64, 8));
            (regs, ram)
        });
        bank.extend(after.iter().map(|(&id, &v)| (id, v)));
        memory.unwrap_or(ram)
    }
    pub fn symbols(&self) -> impl Iterator<Item = Term> + '_ {
        self.external
            .values()
            .flat_map(|(regs, _)| regs.values().copied())
    }
}
