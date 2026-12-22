//! Versioned semantic encoding, deliberately independent of serde and Display.
use super::*;
use arch_common::sha256::Sha256;
use ir_core::ast::*;
pub(super) use crate::encoding::Encoder;

impl Encoder {
    pub fn new(domain: &[u8]) -> Self {
        let mut e = Self(Sha256::new());
        e.0.update(b"custom-ir-receipts-v5\0");
        e.u32(wire::ENCODING);
        e.bytes(domain);
        e
    }
    pub fn finish<K>(self) -> Key<K> {
        Key(self.0.finish(), PhantomData)
    }
    pub fn key<K>(&mut self, v: Key<K>) {
        self.0.update(v.bytes())
    }
    pub fn lift_policy(&mut self, policy: arch_common::X86LiftPolicy) {
        self.tag(policy.canonical_memory.into());
        self.tag(policy.canonical_control_targets.into());
        self.tag(policy.default_mxcsr.into());
    }
    fn base(&mut self, b: Base) {
        match b {
            Base::Absolute(a) => {
                self.tag(0);
                self.u64(a)
            }
            Base::EntryReg(r) => {
                self.tag(1);
                self.u16(r.0)
            }
            Base::EntrySp => self.tag(2),
        }
    }
    pub fn span(&mut self, b: &ByteSpan) {
        self.base(b.base);
        self.u64(b.displacement as u64);
        self.u64(b.len.get())
    }
    fn predicate(&mut self, p: &Predicate) {
        self.ir(p.body().function());
        self.seq(p.arguments(), |e, a| match a {
            ValueSource::Register { when, reg } => {
                e.tag(0);
                e.tag((*when == Moment::Exit) as u8);
                e.u16(reg.0)
            }
            ValueSource::Bytes {
                when,
                range,
                endian,
            } => {
                e.tag(1);
                e.tag((*when == Moment::Exit) as u8);
                e.span(range);
                e.endian(*endian)
            }
            ValueSource::Parameter(i) => {
                e.tag(2);
                e.u32(*i)
            }
            ValueSource::Constant(v) => {
                e.tag(3);
                e.bits(v)
            }
        })
    }
    pub fn precondition(&mut self, p: &Precondition) {
        self.seq(&p.conjuncts, |e, r| match r {
            Requirement::Predicate(p) => {
                e.tag(0);
                e.predicate(p)
            }
            Requirement::Mapped { range, write } => {
                e.tag(1);
                e.span(range);
                e.tag(*write as u8)
            }
            Requirement::Aligned { base, alignment } => {
                e.tag(2);
                e.base(*base);
                e.u64(alignment.get())
            }
            Requirement::NonWrapping(b) => {
                e.tag(3);
                e.span(b)
            }
            Requirement::Disjoint(a, b) => {
                e.tag(4);
                e.span(a);
                e.span(b)
            }
            Requirement::StackCongruent => e.tag(5),
            Requirement::ValidReturnToken => e.tag(6),
            Requirement::Immutable { range, content } => {
                e.tag(7);
                e.span(range);
                e.key(*content)
            }
        })
    }
    fn bound(&mut self, b: &ByteFootprint) {
        match b {
            ByteFootprint::Empty => self.tag(0),
            ByteFootprint::Bounded(spans) => {
                self.tag(1);
                self.seq(spans, Self::span)
            }
            ByteFootprint::All => self.tag(2),
        }
    }
    fn effects(&mut self, x: &Effects) {
        self.bound(&x.reads);
        match &x.writes {
            WriteEffect::Preserve => self.tag(0),
            WriteEffect::MayWrite(b) => {
                self.tag(1);
                self.bound(b)
            }
        }
        self.len(x.registers.entries.len());
        for (id, r) in &x.registers.entries {
            self.u16(id.0);
            self.tag(match r {
                RegisterEffect::Preserve => 0,
                RegisterEffect::Defined => 1,
                RegisterEffect::Unknown => 2,
            })
        }
        self.tag((x.escape == EscapeEffect::MayCapture) as u8);
        self.tag((x.lifetime == LifetimeEffect::MayRetire) as u8);
        match &x.control {
            ControlEffect::Open => self.tag(0),
            ControlEffect::Closed(a) => {
                self.tag(1);
                self.seq(a, |e, a| e.address(*a))
            }
        }
    }
    fn exits(&mut self, x: &ExitContract) {
        match wire::Boundary::from(x.boundary) {
            wire::Boundary::IrReturn => self.tag(0),
            wire::Boundary::StackSlot {
                sp,
                offset,
                width,
                endian,
                context,
                adjust,
            } => {
                self.tag(1);
                self.u16(sp.0);
                self.u64(offset as u64);
                self.u16(width.bits());
                self.endian(endian);
                self.u32(context);
                self.u16(adjust)
            }
            wire::Boundary::Link { reg, context } => {
                self.tag(2);
                self.u16(reg.0);
                self.u32(context)
            }
            wire::Boundary::Interwork { reg } => {
                self.tag(3);
                self.u16(reg.0)
            }
        }
        self.tag((x.termination == Termination::Total) as u8);
        self.len(x.finite.len());
        for k in &x.finite {
            self.tag(match k {
                FiniteExit::Return => 0,
                FiniteExit::Fault => 1,
                FiniteExit::Trap => 2,
                FiniteExit::Indirect => 3,
            })
        }
    }
    pub fn executable(&mut self, x: &Executable) {
        self.ir(x.model.function());
        self.effects(&x.effects);
        self.exits(&x.exits)
    }
    pub fn relation(&mut self, x: &NormalReturns) {
        self.predicate(&x.predicate);
        self.effects(&x.effects);
        self.exits(&x.exits)
    }
    pub fn frame(&mut self, x: &ByteFrame) {
        self.effects(&x.effects);
        self.exits(&x.exits)
    }
    fn coupling(&mut self, c: Coupling) {
        match c {
            Coupling::Independent => self.tag(0),
            Coupling::SharedChannel(id) => {
                self.tag(1);
                self.u32(id.0)
            }
        }
    }
    pub fn axiom(&mut self, x: &Axiom) {
        match x {
            Axiom::Pure(p) => {
                self.tag(0);
                self.key(p.id.0);
                self.widths(&p.arguments);
                self.widths(&p.results)
            }
            Axiom::Entropy(p) => {
                self.tag(1);
                self.key(p.id.0);
                self.u16(p.width.bits());
                self.coupling(p.coupling);
                self.tag((p.status == EntropyStatus::SuccessAndValue) as u8)
            }
            Axiom::External(p) => {
                self.tag(2);
                self.key(p.id.0);
                self.regs(&p.arguments);
                self.effects(&p.effects);
                self.exits(&p.exits);
                self.coupling(p.coupling)
            }
            Axiom::ConditionalDispatch(p) => {
                self.tag(3);
                self.key(p.id.0);
                self.address(p.site);
                self.seq(&p.targets, |e, &a| e.address(a))
            }
        }
    }
}

pub fn ir_key(f: &Function) -> Key<IrTag> {
    let mut e = Encoder::new(b"ir");
    e.ir(f);
    e.finish()
}
