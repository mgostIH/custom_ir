//! Exact, path-local execution over a single shared byte array. A solver term
//! never crosses the checker API. Unsupported feasible arms are not exits.
use super::*;
use crate::{spec, word};
use ir_core::ast::{self, Access, Edge, Endian, Inst, Op, Operand, TrapReason, ValueId, Width};
use sat_smt::{Config, SolveResult, Solver, Term, Terms};
use spec::RegionKind;
use std::rc::Rc;

pub(super) mod memory;
mod run;

#[derive(Clone, Copy, Debug)]
pub enum ScalarOutput {
    Register(RegId),
    Memory(spec::MemoryWord),
}

/// Bind scalar arguments once, in a new prologue (even if the scalar entry
/// has a back edge). All results are evaluated before ordered output stores.
pub fn compile_scalar(
    scalar: &OwnedVerifiedFunction,
    inputs: &[spec::Source],
    outputs: &[ScalarOutput],
) -> Result<OwnedVerifiedFunction, Refusal> {
    let mut f = scalar.function().clone();
    if f.params.len() != inputs.len()
        || f.returns.len() != outputs.len()
        || f.blocks.iter().any(|b| {
            b.insts.iter().any(|i| !i.op.is_total_pure())
                || !matches!(
                    b.term,
                    ast::Term::Jump(_) | ast::Term::BranchIf { .. } | ast::Term::Return(_)
                )
        })
    {
        return Err(Refusal::UnsupportedOperation);
    }
    let address = |w: spec::MemoryWord| -> Result<_, String> { Ok(Operand::Imm(Bits::from_u64(Width::B64, w.absolute_address()?))) };
    let access = |w: spec::MemoryWord| -> Result<_, String> { Ok(Access {
        width: w.width()?,
        endian: w.endian,
        align: 1,
    }) };
    let mut insts = Vec::with_capacity(inputs.len());
    for (p, source) in f.params.drain(..).zip(inputs) {
        let (op, args) = match source {
            spec::Source::Register(r) => (Op::ReadReg(*r, p.width), vec![]),
            spec::Source::Constant(v) => (Op::Const(v.clone()), vec![]),
            spec::Source::Memory(w) => (Op::ReadMem(access(*w)?), vec![address(*w)?]),
        };
        insts.push(Inst {
            results: vec![p],
            op,
            args,
        });
    }
    for b in &mut f.blocks {
        for e in b.term.edges_mut() {
            e.block.0 = e.block.0.checked_add(1).ok_or(Refusal::Budget("blocks"))?;
        }
        if let ast::Term::Return(values) = &mut b.term {
            for ((v, &w), out) in values.drain(..).zip(&f.returns).zip(outputs) {
                let (op, args) = match out {
                    ScalarOutput::Register(r) => (Op::WriteReg(*r, w), vec![v]),
                    ScalarOutput::Memory(m) => (Op::WriteMem(access(*m)?), vec![address(*m)?, v]),
                };
                b.insts.push(Inst {
                    results: vec![],
                    op,
                    args,
                });
            }
        }
    }
    f.returns.clear();
    f.blocks.insert(
        0,
        ast::Block {
            params: vec![],
            insts,
            term: ast::Term::Jump(Edge {
                block: BlockId(1),
                args: vec![],
            }),
        },
    );
    OwnedVerifiedFunction::verify(f).map_err(|e| Refusal::Invalid(e.to_string()))
}

/// A projected scalar theorem does not authorize discarding the other registers
/// or scratch writes. Retain the entire residual machine transition and replace
/// only proved outputs. Read-only scalar loads are evaluated on entry, before
/// the first machine store. Calls and original SSA identifiers remain intact.
pub(super) fn residual(
    p: &Program,
    scalar: &Function,
    c: &spec::Contract,
) -> Result<Arc<OwnedVerifiedFunction>, Refusal> {
    let binary = p.original().function();
    if binary
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .any(|i| matches!(i.op, Op::Havoc(_) | Op::Observe(_)))
    {
        return Err(Refusal::UnsupportedOperation);
    }
    let [block] = scalar.blocks.as_slice() else {
        return Ok(p.shared_original());
    };
    let ast::Term::Return(values) = &block.term else {
        return Ok(p.shared_original());
    };
    if p.machine_body().is_none()
        || matches!(c.binary_exit, spec::BinaryExit::Return | spec::BinaryExit::MachineReturn)
        || c.postcondition.is_some()
        || c.requires.is_some()
        || c.outputs.is_empty()
        || c.spec_args.len() != scalar.params.len()
        || !c.spec_args.iter().all(|i| matches!(i, spec::Source::Register(_)))
        || !c
            .outputs
            .iter()
            .all(|(a, b)| matches!((a,b),(spec::Output::Register(_),spec::Output::Return(n)) if *n < values.len()))
        || binary
            .blocks
            .iter()
            .flat_map(|b| b.term.edges())
            .any(|e| e.block == BlockId(0))
        || block.insts.iter().any(|i| {
            !i.op.is_total_pure()
                && !matches!(i.op, Op::ReadMem(a) if c.binary_bus == c.spec_bus || a.width == Width::B8)
        })
    {
        return Ok(p.shared_original());
    }
    let mut model = binary.clone();
    let mut next = binary
        .blocks
        .iter()
        .flat_map(|b| b.params.iter().chain(b.insts.iter().flat_map(|i| &i.results)))
        .map(|r| r.id.0)
        .max()
        .unwrap_or(0);
    let mut rename = BTreeMap::new();
    for b in scalar.params.iter().chain(block.insts.iter().flat_map(|i| &i.results)) {
        next = next.checked_add(1).ok_or(Refusal::Budget("scalar SSA"))?;
        rename.insert(b.id, ValueId(next));
    }
    let operand = |v: &Operand| match v {
        Operand::Value(id) => Operand::Value(rename[id]),
        Operand::Imm(_) => v.clone(),
    };
    let mut prologue = Vec::new();
    for (param, src) in scalar.params.iter().zip(&c.spec_args) {
        let spec::Source::Register(reg) = src else {
            unreachable!()
        };
        prologue.push(Inst {
            op: Op::ReadReg(*reg, param.width),
            args: vec![],
            results: vec![ast::Binding {
                id: rename[&param.id],
                width: param.width,
            }],
        });
    }
    for i in &block.insts {
        let mut inst = i.clone();
        for r in &mut inst.results {
            r.id = rename[&r.id];
        }
        for a in &mut inst.args {
            *a = operand(a);
        }
        prologue.push(inst);
    }
    model.blocks[0].insts.splice(..0, prologue);
    for b in &mut model.blocks {
        if matches!(b.term, ast::Term::IndirectJump { .. }) {
            for &(a, out) in &c.outputs {
                let (spec::Output::Register(r), spec::Output::Return(n)) = (a, out) else {
                    unreachable!()
                };
                b.insts.push(Inst {
                    op: Op::WriteReg(r, scalar.returns[n]),
                    args: vec![operand(&values[n])],
                    results: vec![],
                });
            }
        }
    }
    OwnedVerifiedFunction::verify(model)
        .map(Arc::new)
        .map_err(|e| Refusal::Invalid(e.to_string()))
}

pub(super) type Bank = BTreeMap<RegId, Term>;
#[derive(Clone)]
pub(super) struct State {
    pub path: Term,
    pub regs: Bank,
    pub ram: Term,
    pub accesses: Vec<Touch>,
    pub(super) events: Vec<Event>,
}
#[derive(Clone, Copy)]
pub(super) struct Touch {
    pub at: Term,
    pub committed: Term,
    pub write: bool,
}
#[derive(Clone, Debug, Eq, PartialEq)]
enum Kind {
    Store(Access),
    Input(u32, Width),
}
#[derive(Clone)]
pub(super) struct Event {
    kind: Kind,
    data: Vec<Term>,
    memory: Option<Term>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Stop {
    Return(Vec<Term>),
    Fault(Term, Access, bool),
    Trap(TrapReason),
    Indirect(Term, Term),
}
pub(super) struct Outcome {
    pub state: State,
    pub stop: Stop,
    pub site: Site,
    pub locals: BTreeMap<ValueId, Term>,
}

pub(super) type SolvePath<'a> = dyn FnMut(&mut Solver, Term) -> Result<bool, Refusal> + 'a;
pub(super) struct PathHost<'a> {
    pub solve: &'a mut SolvePath<'a>,
    pub readonly: &'a [(u64, &'a [u8])],
    pub reads: Vec<Term>,
    pub losses: Vec<(Term,crate::path::Cause)>,
    pub inputs: Vec<crate::path::InputTerm>,
    pub stack: Vec<CallOccurrence>,
}

pub(super) struct Engine<'a> {
    pub s: Solver,
    pub scope: Rc<()>,
    pub plan: &'a Transition<'a>,
    pub map: spec::Contract,
    pub decisions: Vec<BindingDecision>,
    pub active: Vec<Address>,
    pub visited: BTreeSet<Address>,
    pub enabled: bool,
    pub path_host: Option<PathHost<'a>>,
    pub fresh: u64,
    work: usize,
    inputs: BTreeMap<(usize, Width), Term>,
}
pub(super) fn low(s: &mut Terms, t: Term, width: u32) -> Term {
    let n = s.width(t);
    if n > width {
        s.extract(t, width - 1, 0)
    } else {
        s.zext(t, width - n)
    }
}
pub(super) fn eq64(s: &mut Terms, t: Term, v: u64) -> Term {
    let n = s.width(t);
    if n < 64 && v >> n != 0 {
        return s.ff();
    }
    let b = s.bv_u64(v, n);
    s.eq(t, b)
}
pub(super) fn operand(s: &mut Terms, locals: &BTreeMap<ValueId, Term>, a: &Operand) -> Result<Term, Refusal> {
    match a {
        Operand::Imm(v) => Ok(word::constant(s, v)),
        Operand::Value(id) => locals.get(id).copied().ok_or(Refusal::UnsupportedOperation),
    }
}
impl<'a> Engine<'a> {
    pub fn new(plan: &'a Transition<'a>) -> Result<Self, Refusal> {
        let root = plan.bodies;
        let map = replay::environment::memory_contract(&root.domain, &root.observation.host)?;
        Ok(Self {
            s: Solver::with_config(Config {
                tick_limit: Some(50_000_000),
                ..Default::default()
            }),
            scope: Rc::new(()),
            plan,
            map,
            decisions: vec![],
            active: vec![],
            visited: BTreeSet::new(),
            enabled: false,
            path_host: None,
            fresh: 0,
            work: 1_000_000,
            inputs: BTreeMap::new(),
        })
    }
    pub fn spend(&mut self, n: usize) -> Result<(), Refusal> {
        self.work = self
            .work
            .checked_sub(n)
            .filter(|_| !self.s.over_limit())
            .ok_or(Refusal::Budget("transition work"))?;
        Ok(())
    }
    pub fn feasible(&mut self, path: Term) -> Result<bool, Refusal> {
        self.spend(1)?;
        if let Some(b) = self.s.bool_value(path) {
            return Ok(b);
        }
        if let Some(host) = &mut self.path_host {
            return (host.solve)(&mut self.s, path);
        }
        match self.s.check_sat_assuming(&[path]) {
            SolveResult::Unsat(_) => Ok(false),
            SolveResult::Sat(_) => Ok(true),
            SolveResult::Unknown(_) => Err(Refusal::Budget("transition solver")),
        }
    }
    pub fn require(&mut self, path: Term, property: Term, reason: Refusal) -> Result<(), Refusal> {
        let no = self.s.not(property);
        let bad = self.s.and2(path, no);
        if self.feasible(bad)? { Err(reason) } else { Ok(()) }
    }
    pub fn entry(&mut self) -> Result<State, Refusal> {
        let b = self.plan.bodies;
        let d = &b.domain;
        if !d.registers.is_sorted_by(|l, r| l.reg < r.reg)
            || !d.regions.is_sorted_by(|l, r| l.span < r.span)
        {
            return Err(Refusal::MappingMismatch);
        }
        let mut regs = Bank::new();
        for reg in &d.registers {
            reg.validate().map_err(Refusal::Invalid)?;
            let n = u32::from(reg.width.bits());
            if b.programs[&b.entry]
                .machine_body()
                .is_some_and(|m| m.registers.get(&reg.reg) != Some(&reg.width))
            {
                return Err(Refusal::AbiMismatch);
            }
            let x = match &reg.init {
                wire::RegisterInit::Fixed { bytes } => {
                    let bits = wire::decode_bits_le(reg.width, bytes).map_err(Refusal::Invalid)?;
                    crate::word::constant(&mut self.s, &bits)
                }
                wire::RegisterInit::Full | wire::RegisterInit::Range { .. } => {
                    self.s.declare_bv(&format!("entry_{}", reg.reg.0), n)
                }
            };
            regs.insert(reg.reg, x);
        }
        let mut st = State {
            path: self.s.tt(),
            regs,
            ram: self.s.declare_array("entry_ram", 64, 8),
            accesses: vec![],
            events: vec![],
        };
        st.path = self.domain(&st, d)?;
        if let StackPolicy::HiddenWindow { sp, below, align } = b.observation.host.stack {
            let x = *st.regs.get(&sp).ok_or(Refusal::AbiMismatch)?;
            let x = low(&mut self.s, x, 64);
            let bound = self.s.bv_u64(below.get(), 64);
            let room = self.s.bvuge(x, bound);
            let aligned = self.s.aligned(x, align.get());
            st.path = self.s.and(&[st.path, room, aligned]);
        }
        let assumptions = self.assumptions(&st, &b.premises)?;
        st.path = self.s.and2(st.path, assumptions);
        if !self.feasible(st.path)? {
            return Err(Refusal::UnprovedGuard);
        }
        Ok(st)
    }
    /// Both range constraints and initial fixed bits are call-site guards.
    /// Never reuse a region's initialization constraints after a write.
    pub fn domain(&mut self, st: &State, d: &wire::Domain) -> Result<Term, Refusal> {
        let mut g = self.s.tt();
        for reg in &d.registers {
            let x = *st.regs.get(&reg.reg).ok_or(Refusal::HostMismatch)?;
            let n = self.s.width(x);
            if n != u32::from(reg.width.bits()) {
                return Err(Refusal::HostMismatch);
            }
            match &reg.init {
                wire::RegisterInit::Full => {}
                wire::RegisterInit::Fixed { bytes } => {
                    let bits = wire::decode_bits_le(reg.width, bytes).map_err(Refusal::Invalid)?;
                    let c = crate::word::constant(&mut self.s, &bits);
                    let eq = self.s.eq(x, c);
                    g = self.s.and2(g, eq);
                }
                wire::RegisterInit::Range { lo, hi } => {
                    let lo = wire::decode_bits_le(reg.width, lo).map_err(Refusal::Invalid)?;
                    let hi = wire::decode_bits_le(reg.width, hi).map_err(Refusal::Invalid)?;
                    let a = crate::word::constant(&mut self.s, &lo);
                    let b = crate::word::constant(&mut self.s, &hi);
                    let (l, h) = (self.s.bvule(a, x), self.s.bvule(x, b));
                    g = self.s.and(&[g, l, h]);
                }
            }
        }
        for (i, r) in d.regions.iter().enumerate() {
            if r.kind == wire::RegionKind::MmioWrite {
                continue;
            }
            self.spend(r.bytes.len())?;
            let base = self.map.regions[i].absolute_base()?;
            for (j, &(fixed, free)) in r.bytes.iter().enumerate() {
                if free == 255 {
                    continue;
                }
                let at = self.s.bv_u64(base + j as u64, 64);
                let v = self.s.select(st.ram, at);
                let mask = self.s.bv_u64(u64::from(!free), 8);
                let bits = self.s.bvand(v, mask);
                let valid = eq64(&mut self.s, bits, u64::from(fixed));
                g = self.s.and2(g, valid);
            }
        }
        Ok(g)
    }
    pub fn original(&mut self, entry: &State) -> Result<Vec<Outcome>, Refusal> {
        let b = self.plan.bodies;
        self.visited.insert(b.entry);
        self.active.push(b.entry);
        let paths = self.run(
            b.entry,
            b.programs[&b.entry].original().function(),
            entry.clone(),
            BlockId(0),
            &[],
        )?;
        self.active.pop();
        self.cover(entry, &paths)?;
        Ok(paths)
    }
    pub fn cover(&mut self, entry: &State, paths: &[Outcome]) -> Result<(), Refusal> {
        let mut covered = self.s.ff();
        for end in paths {
            covered = self.s.or2(covered, end.state.path);
        }
        self.require(entry.path, covered, Refusal::UnavailableProof)
    }
    /// Check every feasible exit pair, not just paths on which both return.
    pub fn compare(&mut self, entry: &State, left: &[Outcome], right: &[Outcome]) -> Result<(), Refusal> {
        self.cover(entry, left)?;
        self.cover(entry, right)?;
        self.spend(left.len().saturating_mul(right.len()))?;
        let x = self.s.declare_bv("arbitrary_difference_byte", 64);
        for l in left {
            for r in right {
                let path = self.s.and2(l.state.path, r.state.path);
                if !self.feasible(path)? {
                    continue;
                }
                let mut eq = Vec::new();
                let s = &mut self.s;
                let mut equal = |a: Term, b: Term| -> Result<(), Refusal> {
                    if s.sort(a) != s.sort(b) {
                        return Err(Refusal::UnavailableProof);
                    }
                    eq.push(s.eq(a, b));
                    Ok(())
                };
                match (&l.stop, &r.stop) {
                    (Stop::Return(a), Stop::Return(b)) if a.len() == b.len() => {
                        for (&x, &y) in a.iter().zip(b) {
                            equal(x, y)?
                        }
                    }
                    (Stop::Fault(a, i, w), Stop::Fault(b, j, v)) if (i, w) == (j, v) => equal(*a, *b)?,
                    (Stop::Indirect(a, b), Stop::Indirect(c, d)) => {
                        equal(*a, *c)?;
                        equal(*b, *d)?
                    }
                    (Stop::Trap(a), Stop::Trap(b)) if a == b => (),
                    _ => return Err(Refusal::UnavailableProof),
                }
                let (a, b) = (&l.state, &r.state);
                if a.regs.keys().ne(b.regs.keys()) || a.events.len() != b.events.len() {
                    return Err(Refusal::UnavailableProof);
                }
                for (&reg, &v) in &a.regs {
                    equal(v, b.regs[&reg])?;
                }
                for (a, b) in a.events.iter().zip(&b.events) {
                    if a.kind != b.kind || a.data.len() != b.data.len() {
                        return Err(Refusal::UnavailableProof);
                    }
                    for (&v, &w) in a.data.iter().zip(&b.data) {
                        equal(v, w)?;
                    }
                }
                for (m, n) in std::iter::once((a.ram, b.ram)).chain(
                    a.events
                        .iter()
                        .zip(&b.events)
                        .filter_map(|(a, b)| a.memory.zip(b.memory)),
                ) {
                    if m != n {
                        let (u, v) = (s.select(m, x), s.select(n, x));
                        eq.push(s.eq(u, v));
                    }
                }
                let same = s.and(&eq);
                self.require(path, same, Refusal::UnavailableProof)?;
            }
        }
        Ok(())
    }
}
