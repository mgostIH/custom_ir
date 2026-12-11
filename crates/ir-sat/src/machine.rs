//! Exact, bounded one-tick projection for reset machines. Every feasible path must
//! return; unsupported effects, exhausted fuel and solver limits are not equivalence.
use crate::{
    path::{
        Limits,
        query::{Answer, Queries, QueryBudget},
    },
    word,
};
use ir_core::ast::{
    Binary, BlockId, Edge, Endian, Function, Op, Operand, RegId, Term as Exit, ValueId, Width,
};
use sat_smt::{Config, RomId, RomTable, Solver, Term, Terms};
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Clone, Debug)]
pub enum Domain {
    Values(Vec<u64>),
    Range(u64, u64),
}
impl Domain {
    pub fn contains(&self, n: u64) -> bool {
        match self {
            Self::Range(a, b) => (*a..=*b).contains(&n),
            Self::Values(v) => v.contains(&n),
        }
    }
}
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Comparison {
    Eq,
    Less,
    SignedLess,
}
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Predicate {
    pub axis: usize,
    pub comparison: Comparison,
    pub constant: u64,
}
impl Predicate {
    pub fn holds(self, letter: &[u64], widths: &[Width]) -> bool {
        let x = letter[self.axis];
        let k = self.constant;
        match self.comparison {
            Comparison::Eq => x == k,
            Comparison::Less => x < k,
            Comparison::SignedLess => {
                let sign = 1u64 << (widths[self.axis].bits() - 1);
                (x ^ sign) < (k ^ sign)
            }
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Label {
    pub next: u64,
    pub calls: Vec<u64>,
}
pub enum Hypothesis {
    Leaf(Label),
    Split(Predicate, Box<[Self; 2]>),
}
impl Hypothesis {
    pub fn get(&self, letter: &[u64], widths: &[Width]) -> &Label {
        match self {
            Self::Leaf(label) => label,
            Self::Split(p, kids) => kids[usize::from(p.holds(letter, widths))].get(letter, widths),
        }
    }
    fn agrees(&self, t: &mut Terms, axes: &[Term], end: &Return) -> Result<Term, String> {
        Ok(match self {
            Self::Leaf(label) => {
                if end.calls == label.calls && fits(label.next, t.width(end.state)) {
                    let expected = t.bv_u64(label.next, t.width(end.state));
                    t.eq(expected, end.state)
                } else {
                    t.ff()
                }
            }
            Self::Split(p, kids) => {
                let x = *axes.get(p.axis).ok_or("invalid hypothesis axis")?;
                if !fits(p.constant, t.width(x)) {
                    return Err("invalid hypothesis constant".into());
                }
                let k = t.bv_u64(p.constant, t.width(x));
                let cond = match p.comparison {
                    Comparison::Eq => t.eq(x, k),
                    Comparison::Less => t.bvult(x, k),
                    Comparison::SignedLess => t.bvslt(x, k),
                };
                let no = kids[0].agrees(t, axes, end)?;
                let yes = kids[1].agrees(t, axes, end)?;
                t.ite(cond, yes, no)
            }
        })
    }
}
fn fits(v: u64, w: u32) -> bool {
    w == 64 || (w < 64 && v < (1u64 << w))
}

/// Checked machine inputs; cell `i` reads axis `i`. Remaining axes model abstract call results.
pub struct Tick<'a> {
    pub bodies: &'a BTreeMap<u64, Function>,
    pub entry: u64,
    pub abstract_calls: &'a BTreeSet<u64>,
    pub results: &'a BTreeMap<(u64, BlockId), usize>,
    pub link: RegId,
    pub result: RegId,
    pub registers: &'a BTreeMap<RegId, u64>,
    pub state: (u64, Width),
    pub initial_state: u64,
    pub endian: Endian,
    pub memory: &'a [(u64, Width, u64)],
    pub cells: &'a [u64],
    pub axes: &'a [(Width, Domain)],
    pub immutable: &'a [(u64, Vec<u8>)],
}
struct Return {
    guard: Term,
    state: Term,
    calls: Vec<u64>,
}
pub struct Oracle {
    q: Queries<'static>,
    axes: Vec<Term>,
    ends: Vec<Return>,
    hints: BTreeSet<Predicate>,
}
#[derive(Clone)]
struct Frame {
    pc: u64,
    at: BlockId,
    link: Term,
    values: HashMap<ValueId, Term>,
}
impl Frame {
    fn operand(&self, t: &mut Terms, o: &Operand) -> Term {
        match o {
            Operand::Imm(b) => word::constant(t, b),
            Operand::Value(id) => self.values[id],
        }
    }
    fn enter(&mut self, t: &mut Terms, f: &Function, edge: &Edge) {
        let args: Vec<_> = edge.args.iter().map(|o| self.operand(t, o)).collect();
        self.values.extend(
            f.blocks[edge.block.0 as usize]
                .params
                .iter()
                .map(|b| b.id)
                .zip(args),
        );
        self.at = edge.block;
    }
}
#[derive(Clone)]
struct Path {
    guard: Term,
    ram: Term,
    regs: BTreeMap<RegId, Term>,
    calls: Vec<u64>,
    frame: Frame,
    callers: Vec<Frame>,
    fuel: usize,
}
fn resize(t: &mut Terms, x: Term, width: u32) -> Term {
    let w = t.width(x);
    if w > width {
        t.extract(x, width - 1, 0)
    } else {
        t.zext(x, width - w)
    }
}
fn offset(t: &mut Terms, base: Term, i: u32) -> Term {
    let k = t.bv_u64(i.into(), 64);
    t.bvadd(base, k)
}
fn store(t: &mut Terms, mut ram: Term, addr: Term, data: Term, endian: Endian) -> Term {
    let n = t.width(data) / 8;
    for i in 0..n {
        let lo = 8 * if endian == Endian::Big { n - 1 - i } else { i };
        let byte = t.extract(data, lo + 7, lo);
        let a = offset(t, addr, i);
        ram = t.store(ram, a, byte);
    }
    ram
}
fn load(t: &mut Terms, ram: Term, addr: Term, w: Width, endian: Endian, rom: &[RomId]) -> Term {
    let n = u32::from(w.bits()) / 8;
    let mut value = None;
    for i in 0..n {
        let a = offset(t, addr, if endian == Endian::Big { i } else { n - 1 - i });
        let mut b = t.select(ram, a);
        for &r in rom.iter().rev() {
            let inside = t.rom_in_bounds(r, a, 1);
            let v = t.rom_read(r, a, 1, sat_smt::Endian::Little);
            b = t.ite(inside, v, b);
        }
        value = Some(value.map_or(b, |hi| t.concat(hi, b)));
    }
    value.expect("validated byte width")
}
fn bytes(w: Width) -> Result<u32, String> {
    match w.bits() {
        8 | 16 | 32 | 64 => Ok(u32::from(w.bits()) / 8),
        _ => Err("unmodeled machine cell width".into()),
    }
}
impl Oracle {
    pub fn hints(&self) -> &BTreeSet<Predicate> {
        &self.hints
    }
    fn feasible(&mut self, guard: Term) -> Result<bool, String> {
        if let Some(b) = self.q.terms().bool_value(guard) {
            return Ok(b);
        }
        match self.q.solve(&[guard])? {
            Answer::Sat(_) => Ok(true),
            Answer::Unsat => Ok(false),
            Answer::Unknown(e) => Err(format!("incomplete tick projection: {e:?}")),
        }
    }
    fn require(&mut self, guard: Term, ok: Term, why: &str) -> Result<(), String> {
        let t = self.q.terms();
        let bad = t.not(ok);
        let bad = t.and2(guard, bad);
        if self.feasible(bad)? {
            return Err(format!("incomplete tick projection: {why}"));
        }
        Ok(())
    }
    pub fn encode(c: &Tick<'_>) -> Result<Self, String> {
        let limits = Limits::default();
        let solver = Solver::with_config(Config {
            gate_limit: limits.max_gates as u64,
            term_limit: 200_000,
            ..Default::default()
        });
        let mut me = Self {
            q: Queries::from_budget(solver, QueryBudget::new(limits.max_calls, limits.max_ticks)),
            axes: vec![],
            ends: vec![],
            hints: BTreeSet::new(),
        };
        let mut checked = BTreeSet::new();
        let t = me.q.terms();
        let zero = t.bv_u64(0, 8);
        let mut ram = t.const_array(64, zero);
        let mut domain = t.tt();
        if c.axes.len() > 128 || c.cells.len() > c.axes.len() {
            return Err("input axis budget or invalid cells".into());
        }
        for (i, (width, set)) in c.axes.iter().enumerate() {
            let w = u32::from(width.bits());
            if w > 64 {
                return Err("input width above 64".into());
            }
            let x = t.declare_bv(&format!("axis{i}"), w);
            me.axes.push(x);
            let valid = match set {
                Domain::Range(lo, hi) if lo <= hi && fits(*hi, w) => {
                    let l = t.bv_u64(*lo, w);
                    let h = t.bv_u64(*hi, w);
                    let a = t.bvule(l, x);
                    let b = t.bvule(x, h);
                    t.and2(a, b)
                }
                Domain::Values(v)
                    if !v.is_empty() && v.len() <= 1024 && v.iter().all(|n| fits(*n, w)) =>
                {
                    let mut acc = t.ff();
                    for &n in v {
                        let k = t.bv_u64(n, w);
                        let same = t.eq(x, k);
                        acc = t.or2(acc, same);
                    }
                    acc
                }
                Domain::Values(_) | Domain::Range(..) => {
                    return Err("empty, out-of-width or oversized input domain".into());
                }
            };
            domain = t.and2(domain, valid);
        }
        for (addr, w, v) in
            c.memory
                .iter()
                .copied()
                .chain(std::iter::once((c.state.0, c.state.1, c.initial_state)))
        {
            let n = bytes(w)?;
            if addr.checked_add(u64::from(n - 1)).is_none() || !fits(v, w.bits().into()) {
                return Err("invalid reset cell".into());
            }
            let a = t.bv_u64(addr, 64);
            let data = t.bv_u64(v, w.bits().into());
            ram = store(t, ram, a, data, c.endian);
        }
        for (i, &addr) in c.cells.iter().enumerate() {
            let n = bytes(c.axes[i].0)?;
            if addr.checked_add(u64::from(n - 1)).is_none() {
                return Err("input cell wraps".into());
            }
            let a = t.bv_u64(addr, 64);
            ram = store(t, ram, a, me.axes[i], c.endian);
        }
        if c.immutable.iter().map(|(_, d)| d.len()).sum::<usize>() > limits.max_table_cells {
            return Err("immutable byte budget exceeded".into());
        }
        let rom: Vec<_> = c
            .immutable
            .iter()
            .map(|(base, data)| t.add_rom(RomTable::new(*base, data.as_slice())))
            .collect();
        let regs: BTreeMap<_, _> = c
            .registers
            .iter()
            .map(|(&id, &v)| (id, t.bv_u64(v, 64)))
            .collect();
        let zero = t.bv_u64(0, 64);
        let frame = Frame {
            pc: c.entry,
            at: BlockId(0),
            link: *regs.get(&c.link).unwrap_or(&zero),
            values: HashMap::new(),
        };
        let mut pending = vec![Path {
            guard: domain,
            ram,
            regs,
            calls: vec![],
            frame,
            callers: vec![],
            fuel: 10_000,
        }];
        let mut work = 0;
        while let Some(mut p) = pending.pop() {
            let pc = p.frame.pc;
            let f = c
                .bodies
                .get(&pc)
                .ok_or_else(|| format!("open body {pc:#x}"))?;
            if checked.insert(pc) {
                ir_core::verify::verify(f)?;
                if !f.params.is_empty() {
                    return Err("machine functions take no SSA parameters".into());
                }
            }
            let at = p.frame.at;
            let b = &f.blocks[at.0 as usize];
            let cost = b.insts.len() + 1;
            work += cost;
            p.fuel = p.fuel.checked_sub(cost).ok_or_else(|| {
                format!("incomplete tick: loop/instruction budget at {pc:#x} {at:?}")
            })?;
            if work > 100_000 || me.q.terms().over_limit() {
                return Err("incomplete tick: path/term budget".into());
            }
            for i in &b.insts {
                let t = me.q.terms();
                let args: Vec<_> = i.args.iter().map(|a| p.frame.operand(t, a)).collect();
                let vals = match i.op {
                    Op::ReadReg(id, w) if w.bits() <= 64 => vec![resize(
                        t,
                        *p.regs.get(&id).unwrap_or(&zero),
                        w.bits().into(),
                    )],
                    Op::WriteReg(id, w) if w.bits() <= 64 => {
                        p.regs.insert(id, resize(t, args[0], 64));
                        continue;
                    }
                    Op::ReadMem(access) | Op::WriteMem(access) => {
                        let n = bytes(access.width)?;
                        let a = resize(t, args[0], 64);
                        let aligned = t.aligned(a, access.align.into());
                        let max = t.bv_u64(u64::MAX - u64::from(n - 1), 64);
                        let fits = t.bvule(a, max);
                        let ok = t.and2(aligned, fits);
                        me.require(p.guard, ok, "misaligned or wrapping memory access")?;
                        let t = me.q.terms();
                        if args.len() == 1 {
                            vec![load(t, p.ram, a, access.width, access.endian, &rom)]
                        } else {
                            let mut hit = t.ff();
                            for i in 0..n {
                                let addr = offset(t, a, i);
                                for &r in &rom {
                                    let inside = t.rom_in_bounds(r, addr, 1);
                                    hit = t.or2(hit, inside);
                                }
                            }
                            let mutable = t.not(hit);
                            me.require(p.guard, mutable, "write to immutable bytes")?;
                            p.ram = store(me.q.terms(), p.ram, a, args[1], access.endian);
                            continue;
                        }
                    }
                    Op::Fp(op) => {
                        let fp = word::lower_fp(t, op, &args)?;
                        let trap = t.or2(fp.rounding_trap, fp.subnormal_trap);
                        let ok = t.not(trap);
                        me.require(p.guard, ok, "floating-point trap")?;
                        fp.results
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
                    | Op::ByteSelect => {
                        let op = &i.op;
                        if let Op::Binary(b) = op
                            && (b.is_comparison() || *b == Binary::Sub)
                        {
                            mine(t, &me.axes, *b, &args, &mut me.hints);
                        }
                        word::lower(t, op, &args)?
                    }
                    Op::ReadReg(..)
                    | Op::WriteReg(..)
                    | Op::ReadInput(..)
                    | Op::Havoc(_)
                    | Op::Trap(_)
                    | Op::Barrier(_)
                    | Op::DeviceRead(..)
                    | Op::DeviceWrite(..) => {
                        let op = &i.op;
                        return Err(format!(
                            "incomplete tick: unmodeled {op:?} at {pc:#x} {at:?}"
                        ));
                    }
                };
                p.frame
                    .values
                    .extend(i.results.iter().map(|r| r.id).zip(vals));
            }
            let t = me.q.terms();
            match &b.term {
                Exit::BranchIf { cond, yes, no } => {
                    let bit = p.frame.operand(t, cond);
                    let yes_bit = word::is_set(t, bit);
                    if let Some(taken) = t.bool_value(yes_bit) {
                        p.frame.enter(t, f, if taken { yes } else { no });
                        pending.push(p);
                        continue;
                    }
                    if let Some(axis) = me.axes.iter().position(|&x| x == bit) {
                        me.hints.insert(Predicate {
                            axis,
                            comparison: Comparison::Eq,
                            constant: 1,
                        });
                    }
                    let no_bit = t.not(yes_bit);
                    let y = t.and2(p.guard, yes_bit);
                    let n = t.and2(p.guard, no_bit);
                    match (me.feasible(y)?, me.feasible(n)?) {
                        (true, true) => {
                            let mut other = p.clone();
                            other.guard = n;
                            other.frame.enter(me.q.terms(), f, no);
                            pending.push(other);
                            p.guard = y;
                            p.frame.enter(me.q.terms(), f, yes);
                        }
                        (true, false) => p.frame.enter(me.q.terms(), f, yes),
                        (false, true) => p.frame.enter(me.q.terms(), f, no),
                        (false, false) => continue,
                    }
                }
                Exit::Jump(e) => p.frame.enter(t, f, e),
                Exit::Call {
                    context,
                    target,
                    continuation,
                } => {
                    let (Operand::Imm(ctx), Operand::Imm(dest)) = (context, target) else {
                        return Err("open indirect call".into());
                    };
                    if ctx.low_u64() != 0 {
                        return Err("open call context".into());
                    }
                    let dest = dest.low_u64();
                    p.calls.push(dest);
                    p.frame.enter(t, f, continuation);
                    if c.abstract_calls.contains(&dest) {
                        if let Some(&j) = c.results.get(&(pc, at)) {
                            let x = *me.axes.get(j).ok_or("invalid call return axis")?;
                            p.regs.insert(c.result, resize(t, x, 64));
                        }
                    } else {
                        if p.callers.len() >= 6 {
                            return Err("incomplete tick: helper depth exceeded".into());
                        }
                        let callee = Frame {
                            pc: dest,
                            at: BlockId(0),
                            link: *p.regs.get(&c.link).unwrap_or(&zero),
                            values: HashMap::new(),
                        };
                        p.callers.push(std::mem::replace(&mut p.frame, callee));
                    }
                }
                Exit::TrapExit(reason) => {
                    return Err(format!("incomplete tick: reachable trap {reason:?}"));
                }
                Exit::Return(_) | Exit::IndirectJump { .. } => {
                    if let Exit::IndirectJump { context, target } = &b.term {
                        let ctx = p.frame.operand(t, context);
                        let dst = p.frame.operand(t, target);
                        let dst = resize(t, dst, 64);
                        let ctx = resize(t, ctx, 32);
                        let zero = t.bv_u64(0, 32);
                        let normal = t.eq(ctx, zero);
                        let link = t.eq(dst, p.frame.link);
                        let ok = t.and2(normal, link);
                        me.require(p.guard, ok, "open indirect jump")?;
                    }
                    if let Some(caller) = p.callers.pop() {
                        p.frame = caller;
                    } else {
                        let t = me.q.terms();
                        let a = t.bv_u64(c.state.0, 64);
                        let state = load(t, p.ram, a, c.state.1, c.endian, &rom);
                        me.ends.push(Return {
                            guard: p.guard,
                            state,
                            calls: p.calls,
                        });
                        continue;
                    }
                }
            }
            pending.push(p);
        }
        if me.ends.is_empty() {
            return Err("incomplete tick: no normal exit".into());
        }
        Ok(me)
    }
    /// A distinguishing input and the IR outcome. Not a published witness until replayed.
    pub fn distinguish(&mut self, h: &Hypothesis) -> Result<Option<(Vec<u64>, Label)>, String> {
        let t = self.q.terms();
        let mut bad = t.ff();
        for end in &self.ends {
            let same = h.agrees(t, &self.axes, end)?;
            let diff = t.not(same);
            let here = t.and2(end.guard, diff);
            bad = t.or2(bad, here);
        }
        match self.q.solve(&[bad])? {
            Answer::Unsat => Ok(None),
            Answer::Unknown(e) => Err(format!("incomplete equivalence query: {e:?}")),
            Answer::Sat(model) => {
                let t = self.q.terms();
                let value = |x| {
                    model
                        .eval_bv(t, x)
                        .map(|v| v.low_u64())
                        .ok_or("incomplete bitvector model")
                };
                let letter = self
                    .axes
                    .iter()
                    .map(|&x| value(x))
                    .collect::<Result<_, _>>()?;
                let end = self
                    .ends
                    .iter()
                    .find(|e| model.eval_bool(t, e.guard) == Some(true))
                    .ok_or("model has no return")?;
                Ok(Some((
                    letter,
                    Label {
                        next: value(end.state)?,
                        calls: end.calls.clone(),
                    },
                )))
            }
        }
    }
}
/// Hint mining affects convergence only. Every fitted split is checked by the miter.
fn mine(t: &mut Terms, axes: &[Term], op: Binary, args: &[Term], out: &mut BTreeSet<Predicate>) {
    for (reverse, (&x, &k)) in [(false, (&args[0], &args[1])), (true, (&args[1], &args[0]))] {
        let Some(k) = t.bv_value(k).map(|v| v.low_u64()) else {
            continue;
        };
        if t.bv_value(x).is_some() {
            continue;
        }
        for (axis, &a) in axes.iter().enumerate() {
            let w = t.width(a);
            let Some(extra) = t.width(x).checked_sub(w) else {
                continue;
            };
            if t.sext(a, extra) != x && t.zext(a, extra) != x {
                continue;
            }
            let mask = u64::MAX >> (64 - w);
            let constant = k & mask;
            let (comparison, bump) = match op {
                Binary::Eq | Binary::Ne => (Comparison::Eq, false),
                Binary::SLt | Binary::SLe => {
                    (Comparison::SignedLess, reverse ^ (op == Binary::SLe))
                }
                Binary::ULt | Binary::ULe => (Comparison::Less, reverse ^ (op == Binary::ULe)),
                // The sign of a difference changes around equality, even if a
                // later conversion hides the comparison (e.g. conversion to FP).
                Binary::Sub => (Comparison::SignedLess, reverse),
                Binary::Add
                | Binary::Mul
                | Binary::UDiv
                | Binary::SDiv
                | Binary::URem
                | Binary::SRem
                | Binary::And
                | Binary::Or
                | Binary::Xor
                | Binary::Shl
                | Binary::LShr
                | Binary::AShr
                | Binary::Rol
                | Binary::Ror => continue,
            };
            out.insert(Predicate {
                axis,
                comparison,
                constant: constant.wrapping_add(u64::from(bump)) & mask,
            });
        }
    }
}
