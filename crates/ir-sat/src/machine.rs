//! Exact, bounded one-tick projection for reset machines. Every feasible path must
//! return; unsupported effects, exhausted fuel and solver limits are not equivalence.
pub mod learning;
use arch_common::call::{ReturnBoundary, ReturnStorage, TokenRule};
use crate::{
    path::{
        Limits,
        query::{Answer, Queries, QueryBudget},
    },
    word,
};
use ir_core::{
    ast::{Binary, BlockId, ContextId, Edge, Endian, Function, Op, Operand, RegId, Term as Exit, ValueId, Width},
    provenance::Address,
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
    BitSet,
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
            Comparison::BitSet => x & k != 0,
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
    pub next: Vec<u64>,
    pub observed: Vec<u64>,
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
                if end.calls != label.calls || end.states.len() != label.next.len()
                    || end.observed.len() != label.observed.len()
                {
                    return Ok(t.ff());
                }
                let mut same = t.tt();
                for (&term, &value) in end.states.iter().zip(&label.next)
                    .chain(end.observed.iter().zip(&label.observed))
                {
                    let width = t.width(term);
                    if !fits(value, width) { return Ok(t.ff()); }
                    let expected = t.bv_u64(value, width);
                    let equal = t.eq(expected, term);
                    same = t.and2(same, equal);
                }
                same
            }
            Self::Split(p, kids) => {
                let x = *axes.get(p.axis).ok_or("invalid hypothesis axis")?;
                if !fits(p.constant, t.width(x)) {
                    return Err("invalid hypothesis constant".into());
                }
                let k = t.bv_u64(p.constant, t.width(x));
                let cond = match p.comparison {
                    Comparison::Eq => t.eq(x, k),
                    Comparison::BitSet => {
                        let masked = t.bvand(x, k);
                        let zero = t.bv_u64(0, t.width(x));
                        let clear = t.eq(masked, zero);
                        t.not(clear)
                    }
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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Location {
    Ram(u64),
    Register(RegId),
}

#[derive(Clone, Copy, Debug)]
pub enum TickReturn {
    Machine { boundary: ReturnBoundary, reset: ResetPolicy },
    SyntheticLink { reg: RegId, context: ContextId },
}

/// Invocation policy, not a second ABI. Stack alignment applies *after* RET.
#[derive(Clone, Copy, Debug)]
pub struct ResetPolicy {
    pub sentinel: u64,
    pub alignment: u16,
}

impl ResetPolicy {
    pub fn after(self, entry: u64, adjust: u16) -> Result<u64, String> {
        let after = entry.checked_add(u64::from(adjust)).ok_or("ABI stack pointer wraps on return")?;
        if !self.alignment.is_power_of_two() || !after.is_multiple_of(u64::from(self.alignment)) {
            return Err("misaligned ABI stack entry".into());
        }
        Ok(after)
    }

    fn disjoint(reg: RegId, target: Address, tagged: u64, states: &[(Location, Width)], inputs: &[Location],
        bodies: &BTreeMap<u64, Function>, tails: &BTreeMap<Address, u64>) -> Result<(), String> {
        let reserved = Location::Register(reg);
        if states.iter().any(|&(loc, _)| loc == reserved) || inputs.contains(&reserved) {
            return Err("state or input overlaps the return register or ABI stack pointer".into());
        }
        if tails.contains_key(&target) || bodies.contains_key(&tagged) {
            return Err("return token collides with admitted code".into());
        }
        Ok(())
    }
}

impl TickReturn {
    pub fn storage(self) -> ReturnStorage {
        match self {
            Self::Machine { boundary, .. } => boundary.storage(),
            Self::SyntheticLink { reg, .. } => ReturnStorage::Link { reg },
        }
    }

    pub fn stack(self) -> Option<(RegId, Width, Endian, u16, ResetPolicy)> {
        let Self::Machine { boundary, reset } = self else { return None };
        let ReturnStorage::Stack { sp, width, endian, adjust, .. } = boundary.storage() else { return None };
        Some((sp, width, endian, adjust, reset))
    }

    fn rule(self) -> TokenRule {
        match self {
            Self::Machine { boundary, .. } => boundary.rule(),
            Self::SyntheticLink { context, .. } => TokenRule::Exact { context },
        }
    }

    pub fn target(self, raw: u64) -> Result<Address, String> {
        match self {
            Self::SyntheticLink { context, .. } => Ok(Address { pc: raw, context }),
            Self::Machine { boundary, .. } => boundary.capture(raw).and_then(|token| boundary.decode(token))
                .map(|pc| pc.address()).map_err(|e| e.to_string()),
        }
    }

    pub fn validate_reset(self, registers: &BTreeMap<RegId, u64>, states: &[(Location, Width)],
        inputs: &[Location], context: ContextId, bodies: &BTreeMap<u64, Function>, tails: &BTreeMap<Address, u64>,
    ) -> Result<(), String> {
        if let TokenRule::Exact { context: expected } = self.rule() && expected != context {
            return Err("wrong return context".into());
        }
        let (reg, raw) = if let Some((sp, _, _, adjust, reset)) = self.stack() {
            let Self::Machine { boundary, .. } = self else { unreachable!() };
            let congruence = boundary.target().abi().entry_stack_congruence();
            if reset.alignment != congruence.modulus { return Err("invalid ABI stack alignment".into()); }
            reset.after(registers.get(&sp).copied().unwrap_or_default(), adjust)?;
            (sp, reset.sentinel)
        } else {
            let ReturnStorage::Link { reg } = self.storage() else { unreachable!() };
            (reg, registers.get(&reg).copied().unwrap_or(0))
        };
        let target = self.target(raw)?;
        let tagged = match self.rule() {
            TokenRule::Interwork { thumb, tag_bit, .. } if target.context == thumb => target.pc | (1 << tag_bit),
            TokenRule::Exact { .. } | TokenRule::Interwork { .. } => target.pc,
        };
        ResetPolicy::disjoint(reg, target, tagged, states, inputs, bodies, tails)
    }

    fn link_token(self, regs: &BTreeMap<RegId, Term>, zero: Term) -> Term {
        let ReturnStorage::Link { reg } = self.storage() else { unreachable!("stack frame") };
        regs.get(&reg).copied().unwrap_or(zero)
    }

    fn matches(self, t: &mut Terms, frame: &Frame, context: Term, target: Term) -> Term {
        let (mode, pc) = match self.rule() {
            TokenRule::Exact { context } => (t.bv_u64(context.0.into(), 32), frame.token),
            TokenRule::Interwork { arm, thumb, tag_bit, arm_mask, thumb_mask } => {
                let bit = t.extract(frame.token, tag_bit.into(), tag_bit.into());
                let is_thumb = word::is_set(t, bit);
                let arm = t.bv_u64(arm.0.into(), 32);
                let thumb = t.bv_u64(thumb.0.into(), 32);
                let mask_arm = t.bv_u64(arm_mask, 64);
                let mask_thumb = t.bv_u64(thumb_mask, 64);
                let mask = t.ite(is_thumb, mask_thumb, mask_arm);
                (t.ite(is_thumb, thumb, arm), t.bvand(frame.token, mask))
            }
        };
        let same_ctx = t.eq(context, mode);
        let same_pc = t.eq(target, pc);
        let same = t.and2(same_ctx, same_pc);
        if let Self::Machine { boundary, .. } = self {
            let valid = match boundary.target().profile().isa() {
                arch_common::Isa::MipsO32 => t.aligned(pc, 4),
                arch_common::Isa::Gba => {
                    let limit = t.bv_u64(u32::MAX.into(), 64);
                    t.bvule(pc, limit)
                }
                arch_common::Isa::X86_64 => {
                    let low = t.extract(pc, 47, 0);
                    let full = t.sext(low, 16);
                    t.eq(pc, full)
                }
            };
            t.and2(same, valid)
        } else { same }
    }
}

/// Checked machine inputs; cell `i` reads axis `i`. Remaining axes model abstract call results.
pub struct Tick<'a> {
    pub bodies: &'a BTreeMap<u64, Function>,
    pub entry: u64,
    pub abstract_calls: &'a BTreeSet<u64>,
    pub results: &'a BTreeMap<(u64, BlockId), usize>,
    pub return_address: TickReturn,
    pub entry_context: ContextId,
    pub calls: &'a BTreeMap<(u64, BlockId), (u64, ContextId)>,
    pub continuations: &'a BTreeMap<(u64, BlockId), u64>,
    pub tails: &'a BTreeMap<Address, u64>,
    pub result: RegId,
    pub registers: &'a BTreeMap<RegId, u64>,
    pub states: &'a [(Location, Width)],
    pub observe: &'a [(Location, Width)],
    pub layout: Option<&'a ir_core::observation::ReplayLayout>,
    pub initial_state: &'a [u64],
    pub endian: Endian,
    pub memory: &'a [(u64, Width, u64)],
    pub cells: &'a [Location],
    pub initial_data: &'a [(u64, Vec<u8>)],
    pub axes: &'a [(Width, Domain)],
    pub immutable: &'a [(u64, Vec<u8>)],
    /// Write-only restrictions for cached decoded instructions. Do not supply
    /// read values or overlay them on the symbolic RAM.
    pub protected_code: &'a [(u64, usize)],
}
struct Return {
    guard: Term,
    states: Vec<Term>,
    observed: Vec<Term>,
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
    token: Term,
    stack: Option<(Term, Term)>,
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
    valid: BTreeMap<ir_core::observation::StatusSlot, Term>,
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
struct Rom<'a> {
    spans: &'a [(u64, Vec<u8>)],
    windows: BTreeMap<(usize, usize, usize), RomId>,
    complete: BTreeSet<(usize, usize, usize)>,
    overlaps: BTreeMap<Term, bool>,
    remaining: usize,
}

fn in_span(t: &mut Terms, addr: Term, base: u64, len: usize) -> Term {
    if len == 0 { return t.ff(); }
    let first = t.bv_u64(base, 64);
    let last = t.bv_u64(base + (len - 1) as u64, 64);
    let above = t.bvule(first, addr);
    let below = t.bvule(addr, last);
    t.and2(above, below)
}
fn bytes(w: Width) -> Result<u32, String> {
    match w.bits() {
        8 | 16 | 32 | 64 => Ok(u32::from(w.bits()) / 8),
        _ => Err("unmodeled machine cell width".into()),
    }
}

fn validate_cell(at: Location, width: Width) -> Result<(), String> {
    match at {
        Location::Ram(addr) => {
            addr.checked_add(u64::from(bytes(width)? - 1)).ok_or("machine RAM cell wraps")?;
        }
        Location::Register(_) if !(1..=64).contains(&width.bits()) => {
            return Err("invalid machine register cell width".into());
        }
        Location::Register(_) => {}
    }
    Ok(())
}

fn write_cell(t: &mut Terms, ram: &mut Term, regs: &mut BTreeMap<RegId, Term>, at: Location,
    data: Term, endian: Endian) -> Result<(), String>
{
    validate_cell(at, Width::new(t.width(data) as u16).ok_or("invalid machine cell width")?)?;
    match at {
        Location::Ram(addr) => {
            let addr = t.bv_u64(addr, 64);
            *ram = store(t, *ram, addr, data, endian);
        }
        Location::Register(reg) => {
            let width = t.width(data);
            let data = if width == 64 { data } else {
                let zero = t.bv_u64(0, 64);
                let old = t.extract(*regs.get(&reg).unwrap_or(&zero), 63, width);
                t.concat(old, data)
            };
            regs.insert(reg, data);
        }
    }
    Ok(())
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

    fn load(&mut self, p: &Path, addr: Term, width: Width, endian: Endian, rom: &mut Rom<'_>) -> Result<Term, String> {
        let n = bytes(width)?;
        let t = self.q.terms();
        let mut bytes = [(addr, addr); 8];
        let bytes = &mut bytes[..n as usize];
        let concrete = t.bv_value(addr).is_some();
        for (i, (at, byte)) in bytes.iter_mut().enumerate() {
            *at = offset(t, addr, i as u32);
            *byte = if let Some(at) = t.bv_value(*at).map(|v| v.low_u64())
                && let Some(&v) = rom.spans.iter().find_map(|(base, data)| {
                    data.get(usize::try_from(at.checked_sub(*base)?).ok()?)
                })
            {
                t.bv_u64(v.into(), 8)
            } else {
                t.select(p.ram, *at)
            };
        }
        if !concrete {
            // Admit windows once for all bytes; each byte still selects ROM or
            // RAM separately. Reverse order preserves priority of earlier spans.
            for (index, (_, data)) in rom.spans.iter().enumerate().rev() {
                if !data.is_empty() {
                    self.overlay_rom(p.guard, rom, (index, 0, data.len()), bytes)?;
                }
            }
        }
        let t = self.q.terms();
        (0..n as usize).map(|i| bytes[if endian == Endian::Big { i } else { n as usize - 1 - i }].1)
            .reduce(|hi, byte| t.concat(hi, byte)).ok_or_else(|| "empty machine load".into())
    }

    // A fully materialized subtree needs no more admission queries, even at
    // different load addresses. For partial trees, reuse the exact overlap
    // query (including the path guard).
    fn overlay_rom(&mut self, guard: Term, rom: &mut Rom<'_>,
        key: (usize, usize, usize), bytes: &mut [(Term, Term)],
    ) -> Result<bool, String> {
        let (index, start, len) = key;
        let (base, data) = &rom.spans[index];
        let at = base + start as u64;
        let table = if let Some(&table) = rom.windows.get(&key) { Some(table) } else {
            if !rom.complete.contains(&key) {
                let t = self.q.terms();
                // Loads have already been checked not to wrap. A window is
                // touched if the first byte lies at most n-1 bytes before it
                // or anywhere within it.
                let first = at.saturating_sub((bytes.len() - 1) as u64);
                let inside = in_span(t, bytes[0].0, first, len + (at - first) as usize);
                let reaches = t.and2(guard, inside);
                let hit = if let Some(&hit) = rom.overlaps.get(&reaches) { hit } else {
                    let hit = self.feasible(reaches)?;
                    rom.overlaps.insert(reaches, hit);
                    hit
                };
                if !hit { return Ok(false); }
            }
            if len <= 1024 {
                rom.remaining = rom.remaining.checked_sub(len).ok_or("immutable byte budget exceeded")?;
                let table = self.q.terms().add_rom(RomTable::new(at, &data[start..start + len]));
                rom.windows.insert(key, table);
                Some(table)
            } else {
                None
            }
        };
        if let Some(table) = table {
            let t = self.q.terms();
            for (addr, byte) in bytes {
                let inside = in_span(t, *addr, at, len);
                let v = t.rom_read(table, *addr, 1, sat_smt::Endian::Little);
                *byte = t.ite(inside, v, *byte);
            }
            return Ok(true);
        }
        let half = len / 2;
        let left = self.overlay_rom(guard, rom, (index, start, half), bytes)?;
        let right = self.overlay_rom(guard, rom, (index, start + half, len - half), bytes)?;
        if left && right { rom.complete.insert(key); }
        Ok(left && right)
    }

    fn stack_entry(&mut self, ret: TickReturn, p: &Path, expected: u64, rom: &mut Rom<'_>)
        -> Result<(Term, Term, Term), String>
    {
        let (sp, width, endian, adjust, reset) = ret.stack().ok_or("expected stack boundary")?;
        let t = self.q.terms();
        let zero = t.bv_u64(0, 64);
        let sp = p.regs.get(&sp).copied().unwrap_or(zero);
        let max = t.bv_u64(u64::MAX - u64::from(adjust), 64);
        let adjust = t.bv_u64(adjust.into(), 64);
        let after = t.bvadd(sp, adjust);
        let no_wrap = t.bvule(sp, max);
        let aligned = t.aligned(after, u64::from(reset.alignment));
        let ok = t.and2(no_wrap, aligned);
        self.require(p.guard, ok, "misaligned or wrapping ABI stack entry")?;
        if let Some((parent, _)) = p.frame.stack {
            let t = self.q.terms();
            let ok = if expected == reset.sentinel { t.ff() } else { t.bvule(after, parent) };
            self.require(p.guard, ok, "ABI stack slot does not hold a pushed continuation return PC")?;
        }
        let actual = self.load(p, sp, width, endian, rom)?;
        let t = self.q.terms();
        let token = t.bv_u64(expected, 64);
        let ok = t.eq(actual, token);
        self.require(p.guard, ok, "ABI stack slot does not hold the expected continuation return PC")?;
        Ok((sp, after, token))
    }

    fn check_sp(&mut self, c: &Tick<'_>, p: &Path, guard: Term, tail: bool) -> Result<(), String> {
        if let (ReturnStorage::Stack { sp, .. }, Some((entry, after))) = (c.return_address.storage(), p.frame.stack) {
            let t = self.q.terms();
            let zero = t.bv_u64(0, 64);
            let actual = p.regs.get(&sp).copied().unwrap_or(zero);
            let ok = t.eq(actual, if tail { entry } else { after });
            self.require(guard, ok, "ABI stack pointer mismatch at return or tail transfer")?;
        }
        Ok(())
    }
    pub fn encode(c: &Tick<'_>) -> Result<Self, String> {
        if c.states.len() != c.initial_state.len() || !(1..=4).contains(&c.states.len()) || c.observe.len() > 4 {
            return Err("invalid machine cell count".into());
        }
        for &(location, width) in c.observe {
            validate_cell(location, width)?;
        }
        c.return_address.validate_reset(c.registers, c.states, c.cells, c.entry_context, c.bodies, c.tails)?;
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
        if c.initial_data.iter().map(|(_, d)| d.len()).sum::<usize>() > limits.max_table_cells {
            return Err("initial writable byte budget exceeded".into());
        }
        for (start, data) in c.initial_data {
            for (i, &v) in data.iter().enumerate().filter(|&(_, v)| *v != 0) {
                let addr = t.bv_u64(start.checked_add(i as u64).ok_or("initial data wraps")?, 64);
                let data = t.bv_u64(v.into(), 8);
                ram = t.store(ram, addr, data);
            }
        }
        let mut regs: BTreeMap<_, _> = c.registers.iter().map(|(&id, &v)| (id, t.bv_u64(v, 64))).collect();
        for &(addr, w, v) in c.memory {
            if !fits(v, w.bits().into()) { return Err("invalid reset cell".into()); }
            let data = t.bv_u64(v, w.bits().into());
            write_cell(t, &mut ram, &mut regs, Location::Ram(addr), data, c.endian)?;
        }
        for (&(location, width), &initial) in c.states.iter().zip(c.initial_state) {
            if !fits(initial, width.bits().into()) { return Err("invalid initial state".into()); }
            let data = t.bv_u64(initial, width.bits().into());
            write_cell(t, &mut ram, &mut regs, location, data, c.endian)?;
        }
        for (i, &cell) in c.cells.iter().enumerate() {
            write_cell(t, &mut ram, &mut regs, cell, me.axes[i], c.endian)?;
        }
        for (base, data) in c.immutable {
            if !data.is_empty() && base.checked_add((data.len() - 1) as u64).is_none() {
                return Err("immutable image range wraps".into());
            }
        }
        for &(base, len) in c.protected_code {
            if len != 0 && base.checked_add((len - 1) as u64).is_none() {
                return Err("decoded code range wraps".into());
            }
        }
        let mut rom = Rom {
            spans: c.immutable,
            windows: BTreeMap::new(),
            complete: BTreeSet::new(),
            overlaps: BTreeMap::new(),
            remaining: limits.max_table_cells,
        };
        let zero = t.bv_u64(0, 64);
        let frame = Frame {
            pc: c.entry,
            at: BlockId(0),
            token: zero,
            stack: None,
            values: HashMap::new(),
        };
        let mut initial = Path {
            guard: domain,
            ram,
            regs,
            valid: BTreeMap::new(),
            calls: vec![],
            frame,
            callers: vec![],
            fuel: 10_000,
        };
        if let Some((_, _, _, _, reset)) = c.return_address.stack() {
            let (entry, after, token) = me.stack_entry(c.return_address, &initial, reset.sentinel, &mut rom)?;
            initial.frame.stack = Some((entry, after));
            initial.frame.token = token;
        } else {
            initial.frame.token = c.return_address.link_token(&initial.regs, zero);
        }
        let mut pending = vec![initial];
        let mut work = 0;
        while let Some(mut p) = pending.pop() {
            let pc = p.frame.pc;
            let f = c
                .bodies
                .get(&pc)
                .ok_or_else(|| format!("open body {pc:#x}"))?;
            if checked.insert(pc) {
                if let Some(layout) = c.layout {
                    ir_core::verify::verify_with_layout(f, layout)?;
                } else {
                    ir_core::verify::verify(f)?;
                }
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
                        if args.len() == 1 {
                            vec![me.load(&p, a, access.width, access.endian, &mut rom)?]
                        } else {
                            let t = me.q.terms();
                            let mut hit = t.ff();
                            for i in 0..n {
                                let addr = offset(t, a, i);
                                for (base, data) in rom.spans {
                                    let inside = in_span(t, addr, *base, data.len());
                                    hit = t.or2(hit, inside);
                                }
                                for &(base, len) in c.protected_code {
                                    let inside = in_span(t, addr, base, len);
                                    hit = t.or2(hit, inside);
                                }
                            }
                            let mutable = t.not(hit);
                            me.require(p.guard, mutable, "write to immutable bytes or decoded boot code")?;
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
                        if matches!(op, Op::Sbb) && t.bv_value(args[2]).is_some_and(|v| v.low_u64() == 0) {
                            // A zero-borrow subtract is also the x86 compare idiom;
                            // the equality predicate remains useful through its flag computation.
                            mine(t, &me.axes, Binary::Eq, &args, &mut me.hints);
                            mine(t, &me.axes, Binary::Sub, &args, &mut me.hints);
                        }
                        word::lower(t, op, &args)?
                    }
                    Op::Observe(obs) => {
                        let Some(layout) = c.layout else {
                            let op = &i.op;
                            return Err(format!("incomplete tick: unmodeled {op:?} at {pc:#x} {at:?}"));
                        };
                        match obs {
                            ir_core::ast::ObservationOp::RequireConcrete(_) => {
                                return Err(format!("incomplete tick: unmodeled {obs:?} at {pc:#x} {at:?}"));
                            }
                            ir_core::ast::ObservationOp::RequireValid(slot) => {
                                let is_valid = p.valid.get(&slot).copied().unwrap_or_else(|| t.tt());
                                me.require(p.guard, is_valid, "reachable trap")?;
                            }
                            ir_core::ast::ObservationOp::Invalidate(slot) => {
                                p.valid.insert(slot, t.ff());
                            }
                            ir_core::ast::ObservationOp::WriteStatus(slot) => {
                                let carrier = layout.carrier(slot).ok_or("unknown status slot")?;
                                let value = resize(t, args[0], 64);
                                let valid_bit = resize(t, args[1], 1);
                                let is_valid = word::is_set(t, valid_bit);
                                p.regs.insert(carrier, value);
                                p.valid.insert(slot, is_valid);
                            }
                        }
                        continue;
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
                Exit::Call { continuation, .. } => {
                    let &(dest, context) = c.calls.get(&(pc, at)).ok_or("open call context or target")?;
                    if matches!(c.return_address, TickReturn::Machine { .. })
                        && let TokenRule::Exact { context: expected } = c.return_address.rule()
                        && expected != context
                    {
                        return Err("call changes exact return context".into());
                    }
                    let (stack, token) = if c.return_address.stack().is_some() {
                        let resume = *c.continuations.get(&(pc, at)).ok_or("stack call requires continuation PC provenance")?;
                        let (entry, after, token) = me.stack_entry(c.return_address, &p, resume, &mut rom)?;
                        (Some((entry, after)), token)
                    } else {
                        (None, c.return_address.link_token(&p.regs, zero))
                    };
                    let t = me.q.terms();
                    p.calls.push(dest);
                    p.frame.enter(t, f, continuation);
                    if c.abstract_calls.contains(&dest) {
                        if let (ReturnStorage::Stack { sp, .. }, Some((_, after))) = (c.return_address.storage(), stack) {
                            p.regs.insert(sp, after);
                        }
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
                            token,
                            stack,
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
                        if let TickReturn::Machine { boundary, .. } = c.return_address
                            && t.width(dst) != u32::from(boundary.target().profile().register_pointer_width().bits())
                        { return Err("wrong machine return target width".into()); }
                        let dst = resize(t, dst, 64);
                        let ctx = resize(t, ctx, 32);
                        let returned = c.return_address.matches(t, &p.frame, ctx, dst);
                        let mut covered = returned;
                        for (&addr, &entry) in c.tails {
                            let t = me.q.terms();
                            let mode = t.bv_u64(addr.context.0.into(), 32);
                            let pc = t.bv_u64(addr.pc, 64);
                            let same_ctx = t.eq(ctx, mode);
                            let same_pc = t.eq(dst, pc);
                            let same = t.and2(same_ctx, same_pc);
                            let ambiguous = t.and2(returned, same);
                            let unique = t.not(ambiguous);
                            let guard = t.and2(p.guard, same);
                            covered = t.or2(covered, same);
                            me.require(p.guard, unique, "return token collides with admitted handler")?;
                            if me.feasible(guard)? {
                                me.check_sp(c, &p, guard, true)?;
                                let mut next = p.clone();
                                next.guard = guard;
                                next.frame.pc = entry;
                                next.frame.at = BlockId(0);
                                next.frame.values.clear();
                                pending.push(next);
                            }
                        }
                        me.require(p.guard, covered, "open indirect jump")?;
                        let guard = me.q.terms().and2(p.guard, returned);
                        if !me.feasible(guard)? { continue; }
                        p.guard = guard;
                    }
                    me.check_sp(c, &p, p.guard, false)?;
                    if let Some(caller) = p.callers.pop() {
                        p.frame = caller;
                    } else {
                        let mut read = |&(location, width): &(Location, Width)| match location {
                            Location::Ram(addr) => {
                                let a = me.q.terms().bv_u64(addr, 64);
                                me.load(&p, a, width, c.endian, &mut rom)
                            }
                            Location::Register(reg) => {
                                if let Some(slot) = c.layout.and_then(|layout| layout.slot(reg))
                                    && let Some(&valid) = p.valid.get(&slot)
                                {
                                    me.require(p.guard, valid, "undefined architectural state at tick return")?;
                                }
                                Ok(resize(me.q.terms(), *p.regs.get(&reg).unwrap_or(&zero), width.bits().into()))
                            }
                        };
                        let states = c.states.iter().map(&mut read).collect::<Result<_, _>>()?;
                        let observed = c.observe.iter().map(read).collect::<Result<_, _>>()?;
                        me.ends.push(Return {
                            guard: p.guard,
                            states,
                            observed,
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
        // Mealy outputs can depend periodically on low input bits even when
        // no branch compares them. Thresholds alone need a leaf per value.
        if !c.observe.is_empty() {
            for (axis, (width, _)) in c.axes.iter().enumerate() {
                for bit in 0..width.bits() {
                    me.hints.insert(Predicate { axis, comparison: Comparison::BitSet, constant: 1 << bit });
                }
            }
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
                        next: end.states.iter().copied().map(value).collect::<Result<_, _>>()?,
                        observed: end.observed.iter().copied().map(value).collect::<Result<_, _>>()?,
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn undefined_status_cannot_be_projected_as_state_or_output() -> Result<(), String> {
        use ir_core::{ast::{Inst, ObservationOp}, observation::{ReplayLayout, StatusBinding, StatusSlot}};
        let slot = StatusSlot::new(0).expect("slot");
        let reg = RegId(3);
        let layout = ReplayLayout::new([StatusBinding::new(slot, reg)], []).expect("layout");
        let mut f = ir_core::text::parse("fn @tick() -> () { entry: ret }")?;
        f.blocks[0].insts.push(Inst { op: Op::Observe(ObservationOp::Invalidate(slot)), args: vec![], results: vec![] });
        let bodies = BTreeMap::from([(10, f)]);
        let status = (Location::Register(reg), Width::B1);
        let other = (Location::Register(RegId(4)), Width::B8);
        for (state, output) in [(status, other), (other, status), (other, other)] {
            let tick = Tick {
                bodies: &bodies, entry: 10, abstract_calls: &BTreeSet::new(),
                results: &BTreeMap::new(), return_address: TickReturn::SyntheticLink { reg: RegId(1), context: ContextId(0) },
                entry_context: ContextId(0), calls: &BTreeMap::new(), continuations: &BTreeMap::new(),
                tails: &BTreeMap::new(), result: RegId(2), registers: &BTreeMap::new(),
                states: &[state], observe: &[output], layout: Some(&layout),
                initial_state: &[0], endian: Endian::Little, memory: &[], cells: &[],
                initial_data: &[], axes: &[], immutable: &[], protected_code: &[],
            };
            let result = Oracle::encode(&tick);
            if state == status || output == status {
                let error = result.err().expect("invalid projected status");
                assert!(error.contains("undefined architectural state"), "{error}");
            } else {
                result?;
            }
        }
        Ok(())
    }

    #[test]
    fn rejects_invalid_observations_before_projection() {
        for (cell, reason) in [
            ((Location::Ram(u64::MAX), Width::B16), "wraps"),
            ((Location::Ram(4), Width::B1), "cell width"),
            ((Location::Register(RegId(3)), Width::new(65).expect("wide IR width")), "register cell width"),
        ] {
            let tick = Tick {
                bodies: &BTreeMap::new(), entry: 10, abstract_calls: &BTreeSet::new(),
                results: &BTreeMap::new(), return_address: TickReturn::SyntheticLink { reg: RegId(1), context: ContextId(0) },
                entry_context: ContextId(0), calls: &BTreeMap::new(), continuations: &BTreeMap::new(),
                tails: &BTreeMap::new(), result: RegId(2), registers: &BTreeMap::new(),
                states: &[(Location::Ram(16), Width::B8)], observe: &[cell],
                layout: None,
                initial_state: &[0], endian: Endian::Little, memory: &[], cells: &[],
                initial_data: &[], axes: &[], immutable: &[], protected_code: &[],
            };
            let error = Oracle::encode(&tick).err().expect("invalid observation");
            assert!(error.contains(reason), "{error}");
        }
    }
}
