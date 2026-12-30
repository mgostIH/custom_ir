//! Untrusted finite-instance exporter for `custom-ir-theorem-cert-v2`.
//! The requested observation and entry come from the client, not execution.
//! Extract invocation contracts in postorder, then freeze the statement before
//! serializing any proof-only words. No solver receipts or checker linkage.
use ir_core::{ast::*, verified::VerifiedFunction};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Symbolic procedure and simulation export has a separate statement,
/// evidence path and wire profile. The finite encoder below is unchanged.
pub mod symbolic;

pub const PROFILE: &str = "custom-ir-theorem-cert-v2";
const SYSV_ARGS: [u16; 6] = [7, 6, 2, 1, 8, 9];
const SYSV_SAVED: [u16; 6] = [3, 5, 12, 13, 14, 15];

#[derive(Clone, Debug)]
pub struct Body {
    pub original: Function,
    pub resumes: BTreeMap<BlockId, u64>,
}

#[derive(Clone, Copy, Debug)]
pub struct Byte {
    pub value: u8,
    pub read: bool,
    pub write: bool,
}

#[derive(Clone, Debug, Default)]
pub struct State {
    pub registers: BTreeMap<RegId, Bits>,
    pub memory: BTreeMap<u64, Byte>,
    pub parameters: Vec<Bits>,
}

#[derive(Clone, Debug, Default)]
pub struct Observation {
    pub registers: BTreeMap<RegId, Bits>,
    pub ranges: Vec<(u64, Vec<u8>)>,
    pub returned: Vec<Bits>,
}

#[derive(Clone, Debug)]
pub struct Request {
    pub bodies: BTreeMap<u64, Body>,
    pub root: u64,
    /// A fixed, lossless x86-64 SysV text mapping; absent for supplied IR.
    pub image: Option<(u64, Vec<u8>)>,
    pub entry: State,
    pub observation: Observation,
    pub max_blocks: usize,
}

struct Step {
    results: Vec<Bits>,
    access: Vec<u8>,
}
struct Phase {
    block: BlockId,
    state: State,
    live: BTreeMap<ValueId, Bits>,
    steps: Vec<Step>,
    arms: Vec<Vec<Bits>>,
    selected: usize,
    call: Option<usize>,
}
struct Node {
    pc: u64,
    phases: Vec<Phase>,
    exit: State,
}

fn operand<'a>(values: &'a BTreeMap<ValueId, Bits>, op: &'a Operand) -> Result<&'a Bits, String> {
    match op {
        Operand::Imm(b) => Ok(b),
        Operand::Value(v) => values.get(v).ok_or_else(|| format!("missing SSA {v:?}")),
    }
}
fn instruction(
    state: &mut State,
    values: &BTreeMap<ValueId, Bits>,
    inst: &Inst,
) -> Result<Step, String> {
    let args = inst
        .args
        .iter()
        .map(|x| operand(values, x))
        .collect::<Result<Vec<_>, _>>()?;
    let mut results = Vec::new();
    let mut access = Vec::new();
    match inst.op {
        Op::ReadReg(r, w) => {
            let val = state
                .registers
                .get(&r)
                .ok_or_else(|| format!("unbound {r:?}"))?;
            if val.width() != w {
                return Err(format!(
                    "register {r:?} width mismatch: expected {w:?}, got {:?}",
                    val.width()
                ));
            }
            results.push(val.clone());
        }
        Op::WriteReg(r, w) => {
            if args[0].width() != w {
                return Err(format!(
                    "write register {r:?} width mismatch: expected {w:?}, got {:?}",
                    args[0].width()
                ));
            }
            let slot = state
                .registers
                .get_mut(&r)
                .ok_or_else(|| format!("absent {r:?}"))?;
            if slot.width() != w {
                return Err(format!(
                    "register {r:?} destination width mismatch: expected {:?}, got {w:?}",
                    slot.width()
                ));
            }
            *slot = args[0].clone();
        }
        Op::ReadMem(a) | Op::WriteMem(a) => {
            let base = args[0].low_u64();
            let store = matches!(inst.op, Op::WriteMem(_));
            let byte_len = usize::from(a.width.bits() / 8);
            if store {
                access = args[1].to_le_bytes();
                if access.len() < byte_len {
                    return Err(format!(
                        "store operand width mismatch: expected {byte_len} bytes, got {}",
                        access.len()
                    ));
                }
                if a.endian == Endian::Big {
                    access.reverse();
                }
            }
            for i in 0..byte_len {
                let address = base.checked_add(i as u64).ok_or("address wrap")?;
                let cell = state
                    .memory
                    .get_mut(&address)
                    .ok_or_else(|| format!("unmapped {address:#x}"))?;
                if store {
                    cell.value = access[i];
                } else {
                    access.push(cell.value);
                }
            }
            if !store {
                results.push(match a.endian {
                    Endian::Little => Bits::from_le_bytes(a.width, &access),
                    Endian::Big => Bits::from_be_bytes(a.width, &access),
                });
            }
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
            ir_eval::pure::eval_pure(&inst.op, &args, &mut results).map_err(String::from)?
        }
        Op::Fp(_)
        | Op::Trap(_)
        | Op::ReadInput(..)
        | Op::Havoc(_)
        | Op::Barrier(_)
        | Op::Observe(_)
        | Op::DeviceRead(..)
        | Op::DeviceWrite(..) => {
            return Err(format!("unsupported executed instruction: {:?}", inst.op));
        }
    }
    Ok(Step { results, access })
}

struct Run<'a> {
    request: &'a Request,
    remaining: usize,
    nodes: Vec<Node>,
    active: BTreeSet<u64>,
}
impl Run<'_> {
    fn procedure(&mut self, pc: u64, mut state: State) -> Result<usize, String> {
        if self.active.len() >= 64 || !self.active.insert(pc) {
            return Err("recursive or excessively deep dependency".into());
        }
        let body = self
            .request
            .bodies
            .get(&pc)
            .ok_or_else(|| format!("no original at {pc:#x}"))?;
        let f = &body.original;
        let verified = VerifiedFunction::verify(f).map_err(|e| e.to_string())?;
        if f.params.len() != state.parameters.len() {
            return Err("entry parameter count".into());
        }
        for (binding, value) in f.params.iter().zip(&state.parameters) {
            if binding.width != value.width() {
                return Err(format!(
                    "entry parameter {:?} width mismatch: expected {:?}, got {:?}",
                    binding.id,
                    binding.width,
                    value.width()
                ));
            }
        }
        let mut values = f
            .params
            .iter()
            .map(|b| b.id)
            .zip(state.parameters.iter().cloned())
            .collect::<BTreeMap<_, _>>();
        let mut phases = Vec::new();
        let mut block = BlockId(0);
        let mut live_cache = BTreeMap::new();
        loop {
            self.remaining = self
                .remaining
                .checked_sub(1)
                .ok_or("phase budget exhausted")?;
            let b = &f.blocks[block.0 as usize];
            let live_ids = live_cache
                .entry(block)
                .or_insert_with(|| verified.block_live_ins(block).unwrap_or_default());
            let live = if phases.is_empty() {
                values.clone()
            } else {
                live_ids
                    .iter()
                    .copied()
                    .chain(b.params.iter().map(|p| p.id))
                    .map(|id| (id, values[&id].clone()))
                    .collect()
            };
            let mut phase = Phase {
                block,
                state: state.clone(),
                live,
                steps: Vec::new(),
                arms: Vec::new(),
                selected: 0,
                call: None,
            };
            for inst in &b.insts {
                let step = instruction(&mut state, &values, inst)?;
                values.extend(
                    inst.results
                        .iter()
                        .map(|b| b.id)
                        .zip(step.results.iter().cloned()),
                );
                phase.steps.push(step);
            }
            for edge in b.term.edges() {
                phase.arms.push(
                    edge.args
                        .iter()
                        .map(|v| operand(&values, v).cloned())
                        .collect::<Result<_, _>>()?,
                );
            }
            let edge = match &b.term {
                Term::Jump(e) => e,
                Term::BranchIf { cond, yes, no } => {
                    if operand(&values, cond)?.low_u64() == 0 {
                        phase.selected = 1;
                        no
                    } else {
                        yes
                    }
                }
                Term::Call {
                    target,
                    continuation,
                    ..
                } => {
                    let address = operand(&values, target)?.low_u64();
                    let child = self.procedure(address, state)?;
                    state = self.nodes[child].exit.clone();
                    phase.call = Some(child);
                    continuation
                }
                Term::Return(_) | Term::IndirectJump { .. } => {
                    phases.push(phase);
                    break;
                }
                Term::TrapExit(reason) => return Err(format!("reached trap {reason:?}")),
            };
            values.extend(
                f.blocks[edge.block.0 as usize]
                    .params
                    .iter()
                    .map(|b| b.id)
                    .zip(phase.arms[phase.selected].iter().cloned()),
            );
            phases.push(phase);
            block = edge.block;
        }
        self.active.remove(&pc);
        self.nodes.push(Node {
            pc,
            phases,
            exit: state,
        });
        Ok(self.nodes.len() - 1)
    }
}

#[derive(Default)]
struct Pool {
    words: Vec<Bits>,
    ids: HashMap<Bits, u32>,
}
impl Pool {
    fn intern(&mut self, x: &Bits) -> u32 {
        if let Some(&id) = self.ids.get(x) {
            return id;
        }
        let id = self.words.len() as u32;
        self.words.push(x.clone());
        self.ids.insert(x.clone(), id);
        id
    }
}
#[derive(Default)]
pub(super) struct Wire(pub(super) Vec<u8>);
impl Wire {
    pub(super) fn tag(&mut self, x: u8) {
        self.0.push(x);
    }
    pub(super) fn uint(&mut self, mut x: u32) {
        while x >= 128 {
            self.tag(x as u8 | 128);
            x >>= 7;
        }
        self.tag(x as u8);
    }
    pub(super) fn count(&mut self, n: usize) {
        self.uint(u32::try_from(n).expect("certificate table exceeds u32"));
    }
    fn wide(&mut self, n: u64) {
        self.0.extend_from_slice(&n.to_le_bytes());
    }
    pub(super) fn section(&mut self, n: usize, write: impl FnOnce(&mut Wire)) {
        let start = self.0.len();
        self.0.extend_from_slice(&[0; 4]);
        self.count(n);
        write(self);
        let len = u32::try_from(self.0.len() - start - 4).expect("v2 section exceeds u32");
        self.0[start..start + 4].copy_from_slice(&len.to_le_bytes());
    }
    fn word(&mut self, x: &Bits) {
        self.tag(1);
        self.uint(x.width().bits().into());
        self.tag(2);
        self.0.extend_from_slice(&x.to_le_bytes());
        self.tag(0);
    }
    fn literal(&mut self, pool: &mut Pool, x: &Bits) {
        self.uint(pool.intern(x));
    }
    fn byte(&mut self, pool: &mut Pool, x: u8) {
        self.literal(pool, &Bits::from_u64(Width::B8, x.into()));
    }
    fn bindings(&mut self, items: &[Binding]) {
        self.count(items.len());
        for b in items {
            self.uint(b.id.0);
            self.uint(b.width.bits().into());
        }
    }
    fn operand(&mut self, pool: &mut Pool, x: &Operand) {
        match x {
            Operand::Imm(v) => {
                self.tag(1);
                self.literal(pool, v);
            }
            Operand::Value(id) => {
                self.tag(0);
                self.uint(id.0);
            }
        }
    }
    fn operands(&mut self, pool: &mut Pool, items: &[Operand]) {
        self.count(items.len());
        for x in items {
            self.operand(pool, x);
        }
    }
    fn edge(&mut self, pool: &mut Pool, e: &Edge) {
        self.uint(e.block.0);
        self.operands(pool, &e.args);
    }
    fn regs(&mut self, items: &[u16]) {
        self.count(items.len());
        for &x in items {
            self.uint(x.into());
        }
    }
    fn trap(&mut self, t: TrapReason) -> Result<(), String> {
        match t {
            TrapReason::Arch(code) => self.uint(code),
            TrapReason::Unimplemented
            | TrapReason::FpSubnormal
            | TrapReason::FpRoundingMode
            | TrapReason::FpControlState => return Err(format!("unsupported trap {t:?}")),
        }
        Ok(())
    }
    fn op(&mut self, pool: &mut Pool, op: &Op) -> Result<(), String> {
        match op {
            Op::Const(v) => {
                self.tag(0);
                self.literal(pool, v);
            }
            Op::Unary(Unary::Not) => self.0.extend([1, 11]),
            Op::Unary(Unary::Neg) => self.0.extend([1, 12]),
            Op::Unary(Unary::Popcnt) => self.tag(7),
            Op::Binary(Binary::Ne) => self.tag(6),
            Op::Binary(b) => {
                use Binary::*;
                let code = match b {
                    Eq => 9,
                    And => 13,
                    Or => 14,
                    Xor => 15,
                    Add => 16,
                    Sub => 17,
                    Mul => 18,
                    UDiv => 19,
                    URem => 20,
                    SDiv => 21,
                    SRem => 22,
                    Shl => 23,
                    LShr => 24,
                    AShr => 25,
                    ULt => 26,
                    ULe => 27,
                    SLt => 28,
                    SLe => 29,
                    Ne | Rol | Ror => return Err(format!("unsupported binary {b:?}")),
                };
                self.0.extend([1, code]);
            }
            Op::Concat => self.0.extend([1, 30]),
            Op::Extract { lo, .. } => {
                self.tag(2);
                self.uint((*lo).into());
            }
            Op::Trunc(_) => self.tag(15),
            Op::ZExt(_) => self.tag(3),
            Op::SExt(_) => self.tag(4),
            Op::Select => self.tag(5),
            Op::Adc => self.tag(8),
            Op::Sbb => self.tag(9),
            Op::ReadReg(r, _) | Op::WriteReg(r, _) => {
                self.tag(if matches!(op, Op::ReadReg(..)) {
                    10
                } else {
                    11
                });
                self.uint(r.0.into());
            }
            Op::ReadMem(a) | Op::WriteMem(a) => {
                self.tag(if matches!(op, Op::ReadMem(_)) { 12 } else { 13 });
                self.uint(a.width.bits().into());
                self.uint(a.align.into());
                self.tag(u8::from(a.endian == Endian::Big));
            }
            Op::Trap(t) => {
                self.tag(14);
                self.trap(*t)?;
            }
            Op::Unary(Unary::Clz | Unary::Ctz)
            | Op::Fp(_)
            | Op::ReadInput(..)
            | Op::Havoc(_)
            | Op::Barrier(_)
            | Op::Observe(_)
            | Op::DeviceRead(..)
            | Op::DeviceWrite(..)
            | Op::LaneMap { .. }
            | Op::ByteSelect => return Err(format!("unsupported original operation: {op:?}")),
        }
        Ok(())
    }
    fn original(&mut self, pool: &mut Pool, body: &Body, node: &Node) -> Result<(), String> {
        let f = &body.original;
        let mut dependencies = BTreeMap::<BlockId, Vec<usize>>::new();
        for phase in &node.phases {
            if let Some(id) = phase.call {
                dependencies.entry(phase.block).or_default().push(id);
            }
        }
        self.bindings(&f.params);
        self.count(f.returns.len());
        for w in &f.returns {
            self.uint(w.bits().into());
        }
        self.count(f.blocks.len());
        for (i, b) in f.blocks.iter().enumerate() {
            self.bindings(&b.params);
            self.count(b.insts.len());
            for inst in &b.insts {
                self.op(pool, &inst.op)?;
                self.operands(pool, &inst.args);
                self.bindings(&inst.results);
            }
            match &b.term {
                Term::Jump(e) => {
                    self.tag(0);
                    self.edge(pool, e);
                }
                Term::BranchIf { cond, yes, no } => {
                    self.tag(1);
                    self.operand(pool, cond);
                    self.edge(pool, yes);
                    self.edge(pool, no);
                }
                Term::Return(v) => {
                    self.tag(2);
                    self.operands(pool, v);
                }
                Term::IndirectJump { context, target } => {
                    self.tag(3);
                    self.operand(pool, context);
                    self.operand(pool, target);
                }
                Term::Call {
                    context,
                    target,
                    continuation,
                } => {
                    self.tag(4);
                    self.operand(pool, context);
                    self.operand(pool, target);
                    self.edge(pool, continuation);
                    self.wide(
                        *body
                            .resumes
                            .get(&BlockId(i as u32))
                            .ok_or("unlinked machine call")?,
                    );
                    let ids = dependencies
                        .get(&BlockId(i as u32))
                        .map(Vec::as_slice)
                        .unwrap_or_default();
                    self.count(ids.len());
                    for &id in ids {
                        self.count(id);
                    }
                    self.0.extend([0, 0]);
                }
                Term::TrapExit(t) => {
                    self.tag(5);
                    self.trap(*t)?;
                }
            }
            self.tag(0); // ghost updates
        }
        Ok(())
    }
    fn state(&mut self, pool: &mut Pool, state: &State) {
        self.count(state.registers.len());
        for x in state.registers.values() {
            self.literal(pool, x);
        }
        self.count(state.memory.len());
        for c in state.memory.values() {
            self.byte(pool, c.value);
        }
        self.tag(0); // ghost vector (exports for a summary)
    }
    fn env(&mut self, pool: &mut Pool, phase: &Phase) {
        self.state(pool, &phase.state);
        self.count(phase.live.len());
        for (id, x) in &phase.live {
            self.uint(id.0);
            self.literal(pool, x);
        }
        self.tag(0);
    }
    fn subject(
        &mut self,
        pool: &mut Pool,
        req: &Request,
        node: &Node,
        root: bool,
    ) -> Result<(), String> {
        self.wide(node.pc);
        self.uint(0);
        if let Some((base, bytes)) = &req.image {
            self.tag(1);
            self.wide(*base);
            self.count(bytes.len());
            self.0.extend_from_slice(bytes);
            self.tag(1);
            self.0.extend([4, 16, 8]);
            self.regs(&SYSV_ARGS);
            self.regs(&SYSV_SAVED);
        } else {
            self.0.extend([0, 0]);
        }
        self.original(pool, &req.bodies[&node.pc], node)?;
        self.tag(0); // total
        let entry = &node.phases[0];
        self.count(entry.state.registers.len());
        for r in entry.state.registers.keys() {
            self.uint(r.0.into());
        }
        self.count(entry.state.memory.len());
        for (&address, c) in &entry.state.memory {
            self.wide(address);
            self.tag(c.read.into());
            self.tag(c.write.into());
        }
        self.env(pool, entry);
        self.0.extend([0, 0, 0]); // true domain, no logical imports or exports
        if root {
            let post = &req.observation;
            self.count(post.registers.len());
            for (r, v) in &post.registers {
                self.uint(r.0.into());
                self.literal(pool, v);
            }
            self.count(post.ranges.len());
            for (address, bytes) in &post.ranges {
                self.wide(*address);
                self.count(bytes.len());
                self.count(bytes.len());
                for &x in bytes {
                    self.byte(pool, x);
                }
            }
            self.count(post.returned.len());
            for v in &post.returned {
                self.literal(pool, v);
            }
        } else {
            self.0.extend([0, 0, 0]);
        }
        self.tag(0);
        Ok(())
    }
    fn induction(
        &mut self,
        pool: &mut Pool,
        req: &Request,
        nodes: &[Node],
        node: &Node,
        root: bool,
    ) -> Result<(), String> {
        let f = &req.bodies[&node.pc].original;
        self.tag(0); // seed for true
        let mut cuts = BTreeSet::new();
        for (i, b) in f.blocks.iter().enumerate() {
            for e in b.term.edges() {
                if e.block.0 as usize <= i {
                    cuts.insert(e.block.0);
                }
            }
        }
        self.count(cuts.len());
        for cut in cuts {
            self.uint(cut);
        }
        self.count(node.phases.len());
        for (index, phase) in node.phases.iter().enumerate() {
            self.uint(phase.block.0);
            self.env(pool, phase);
            self.tag(0);
            self.0.extend([1, 0]);
            self.literal(pool, &Bits::from_u64(Width::B32, 0));
            self.count(node.phases.len() - index);
            self.count(phase.steps.len());
            for (ordinal, step) in phase.steps.iter().enumerate() {
                self.count(ordinal);
                self.count(step.results.len());
                for x in &step.results {
                    self.literal(pool, x);
                }
                self.count(step.access.len());
                for &byte in &step.access {
                    self.byte(pool, byte);
                }
            }
            if phase.arms.is_empty() {
                self.0.extend([1, 0, 0, 0, 0, 0, 0, 0, 2]);
                let post = &req.observation;
                let goals = if root {
                    post.returned.len()
                        + post.registers.len()
                        + post.ranges.iter().map(|v| v.1.len()).sum::<usize>()
                } else {
                    0
                };
                self.count(goals);
                self.0.resize(self.0.len() + goals, 0);
            } else {
                self.count(phase.arms.len());
                for (i, (args, edge)) in phase
                    .arms
                    .iter()
                    .zip(f.blocks[phase.block.0 as usize].term.edges())
                    .enumerate()
                {
                    self.count(i);
                    self.0.extend([0, 1]);
                    self.uint(edge.block.0);
                    self.count(args.len());
                    for x in args {
                        self.literal(pool, x);
                    }
                    self.0.extend([0, 0]);
                    if let Some(callee) = phase.call {
                        self.tag(1);
                        self.count(callee);
                        self.count(index);
                        self.count(SYSV_ARGS.len());
                        let entry = &nodes[callee].phases[0].state;
                        for id in SYSV_ARGS {
                            self.literal(
                                pool,
                                entry
                                    .registers
                                    .get(&RegId(id))
                                    .ok_or("missing ABI register")?,
                            );
                        }
                        self.0.extend([0, 0, 0]); // imports, substitution, precondition
                        self.state(pool, &nodes[callee].exit);
                    } else {
                        self.tag(0);
                    }
                    if phase.selected == i {
                        self.tag(1);
                        self.count(index + 1);
                        self.0.extend([0, 0, 1, 0]);
                    } else {
                        self.0.extend([0, 0]);
                    }
                }
            }
        }
        self.tag(u8::from(!root));
        if !root {
            self.state(pool, &node.exit);
        }
        Ok(())
    }
}

/// The exact statement can be retained or distributed before emitting any
/// transition evidence. A public observation is never synthesized from a run.
pub struct Prepared<'a> {
    request: &'a Request,
    nodes: Vec<Node>,
    statement: Vec<u8>,
    pool: Pool,
}

pub fn prepare(request: &Request) -> Result<Prepared<'_>, String> {
    let mut run = Run {
        request,
        remaining: request.max_blocks,
        nodes: Vec::new(),
        active: BTreeSet::new(),
    };
    let root = run.procedure(request.root, request.entry.clone())?;
    let mut pool = Pool::default();
    let mut body = Wire::default();
    body.count(run.nodes.len());
    for (i, node) in run.nodes.iter().enumerate() {
        body.subject(&mut pool, request, node, i == root)?;
    }
    body.tag(1);
    body.count(root);
    let mut statement = Wire::default();
    statement.section(0, |_| {});
    statement.section(pool.words.len(), |w| {
        for (i, x) in pool.words.iter().enumerate() {
            w.count(i);
            w.word(x);
        }
    });
    statement.0.extend(body.0);
    Ok(Prepared {
        request,
        nodes: run.nodes,
        statement: statement.0,
        pool,
    })
}

impl Prepared<'_> {
    pub fn statement(&self) -> &[u8] {
        &self.statement
    }
    pub fn export(mut self) -> Result<Vec<u8>, String> {
        let mut proof = Wire::default();
        let prefix = self.pool.words.len();
        proof.count(self.nodes.len());
        for (i, node) in self.nodes.iter().enumerate() {
            proof.induction(
                &mut self.pool,
                self.request,
                &self.nodes,
                node,
                i + 1 == self.nodes.len(),
            )?;
        }
        let mut w = Wire(PROFILE.as_bytes().to_vec());
        w.count(self.statement.len());
        w.0.extend(self.statement);
        w.count(self.pool.words.len() - prefix);
        for x in &self.pool.words[prefix..] {
            w.word(x);
        }
        w.section(1, |w| w.0.extend([0, 0]));
        w.section(0, |_| {});
        w.0.extend(proof.0);
        w.tag(0);
        Ok(w.0)
    }
}
