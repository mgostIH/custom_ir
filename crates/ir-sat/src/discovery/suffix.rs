//! Bounded L0 continuation compilation. Branches enqueue guarded states in
//! reverse postorder; feedback edges advance the unrolling layer. A join
//! merges SSA, registers and private bytes, not a list of complete paths.
//! All lengths share one simplifying, hash-consed SMT arena.
use super::continuation::{
    ContinuationInterface, ContinuationMemory, ExtraByteTreatment, FinishError, PaddingPolicy, end,
};
use crate::{
    proof::{AttemptBudget, Exhaustion, Peaks, Solver, Term, Work},
    receipt::Program,
    word,
};
use arch_common::{abi::SYSV, registers::x86};
use ir_core::{
    ast::{self, Access, BlockId, Endian, Op, Operand, RegId, ValueId, Width},
    provenance::Site,
};
use sat_smt::{BvVal, SolveResult};
use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};

type Result<T, E = FinishError> = std::result::Result<T, E>;

#[derive(Clone, Copy, Debug)]
pub struct GuardedCheck {
    pub site: Site,
    pub guard: Term,
    pub condition: Term,
}

/// The symbolic suffix slots and the original guarded proof obligations.
/// The result is published only after totality and independence checks.
#[derive(Debug)]
pub struct CompiledFinish {
    suffix_slots: Vec<Term>,
    guards: Vec<(BlockId, Term)>,
    access_checks: Vec<GuardedCheck>,
    terminal_checks: Vec<GuardedCheck>,
    arbitrary: Vec<Term>,
    result: Term,
    covered: Term,
}

impl CompiledFinish {
    fn retained_bytes(&self) -> u64 {
        // Count allocated capacity, not just the occupied part of each
        // buffer. The map stores the key and template inline.
        (size_of::<(usize, Self)>()
            + self.suffix_slots.capacity() * size_of::<Term>()
            + self.guards.capacity() * size_of::<(BlockId, Term)>()
            + self.access_checks.capacity() * size_of::<GuardedCheck>()
            + self.terminal_checks.capacity() * size_of::<GuardedCheck>()
            + self.arbitrary.capacity() * size_of::<Term>()) as u64
    }

    pub fn suffix_slots(&self) -> &[Term] {
        &self.suffix_slots
    }
    pub fn guards(&self) -> &[(BlockId, Term)] {
        &self.guards
    }
    pub fn access_checks(&self) -> &[GuardedCheck] {
        &self.access_checks
    }
    pub fn terminal_checks(&self) -> &[GuardedCheck] {
        &self.terminal_checks
    }
    pub fn arbitrary_inputs(&self) -> &[Term] {
        &self.arbitrary
    }
    pub fn result(&self) -> Term {
        self.result
    }
}

/// A legal future of this particular machine, at this cut, with exactly
/// `suffix.len()` remaining. Not a reachability proof for a modified prefix.
#[derive(Debug)]
pub struct CertifiedContinuation<'a> {
    program: &'a Program,
    cut: BlockId,
    memory: ContinuationMemory<'a>,
    suffix: Box<[u8]>,
    result: Term,
    arena: u64,
}

impl<'a> CertifiedContinuation<'a> {
    pub fn program(&self) -> &'a Program {
        self.program
    }
    pub fn cut(&self) -> BlockId {
        self.cut
    }
    pub fn memory(&self) -> ContinuationMemory<'a> {
        self.memory
    }
    pub fn suffix(&self) -> &[u8] {
        &self.suffix
    }
    pub fn result(&self, solver: &Solver) -> Option<Term> {
        (self.arena == solver.arena_id()).then_some(self.result)
    }

    /// A cut reached with a different remaining length may also contain
    /// cached length-dependent history. Without a separate prefix argument
    /// the re-based observation is a feature only.
    pub fn at_remaining(self, remaining: u64) -> Experiment<'a> {
        if self.suffix.len() as u64 == remaining {
            Experiment::Certified(self)
        } else {
            Experiment::Synthetic {
                result: self.result,
            }
        }
    }
}

/// An arbitrary deterministic feature cannot be promoted by a caller to a
/// checked continuation. A synthetic classifier still needs simulation.
#[derive(Debug)]
pub enum Experiment<'a> {
    Certified(CertifiedContinuation<'a>),
    Synthetic { result: Term },
}

pub struct FinishCompiler<'a, 's> {
    interface: ContinuationInterface<'a>,
    input_slots: BTreeMap<RegId, Term>,
    templates: BTreeMap<usize, CompiledFinish>,
    retained_bytes: u64,
    pub(super) s: &'s mut Solver,
    pub(super) budget: &'s mut AttemptBudget,
}

pub(super) fn charge(s: &Solver, budget: &mut AttemptBudget, before: usize) -> Result<()> {
    // Interning cannot be rolled back. Even a failed batch must consume
    // its delta, or a retry can reuse the same nodes for free.
    budget.charge_batch(Work {
        expression_nodes: (s.len() - before) as u64,
        ..Work::default()
    })?;
    if s.over_limit() || s.len() as u64 > s.config().term_limit {
        return Err(FinishError::Exhausted(Exhaustion::BudgetExceeded(
            "term_limit",
        )));
    }
    budget.reserve(
        Work::default(),
        Peaks {
            live_nodes: s.len() as u64,
            ..Peaks::default()
        },
    )?;
    Ok(())
}

impl<'a, 's> FinishCompiler<'a, 's> {
    pub fn new(
        interface: ContinuationInterface<'a>,
        s: &'s mut Solver,
        budget: &'s mut AttemptBudget,
    ) -> Result<Self> {
        if !s.assertions().is_empty() {
            return Err(FinishError::InvalidCut);
        }
        let before = s.len();
        let input_slots = interface
            .history
            .iter()
            .map(|(&reg, width)| {
                (
                    reg,
                    s.declare_bv(&format!("cut_r{}", reg.0), width.bits().into()),
                )
            })
            .collect();
        charge(s, budget, before)?;
        Ok(Self {
            interface,
            input_slots,
            templates: BTreeMap::new(),
            retained_bytes: 0,
            s,
            budget,
        })
    }

    pub fn input_slots(&self) -> &BTreeMap<RegId, Term> {
        &self.input_slots
    }
    pub fn templates(&self) -> &BTreeMap<usize, CompiledFinish> {
        &self.templates
    }
    pub fn solver(&self) -> &Solver {
        self.s
    }

    fn check_length(&self, length: usize) -> Result<()> {
        let limit = self.interface.suffix_limit;
        if length > usize::from(limit) {
            return Err(FinishError::SuffixLimit {
                requested: length,
                limit,
            });
        }
        Ok(())
    }

    pub fn compile(&mut self, length: usize) -> Result<&CompiledFinish> {
        self.check_length(length)?;
        if let Entry::Vacant(slot) = self.templates.entry(length) {
            let before = self.s.len();
            self.budget.reserve(
                Work {
                    checker_work: length as u64 + 1,
                    ..Work::default()
                },
                Peaks {
                    retained_bytes: self.retained_bytes.saturating_add(size_of::<(
                        usize,
                        CompiledFinish,
                    )>()
                        as u64),
                    ..Peaks::default()
                },
            )?;
            let suffix_slots = (0..length)
                .map(|i| self.s.declare_bv(&format!("suffix_{length}_{i}"), 8))
                .collect();
            let mut regs = self.input_slots.clone();
            let cut = &self.interface;
            regs.insert(cut.cursor(), self.s.bv_u64(cut.memory.cursor, 64));
            regs.insert(cut.remaining(), self.s.bv_u64(length as u64, 64));
            regs.insert(x86::RSP, self.s.bv_u64(cut.memory.stack_pointer, 64));
            let entry = Frame {
                regs,
                path: self.s.tt(),
                locals: BTreeMap::new(),
                scratch: BTreeMap::new(),
            };
            let finish = CompiledFinish {
                suffix_slots,
                guards: Vec::new(),
                access_checks: Vec::new(),
                terminal_checks: Vec::new(),
                arbitrary: Vec::new(),
                result: self.s.ff(),
                covered: self.s.ff(),
            };
            charge(self.s, self.budget, before)?;
            let builder = Builder {
                cut,
                s: self.s,
                budget: self.budget,
                finish,
                extra: BTreeMap::new(),
                pending: BTreeMap::new(),
            };
            let finish = builder.run(entry)?;
            let retained_bytes = self.retained_bytes.saturating_add(finish.retained_bytes());
            self.budget.reserve(
                Work::default(),
                Peaks {
                    retained_bytes,
                    ..Peaks::default()
                },
            )?;
            slot.insert(finish);
            self.retained_bytes = retained_bytes;
        }
        Ok(&self.templates[&length])
    }

    pub fn specialize(&mut self, suffix: &[u8]) -> Result<CertifiedContinuation<'a>> {
        self.check_length(suffix.len())?;
        self.budget.reserve(
            Work {
                experiments: 1,
                checker_work: suffix.len() as u64,
                ..Work::default()
            },
            Peaks::default(),
        )?;
        self.compile(suffix.len())?;
        let finish = &self.templates[&suffix.len()];
        let before = self.s.len();
        let pairs = finish
            .suffix_slots
            .iter()
            .zip(suffix)
            .map(|(&slot, &byte)| (slot, self.s.bv_u64(byte.into(), 8)))
            .collect::<Vec<_>>();
        // substitute_pairs keeps every suffix-independent node by identity.
        let result = if pairs.is_empty() {
            finish.result
        } else {
            self.s.substitute_pairs(&[finish.result], &pairs)[0]
        };
        charge(self.s, self.budget, before)?;
        Ok(CertifiedContinuation {
            program: self.interface.program,
            cut: self.interface.cut,
            memory: self.interface.memory,
            suffix: suffix.into(),
            result,
            arena: self.s.arena_id(),
        })
    }
}

#[derive(Clone)]
struct Frame {
    path: Term,
    regs: BTreeMap<RegId, Term>,
    locals: BTreeMap<ValueId, Term>,
    scratch: BTreeMap<u64, Term>,
}

impl Frame {
    fn operand(&self, s: &mut Solver, arg: &Operand) -> Result<Term> {
        match arg {
            Operand::Imm(bits) => Ok(word::constant(s, bits)),
            Operand::Value(id) => self.locals.get(id).copied().ok_or(FinishError::InvalidCut),
        }
    }
}

// A value absent on one incoming edge is not initialized at the join. In
// particular, do not invent zero bytes on the uninitialized arm of a store.
fn merge<K: Ord>(
    s: &mut Solver,
    guard: Term,
    dst: &mut BTreeMap<K, Term>,
    src: &BTreeMap<K, Term>,
) {
    dst.retain(|key, old| {
        let Some(&next) = src.get(key) else {
            return false;
        };
        if next != *old {
            *old = s.ite(guard, next, *old);
        }
        true
    });
}

struct Builder<'a, 'b> {
    cut: &'b ContinuationInterface<'a>,
    s: &'b mut Solver,
    budget: &'b mut AttemptBudget,
    finish: CompiledFinish,
    extra: BTreeMap<usize, Term>,
    pending: BTreeMap<(usize, usize, BlockId), Frame>,
}

impl Builder<'_, '_> {
    fn enqueue(&mut self, layer: usize, target: BlockId, frame: Frame) -> Result<()> {
        if frame.path == self.s.ff() {
            return Ok(());
        }
        if layer > self.finish.suffix_slots.len() + 1 {
            return Err(FinishError::CycleLimit(target));
        }
        self.budget.reserve(
            Work {
                cfg_edges: 1,
                ..Work::default()
            },
            Peaks::default(),
        )?;
        let rank = self.cut.order[target.0 as usize];
        match self.pending.entry((layer, rank, target)) {
            Entry::Vacant(v) => {
                v.insert(frame);
            }
            Entry::Occupied(mut v) => {
                let other = v.get_mut();
                let cells = other.regs.len() + other.locals.len() + other.scratch.len();
                self.budget.reserve(
                    Work {
                        merge_cells: cells as u64,
                        ..Work::default()
                    },
                    Peaks::default(),
                )?;
                merge(self.s, frame.path, &mut other.regs, &frame.regs);
                merge(self.s, frame.path, &mut other.locals, &frame.locals);
                merge(self.s, frame.path, &mut other.scratch, &frame.scratch);
                other.path = self.s.or2(other.path, frame.path);
            }
        }
        Ok(())
    }

    fn edge(
        &mut self,
        layer: usize,
        rank: usize,
        edge: &ast::Edge,
        mut frame: Frame,
    ) -> Result<()> {
        let target = &self.cut.program.original().function().blocks[edge.block.0 as usize];
        if !edge.args.is_empty() {
            let args = edge
                .args
                .iter()
                .map(|op| frame.operand(self.s, op))
                .collect::<Result<Vec<_>>>()?;
            frame
                .locals
                .extend(target.params.iter().map(|p| p.id).zip(args));
        } else if self
            .cut
            .program
            .machine_body()
            .and_then(|body| body.provenance.origin(Site::Term(edge.block)).machine())
            .is_some_and(|origin| origin.original_local_site == Site::Term(BlockId(0)))
        {
            // Program::linked relocates SSA independently per machine
            // window. Only internal micro-blocks can use the old locals.
            frame.locals.clear();
        }
        let feedback = self.cut.order[edge.block.0 as usize] <= rank;
        self.enqueue(layer + usize::from(feedback), edge.block, frame)
    }

    fn run(mut self, entry: Frame) -> Result<CompiledFinish> {
        self.enqueue(0, self.cut.cut, entry)?;
        while let Some(((layer, rank, id), frame)) = self.pending.pop_first() {
            let before = self.s.len();
            let step = self.step(layer, rank, id, frame);
            charge(self.s, self.budget, before)?;
            step?;
        }
        self.certify()?;
        Ok(self.finish)
    }

    fn step(&mut self, layer: usize, rank: usize, id: BlockId, mut frame: Frame) -> Result<()> {
        let block = &self.cut.program.original().function().blocks[id.0 as usize];
        self.budget.reserve(
            Work {
                ir_steps: block.insts.len() as u64 + 1,
                ..Work::default()
            },
            Peaks::default(),
        )?;
        self.finish.guards.push((id, frame.path));
        for (index, inst) in block.insts.iter().enumerate() {
            self.instruction(&mut frame, inst, Site::Inst(id, index))?;
        }
        let site = Site::Term(id);
        match &block.term {
            ast::Term::Jump(edge) => self.edge(layer, rank, edge, frame)?,
            ast::Term::BranchIf { cond, yes, no } => {
                let flag = frame.operand(self.s, cond)?;
                let cond = word::is_set(self.s, flag);
                if let Some(taken) = self.s.bool_value(cond) {
                    self.edge(layer, rank, if taken { yes } else { no }, frame)?;
                } else {
                    let mut other = frame.clone();
                    let neg = self.s.not(cond);
                    other.path = self.s.and2(other.path, neg);
                    frame.path = self.s.and2(frame.path, cond);
                    self.edge(layer, rank, no, other)?;
                    self.edge(layer, rank, yes, frame)?;
                }
            }
            ast::Term::IndirectJump { context, target } => {
                let context = frame.operand(self.s, context)?;
                let target = frame.operand(self.s, target)?;
                self.terminal(&frame, site, context, target)?;
            }
            ast::Term::TrapExit(_) => self.finish.terminal_checks.push(GuardedCheck {
                site,
                guard: frame.path,
                condition: self.s.ff(),
            }),
            ast::Term::Call { .. } | ast::Term::Return(_) => {
                return Err(FinishError::Unsupported(site));
            }
        }
        Ok(())
    }

    fn instruction(&mut self, frame: &mut Frame, inst: &ast::Inst, site: Site) -> Result<()> {
        // All total L0 ops have at most three operands.
        let mut args = [self.s.ff(); 3];
        let args = args
            .get_mut(..inst.args.len())
            .ok_or(FinishError::Unsupported(site))?;
        for (dst, arg) in args.iter_mut().zip(&inst.args) {
            *dst = frame.operand(self.s, arg)?;
        }
        let value = match &inst.op {
            Op::ReadReg(reg, _) => *frame.regs.get(reg).ok_or(FinishError::InvalidCut)?,
            Op::WriteReg(reg, _) => {
                frame.regs.insert(*reg, args[0]);
                return Ok(());
            }
            Op::ReadInput(0, Width::B16) => {
                // x86 UNDEFINED_FLAGS. Preserve freshness, then prove it is
                // irrelevant to the terminal observation, just like padding.
                let flag = self.s.declare_bv("undefined_flags", 16);
                self.finish.arbitrary.push(flag);
                flag
            }
            Op::ReadMem(access) | Op::WriteMem(access) => {
                let addr = self
                    .s
                    .bv_value(args[0])
                    .and_then(BvVal::to_u64)
                    .ok_or(FinishError::Unsupported(site))?;
                let Some(v) = self.transfer(frame, site, *access, addr, args.get(1).copied())?
                else {
                    return Ok(());
                };
                v
            }
            Op::Trap(_) => {
                self.finish.terminal_checks.push(GuardedCheck {
                    site,
                    guard: frame.path,
                    condition: self.s.ff(),
                });
                return Ok(());
            }
            Op::Observe(_)
            | Op::ReadInput(..)
            | Op::Havoc(_)
            | Op::Fp(_)
            | Op::Barrier(_)
            | Op::DeviceRead(..)
            | Op::DeviceWrite(..) => return Err(FinishError::Unsupported(site)),
            pure @ (Op::Const(_)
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
            | Op::ByteSelect) => {
                let results =
                    word::lower(self.s, pure, args).map_err(|_| FinishError::Unsupported(site))?;
                frame
                    .locals
                    .extend(inst.results.iter().map(|p| p.id).zip(results));
                return Ok(());
            }
        };
        frame.locals.insert(inst.results[0].id, value);
        Ok(())
    }

    fn transfer(
        &mut self,
        frame: &mut Frame,
        site: Site,
        access: Access,
        addr: u64,
        store: Option<Term>,
    ) -> Result<Option<Term>> {
        let m = self.cut.memory;
        let len = self.finish.suffix_slots.len();
        let bytes = u64::from(access.width.bits() / 8);
        let stop = end(addr, bytes).ok_or(FinishError::InvalidAccess(site))?;
        if !access.width.bits().is_multiple_of(8)
            || access.endian != Endian::Little
            || !addr.is_multiple_of(access.align.into())
        {
            return Err(FinishError::InvalidAccess(site));
        }
        let scratch =
            addr >= m.stack_pointer && stop <= m.stack_pointer + u64::from(m.padding.scratch());
        let mut loaded = None;
        if let Some(value) = store {
            if !scratch {
                return Err(FinishError::InvalidAccess(site));
            }
            for i in 0..bytes {
                let bit = (8 * i) as u32;
                frame
                    .scratch
                    .insert(addr + i, self.s.extract(value, bit + 7, bit));
            }
        } else if scratch {
            for at in addr..stop {
                let byte = *frame
                    .scratch
                    .get(&at)
                    .ok_or(FinishError::InvalidAccess(site))?;
                loaded = Some(loaded.map_or(byte, |low| self.s.concat(byte, low)));
            }
        } else if addr == m.return_slot && bytes == 8 {
            loaded = Some(self.s.bv_u64(m.return_pc, 64));
        } else if let Some(offset) = addr
            .checked_sub(m.cursor)
            .and_then(|n| usize::try_from(n).ok())
            && m.padding.allows_input_read(len, offset, bytes as usize)
        {
            for i in offset..offset + bytes as usize {
                let byte = if let Some(&slot) = self.finish.suffix_slots.get(i) {
                    slot
                } else if matches!(
                    m.padding,
                    PaddingPolicy::CallerProvided {
                        treatment: ExtraByteTreatment::Arbitrary,
                        ..
                    }
                ) {
                    *self.extra.entry(i).or_insert_with(|| {
                        let byte = self.s.declare_bv("padding", 8);
                        self.finish.arbitrary.push(byte);
                        byte
                    })
                } else {
                    self.s.bv_zero(8)
                };
                loaded = Some(loaded.map_or(byte, |low| self.s.concat(byte, low)));
            }
        } else {
            let data = m
                .readonly
                .iter()
                .find_map(|&(base, data)| {
                    let start = usize::try_from(addr.checked_sub(base)?).ok()?;
                    data.get(start..)?.get(..bytes as usize)
                })
                .ok_or(FinishError::InvalidAccess(site))?;
            loaded = Some(
                self.s
                    .bv(BvVal::from_le_bytes(data, access.width.bits().into())),
            );
        }
        self.finish.access_checks.push(GuardedCheck {
            site,
            guard: frame.path,
            // Bounds, alignment and definite initialization were checked
            // above. The byte layout belongs to the machine, not the ABI.
            condition: self.s.tt(),
        });
        Ok(loaded)
    }

    fn terminal(&mut self, frame: &Frame, site: Site, context: Term, target: Term) -> Result<()> {
        if !self
            .cut
            .program
            .machine_body()
            .is_some_and(|body| body.ordinary_ret(site))
        {
            return Err(FinishError::Unsupported(site));
        }
        let sp = *frame.regs.get(&x86::RSP).ok_or(FinishError::InvalidCut)?;
        let rax = *frame
            .regs
            .get(&SYSV.results[0])
            .ok_or(FinishError::InvalidCut)?;
        let eax = self.s.extract(rax, 31, 0);
        let one = self.s.bv_u64(1, 32);
        let result = self.s.eq(eax, one);
        let boolean = self.s.bvule(eax, one);
        let mode = self.s.bv_u64(x86::LONG.0.into(), 32);
        let mode = self.s.eq(context, mode);
        let pc = self.s.bv_u64(self.cut.memory.return_pc, 64);
        let returned = self.s.eq(target, pc);
        let after = self.s.bv_u64(self.cut.memory.return_slot + 8, 64);
        let popped = self.s.eq(sp, after);
        let valid = self.s.and(&[boolean, mode, returned, popped]);
        self.finish.terminal_checks.push(GuardedCheck {
            site,
            guard: frame.path,
            condition: valid,
        });
        self.finish.covered = self.s.or2(self.finish.covered, frame.path);
        self.finish.result = self.s.ite(frame.path, result, self.finish.result);
        Ok(())
    }

    fn certify(&mut self) -> Result<()> {
        let before = self.s.len();
        let mut valid = self.finish.covered;
        for check in self
            .finish
            .access_checks
            .iter()
            .chain(&self.finish.terminal_checks)
        {
            let ok = self.s.implies(check.guard, check.condition);
            valid = self.s.and2(valid, ok);
        }
        let bad = self.s.not(valid);
        charge(self.s, self.budget, before)?;
        reject_if_possible(self.s, self.budget, bad, FinishError::UndefinedTerminal)?;
        // Syntactic independence is sufficient, not necessary. Fall back to
        // a two-copy miter if the simplifying arena retained any suspect slot.
        let roots = [self.finish.result];
        let arbitrary: BTreeSet<_> = self.finish.arbitrary.iter().copied().collect();
        let before = self.s.len();
        let mut pairs = Vec::new();
        for term in self.s.topological(&roots) {
            if arbitrary.contains(&term) {
                let width = self.s.width(term);
                pairs.push((term, self.s.declare_bv("alternative", width)));
            }
        }
        if !pairs.is_empty() {
            let other = self.s.substitute_pairs(&roots, &pairs)[0];
            let same = self.s.eq(roots[0], other);
            let differs = self.s.not(same);
            charge(self.s, self.budget, before)?;
            reject_if_possible(
                self.s,
                self.budget,
                differs,
                FinishError::DependsOnExtraInput,
            )?;
        }
        Ok(())
    }
}

fn reject_if_possible(
    s: &mut Solver,
    budget: &mut AttemptBudget,
    bad: Term,
    reason: FinishError,
) -> Result<()> {
    if bad == s.ff() {
        return Ok(());
    }
    match crate::proof::vector::check_counterexample(s, budget, bad)? {
        SolveResult::Unsat(_) => Ok(()),
        SolveResult::Sat(_) => Err(reason),
        SolveResult::Unknown(why) => Err(FinishError::Solver(why)),
    }
}
