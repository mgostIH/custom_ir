//! Exact, bounded concretization of one architectural register on normal observations.
use crate::{
    path::{
        binary_work,
        memory::rom_value,
        query::{Answer, Queries, QueryBudget},
    },
    word,
};
use ir_core::{
    ast::*,
    provenance::{Address, Provenance, Site},
    verify::verify,
};
use ir_eval::sandbox::{self, CalleeResolver, SandboxConfig, StopBoundary, StopMatch, Verdict};
use ir_passes::ReadOnlyImage;
use sat_smt::{Config, Model, RomId, RomTable, Solver, Term as Expr, Terms};
use std::collections::BTreeMap;

pub type WitnessInputs = BTreeMap<RegId, Bits>;
pub type Witness = (WitnessInputs, Bits);

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ConcretizeVerdict {
    Unique {
        value: Bits,
        witness_inputs: WitnessInputs,
        solver_calls: usize,
    },
    Ambiguous {
        witness_a: Witness,
        witness_b: Witness,
        solver_calls: usize,
    },
    Unfeasible {
        solver_calls: usize,
    },
    Unknown {
        reason: String,
        solver_calls: usize,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ConcretizeLimits {
    /// Total symbolically executed instructions and terminators across all paths.
    pub max_steps: usize,
    pub max_calls: usize,
    pub max_ticks: u64,
    pub max_gates: usize,
    pub max_terms: usize,
    pub max_table_bytes: usize,
}

impl Default for ConcretizeLimits {
    fn default() -> Self {
        Self {
            max_steps: 4096,
            max_calls: 3,
            max_ticks: 20_000_000,
            max_gates: 100_000,
            max_terms: 100_000,
            max_table_bytes: 64 << 10,
        }
    }
}

#[derive(Clone)]
pub struct ConcretizeConfig<'a> {
    pub fixed_regs: WitnessInputs,
    /// If supplied, reads outside all mapped regions fault. Without an image or ABI
    /// memory contract, a reachable read is unsupported rather than an invented value.
    pub readonly: Option<&'a ReadOnlyImage<'a>>,
    /// Reuse the sandbox's initial memory, fixed registers, inputs and return sentinel
    /// for lifted indirect returns. Writes and calls are still unsupported.
    pub abi: Option<(&'a SandboxConfig, Address)>,
    pub addr_bits: u16,
    pub stop_at: Option<Address>,
    pub output_reg: RegId,
    /// Required only if the output's width cannot be inferred from IR or fixed registers.
    pub output_width: Option<Width>,
    pub limits: ConcretizeLimits,
}

impl Default for ConcretizeConfig<'_> {
    fn default() -> Self {
        Self {
            fixed_regs: BTreeMap::new(),
            readonly: None,
            abi: None,
            addr_bits: 64,
            stop_at: None,
            output_reg: RegId(0),
            output_width: None,
            limits: ConcretizeLimits::default(),
        }
    }
}

/// Query for a feasible observation and then for a different output. A satisfiable
/// unsupported prefix, exhausted budget or solver failure never counts as a proof.
/// A supplied image is the whole readable memory contract, not a hint about RAM.
pub fn concretize_output(
    function: &Function,
    provenance: &Provenance,
    config: &ConcretizeConfig<'_>,
) -> ConcretizeVerdict {
    let encoded = match encode(function, provenance, config) {
        Ok(encoded) => encoded,
        Err(reason) => {
            return ConcretizeVerdict::Unknown {
                reason,
                solver_calls: 0,
            };
        }
    };
    let Projection {
        solver,
        reach,
        value,
        entry,
        fixed,
        unsupported,
    } = encoded;
    let mut queries = Queries::from_budget(
        solver,
        QueryBudget::new(config.limits.max_calls, config.limits.max_ticks),
    );
    let result = solve(&mut queries, reach, value, &entry, &fixed, &unsupported);
    let solver_calls = queries.calls();
    match result {
        Ok(Outcome::Unique((witness_inputs, value))) => ConcretizeVerdict::Unique {
            value,
            witness_inputs,
            solver_calls,
        },
        Ok(Outcome::Ambiguous(witness_a, witness_b)) => ConcretizeVerdict::Ambiguous {
            witness_a,
            witness_b,
            solver_calls,
        },
        Ok(Outcome::Unfeasible) => ConcretizeVerdict::Unfeasible { solver_calls },
        Err(reason) => ConcretizeVerdict::Unknown {
            reason,
            solver_calls,
        },
    }
}

/// Replay a SAT witness against the concrete ABI and require the same observation and output.
pub fn verify_witness(
    function: &Function,
    provenance: &Provenance,
    entry: Address,
    config: SandboxConfig,
    resolver: &mut impl CalleeResolver,
    observation: &ConcretizeConfig<'_>,
    witness: (&WitnessInputs, &Bits),
) -> Result<(), String> {
    let (inputs, expected) = witness;
    let prepared = if let Some((abi, abi_entry)) = observation.abi {
        if abi.inputs != config.inputs {
            return Err("replay named inputs differ from the symbolic ABI inputs".into());
        }
        if observation.stop_at.is_some() && abi.has_delay_slots != config.has_delay_slots {
            return Err("witness replay delay-slot policy differs from the symbolic observation".into());
        }
        sandbox::initial_state(abi, abi_entry)?.registers
    } else {
        BTreeMap::new()
    };
    for (reg, expected) in observation.fixed_regs.iter().chain(&prepared) {
        if inputs.get(reg) != Some(expected) {
            return Err(format!(
                "witness does not preserve symbolic fixed register {}",
                reg.0
            ));
        }
    }
    if observation.stop_at != config.stop_at {
        return Err("witness replay stop PC differs from the symbolic observation".into());
    }
    let output_reg = observation.output_reg;
    let result = sandbox::evaluate_with_registers(
        function, provenance, entry, &config, resolver, inputs, &prepared,
    )?;
    let expected_verdict = if config.stop_at.is_some() {
        Verdict::StoppedAtPc
    } else {
        Verdict::Returned
    };
    if result.verdict != expected_verdict {
        return Err(format!(
            "witness did not reach the observation: {:?}",
            result.verdict
        ));
    }
    if result.state.registers.get(&output_reg) != Some(expected) {
        return Err(format!(
            "witness disagrees on output register {}",
            output_reg.0
        ));
    }
    Ok(())
}

enum Outcome {
    Unique(Witness),
    Ambiguous(Witness, Witness),
    Unfeasible,
}

type Unsupported = (Expr, Site, String);

fn solve(
    queries: &mut Queries,
    reach: Expr,
    value: Option<Expr>,
    entry: &BTreeMap<RegId, Expr>,
    fixed: &WitnessInputs,
    unsupported: &[Unsupported],
) -> Result<Outcome, String> {
    if !unsupported.is_empty() {
        let guards: Vec<_> = unsupported.iter().map(|&(guard, ..)| guard).collect();
        let guard = queries.terms().or(&guards);
        match queries.solve(&[guard])? {
            Answer::Sat(model) => {
                let (_, site, detail) = unsupported
                    .iter()
                    .find(|&&(guard, ..)| queries.holds(&model, guard))
                    .ok_or("solver returned a model without a reachable unsupported path")?;
                return Err(format!("unsupported at {site:?}: {detail}"));
            }
            Answer::Unsat => {}
            Answer::Unknown(why) => return Err(why.to_string()),
        }
    }
    let first = match queries.solve(&[reach])? {
        Answer::Sat(model) => model,
        Answer::Unsat => return Ok(Outcome::Unfeasible),
        Answer::Unknown(why) => return Err(why.to_string()),
    };
    let value = value.ok_or("solver returned a model without an observation")?;
    let a = witness(queries.terms(), &first, value, entry, fixed)?;
    let observed = word::constant(queries.terms(), &a.1);
    let same = queries.terms().eq(observed, value);
    let different = queries.terms().not(same);
    match queries.solve(&[reach, different])? {
        Answer::Unsat => Ok(Outcome::Unique(a)),
        Answer::Sat(model) => {
            let b = witness(queries.terms(), &model, value, entry, fixed)?;
            if a.1 == b.1 {
                return Err("solver returned a model that violated the output block".into());
            }
            Ok(Outcome::Ambiguous(a, b))
        }
        Answer::Unknown(why) => Err(why.to_string()),
    }
}

fn witness(
    s: &Terms,
    model: &Model,
    value: Expr,
    entry: &BTreeMap<RegId, Expr>,
    fixed: &WitnessInputs,
) -> Result<Witness, String> {
    let read = |term| word::bits_of(&model.eval_bv(s, term).ok_or("missing bitvector in model")?);
    let mut inputs = fixed.clone();
    for (&reg, &term) in entry {
        inputs.insert(reg, read(term)?);
    }
    Ok((inputs, read(value)?))
}

struct Projection {
    solver: Solver,
    reach: Expr,
    value: Option<Expr>,
    entry: BTreeMap<RegId, Expr>,
    fixed: WitnessInputs,
    unsupported: Vec<Unsupported>,
}

#[derive(Clone)]
struct Path {
    guard: Expr,
    block: BlockId,
    values: BTreeMap<ValueId, Expr>,
    registers: BTreeMap<RegId, Expr>,
    stop: Option<StopBoundary>,
}

struct Region {
    base: u64,
    end: u64,
    parts: std::ops::Range<usize>,
    rom: Option<RomId>,
}

struct Memory<'a> {
    regions: Vec<Region>,
    parts: Vec<(u64, &'a [u8])>,
    known: bool,
    table_bytes: usize,
}

impl<'a> Memory<'a> {
    fn new(
        ranges: impl Iterator<Item = (u64, &'a [u8])>,
        known: bool,
        domain: &SandboxConfig,
        max_bytes: usize,
        max_regions: usize,
    ) -> Result<Self, String> {
        if !matches!(domain.addr_bits, 32 | 64) {
            return Err("invalid address width".into());
        }
        let mut parts = Vec::new();
        for (base, bytes) in ranges {
            if parts.len() == max_regions {
                return Err("memory region budget exhausted".into());
            }
            if !bytes.is_empty() {
                parts.push((base, bytes));
            }
        }
        parts.sort_unstable_by_key(|&(base, _)| base);
        let mut regions: Vec<Region> = Vec::new();
        for (index, &(base, bytes)) in parts.iter().enumerate() {
            let end = base
                .checked_add((bytes.len() - 1) as u64)
                .filter(|&end| domain.contains_address_range(base, end))
                .ok_or("memory exceeds the pointer domain")?;
            if let Some(prev) = regions.last_mut() {
                if prev.end >= base {
                    return Err("overlapping concretization memory ranges".into());
                }
                if prev.end.checked_add(1) == Some(base) {
                    prev.end = end;
                    prev.parts.end = index + 1;
                    continue;
                }
            }
            regions.push(Region {
                base,
                end,
                parts: index..index + 1,
                rom: None,
            });
        }
        Ok(Self {
            regions,
            parts,
            known,
            table_bytes: max_bytes,
        })
    }

    fn load(&mut self, s: &mut Terms, addr: Expr, access: Access) -> Result<(Expr, Expr), String> {
        let size = usize::from(access.width.bits() / 8);
        let width = u32::from(access.width.bits());
        let mut value = s.bv_zero(width);
        if let Some(addr) = s.bv_value(addr).map(sat_smt::BvVal::low_u64) {
            if let Some(data) = self.concrete_bytes(addr, size) {
                let bits = match access.endian {
                    Endian::Little => Bits::from_le_bytes(access.width, &data),
                    Endian::Big => Bits::from_be_bytes(access.width, &data),
                };
                return Ok((word::constant(s, &bits), s.tt()));
            }
            return Ok((value, s.ff()));
        }
        let addr = s.zext(addr, 64 - s.width(addr));
        let mut covered = s.ff();
        for r in &mut self.regions {
            let Some(last) = r
                .end
                .checked_sub((size - 1) as u64)
                .filter(|&end| end >= r.base)
            else {
                continue;
            };
            let start = s.bv_u64(r.base, 64);
            let end = s.bv_u64(last, 64);
            let low = s.bvule(start, addr);
            let high = s.bvule(addr, end);
            let in_region = s.and2(low, high);
            if s.bool_value(in_region) == Some(false) {
                continue;
            }
            let rom = match r.rom {
                Some(rom) => rom,
                None => {
                    let len = (r.end - r.base)
                        .checked_add(1)
                        .and_then(|len| usize::try_from(len).ok())
                        .ok_or("immutable memory table budget exhausted")?;
                    self.table_bytes = self
                        .table_bytes
                        .checked_sub(len)
                        .ok_or("immutable memory table budget exhausted")?;
                    let parts = &self.parts[r.parts.clone()];
                    let bytes: std::sync::Arc<[u8]> = if let [(_, bytes)] = parts {
                        std::sync::Arc::from(*bytes)
                    } else {
                        let mut bytes = Vec::with_capacity(len);
                        for &(_, part) in parts {
                            bytes.extend_from_slice(part);
                        }
                        std::sync::Arc::from(bytes)
                    };
                    let rom = s.add_rom(RomTable::new(r.base, bytes));
                    r.rom = Some(rom);
                    rom
                }
            };
            let read = rom_value(s, rom, addr, size as u64, access.endian);
            value = s.ite(in_region, read, value);
            covered = s.or2(covered, in_region);
        }
        Ok((value, covered))
    }

    fn concrete_bytes(&self, addr: u64, size: usize) -> Option<std::borrow::Cow<'_, [u8]>> {
        let i = self
            .parts
            .partition_point(|&(base, _)| base <= addr)
            .checked_sub(1)?;
        let (base, part) = self.parts[i];
        let first = part.get(usize::try_from(addr - base).ok()?..)?;
        if let Some(bytes) = first.get(..size) {
            return Some(std::borrow::Cow::Borrowed(bytes));
        }
        let run = self.regions.get(
            self.regions
                .partition_point(|r| r.base <= addr)
                .checked_sub(1)?,
        )?;
        if addr.checked_add((size - 1) as u64)? > run.end {
            return None;
        }
        let mut data = Vec::with_capacity(size);
        data.extend_from_slice(first);
        for &(_, part) in &self.parts[i + 1..run.parts.end] {
            data.extend_from_slice(&part[..part.len().min(size - data.len())]);
            if data.len() == size {
                break;
            }
        }
        Some(std::borrow::Cow::Owned(data))
    }
}

#[derive(Clone, Copy)]
struct ReturnAbi<'a> {
    config: &'a SandboxConfig,
    target: Address,
    pointer: u64,
}

struct Encoder<'a> {
    s: Solver,
    fixed: WitnessInputs,
    entry: BTreeMap<RegId, Expr>,
    reach: Expr,
    value: Option<Expr>,
    output: (RegId, Width),
    unsupported: Vec<Unsupported>,
    edge_args: Vec<Expr>,
    memory: Memory<'a>,
    abi: Option<ReturnAbi<'a>>,
    steps: usize,
    work: usize,
    max_terms: usize,
}

fn encode(
    function: &Function,
    provenance: &Provenance,
    config: &ConcretizeConfig<'_>,
) -> Result<Projection, String> {
    let limits = config.limits;
    let shape = function
        .blocks
        .iter()
        .fold(function.params.len(), |cost, block| {
            cost.saturating_add(1 + block.params.len())
                .saturating_add(block.insts.len())
        });
    if shape > limits.max_terms {
        return Err("function size exceeds the term budget".into());
    }
    verify(function)?;
    if config.abi.is_some_and(|(abi, _)| abi.buffers.iter().any(|(_, buffer)| {
        buffer.uninitialized && buffer.initial_bytes.len() < buffer.size
    })) {
        // These reads are unsupported sandbox events, not infeasible memory faults.
        return Err("symbolic evaluation does not model uninitialized caller-frame buffers".into());
    }
    let initial = config
        .abi
        .map(|(abi, entry)| sandbox::initial_state(abi, entry))
        .transpose()?;
    let mut fixed = config.fixed_regs.clone();
    let abi = match (&initial, config.abi) {
        (Some(state), Some((abi, _))) => {
            let target = state.return_to.ok_or("missing sandbox return boundary")?;
            let pointer = state.return_pointer.ok_or("missing sandbox return pointer")?;
            sandbox::check_return_provenance(provenance, target, abi.addr_bits)?;
            if config.readonly.is_some_and(|image| {
                image.ranges().iter().any(|&(base, bytes)| {
                    target.pc
                        .checked_sub(base)
                        .is_some_and(|offset| offset < bytes.len() as u64)
                })
            }) {
                return Err("sandbox return sentinel overlaps the symbolic image".into());
            }
            for (&reg, bits) in &state.registers {
                if fixed.get(&reg).is_some_and(|v| v != bits) {
                    return Err(format!(
                        "fixed register {} conflicts with the sandbox ABI state",
                        reg.0
                    ));
                }
                fixed.insert(reg, bits.clone());
            }
            Some(ReturnAbi { config: abi, target, pointer })
        }
        _ => None,
    };
    let output = (config.output_reg, output_width(function, config, &fixed)?);
    let ranges = config
        .readonly
        .into_iter()
        .flat_map(|image| image.ranges().iter().copied())
        .chain(initial.iter().flat_map(|state| state.memory.regions()));
    let default_domain = SandboxConfig {
        addr_bits: config.addr_bits,
        ..SandboxConfig::default()
    };
    let memory = Memory::new(
        ranges,
        config.readonly.is_some() || initial.is_some(),
        abi.map_or(&default_domain, |abi| abi.config),
        limits.max_table_bytes,
        limits.max_terms,
    )?;
    let mut s = Solver::with_config(Config {
        gate_limit: limits.max_gates as u64,
        term_limit: limits.max_terms as u64,
        lazy_mul_width: u32::MAX,
        ..Config::default()
    });
    let args = abi.map_or([].as_slice(), |abi| abi.config.arguments.as_slice());
    if args.len() != function.params.len()
        || args
            .iter()
            .zip(&function.params)
            .any(|(arg, p)| arg.width() != p.width)
    {
        return Err("function parameters require matching concrete sandbox arguments".into());
    }
    let values = function
        .params
        .iter()
        .zip(args)
        .map(|(p, bits)| (p.id, word::constant(&mut s, bits)))
        .collect();
    let path = Path {
        guard: s.tt(),
        block: BlockId(0),
        values,
        registers: BTreeMap::new(),
        stop: config.stop_at.map(|at| {
            StopBoundary::new(at, abi.map_or(config.addr_bits, |abi| abi.config.addr_bits),
                abi.is_some_and(|abi| abi.config.has_delay_slots))
        }),
    };
    let mut enc = Encoder {
        reach: s.ff(),
        s,
        fixed,
        entry: BTreeMap::new(),
        output,
        value: None,
        unsupported: Vec::new(),
        edge_args: Vec::new(),
        memory,
        abi,
        steps: limits.max_steps,
        work: limits.max_gates.saturating_mul(8),
        max_terms: limits.max_terms,
    };
    enc.lower(function, provenance, config.stop_at, path)?;
    Ok(Projection {
        solver: enc.s,
        reach: enc.reach,
        value: enc.value,
        entry: enc.entry,
        fixed: enc.fixed,
        unsupported: enc.unsupported,
    })
}

fn output_width(
    f: &Function,
    config: &ConcretizeConfig<'_>,
    fixed: &WitnessInputs,
) -> Result<Width, String> {
    let ir = f.blocks.iter().flat_map(|b| &b.insts).find_map(|i| {
        if let Op::ReadReg(id, width) | Op::WriteReg(id, width) = i.op
            && id == config.output_reg
        {
            Some(width)
        } else {
            None
        }
    });
    let width = config
        .output_width
        .or(ir)
        .or_else(|| fixed.get(&config.output_reg).map(Bits::width))
        .or_else(|| {
            let (abi, _) = config.abi?;
            let (reg, bits) = abi.observation_pc(config.stop_at?)?;
            (reg == config.output_reg).then_some(bits.width())
        })
        .ok_or("cannot infer output register width")?;
    if ir.is_some_and(|ir| ir != width) {
        return Err("output width disagrees with IR".into());
    }
    Ok(width)
}

impl Encoder<'_> {
    fn live(&self, guard: Expr) -> bool {
        self.s.bool_value(guard) != Some(false)
    }

    fn charge(&mut self, work: usize) -> Result<(), String> {
        self.work = self
            .work
            .checked_sub(work)
            .ok_or("symbolic lowering work budget exhausted")?;
        if self.s.len() > self.max_terms {
            return Err("solver term budget exhausted".into());
        }
        Ok(())
    }

    fn step(&mut self) -> Result<(), String> {
        self.steps = self
            .steps
            .checked_sub(1)
            .ok_or("symbolic step budget exhausted")?;
        self.charge(1)
    }

    fn lower(
        &mut self,
        f: &Function,
        provenance: &Provenance,
        stop: Option<Address>,
        initial: Path,
    ) -> Result<(), String> {
        let mut remaining = vec![initial];
        'path: while let Some(mut path) = remaining.pop() {
            while self.live(path.guard) {
                let id = path.block;
                let body = &f.blocks[id.0 as usize];
                for (i, inst) in body.insts.iter().enumerate() {
                    let site = Site::Inst(id, i);
                    if self.stop(&mut path, provenance, site) {
                        continue 'path;
                    }
                    self.step()?;
                    self.instruction(&mut path, site, inst)?;
                    if !self.live(path.guard) {
                        continue 'path;
                    }
                }
                let site = Site::Term(id);
                if self.stop(&mut path, provenance, site) {
                    continue 'path;
                }
                self.step()?;
                match &body.term {
                    Term::Jump(edge) => self.enter(f, &mut path, edge),
                    Term::BranchIf { cond, yes, no } => {
                        let cond = self.operand(&path, cond);
                        let cond = word::is_set(&mut self.s, cond);
                        let yes_guard = self.s.and2(path.guard, cond);
                        let not = self.s.not(cond);
                        let no_guard = self.s.and2(path.guard, not);
                        if self.live(yes_guard) {
                            if self.live(no_guard) {
                                self.charge(
                                    path.values.len().saturating_add(path.registers.len()),
                                )?;
                                let mut other = path.clone();
                                other.guard = no_guard;
                                self.enter(f, &mut other, no);
                                remaining.push(other);
                            }
                            path.guard = yes_guard;
                            self.enter(f, &mut path, yes);
                        } else {
                            path.guard = no_guard;
                            self.enter(f, &mut path, no);
                        }
                    }
                    Term::Return(_) => {
                        if let Some(abi) = self.abi {
                            self.return_port(&mut path, site, abi)?;
                        }
                        if stop.is_none() && self.live(path.guard) {
                            self.observe(&path, site);
                        }
                        continue 'path;
                    }
                    Term::IndirectJump { context, target } => {
                        if let Some(abi) = self.abi {
                            let context = self.operand(&path, context);
                            let target = self.operand(&path, target);
                            let at = self.s.bv_u64(u64::from(abi.target.context.0), 32);
                            let ctx = self.s.eq(context, at);
                            let extra = 64 - self.s.width(target);
                            let target = self.s.zext(target, extra);
                            let pc = self.s.bv_u64(abi.target.pc, 64);
                            let pc = self.s.eq(target, pc);
                            let ret = self.s.and2(ctx, pc);
                            let other = self.s.not(ret);
                            let lost = self.s.and2(path.guard, other);
                            self.lose(
                                lost,
                                site,
                                "indirect transfer does not return to the sentinel",
                            );
                            path.guard = self.s.and2(path.guard, ret);
                            if stop.is_none() && self.live(path.guard) {
                                self.observe(&path, site);
                            }
                        } else {
                            self.lose(path.guard, site, "indirect transfer requires a sandbox ABI");
                        }
                        continue 'path;
                    }
                    Term::Call { .. } => {
                        self.lose(path.guard, site, "call");
                        continue 'path;
                    }
                    Term::TrapExit(reason) => {
                        if *reason == TrapReason::Unimplemented {
                            self.lose(path.guard, site, "unimplemented instruction");
                        }
                        continue 'path;
                    }
                }
            }
        }
        self.charge(0)
    }

    fn stop(&mut self, path: &mut Path, provenance: &Provenance, site: Site) -> bool {
        let Some(stop) = &mut path.stop else {
            return false;
        };
        let bundle = provenance.get(&site).map_or([].as_slice(), AsRef::as_ref);
        match stop.visit(bundle) {
            StopMatch::Before(at) => {
                if let Some((reg, bits)) = self.abi.and_then(|abi| abi.config.observation_pc(at))
                    && reg == self.output.0
                {
                    if bits.width() == self.output.1 {
                        let value = word::constant(&mut self.s, &bits);
                        self.observe_value(path.guard, value);
                    } else {
                        self.lose(
                            path.guard,
                            site,
                            "observation PC register width disagrees with output",
                        );
                    }
                } else {
                    self.observe(path, site);
                }
            }
            StopMatch::InsideBundle => self.lose(
                path.guard,
                site,
                "stop PC is inside a fused provenance bundle",
            ),
            StopMatch::AfterDelaySlot => {
                self.lose(path.guard, site, "stop PC is reached after its delay slot")
            }
            StopMatch::No => return false,
        }
        true
    }

    fn operand(&mut self, path: &Path, operand: &Operand) -> Expr {
        match operand {
            Operand::Imm(bits) => word::constant(&mut self.s, bits),
            Operand::Value(id) => path.values[id],
        }
    }

    fn enter(&mut self, f: &Function, path: &mut Path, edge: &Edge) {
        let target = &f.blocks[edge.block.0 as usize];
        for arg in &edge.args {
            let term = self.operand(path, arg);
            self.edge_args.push(term);
        }
        path.values.extend(
            target
                .params
                .iter()
                .zip(self.edge_args.drain(..))
                .map(|(param, word)| (param.id, word)),
        );
        path.block = edge.block;
    }

    fn register(&mut self, path: &Path, id: RegId, width: Width) -> Result<Expr, String> {
        let term = if let Some(&term) = path.registers.get(&id).or_else(|| self.entry.get(&id)) {
            term
        } else if let Some(bits) = self.fixed.get(&id) {
            word::constant(&mut self.s, bits)
        } else {
            let term = self
                .s
                .declare_bv(&format!("r{}", id.0), u32::from(width.bits()));
            self.entry.insert(id, term);
            term
        };
        if self.s.width(term) != u32::from(width.bits()) {
            return Err(format!("wrong width for register {}", id.0));
        }
        Ok(term)
    }

    fn observe(&mut self, path: &Path, site: Site) {
        match self.register(path, self.output.0, self.output.1) {
            Ok(value) => self.observe_value(path.guard, value),
            Err(detail) => self.lose(path.guard, site, detail),
        }
    }

    fn observe_value(&mut self, guard: Expr, value: Expr) {
        self.value = Some(
            self.value
                .map_or(value, |prev| self.s.ite(guard, value, prev)),
        );
        self.reach = self.s.or2(self.reach, guard);
    }

    fn lose(&mut self, guard: Expr, site: Site, detail: impl Into<String>) {
        if self.live(guard) {
            self.unsupported.push((guard, site, detail.into()));
        }
    }

    fn return_port(
        &mut self,
        path: &mut Path,
        site: Site,
        abi: ReturnAbi<'_>,
    ) -> Result<(), String> {
        let width = Width::new(abi.config.addr_bits).expect("validated ABI width");
        let reg = abi.config.link_reg.unwrap_or(abi.config.sp_reg);
        let pointer = match self.register(path, reg, width) {
            Ok(value) => value,
            Err(detail) => {
                self.lose(path.guard, site, detail);
                path.guard = self.s.ff();
                return Ok(());
            }
        };
        let raw = if abi.config.link_reg.is_none() {
            let word = width.bits() / 8;
            let access = Access {
                width,
                endian: abi.config.endian,
                align: word,
            };
            let raw = self.load(path, site, pointer, access)?;
            let size = self.s.bv_u64(u64::from(word), u32::from(width.bits()));
            let sp = self.s.bvadd(pointer, size);
            let no_wrap = self.s.bvule(pointer, sp);
            let wrap = self.s.not(no_wrap);
            let overflow = self.s.and2(path.guard, wrap);
            self.lose(overflow, site, "return stack pointer overflow");
            path.guard = self.s.and2(path.guard, no_wrap);
            path.registers.insert(reg, sp);
            raw
        } else {
            pointer
        };
        let expected = self.s.bv_u64(abi.pointer, u32::from(width.bits()));
        let matches = self.s.eq(expected, raw);
        let mismatch = self.s.not(matches);
        let lost = self.s.and2(path.guard, mismatch);
        self.lose(
            lost,
            site,
            "return slot or link register does not match the sentinel",
        );
        path.guard = self.s.and2(path.guard, matches);
        Ok(())
    }

    fn load(
        &mut self,
        path: &mut Path,
        site: Site,
        pointer: Expr,
        access: Access,
    ) -> Result<Expr, String> {
        if access.align > 1 {
            let width = self.s.width(pointer);
            let mask = self.s.bv_u64(u64::from(access.align - 1), width);
            let offset = self.s.bvand(pointer, mask);
            let zero = self.s.bv_zero(width);
            let aligned = self.s.eq(offset, zero);
            let misaligned = self.s.not(aligned);
            let lost = self.s.and2(path.guard, misaligned);
            self.lose(lost, site, "misaligned memory read");
            path.guard = self.s.and2(path.guard, aligned);
        }
        if !self.live(path.guard) {
            return Ok(self.s.bv_zero(u32::from(access.width.bits())));
        }
        self.charge(self.memory.regions.len().saturating_mul(64))?;
        let (value, covered) = self.memory.load(&mut self.s, pointer, access)?;
        path.guard = self.s.and2(path.guard, covered);
        Ok(value)
    }

    fn instruction(&mut self, path: &mut Path, site: Site, inst: &Inst) -> Result<(), String> {
        let mut args = [self.s.ff(); 4];
        let args = &mut args[..inst.args.len()];
        for (encoded, arg) in args.iter_mut().zip(&inst.args) {
            *encoded = self.operand(path, arg);
        }
        let lowered = match inst.op {
            Op::ReadReg(id, width) => self.register(path, id, width).map(|t| vec![t]),
            Op::WriteReg(id, _) => {
                path.registers.insert(id, args[0]);
                return Ok(());
            }
            Op::ReadInput(id, width) => self
                .abi
                .and_then(|abi| abi.config.inputs.get(&id))
                .filter(|b| b.width() == width)
                .map(|bits| vec![word::constant(&mut self.s, bits)])
                .ok_or_else(|| format!("unconfigured or wrong-width input {id}")),
            Op::ReadMem(access) if self.memory.known => {
                Ok(vec![self.load(path, site, args[0], access)?])
            }
            Op::Trap(reason) if reason != TrapReason::Unimplemented => {
                path.guard = self.s.ff();
                return Ok(());
            }
            Op::Fp(op) => {
                self.charge(word::fp_work(op))?;
                word::lower_fp(&mut self.s, op, args).map(|lowered| {
                    let rounded = self.s.not(lowered.rounding_trap);
                    let normal = self.s.not(lowered.subnormal_trap);
                    path.guard = self.s.and(&[path.guard, rounded, normal]);
                    lowered.results
                })
            }
            Op::ReadMem(_)
            | Op::WriteMem(_)
            | Op::Trap(_)
            | Op::Barrier(_)
            | Op::DeviceRead(..)
            | Op::DeviceWrite(..)
            | Op::Havoc(_) | Op::Observe(_) => Err(format!("{:?}", inst.op)),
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
                let width = args.first().map_or(1, |&arg| self.s.width(arg) as usize);
                let work = if let Op::Binary(op) = inst.op {
                    binary_work(op, width, width)
                } else if let Op::LaneMap { op, lane } = inst.op {
                    binary_work(op, width, usize::from(lane.bits()))
                } else {
                    width
                };
                self.charge(work)?;
                word::lower(&mut self.s, &inst.op, args)
            }
        };
        match lowered {
            Ok(results) => path.values.extend(
                inst.results
                    .iter()
                    .zip(results)
                    .map(|(binding, word)| (binding.id, word)),
            ),
            Err(detail) => {
                self.lose(path.guard, site, detail);
                path.guard = self.s.ff();
            }
        }
        Ok(())
    }
}
