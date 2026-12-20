//! Execute one verified function concretely and shadow selected inputs with bitvectors.
//!
//! The host must implement stable registers and ordinary, nonaliasing byte RAM for
//! the declared ranges, with the requested byte order. Selected ordered memory
//! reads are independent host replies, never RAM. Opaque events must not read
//! or change shadow-dependent state except through their explicit requests
//! and replies.
//! Addresses and opaque write payloads are fixed to their observed values, not
//! symbolically dispatched. Different inputs require a fresh live host; replay is
//! only for the exact requests and exit of a previously recorded execution.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::ops::RangeInclusive;
use std::sync::Arc;

use ir_core::ast::{
    Access, Binding, Bits, ContextId, Edge, Endian, Function, Inst, Op, Operand, RegId, Term,
    ValueId, Width,
};
use ir_core::provenance::{Address, Site};
use ir_eval::trace::{Record, Recorder, Replay};
use ir_eval::{Executable, Exit, Machine, MachineEnv, Step};

use crate::{Aig, Cdcl, Encoded, Lit, Model, Word, blast};

#[derive(Clone, Debug, Default)]
pub struct Config {
    /// Zero-based function parameter indexes.
    pub parameters: BTreeSet<usize>,
    /// ReadInput source IDs, not device IDs. Every dynamic read of a selected ID is independent.
    pub read_inputs: BTreeSet<u32>,
    /// Ordinary byte-addressed RAM ranges, inclusive. All other memory is opaque.
    pub ram: Vec<RangeInclusive<u64>>,
}

/// One dynamic ReadInput, indexed by occurrence within its source ID, from zero.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct InputRead {
    pub id: u32,
    pub occurrence: usize,
}

/// One dynamic ordered ReadMem reply, indexed from zero for this exact address and access.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct OrderedRead {
    pub address: u64,
    pub access: Access,
    pub occurrence: usize,
}

impl Ord for OrderedRead {
    fn cmp(&self, other: &Self) -> Ordering {
        let key = |read: &Self| {
            (
                read.address,
                read.access.width,
                read.access.endian as u8,
                read.access.align,
                read.occurrence,
            )
        };
        key(self).cmp(&key(other))
    }
}

impl PartialOrd for OrderedRead {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub struct Inputs {
    pub params: Vec<Bits>,
    /// Initial values of selected RAM bytes. The live host must initialize them accordingly.
    pub memory: BTreeMap<u64, u8>,
    /// Values the host must return for these reads. Missing entries use and capture the live reply.
    pub reads: BTreeMap<InputRead, Bits>,
    /// Full ordered memory replies, including fixed bits. Missing entries use and capture
    /// the live reply. The engine checks supplied values; it never replaces host replies.
    pub ordered_reads: BTreeMap<OrderedRead, Bits>,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Branch {
    pub site: Site,
    pub taken: bool,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Indirect {
    pub site: Site,
    pub address: Address,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Goal {
    Branch(Branch),
    Indirect(Indirect),
}

#[derive(Clone, Debug, Default)]
pub struct Coverage {
    pub branches: BTreeSet<Branch>,
    pub indirect: BTreeSet<Indirect>,
}

impl Coverage {
    pub fn record(&mut self, execution: &Execution) {
        self.branches.extend(execution.branches().iter().copied());
        self.indirect.extend(execution.indirect);
    }

    fn contains(&self, goal: Goal) -> bool {
        match goal {
            Goal::Branch(branch) => self.branches.contains(&branch),
            Goal::Indirect(indirect) => self.indirect.contains(&indirect),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Execution {
    pub inputs: Arc<Inputs>,
    pub exit: Exit,
    pub indirect: Option<Indirect>,
    branches: Arc<Vec<Branch>>,
}

impl Execution {
    /// Decisions in dynamic order, including concrete branches and repeated loop sites.
    pub fn branches(&self) -> &[Branch] {
        &self.branches
    }
}

#[derive(Clone, Debug)]
pub struct Candidate {
    pub inputs: Arc<Inputs>,
    pub goal: Goal,
    prefix: Arc<Vec<Branch>>,
    prefix_len: usize,
}

impl Candidate {
    /// Verify the proposed goal was reached after the same ordered branch prefix.
    pub fn reaches(&self, execution: &Execution) -> bool {
        let prefix = &self.prefix[..self.prefix_len];
        let path = execution.branches();
        if !path.starts_with(prefix) {
            return false;
        }
        match self.goal {
            Goal::Branch(branch) => path.get(prefix.len()) == Some(&branch),
            Goal::Indirect(indirect) => {
                path.len() == prefix.len() && execution.indirect == Some(indirect)
            }
        }
    }
}

#[derive(Debug)]
pub struct Alternatives {
    pub branches: Vec<Candidate>,
    pub indirect: Vec<Candidate>,
    /// Whether all uncovered targets satisfying this run's full prefix and concretizations
    /// were enumerated. This is not a claim about targets on other paths.
    pub indirect_complete: bool,
}

pub struct Run {
    execution: Execution,
    analysis: Option<Analysis>,
}

impl Run {
    pub fn execution(&self) -> &Execution {
        &self.execution
    }

    /// False when execution never allocated a symbolic graph.
    pub fn has_symbolic_inputs(&self) -> bool {
        self.analysis.is_some()
    }

    /// Find a witness for each feasible uncovered branch, and enumerate at most `indirect_limit`
    /// uncovered targets of this run's final indirect jump. This run's own coverage is excluded.
    pub fn alternatives(
        &self,
        covered: &Coverage,
        indirect_limit: usize,
    ) -> Result<Alternatives, String> {
        let mut result = Alternatives {
            branches: Vec::new(),
            indirect: Vec::new(),
            indirect_complete: true,
        };
        let Some(analysis) = self.analysis.as_ref() else {
            return Ok(result);
        };
        if analysis.flips.is_empty() && analysis.dispatch.is_none() {
            return Ok(result);
        }
        let execution = &self.execution;
        let mut found: BTreeSet<_> = execution.branches().iter().copied().collect();
        let mut assertions = Vec::new();
        let mut encoded = None;
        let mut prefix = 0;
        for flip in &analysis.flips {
            let branch = execution.branches()[flip.index];
            let opposite = Branch {
                taken: !branch.taken,
                ..branch
            };
            if covered.branches.contains(&opposite) || found.contains(&opposite) {
                continue;
            }
            assertions.extend_from_slice(&analysis.path[prefix..flip.prefix]);
            prefix = flip.prefix;
            assertions.push(!analysis.path[prefix]);
            if let Some(model) = solver(analysis, &mut encoded)?.solve(&assertions)? {
                found.insert(opposite);
                result.branches.push(candidate(
                    execution,
                    analysis,
                    &model,
                    Goal::Branch(opposite),
                    flip.index,
                    flip.sources,
                ));
            }
            assertions.pop();
        }

        let (Some(indirect), Some(dispatch)) = (execution.indirect, analysis.dispatch.as_ref())
        else {
            return Ok(result);
        };
        let solver = solver(analysis, &mut encoded)?;
        let mut block = Vec::new();
        let first = Indirect {
            site: indirect.site,
            address: Address {
                context: ContextId(0),
                pc: 0,
            },
        };
        for address in covered
            .indirect
            .range(first..)
            .take_while(|entry| entry.site == indirect.site)
            .map(|entry| entry.address)
            .chain([indirect.address])
        {
            dispatch.exclude(solver, &mut block, indirect.address, address)?;
        }
        while let Some(model) = solver.solve(&analysis.path)? {
            if result.indirect.len() == indirect_limit {
                result.indirect_complete = false;
                break;
            }
            let address = dispatch.decode(&model, indirect.address);
            let goal = Goal::Indirect(Indirect {
                address,
                ..indirect
            });
            result.indirect.push(candidate(
                execution,
                analysis,
                &model,
                goal,
                execution.branches().len(),
                analysis.sources.len(),
            ));
            dispatch.exclude(solver, &mut block, indirect.address, address)?;
        }
        Ok(result)
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Instruction/terminator steps per run, including loop iterations.
    pub fuel: usize,
    /// Total attempted runs, including the seed and rejected candidates.
    pub runs: usize,
    /// Maximum new indirect targets enumerated per successful path.
    pub indirect_targets: usize,
}

#[derive(Debug)]
pub struct Failure {
    pub candidate: Candidate,
    pub error: String,
}

#[derive(Debug)]
pub struct Exploration {
    pub coverage: Coverage,
    pub runs: Vec<Execution>,
    /// Failed runs do not add coverage or generate further candidates.
    pub failures: Vec<Failure>,
    pub run_limit_reached: bool,
    /// False if any analyzed successful path hit its indirect enumeration limit.
    pub indirect_complete: bool,
}

pub struct Concolic<'a> {
    function: &'a Function,
    executable: Executable<'a>,
    config: Config,
    ordered_read_masks: HashMap<(u64, Access), Bits>,
}

impl<'a> Concolic<'a> {
    pub fn new(function: &'a Function, mut config: Config) -> Result<Self, String> {
        let executable = Executable::new(function)?;
        if config
            .parameters
            .iter()
            .any(|&index| index >= function.params.len())
        {
            return Err("symbolic parameter index out of bounds".into());
        }
        config.ram = normalize_ram(config.ram)?;
        Ok(Self {
            function,
            executable,
            config,
            ordered_read_masks: HashMap::new(),
        })
    }

    /// Symbolize the masked bits of each successful ReadMem reply matching the
    /// exact address, width, endianness and alignment. The nonzero mask is in
    /// reply bit order; other bits stay fixed to the observed value. The host
    /// still performs the original request once, with its normal effects.
    pub fn with_ordered_read(
        mut self,
        address: u64,
        access: Access,
        variable_mask: Bits,
    ) -> Result<Self, String> {
        if !access.width.bits().is_multiple_of(8) || !access.align.is_power_of_two() {
            return Err(format!("invalid ordered read access {access:?}"));
        }
        if variable_mask.width() != access.width || variable_mask == Bits::from_u64(access.width, 0)
        {
            return Err("ordered read requires a nonzero mask of the access width".into());
        }
        let in_ram = if self.config.ram.is_empty() {
            last_byte(address, access.width)?;
            false
        } else {
            ram_access(&self.config.ram, address, access.width)?
        };
        if in_ram {
            return Err(format!("ordered read at {address:#x} overlaps declared RAM"));
        }
        if self
            .ordered_read_masks
            .insert((address, access), variable_mask)
            .is_some()
        {
            return Err(format!(
                "duplicate ordered read selector at {address:#x}: {access:?}"
            ));
        }
        Ok(self)
    }

    pub fn run(
        &self,
        inputs: &Inputs,
        host: &mut impl MachineEnv,
        fuel: usize,
    ) -> Result<Run, String> {
        let mut machine = self.executable.start(&inputs.params)?;
        let mut shadow = Shadow::new(&self.config, &self.ordered_read_masks, self.function, inputs)?;
        for _ in 0..fuel {
            let site = machine
                .site()
                .ok_or("concolic machine stopped without an exit")?;
            let mut taken = None;
            let step = machine
                .step_with_branch(host, |branch| taken = Some(branch.taken))
                .map_err(|error| format!("{site:?}: {error}"))?;
            match site {
                Site::Inst(block, index) => {
                    let inst = &self.function.blocks[block.0 as usize].insts[index];
                    match step {
                        Step::Advanced(_) => {}
                        Step::Exit(exit) => {
                            return Err(format!("concolic instruction exited at {site:?}: {exit:?}"));
                        }
                    }
                    shadow
                        .inst(&machine, inst)
                        .map_err(|error| format!("{site:?}: {error}"))?;
                }
                Site::Term(block) => match &self.function.blocks[block.0 as usize].term {
                    Term::Jump(edge) => shadow.enter(self.function, edge),
                    Term::BranchIf { cond, yes, no } => {
                        let taken = taken.ok_or("missing concrete branch decision")?;
                        shadow.branch(Branch { site, taken }, cond);
                        shadow.enter(self.function, if taken { yes } else { no });
                    }
                    Term::Return(operands) => return shadow.finish(step, None, operands),
                    Term::IndirectJump { context, target } => {
                        shadow.dispatch(context, target);
                        return shadow.finish(step, Some(site), &[]);
                    }
                    Term::Call { .. } => {
                        return Err(format!(
                            "concolic call at {site:?} requires external dispatch"
                        ));
                    }
                    Term::TrapExit(reason) => {
                        return Err(format!("concolic trap at {site:?}: {reason}"));
                    }
                },
            }
        }
        Err("concolic execution fuel exhausted".into())
    }

    /// Append the actual host requests/replies, including a failed callback, without retries.
    pub fn record(
        &self,
        inputs: &Inputs,
        host: &mut impl MachineEnv,
        fuel: usize,
        records: &mut Vec<Record>,
    ) -> Result<Run, String> {
        self.run(
            inputs,
            &mut Recorder::new(host, |request, reply| {
                records.push(Record::capture(request, reply));
                Ok(())
            }),
            fuel,
        )
    }

    /// Require exact event matches, no leftover records, and the same final exit.
    pub fn replay(
        &self,
        inputs: &Inputs,
        records: impl IntoIterator<Item = Record>,
        expected: &Exit,
        fuel: usize,
    ) -> Result<Run, String> {
        let mut replay = Replay::new(records.into_iter());
        let run = self.run(inputs, &mut replay, fuel)?;
        replay.finish()?;
        if &run.execution.exit != expected {
            return Err(format!(
                "concolic replay exit: expected {expected:?}, got {:?}",
                run.execution.exit
            ));
        }
        Ok(run)
    }

    /// Explore with a fresh host for each input assignment, initialized from the same state
    /// except for the given inputs. Missing selected reads may use deterministic host defaults.
    /// The seed must succeed; subsequent faulting or divergent witnesses are reported separately.
    pub fn explore<H: MachineEnv>(
        &self,
        seed: Inputs,
        limits: Limits,
        mut host: impl FnMut(&Inputs) -> Result<H, String>,
    ) -> Result<Exploration, String> {
        if limits.runs == 0 {
            return Err("concolic exploration requires at least one run".into());
        }
        let mut result = Exploration {
            coverage: Coverage::default(),
            runs: Vec::new(),
            failures: Vec::new(),
            run_limit_reached: false,
            indirect_complete: true,
        };
        let mut queue = VecDeque::new();
        let initial = self.run(&seed, &mut host(&seed)?, limits.fuel)?;
        let mut attempted = HashSet::from([Arc::new(seed), Arc::clone(&initial.execution.inputs)]);
        result.add(initial, &mut queue, limits.indirect_targets)?;
        while result.runs.len() + result.failures.len() < limits.runs {
            let Some(next) = queue.pop_front() else { break };
            if result.coverage.contains(next.goal) || !attempted.insert(Arc::clone(&next.inputs)) {
                continue;
            }
            let run = host(&next.inputs)
                .and_then(|mut env| self.run(&next.inputs, &mut env, limits.fuel));
            match run {
                Ok(run) if next.reaches(run.execution()) => {
                    attempted.insert(Arc::clone(&run.execution.inputs));
                    result.add(run, &mut queue, limits.indirect_targets)?;
                }
                Ok(_) => result.failures.push(Failure {
                    candidate: next,
                    error: "candidate did not reach its predicted path".into(),
                }),
                Err(error) => result.failures.push(Failure {
                    candidate: next,
                    error,
                }),
            }
        }
        result.run_limit_reached = queue
            .iter()
            .any(|next| !result.coverage.contains(next.goal) && !attempted.contains(&next.inputs));
        Ok(result)
    }
}

impl Exploration {
    fn add(
        &mut self,
        run: Run,
        queue: &mut VecDeque<Candidate>,
        indirect_limit: usize,
    ) -> Result<(), String> {
        self.coverage.record(run.execution());
        let alternatives = run.alternatives(&self.coverage, indirect_limit)?;
        self.indirect_complete &= alternatives.indirect_complete;
        queue.extend(alternatives.branches);
        queue.extend(alternatives.indirect);
        self.runs.push(run.execution);
        Ok(())
    }
}

// A symbolic word may be shared by parallel edge assignments and register reads.
type Symbol = Arc<Word>;

struct Flip {
    index: usize,
    prefix: usize,
    sources: usize,
}

#[derive(Default)]
struct Analysis {
    aig: Aig,
    sources: Vec<(Source, Symbol)>,
    path: Vec<Lit>,
    flips: Vec<Flip>,
    dispatch: Option<Dispatch>,
}

#[derive(Clone, Copy)]
enum Source {
    Param(usize),
    Byte(u64),
    Read { read: InputRead, supplied: bool },
    OrderedRead { read: OrderedRead, supplied: bool },
}

struct Dispatch {
    context: Option<Symbol>,
    target: Option<Symbol>,
}

impl Dispatch {
    fn decode(&self, model: &Model, concrete: Address) -> Address {
        let low = |bits: &Word| {
            bits.iter()
                .enumerate()
                .fold(0, |acc, (i, &lit)| acc | (u64::from(model.get(lit)) << i))
        };
        Address {
            context: self
                .context
                .as_deref()
                .map_or(concrete.context, |word| ContextId(low(word) as u32)),
            pc: self.target.as_deref().map_or(concrete.pc, low),
        }
    }

    fn exclude(
        &self,
        solver: &mut Encoded<Cdcl>,
        block: &mut Vec<Lit>,
        concrete: Address,
        excluded: Address,
    ) -> Result<(), String> {
        block.clear();
        if differences(
            block,
            self.context.as_deref(),
            u64::from(concrete.context.0),
            u64::from(excluded.context.0),
        ) && differences(block, self.target.as_deref(), concrete.pc, excluded.pc)
        {
            solver.add_clause(block)?;
        }
        Ok(())
    }
}

fn solver<'a>(
    analysis: &Analysis,
    encoded: &'a mut Option<Encoded<Cdcl>>,
) -> Result<&'a mut Encoded<Cdcl>, String> {
    if encoded.is_none() {
        *encoded = Some(analysis.aig.encode::<Cdcl>()?);
    }
    encoded
        .as_mut()
        .ok_or_else(|| "missing encoded concolic graph".into())
}

// Return false when this field alone is necessarily distinct from the excluded target.
fn differences(clause: &mut Vec<Lit>, word: Option<&Word>, concrete: u64, excluded: u64) -> bool {
    let Some(word) = word else {
        return concrete == excluded;
    };
    if word.len() < 64 && excluded >> word.len() != 0 {
        return false;
    }
    for (i, &lit) in word.iter().enumerate() {
        let different = if excluded & (1 << i) != 0 { !lit } else { lit };
        match different.as_const() {
            Some(true) => return false,
            Some(false) => {}
            None => clause.push(different),
        }
    }
    true
}

fn candidate(
    execution: &Execution,
    analysis: &Analysis,
    model: &Model,
    goal: Goal,
    prefix_len: usize,
    source_len: usize,
) -> Candidate {
    let mut inputs = execution.inputs.as_ref().clone();
    for (source, word) in &analysis.sources[..source_len] {
        let bits = model.bits(word);
        match *source {
            Source::Param(index) => inputs.params[index] = bits,
            Source::Byte(address) => {
                inputs.memory.insert(address, bits.low_u64() as u8);
            }
            Source::Read { read, .. } => {
                inputs.reads.insert(read, bits);
            }
            Source::OrderedRead { read, .. } => {
                inputs.ordered_reads.insert(read, bits);
            }
        }
    }
    for (source, _) in &analysis.sources[source_len..] {
        match source {
            Source::Read {
                read,
                supplied: false,
            } => {
                inputs.reads.remove(read);
            }
            Source::OrderedRead {
                read,
                supplied: false,
            } => {
                inputs.ordered_reads.remove(read);
            }
            Source::Param(_)
            | Source::Byte(_)
            | Source::Read { supplied: true, .. }
            | Source::OrderedRead { supplied: true, .. } => {}
        }
    }
    Candidate {
        inputs: Arc::new(inputs),
        goal,
        prefix: Arc::clone(&execution.branches),
        prefix_len,
    }
}

fn constant_byte(byte: u8) -> [Lit; 8] {
    std::array::from_fn(|bit| Lit::constant(byte & (1 << bit) != 0))
}

struct Register {
    bits: Symbol,
    concrete: Bits,
}

struct Shadow<'a> {
    config: &'a Config,
    ordered_read_masks: &'a HashMap<(u64, Access), Bits>,
    inputs: Inputs,
    seeds: Vec<bool>,
    analysis: Option<Analysis>,
    values: HashMap<ValueId, Symbol>,
    bytes: HashMap<u64, [Lit; 8]>,
    // Both unmaterialized inputs and symbolic stores have expected host bytes.
    expected: HashMap<u64, u8>,
    registers: HashMap<RegId, Register>,
    reads: HashMap<u32, usize>,
    ordered_reads: HashMap<(u64, Access), usize>,
    branches: Vec<Branch>,
    edge_args: Vec<Option<Symbol>>,
}

impl<'a> Shadow<'a> {
    fn new(
        config: &'a Config,
        ordered_read_masks: &'a HashMap<(u64, Access), Bits>,
        function: &Function,
        inputs: &Inputs,
    ) -> Result<Self, String> {
        let mut expected = HashMap::with_capacity(inputs.memory.len());
        for (&address, &byte) in &inputs.memory {
            if !ram_access(&config.ram, address, Width::B8)? {
                return Err(format!(
                    "symbolic byte {address:#x} is outside declared RAM"
                ));
            }
            expected.insert(address, byte);
        }
        if inputs
            .reads
            .keys()
            .any(|read| !config.read_inputs.contains(&read.id))
        {
            return Err("input values specified for an unselected ReadInput source".into());
        }
        for (read, reply) in &inputs.ordered_reads {
            if !ordered_read_masks.contains_key(&(read.address, read.access)) {
                return Err(format!(
                    "input value specified for unselected ordered read {read:?}"
                ));
            }
            if reply.width() != read.access.width {
                return Err(format!("incorrect input width for ordered read {read:?}"));
            }
        }
        let mut shadow = Self {
            config,
            ordered_read_masks,
            inputs: inputs.clone(),
            seeds: Vec::new(),
            analysis: None,
            values: HashMap::new(),
            bytes: HashMap::new(),
            expected,
            registers: HashMap::new(),
            reads: HashMap::new(),
            ordered_reads: HashMap::new(),
            branches: Vec::new(),
            edge_args: Vec::new(),
        };
        for &index in &config.parameters {
            let word = shadow.fresh(Source::Param(index), &inputs.params[index], None);
            shadow.values.insert(function.params[index].id, word);
        }
        Ok(shadow)
    }

    fn fresh(&mut self, source: Source, concrete: &Bits, mask: Option<&Bits>) -> Symbol {
        let analysis = self.analysis.get_or_insert_with(Analysis::default);
        let word = if let Some(mask) = mask {
            (0..usize::from(concrete.width().bits()))
                .map(|i| {
                    let value = bit(concrete, i);
                    if bit(mask, i) {
                        self.seeds.push(value);
                        analysis.aig.input()
                    } else {
                        Lit::constant(value)
                    }
                })
                .collect()
        } else {
            let word = analysis.aig.fresh(concrete.width());
            self.seeds.extend((0..word.len()).map(|i| bit(concrete, i)));
            word
        };
        let word = Arc::new(word);
        analysis.sources.push((source, Arc::clone(&word)));
        word
    }

    fn inst(&mut self, machine: &Machine<'_>, inst: &Inst) -> Result<(), String> {
        match &inst.op {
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
            | Op::ByteSelect
            | Op::Fp(_) => self.pure(machine, inst)?,
            Op::ReadReg(id, _) => {
                let binding = inst.results[0];
                if let Some(register) = self.registers.get(id) {
                    if &register.concrete != bound(machine, binding)? {
                        return Err(format!("host changed modeled register {}", id.0));
                    }
                    self.values.insert(binding.id, Arc::clone(&register.bits));
                } else {
                    self.values.remove(&binding.id);
                }
            }
            Op::WriteReg(id, _) => {
                let operand = &inst.args[0];
                if let Some(bits) = symbol(&self.values, operand) {
                    let concrete = concrete(machine, operand)?.clone();
                    self.registers.insert(
                        *id,
                        Register {
                            bits: Arc::clone(bits),
                            concrete,
                        },
                    );
                } else {
                    self.registers.remove(id);
                }
            }
            Op::ReadMem(access) => {
                let binding = inst.results[0];
                let address = self.address(machine, &inst.args[0])?;
                self.values.remove(&binding.id);
                if ram_access(&self.config.ram, address, access.width)? {
                    self.load(address, *access, binding, machine)?;
                } else if let Some(mask) = self.ordered_read_masks.get(&(address, *access)) {
                    self.read_ordered(address, *access, mask, binding, machine)?;
                }
            }
            Op::WriteMem(access) => {
                let address = self.address(machine, &inst.args[0])?;
                let value = &inst.args[1];
                if ram_access(&self.config.ram, address, access.width)? {
                    self.store(address, *access, value, machine)?;
                } else {
                    self.concretize(machine, value)?;
                }
            }
            Op::ReadInput(id, _) => {
                let binding = inst.results[0];
                if self.config.read_inputs.contains(id) {
                    let next = self.reads.entry(*id).or_default();
                    let read = InputRead {
                        id: *id,
                        occurrence: *next,
                    };
                    *next += 1;
                    let bits = bound(machine, binding)?;
                    let (seed, supplied) = match self.inputs.reads.entry(read) {
                        std::collections::btree_map::Entry::Occupied(entry) => {
                            (entry.into_mut(), true)
                        }
                        std::collections::btree_map::Entry::Vacant(entry) => {
                            (entry.insert(bits.clone()), false)
                        }
                    };
                    if &*seed != bits {
                        return Err(format!("host did not supply selected input {read:?}"));
                    }
                    let word = self.fresh(Source::Read { read, supplied }, bits, None);
                    self.values.insert(binding.id, word);
                } else {
                    self.values.remove(&binding.id);
                }
            }
            Op::DeviceRead(..) => {
                self.values.remove(&inst.results[0].id);
            }
            Op::DeviceWrite(..) => self.concretize(machine, &inst.args[0])?,
            Op::Barrier(_) => {}
            Op::Trap(reason) => return Err(format!("concolic trap: {reason}")),
            Op::Observe(_) => return Err("SAT execution does not support replay observers".into()),
            Op::Havoc(_) => return Err("concolic execution cannot run havoc: no execution determines its value".into()),
        }
        Ok(())
    }

    fn pure(&mut self, machine: &Machine<'_>, inst: &Inst) -> Result<(), String> {
        if !inst
            .args
            .iter()
            .any(|operand| symbol(&self.values, operand).is_some())
        {
            for binding in &inst.results {
                self.values.remove(&binding.id);
            }
            return Ok(());
        }
        let mut constants = [const { Vec::new() }; 4];
        let mut args: [&[Lit]; 4] = [&[]; 4];
        for (i, operand) in inst.args.iter().enumerate() {
            if let Some(word) = symbol(&self.values, operand) {
                args[i] = word;
            } else {
                constants[i] = Aig::constant(concrete(machine, operand)?);
            }
        }
        for (index, word) in constants.iter().enumerate() {
            if !word.is_empty() {
                args[index] = word;
            }
        }
        let analysis = self.analysis.as_mut().ok_or("missing symbolic graph")?;
        let results = blast(&mut analysis.aig, &inst.op, &args[..inst.args.len()])?;
        if results.len() != inst.results.len() {
            return Err("incorrect symbolic result count".into());
        }
        for (&binding, word) in inst.results.iter().zip(results) {
            if word.len() != usize::from(binding.width.bits()) {
                return Err("incorrect symbolic result width".into());
            }
            if word.iter().all(|lit| lit.as_const().is_some()) {
                let bits = bound(machine, binding)?;
                if word
                    .iter()
                    .enumerate()
                    .any(|(i, lit)| lit.as_const() != Some(bit(bits, i)))
                {
                    return Err("symbolic constant differs from concrete result".into());
                }
                self.values.remove(&binding.id);
            } else {
                self.values.insert(binding.id, Arc::new(word));
            }
        }
        Ok(())
    }

    fn address(&mut self, machine: &Machine<'_>, operand: &Operand) -> Result<u64, String> {
        self.concretize(machine, operand)?;
        Ok(concrete(machine, operand)?.low_u64())
    }

    fn concretize(&mut self, machine: &Machine<'_>, operand: &Operand) -> Result<(), String> {
        if let Some(word) = symbol(&self.values, operand) {
            let analysis = self.analysis.as_mut().ok_or("missing symbolic graph")?;
            let concrete = concrete(machine, operand)?;
            // Assert each bit directly, without introducing gates for equality guards.
            analysis
                .path
                .extend(word.iter().enumerate().filter_map(|(i, &lit)| {
                    let expected = if bit(concrete, i) { lit } else { !lit };
                    (expected.as_const() != Some(true)).then_some(expected)
                }));
        }
        Ok(())
    }

    fn read_ordered(
        &mut self,
        address: u64,
        access: Access,
        mask: &Bits,
        binding: Binding,
        machine: &Machine<'_>,
    ) -> Result<(), String> {
        let next = self.ordered_reads.entry((address, access)).or_default();
        let read = OrderedRead {
            address,
            access,
            occurrence: *next,
        };
        *next += 1;
        let bits = bound(machine, binding)?;
        let supplied = match self.inputs.ordered_reads.entry(read) {
            std::collections::btree_map::Entry::Occupied(entry) => {
                if entry.get() != bits {
                    return Err(format!(
                        "host did not supply selected ordered read {read:?}"
                    ));
                }
                true
            }
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(bits.clone());
                false
            }
        };
        let word = self.fresh(Source::OrderedRead { read, supplied }, bits, Some(mask));
        self.values.insert(binding.id, word);
        Ok(())
    }

    fn load(
        &mut self,
        address: u64,
        access: Access,
        binding: Binding,
        machine: &Machine<'_>,
    ) -> Result<(), String> {
        if self.expected.is_empty() {
            return Ok(());
        }
        let end = last_byte(address, access.width)?;
        let mut addresses = byte_addresses(address, end, access.endian).enumerate();
        let Some(first) = addresses.find(|(_, addr)| self.expected.contains_key(addr)) else {
            return Ok(());
        };
        let concrete = bound(machine, binding)?;
        let mut word = Vec::with_capacity(usize::from(access.width.bits()));
        for i in 0..first.0 {
            word.extend_from_slice(&constant_byte(byte(concrete, i)));
        }
        for (i, addr) in std::iter::once(first).chain(addresses) {
            let observed = byte(concrete, i);
            let bits = if let Some(&expected) = self.expected.get(&addr) {
                if expected != observed {
                    return Err(format!("host RAM differs from shadow at {addr:#x}"));
                }
                if let Some(&bits) = self.bytes.get(&addr) {
                    bits
                } else {
                    let input = Bits::from_u64(Width::B8, u64::from(expected));
                    let symbol = self.fresh(Source::Byte(addr), &input, None);
                    let bits: [Lit; 8] = symbol
                        .as_slice()
                        .try_into()
                        .map_err(|_| "incorrect symbolic byte width")?;
                    self.bytes.insert(addr, bits);
                    bits
                }
            } else {
                constant_byte(observed)
            };
            word.extend_from_slice(&bits);
        }
        self.values.insert(binding.id, Arc::new(word));
        Ok(())
    }

    fn store(
        &mut self,
        address: u64,
        access: Access,
        operand: &Operand,
        machine: &Machine<'_>,
    ) -> Result<(), String> {
        let end = last_byte(address, access.width)?;
        if let Some(word) = symbol(&self.values, operand) {
            let concrete = concrete(machine, operand)?;
            for (i, (addr, bits)) in byte_addresses(address, end, access.endian)
                .zip(word.as_chunks::<8>().0)
                .enumerate()
            {
                if bits.iter().all(|lit| lit.as_const().is_some()) {
                    if self.expected.remove(&addr).is_some() {
                        self.bytes.remove(&addr);
                    }
                } else {
                    self.bytes.insert(addr, *bits);
                    self.expected.insert(addr, byte(concrete, i));
                }
            }
        } else if !self.expected.is_empty() {
            for addr in address..=end {
                if self.expected.remove(&addr).is_some() {
                    self.bytes.remove(&addr);
                }
            }
        }
        Ok(())
    }

    fn branch(&mut self, branch: Branch, operand: &Operand) {
        if let (Some(word), Some(analysis)) = (symbol(&self.values, operand), &mut self.analysis) {
            let lit = if branch.taken { word[0] } else { !word[0] };
            analysis.flips.push(Flip {
                index: self.branches.len(),
                prefix: analysis.path.len(),
                sources: analysis.sources.len(),
            });
            analysis.path.push(lit);
        }
        self.branches.push(branch);
    }

    fn enter(&mut self, function: &Function, edge: &Edge) {
        self.edge_args.extend(
            edge.args
                .iter()
                .map(|operand| symbol(&self.values, operand).cloned()),
        );
        for (binding, word) in function.blocks[edge.block.0 as usize]
            .params
            .iter()
            .zip(self.edge_args.drain(..))
        {
            if let Some(word) = word {
                self.values.insert(binding.id, word);
            } else {
                self.values.remove(&binding.id);
            }
        }
    }

    fn dispatch(&mut self, context: &Operand, target: &Operand) {
        let context = symbol(&self.values, context).cloned();
        let target = symbol(&self.values, target).cloned();
        if let Some(analysis) = &mut self.analysis
            && (context.is_some() || target.is_some())
        {
            analysis.dispatch = Some(Dispatch { context, target });
        }
    }

    fn finish(self, step: Step, site: Option<Site>, returns: &[Operand]) -> Result<Run, String> {
        let exit = match step {
            Step::Advanced(_) => return Err("concolic terminator did not exit".into()),
            Step::Exit(exit) => exit,
        };
        let indirect = if let (Some(site), Exit::IndirectJump(address)) = (site, &exit) {
            Some(Indirect {
                site,
                address: *address,
            })
        } else {
            None
        };
        if let Some(analysis) = &self.analysis {
            let model = analysis.aig.evaluate(&self.seeds)?;
            if !analysis.path.iter().all(|&lit| model.get(lit)) {
                return Err("symbolic path disagrees with concrete execution".into());
            }
            if let (Some(dispatch), Some(observed)) = (&analysis.dispatch, indirect)
                && dispatch.decode(&model, observed.address) != observed.address
            {
                return Err("symbolic indirect target disagrees with concrete execution".into());
            }
            if let Exit::Return(bits) = &exit {
                for (operand, concrete) in returns.iter().zip(bits) {
                    if let Some(word) = symbol(&self.values, operand)
                        && word
                            .iter()
                            .enumerate()
                            .any(|(i, &lit)| model.get(lit) != bit(concrete, i))
                    {
                        return Err("symbolic return disagrees with concrete execution".into());
                    }
                }
            }
        }
        Ok(Run {
            execution: Execution {
                inputs: Arc::new(self.inputs),
                exit,
                indirect,
                branches: Arc::new(self.branches),
            },
            analysis: self.analysis,
        })
    }
}

fn symbol<'a>(values: &'a HashMap<ValueId, Symbol>, operand: &Operand) -> Option<&'a Symbol> {
    match operand {
        Operand::Value(id) => values.get(id),
        Operand::Imm(_) => None,
    }
}

fn concrete<'a>(machine: &'a Machine<'_>, operand: &'a Operand) -> Result<&'a Bits, String> {
    match operand {
        Operand::Value(id) => machine
            .value(*id)
            .ok_or_else(|| format!("unbound concrete operand {id:?}")),
        Operand::Imm(bits) => Ok(bits),
    }
}

fn bound<'a>(machine: &'a Machine<'_>, binding: Binding) -> Result<&'a Bits, String> {
    machine
        .value(binding.id)
        .ok_or_else(|| format!("unbound concrete result {:?}", binding.id))
}

fn bit(bits: &Bits, index: usize) -> bool {
    bits.as_biguint().map_or_else(
        || bits.low_u64() & (1 << index) != 0,
        |value| value.bit(index as u64),
    )
}

fn byte(bits: &Bits, index: usize) -> u8 {
    match bits.as_biguint() {
        None => (bits.low_u64() >> (index * 8)) as u8,
        Some(value) => (0..8).fold(0, |acc, b| {
            acc | (u8::from(value.bit((index * 8 + b) as u64)) << b)
        }),
    }
}

fn byte_addresses(address: u64, end: u64, endian: Endian) -> impl Iterator<Item = u64> {
    let count = end - address;
    (0..=count).map(move |i| match endian {
        Endian::Little => address + i,
        Endian::Big => end - i,
    })
}

fn normalize_ram(mut ranges: Vec<RangeInclusive<u64>>) -> Result<Vec<RangeInclusive<u64>>, String> {
    ranges.sort_unstable_by_key(|range| *range.start());
    let mut normalized: Vec<RangeInclusive<u64>> = Vec::new();
    for range in ranges {
        if range.is_empty() {
            return Err("empty declared RAM range".into());
        }
        if let Some(previous) = normalized.last_mut()
            && *range.start() <= previous.end().saturating_add(1)
        {
            *previous = *previous.start()..=(*previous.end()).max(*range.end());
        } else {
            normalized.push(range);
        }
    }
    Ok(normalized)
}

fn last_byte(address: u64, width: Width) -> Result<u64, String> {
    address
        .checked_add(u64::from(width.bits() / 8 - 1))
        .ok_or_else(|| "memory access crosses address space".into())
}

fn ram_access(ranges: &[RangeInclusive<u64>], address: u64, width: Width) -> Result<bool, String> {
    if ranges.is_empty() {
        return Ok(false);
    }
    let end = last_byte(address, width)?;
    let i = ranges.partition_point(|range| *range.end() < address);
    let Some(range) = ranges.get(i) else {
        return Ok(false);
    };
    if end < *range.start() {
        Ok(false)
    } else if range.contains(&address) && range.contains(&end) {
        Ok(true)
    } else {
        Err(format!(
            "access {address:#x}..={end:#x} crosses a declared RAM boundary"
        ))
    }
}
