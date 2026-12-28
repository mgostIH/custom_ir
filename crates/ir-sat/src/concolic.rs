//! Execute one verified function (and optional mapped callees) concretely while
//! shadowing selected inputs with `sat-smt` bitvectors.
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

use ir_core::ast::{Access, Bits, BlockId, Function, Op, RegId, Term, TrapReason, Width};
use ir_core::provenance::{Address, Site};
use ir_eval::trace::{Record, Recorder, Replay};
use ir_eval::{Executable, Exit, MachineEnv, Step};

mod shadow;
mod solve;
mod target;

pub use sat_smt::LinearFallback;
pub use solve::SolverStats;
pub use target::TargetGoal;

use shadow::Shadow;
use solve::Analysis;
use target::DistanceMap;

/// Default budget per `alternatives()` call: CDCL ticks, linear work, 4 per gate and 1 per exhaustive point.
pub const DEFAULT_MAX_TICKS: u64 = 200_000_000;
/// Default gate-allocation cap per analyzed run.
pub const DEFAULT_MAX_GATES: usize = 500_000;
/// Default term-store cap per analyzed run.
pub const DEFAULT_TERM_LIMIT: u64 = 4_000_000;

#[derive(Clone, Debug, Default)]
pub struct Config {
    /// Zero-based function parameter indexes.
    pub parameters: BTreeSet<usize>,
    /// Architectural registers symbolized lazily on first read before any write.
    pub registers: BTreeSet<RegId>,
    /// ReadInput source IDs, not device IDs. Every dynamic read of a selected ID is independent.
    pub read_inputs: BTreeSet<u32>,
    /// Ordinary byte-addressed RAM ranges, inclusive. All other memory is opaque.
    pub ram: Vec<RangeInclusive<u64>>,
    /// Optional subset of `ram` whose unwritten entry bytes are symbolic inputs.
    /// `None` treats all of `ram` as symbolic (default for backwards compatibility).
    pub symbolic_ram: Option<Vec<RangeInclusive<u64>>>,
    /// Sign-extend 32-bit addresses to 64 bits (for MIPS/N64 guests), matching the host.
    pub sign_extend_addresses: bool,
    /// Record traps (`Op::Trap`, `Term::TrapExit`, pure traps) as completed `Exit::Trap`
    /// executions instead of returning an error.
    pub record_traps: bool,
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
    /// Entry values for selected symbolic registers. Missing entries use and capture live replies.
    pub registers: BTreeMap<RegId, Bits>,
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

/// Recorded trap site inside either the root function (`None`) or a mapped callee.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct TrapHit {
    pub function: Option<Address>,
    pub site: Site,
    pub reason: TrapReason,
}

impl Ord for TrapHit {
    fn cmp(&self, other: &Self) -> Ordering {
        let key = |hit: &Self| {
            let reason_key = match hit.reason {
                TrapReason::Unimplemented => (0u8, 0u32),
                TrapReason::FpSubnormal => (1, 0),
                TrapReason::FpRoundingMode => (2, 0),
                TrapReason::FpControlState => (3, 0),
                TrapReason::Arch(code) => (4, code),
            };
            (hit.function, hit.site, reason_key)
        };
        key(self).cmp(&key(other))
    }
}

impl PartialOrd for TrapHit {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Debug, Default)]
pub struct Coverage {
    /// Branches executed in the root function (preserved for single-function callers).
    pub branches: BTreeSet<Branch>,
    /// Branches executed across the root function (`None`) and mapped callees (`Some(addr)`).
    pub scoped_branches: BTreeSet<(Option<Address>, Branch)>,
    /// Indirect jumps executed in the root function.
    pub indirect: BTreeSet<Indirect>,
    /// Indirect jumps executed across the root function and mapped callees.
    pub scoped_indirect: BTreeSet<(Option<Address>, Indirect)>,
    /// Trap sites reached when `Config::record_traps` is enabled.
    pub traps: BTreeSet<TrapHit>,
}

impl Coverage {
    pub fn record(&mut self, execution: &Execution) {
        for (i, &branch) in execution.branches().iter().enumerate() {
            let scope = execution.branch_function(i);
            if scope.is_none() {
                self.branches.insert(branch);
            }
            self.scoped_branches.insert((scope, branch));
        }
        if let Some(indirect) = execution.indirect {
            let scope = execution.indirect_function;
            if scope.is_none() {
                self.indirect.insert(indirect);
            }
            self.scoped_indirect.insert((scope, indirect));
        }
        if let Some(trap) = execution.trap {
            self.traps.insert(trap);
        }
        self.traps.extend(execution.trap_events.iter().copied());
    }

    pub fn total_branches(&self) -> usize {
        self.scoped_branches.len()
    }

    pub fn contains_scoped(&self, function: Option<Address>, goal: Goal) -> bool {
        match goal {
            Goal::Branch(branch) => {
                self.scoped_branches.contains(&(function, branch))
                    || (function.is_none() && self.branches.contains(&branch))
            }
            Goal::Indirect(indirect) => {
                self.scoped_indirect.contains(&(function, indirect))
                    || (function.is_none() && self.indirect.contains(&indirect))
            }
        }
    }

    pub(crate) fn indirect_range_for(
        &self,
        function: Option<Address>,
        site: Site,
    ) -> Vec<Address> {
        let first = Indirect {
            site,
            address: Address {
                context: ir_core::ast::ContextId(0),
                pc: 0,
            },
        };
        let mut addrs: BTreeSet<Address> = self
            .scoped_indirect
            .range((function, first)..)
            .take_while(|(scope, entry)| *scope == function && entry.site == site)
            .map(|(_, entry)| entry.address)
            .collect();
        if function.is_none() {
            addrs.extend(
                self.indirect
                    .range(first..)
                    .take_while(|entry| entry.site == site)
                    .map(|entry| entry.address),
            );
        }
        addrs.into_iter().collect()
    }
}

#[derive(Clone, Debug)]
pub struct Execution {
    pub inputs: Arc<Inputs>,
    pub exit: Exit,
    pub indirect: Option<Indirect>,
    pub indirect_function: Option<Address>,
    pub trap: Option<TrapHit>,
    /// Explicit `Op::Trap` instructions encountered during execution (even when followed by `ret`).
    pub trap_events: Vec<TrapHit>,
    pub target_reached: bool,
    branches: Arc<Vec<Branch>>,
    branch_scopes: Arc<Vec<Option<Address>>>,
}

impl Execution {
    /// Decisions in dynamic order, including concrete branches and repeated loop sites.
    pub fn branches(&self) -> &[Branch] {
        &self.branches
    }

    /// Callee entry address owning the dynamic branch at `index` (`None` for the root function).
    pub fn branch_function(&self, index: usize) -> Option<Address> {
        self.branch_scopes.get(index).copied().flatten()
    }
}

#[derive(Clone, Debug)]
pub struct Candidate {
    pub inputs: Arc<Inputs>,
    pub goal: Goal,
    pub goal_function: Option<Address>,
    prefix: Arc<Vec<Branch>>,
    prefix_scopes: Arc<Vec<Option<Address>>>,
    prefix_len: usize,
}

impl Candidate {
    /// Verify the proposed goal was reached after the same ordered branch prefix.
    pub fn reaches(&self, execution: &Execution) -> bool {
        let prefix = &self.prefix[..self.prefix_len];
        let prefix_scopes = &self.prefix_scopes[..self.prefix_len];
        let path = execution.branches();
        if !path.starts_with(prefix) {
            return false;
        }
        for (i, &expected_scope) in prefix_scopes.iter().enumerate() {
            if execution.branch_function(i) != expected_scope {
                return false;
            }
        }
        match self.goal {
            Goal::Branch(branch) => {
                path.get(prefix.len()) == Some(&branch)
                    && execution.branch_function(prefix.len()) == self.goal_function
            }
            Goal::Indirect(indirect) => {
                path.len() == prefix.len()
                    && execution.indirect == Some(indirect)
                    && execution.indirect_function == self.goal_function
            }
        }
    }
}

#[derive(Debug)]
pub struct Alternatives {
    pub branches: Vec<Candidate>,
    pub indirect: Vec<Candidate>,
    /// Whether all uncovered targets satisfying this run's full prefix and concretizations
    /// were enumerated. False if `indirect_limit` was reached or any solver query was clipped.
    pub indirect_complete: bool,
    /// Branch flips skipped solely because global branch coverage already saw the outcome.
    pub coverage_pruned: u64,
    /// Solver work and clipping summary for this `alternatives()` invocation.
    pub solver_stats: SolverStats,
}

pub struct Run {
    execution: Execution,
    analysis: Option<Analysis>,
    concretizations: u64,
    fp_non_trapping_pins: u64,
    fp_trap_exit_pruned: u64,
    rom_table_restricted: u64,
    rom_address_class_restricted: u64,
    unimplemented_traps: u64,
    consistency_unevaluated: u64,
}

impl Run {
    pub fn execution(&self) -> &Execution {
        &self.execution
    }

    /// False when execution never allocated a symbolic graph.
    pub fn has_symbolic_inputs(&self) -> bool {
        self.analysis.is_some()
    }

    pub fn concretizations(&self) -> u64 {
        self.concretizations
    }

    pub fn fp_non_trapping_pins(&self) -> u64 {
        self.fp_non_trapping_pins
    }

    pub fn fp_trap_exit_pruned(&self) -> u64 {
        self.fp_trap_exit_pruned
    }

    pub fn rom_table_restricted(&self) -> u64 {
        self.rom_table_restricted
    }

    pub fn rom_address_class_restricted(&self) -> u64 {
        self.rom_address_class_restricted
    }

    pub fn unimplemented_traps(&self) -> u64 {
        self.unimplemented_traps
    }

    /// Consistency-check roots (e.g. `Kind::Fp`, arrays, UF) that could not be concretely folded.
    pub fn consistency_unevaluated(&self) -> u64 {
        self.consistency_unevaluated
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
            coverage_pruned: 0,
            solver_stats: SolverStats::default(),
        };
        let Some(analysis) = self.analysis.as_ref() else {
            return Ok(result);
        };
        solve::alternatives(
            &self.execution,
            analysis,
            covered,
            indirect_limit,
            &mut result,
            None,
        )?;
        Ok(result)
    }

    fn pruning_summary(&self, covered: &Coverage) -> (bool, u64) {
        self.analysis
            .as_ref()
            .map_or((false, 0), |analysis| {
                solve::pruning_summary(&self.execution, analysis, covered)
            })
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
    /// False if any analyzed successful path hit its indirect enumeration or solver budget limit.
    pub indirect_complete: bool,
    /// True when a configured `TargetGoal` was reached on a verified run.
    pub target_reached: bool,
    /// Index into `runs` of the first verified execution reaching the target goal.
    pub winning_run: Option<usize>,
    /// Count of symbolic address/payload/target concretizations pinned across successful runs.
    pub concretizations: u64,
    /// Count of non-trapping FP guard pins (`!rounding_trap`, `!subnormal_trap`) across successful runs.
    pub fp_non_trapping_pins: u64,
    /// Executions exiting on an `Op::Fp` trap with symbolic operands (non-trapping modes unmodeled).
    pub fp_trap_exit_pruned: u64,
    /// Branch flips/candidates skipped because global or same-run coverage already observed the outcome.
    pub coverage_pruned: u64,
    /// Symbolic ROM reads restricted to the seed table when table count exceeded the union cap.
    pub rom_table_restricted: u64,
    /// Symbolic ROM reads where non-ROM RAM or ordered-read regions existed (alternatives discarded).
    pub rom_address_class_restricted: u64,
    /// Executions hitting `TrapReason::Unimplemented` (analysis gap, never a guest trap hit).
    pub unimplemented_traps: u64,
    /// Consistency-check roots (e.g. `Kind::Fp`, arrays, UF) that could not be concretely folded.
    pub consistency_unevaluated: u64,
    /// Aggregate solver statistics across all analyzed runs.
    pub solver_stats: SolverStats,
}

#[derive(Clone, Copy, Debug)]
struct SolverLimits {
    max_ticks: u64,
    max_gates: usize,
    term_limit: u64,
}

impl Default for SolverLimits {
    fn default() -> Self {
        Self {
            max_ticks: DEFAULT_MAX_TICKS,
            max_gates: DEFAULT_MAX_GATES,
            term_limit: DEFAULT_TERM_LIMIT,
        }
    }
}

pub struct Concolic<'a> {
    function: &'a Function,
    executable: Executable<'a>,
    config: Config,
    solver_limits: SolverLimits,
    ordered_read_masks: HashMap<(u64, Access), Bits>,
    callees: Option<&'a BTreeMap<Address, Function>>,
    callee_execs: BTreeMap<Address, Executable<'a>>,
    call_returns: BTreeMap<(Option<Address>, Site), Address>,
    rom_regions: Vec<sat_smt::RomTable>,
    max_call_depth: usize,
    target: Option<TargetGoal>,
}

struct ActiveFrame<'a> {
    function: &'a Function,
    scope: Option<Address>,
    machine: ir_eval::Machine<'a>,
    return_to: Option<Address>,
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
        if let Some(sym) = config.symbolic_ram.take() {
            let sym = normalize_ram(sym)?;
            for range in &sym {
                if !config
                    .ram
                    .iter()
                    .any(|outer| *outer.start() <= *range.start() && *range.end() <= *outer.end())
                {
                    return Err(format!(
                        "symbolic RAM range {:#x}..={:#x} is outside declared RAM",
                        range.start(),
                        range.end()
                    ));
                }
            }
            config.symbolic_ram = Some(sym);
        }
        Ok(Self {
            function,
            executable,
            config,
            solver_limits: SolverLimits::default(),
            ordered_read_masks: HashMap::new(),
            callees: None,
            callee_execs: BTreeMap::new(),
            call_returns: BTreeMap::new(),
            rom_regions: Vec::new(),
            max_call_depth: 0,
            target: None,
        })
    }

    /// Supply immutable read-only regions (disjoint from declared RAM and
    /// ordered reads) so symbolically addressed loads (such as jump tables)
    /// lower to `sat-smt` `RomRead` terms instead of pinning the index to its
    /// observed value.
    pub fn with_rom_regions(
        mut self,
        regions: Vec<(u64, Arc<[u8]>)>,
    ) -> Result<Self, String> {
        let mut tables: Vec<sat_smt::RomTable> = Vec::with_capacity(regions.len());
        for (base, bytes) in regions {
            if bytes.is_empty() {
                continue;
            }
            let len = u64::try_from(bytes.len()).map_err(|_| "ROM region too large")?;
            let end = base
                .checked_add(len - 1)
                .ok_or("ROM region overflows address space")?;
            if self.config.ram.iter().any(|r| *r.start() <= end && *r.end() >= base) {
                return Err(format!("ROM region {base:#x}..={end:#x} overlaps declared RAM"));
            }
            for other in &tables {
                let other_end = other
                    .base
                    .saturating_add((other.len() as u64).saturating_sub(1));
                if other.base <= end && other_end >= base {
                    return Err(format!(
                        "ROM regions {base:#x}..={end:#x} and {:#x}..={other_end:#x} overlap",
                        other.base
                    ));
                }
            }
            for &(addr, access) in self.ordered_read_masks.keys() {
                let ord_end = last_byte(addr, access.width)?;
                if addr <= end && ord_end >= base {
                    return Err(format!(
                        "ROM region {base:#x}..={end:#x} overlaps ordered read at {addr:#x}"
                    ));
                }
            }
            tables.push(sat_smt::RomTable::new(base, bytes));
        }
        self.rom_regions = tables;
        Ok(self)
    }

    /// Override deterministic `sat-smt` tick and gate caps.
    pub fn with_solver_limits(mut self, max_ticks: u64, max_gates: usize) -> Self {
        self.solver_limits.max_ticks = max_ticks;
        self.solver_limits.max_gates = max_gates;
        self
    }

    /// Control whether traps record as completed `Exit::Trap` executions.
    pub fn with_record_traps(mut self, record_traps: bool) -> Self {
        self.config.record_traps = record_traps;
        self
    }

    /// Enable bounded interprocedural dispatch for `Term::Call` into `callees`.
    /// Passing `max_call_depth == 0` disables dispatch (preserving existing error behavior).
    pub fn with_callees(
        mut self,
        callees: &'a BTreeMap<Address, Function>,
        max_call_depth: usize,
    ) -> Result<Self, String> {
        let mut execs = BTreeMap::new();
        for (&addr, callee) in callees {
            if !callee.params.is_empty() {
                return Err(format!("mapped callee {addr:?} must not take SSA parameters"));
            }
            execs.insert(addr, Executable::new(callee)?);
        }
        self.callees = Some(callees);
        self.callee_execs = execs;
        self.max_call_depth = max_call_depth;
        Ok(self)
    }

    /// Supply machine return addresses for `Term::Call` sites whose callees exit
    /// via `Term::IndirectJump` (such as lifted x86 `ret` instructions).
    pub fn with_call_returns(mut self, returns: BTreeMap<(Option<Address>, Site), Address>) -> Self {
        self.call_returns = returns;
        self
    }

    /// Steer exploration using reverse-CFG BFS distance toward `target` and stop
    /// early once a concretely verified execution reaches it.
    pub fn with_target(mut self, target: TargetGoal) -> Self {
        self.target = Some(target);
        self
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
        let ord_end = last_byte(address, access.width)?;
        for table in &self.rom_regions {
            if table.is_empty() {
                continue;
            }
            let rom_end = table
                .base
                .saturating_add((table.len() as u64).saturating_sub(1));
            if address <= rom_end && ord_end >= table.base {
                return Err(format!(
                    "ordered read at {address:#x} overlaps ROM region {:#x}..={rom_end:#x}",
                    table.base
                ));
            }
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
        let mut frames = vec![ActiveFrame {
            function: self.function,
            scope: None,
            machine: self.executable.start(&inputs.params)?,
            return_to: None,
        }];
        let mut shadow = Shadow::new(
            &self.config,
            self.solver_limits,
            &self.ordered_read_masks,
            &self.rom_regions,
            self.function,
            inputs,
            self.target.as_ref(),
        )?;
        for _ in 0..fuel {
            let (site, scope, cur_fn) = {
                let top = frames.last().ok_or("concolic frame stack unexpectedly empty")?;
                let site = top
                    .machine
                    .site()
                    .ok_or("concolic machine stopped without an exit")?;
                (site, top.scope, top.function)
            };
            shadow.observe_site(scope, site);
            let mut taken = None;
            let step = {
                let top = frames.last_mut().expect("non-empty frame stack");
                top.machine
                    .step_with_branch(host, |branch| taken = Some(branch.taken))
                    .map_err(|error| format!("{site:?}: {error}"))?
            };
            match site {
                Site::Inst(block, index) => {
                    let inst = &cur_fn.blocks[block.0 as usize].insts[index];
                    let is_trap_inst = matches!(inst.op, Op::Trap(_));
                    match step {
                        Step::Advanced(_) => {}
                        Step::Exit(Exit::Trap(reason)) if self.config.record_traps => {
                            if matches!(inst.op, Op::Fp(_)) && shadow.has_symbolic_operand(inst) {
                                shadow.record_fp_trap_exit();
                            }
                            let trap = TrapHit {
                                function: scope,
                                site,
                                reason,
                            };
                            return shadow.finish_trap(trap);
                        }
                        Step::Exit(exit) => {
                            return Err(format!("concolic instruction exited at {site:?}: {exit:?}"));
                        }
                    }
                    let top = frames.last().expect("non-empty frame stack");
                    shadow
                        .inst(&top.machine, inst, scope, site)
                        .map_err(|error| format!("{site:?}: {error}"))?;
                    if !is_trap_inst {
                        shadow.clear_pending_trap_inst();
                    }
                }
                Site::Term(block) => match &cur_fn.blocks[block.0 as usize].term {
                    Term::Jump(edge) => {
                        shadow.clear_pending_trap_inst();
                        shadow.enter(cur_fn, edge);
                    }
                    Term::BranchIf { cond, yes, no } => {
                        shadow.clear_pending_trap_inst();
                        let taken = taken.ok_or("missing concrete branch decision")?;
                        shadow.branch(scope, Branch { site, taken }, cond)?;
                        shadow.enter(cur_fn, if taken { yes } else { no });
                    }
                    Term::Return(operands) => {
                        shadow.clear_pending_trap_inst();
                        if frames.len() > 1 {
                            if !operands.is_empty() {
                                return Err(format!(
                                    "callee {scope:?} returned values across Term::Call at {site:?}"
                                ));
                            }
                            frames.pop();
                            shadow.pop_frame()?;
                        } else {
                            return shadow.finish(step, scope, None, operands);
                        }
                    }
                    Term::IndirectJump { context, target } => {
                        shadow.clear_pending_trap_inst();
                        let Step::Exit(Exit::IndirectJump(address)) = step else {
                            return Err("concolic indirect jump did not exit".into());
                        };
                        let return_to = frames.last().and_then(|f| f.return_to);
                        if frames.len() > 1 && return_to == Some(address) {
                            shadow.concretize_address(context, target, address)?;
                            frames.pop();
                            shadow.pop_frame()?;
                        } else {
                            shadow.dispatch(context, target);
                            return shadow.finish(step, scope, Some(site), &[]);
                        }
                    }
                    Term::Call {
                        context,
                        target,
                        continuation,
                    } => {
                        shadow.clear_pending_trap_inst();
                        let Step::Exit(Exit::Call(callee_addr)) = step else {
                            return Err("concolic call did not return Exit::Call".into());
                        };
                        if self.max_call_depth == 0 {
                            return Err(format!(
                                "concolic call at {site:?} requires external dispatch"
                            ));
                        }
                        let Some(callee_exec) = self.callee_execs.get(&callee_addr) else {
                            return Err(format!(
                                "concolic unmapped call target {callee_addr:?} at {site:?}"
                            ));
                        };
                        let callee_fn = self
                            .callees
                            .and_then(|map| map.get(&callee_addr))
                            .ok_or_else(|| format!("missing callee body for {callee_addr:?}"))?;
                        if frames.len() > self.max_call_depth {
                            return Err(format!(
                                "concolic call depth exceeded {} at {site:?}",
                                self.max_call_depth
                            ));
                        }
                        shadow.concretize_address(context, target, callee_addr)?;
                        shadow.enter(cur_fn, continuation);
                        let return_to = self.call_returns.get(&(scope, site)).copied();
                        let callee_machine = callee_exec.start(&[])?;
                        frames.push(ActiveFrame {
                            function: callee_fn,
                            scope: Some(callee_addr),
                            machine: callee_machine,
                            return_to,
                        });
                        shadow.push_frame();
                    }
                    Term::TrapExit(reason) => {
                        if self.config.record_traps {
                            let trap = TrapHit {
                                function: scope,
                                site,
                                reason: *reason,
                            };
                            return shadow.finish_trap(trap);
                        }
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
        let mut replay =
            Replay::new(records.into_iter()).with_sign_extend_addresses(self.config.sign_extend_addresses);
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
            target_reached: false,
            winning_run: None,
            concretizations: 0,
            fp_non_trapping_pins: 0,
            fp_trap_exit_pruned: 0,
            coverage_pruned: 0,
            rom_table_restricted: 0,
            rom_address_class_restricted: 0,
            unimplemented_traps: 0,
            consistency_unevaluated: 0,
            solver_stats: SolverStats::default(),
        };
        let distances = self.target.as_ref().map(|goal| {
            let callees = if self.max_call_depth > 0 {
                self.callees
            } else {
                None
            };
            target::compute_distances(self.function, callees, &self.call_returns, goal)
        });
        let queue_cap = limits.runs.saturating_mul(4).clamp(64, 1024);
        let mut queue = Worklist::new(distances.is_some(), queue_cap);
        let mut seq = 0usize;
        let mut queue_dropped = false;
        let mut pending_at_limit = false;
        let initial = self.run(&seed, &mut host(&seed)?, limits.fuel)?;
        let mut attempted = HashSet::from([Arc::new(seed), Arc::clone(&initial.execution.inputs)]);
        result.add(
            initial,
            &mut queue,
            limits.runs,
            limits.indirect_targets,
            self.function,
            self.callees,
            distances.as_ref(),
            &mut seq,
            &mut queue_dropped,
            &mut pending_at_limit,
        )?;
        while !result.target_reached && result.runs.len() + result.failures.len() < limits.runs {
            let Some(next) = queue.pop() else { break };
            if result.coverage.contains_scoped(next.goal_function, next.goal) {
                result.coverage_pruned = result.coverage_pruned.saturating_add(1);
                continue;
            }
            if !attempted.insert(Arc::clone(&next.inputs)) {
                continue;
            }
            let run = host(&next.inputs)
                .and_then(|mut env| self.run(&next.inputs, &mut env, limits.fuel));
            match run {
                Ok(run) if next.reaches(run.execution()) => {
                    attempted.insert(Arc::clone(&run.execution.inputs));
                    result.add(
                        run,
                        &mut queue,
                        limits.runs,
                        limits.indirect_targets,
                        self.function,
                        self.callees,
                        distances.as_ref(),
                        &mut seq,
                        &mut queue_dropped,
                        &mut pending_at_limit,
                    )?;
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
        result.run_limit_reached = !result.target_reached
            && (queue_dropped
                || pending_at_limit
                || queue.any_unexplored(&result.coverage, &attempted));
        Ok(result)
    }
}

struct Prioritized {
    distance: usize,
    seq: usize,
    candidate: Candidate,
}

impl Eq for Prioritized {}

impl PartialEq for Prioritized {
    fn eq(&self, other: &Self) -> bool {
        (self.distance, self.seq) == (other.distance, other.seq)
    }
}

impl Ord for Prioritized {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.distance, self.seq).cmp(&(other.distance, other.seq))
    }
}

impl PartialOrd for Prioritized {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

enum Worklist {
    Fifo {
        queue: VecDeque<Candidate>,
        cap: usize,
    },
    Guided {
        set: BTreeSet<Prioritized>,
        cap: usize,
    },
}

impl Worklist {
    fn new(guided: bool, cap: usize) -> Self {
        if guided {
            Self::Guided {
                set: BTreeSet::new(),
                cap,
            }
        } else {
            Self::Fifo {
                queue: VecDeque::new(),
                cap,
            }
        }
    }

    fn can_admit(&self, distance: usize) -> bool {
        match self {
            Self::Fifo { queue, cap } => queue.len() < *cap,
            Self::Guided { set, cap } => {
                set.len() < *cap
                    || set
                        .last()
                        .is_some_and(|worst| distance < worst.distance)
            }
        }
    }

    fn push(&mut self, candidate: Candidate, distance: usize, seq: &mut usize) -> bool {
        match self {
            Self::Fifo { queue, cap } => {
                if queue.len() >= *cap {
                    return false;
                }
                queue.push_back(candidate);
                true
            }
            Self::Guided { set, cap } => {
                let id = *seq;
                *seq += 1;
                let entry = Prioritized {
                    distance,
                    seq: id,
                    candidate,
                };
                if set.len() < *cap {
                    set.insert(entry);
                    return true;
                }
                if let Some(worst) = set.last()
                    && entry.distance < worst.distance
                {
                    set.pop_last();
                    set.insert(entry);
                }
                false
            }
        }
    }

    fn pop(&mut self) -> Option<Candidate> {
        match self {
            Self::Fifo { queue, .. } => queue.pop_front(),
            Self::Guided { set, .. } => set.pop_first().map(|entry| entry.candidate),
        }
    }

    fn any_unexplored(&self, coverage: &Coverage, attempted: &HashSet<Arc<Inputs>>) -> bool {
        let pending = |next: &Candidate| {
            !coverage.contains_scoped(next.goal_function, next.goal)
                && !attempted.contains(&next.inputs)
        };
        match self {
            Self::Fifo { queue, .. } => queue.iter().any(pending),
            Self::Guided { set, .. } => set.iter().any(|entry| pending(&entry.candidate)),
        }
    }
}

impl Exploration {
    #[allow(clippy::too_many_arguments)]
    fn add(
        &mut self,
        run: Run,
        queue: &mut Worklist,
        run_limit: usize,
        indirect_limit: usize,
        root: &Function,
        callees: Option<&BTreeMap<Address, Function>>,
        distances: Option<&DistanceMap>,
        seq: &mut usize,
        queue_dropped: &mut bool,
        pending_at_limit: &mut bool,
    ) -> Result<(), String> {
        self.coverage.record(run.execution());
        self.concretizations = self.concretizations.saturating_add(run.concretizations);
        self.fp_non_trapping_pins = self
            .fp_non_trapping_pins
            .saturating_add(run.fp_non_trapping_pins);
        self.fp_trap_exit_pruned = self
            .fp_trap_exit_pruned
            .saturating_add(run.fp_trap_exit_pruned);
        self.rom_table_restricted = self
            .rom_table_restricted
            .saturating_add(run.rom_table_restricted);
        self.rom_address_class_restricted = self
            .rom_address_class_restricted
            .saturating_add(run.rom_address_class_restricted);
        self.unimplemented_traps = self
            .unimplemented_traps
            .saturating_add(run.unimplemented_traps);
        self.consistency_unevaluated = self
            .consistency_unevaluated
            .saturating_add(run.consistency_unevaluated);
        if run.execution().target_reached && !self.target_reached {
            self.target_reached = true;
            self.winning_run = Some(self.runs.len());
            self.runs.push(run.execution);
            return Ok(());
        }
        // Avoid solving and cloning candidate input maps once the run budget is full,
        // while still accounting for coverage-pruned flips.
        if self.runs.len() + self.failures.len() + 1 >= run_limit {
            let (pending, pruned) = run.pruning_summary(&self.coverage);
            if pending {
                *pending_at_limit = true;
            }
            self.coverage_pruned = self.coverage_pruned.saturating_add(pruned);
            self.runs.push(run.execution);
            return Ok(());
        }
        let mut alts = Alternatives {
            branches: Vec::new(),
            indirect: Vec::new(),
            indirect_complete: true,
            coverage_pruned: 0,
            solver_stats: SolverStats::default(),
        };
        let dropped = if let Some(analysis) = run.analysis.as_ref() {
            struct QueueSink<'q> {
                queue: &'q mut Worklist,
                seq: &'q mut usize,
                root: &'q Function,
                callees: Option<&'q BTreeMap<Address, Function>>,
                distances: Option<&'q DistanceMap>,
            }
            impl solve::AlternativesSink for QueueSink<'_> {
                fn can_admit(&self, goal_function: Option<Address>, goal: Goal) -> bool {
                    let dist = self.distances.map_or(0, |map| {
                        target::goal_distance(self.root, self.callees, map, goal_function, goal)
                    });
                    self.queue.can_admit(dist)
                }

                fn accept(&mut self, cand: Candidate) -> bool {
                    let dist = self.distances.map_or(0, |map| {
                        target::goal_distance(
                            self.root,
                            self.callees,
                            map,
                            cand.goal_function,
                            cand.goal,
                        )
                    });
                    self.queue.push(cand, dist, self.seq)
                }

                fn stop_when_full(&self) -> bool {
                    matches!(self.queue, Worklist::Fifo { .. })
                }
            }
            let mut sink = QueueSink {
                queue,
                seq,
                root,
                callees,
                distances,
            };
            solve::alternatives(
                &run.execution,
                analysis,
                &self.coverage,
                indirect_limit,
                &mut alts,
                Some(&mut sink),
            )?
        } else {
            false
        };
        if dropped {
            *queue_dropped = true;
        }
        self.solver_stats.merge(alts.solver_stats);
        self.indirect_complete &= alts.indirect_complete;
        self.coverage_pruned = self
            .coverage_pruned
            .saturating_add(alts.coverage_pruned);
        self.runs.push(run.execution);
        Ok(())
    }
}

pub(crate) fn normalize_addr(sign_extend: bool, bits: &Bits) -> u64 {
    if sign_extend {
        bits.low_u64() as i32 as i64 as u64
    } else {
        bits.low_u64()
    }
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

fn block_of(site: Site) -> BlockId {
    match site {
        Site::Inst(block, _) | Site::Term(block) => block,
    }
}
