//! Witness search only. Solver models are input proposals; only two complete
//! executions of the original entries can establish a difference.
use super::*;
use crate::{
    compare::{DisjointIoDomain, IoPlacement},
    concolic::{self, Concolic, Coverage, Inputs},
};
use ir_eval::Executable;
use std::{
    collections::VecDeque,
    sync::{Arc, OnceLock},
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IoFill {
    A5,
    FiveA,
    Ascending,
}

impl IoFill {
    pub const SCHEDULE: [Self; 3] = [Self::A5, Self::FiveA, Self::Ascending];

    fn byte(self, index: u8) -> u8 {
        match self {
            Self::A5 => 0xa5,
            Self::FiveA => 0x5a,
            Self::Ascending => index,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IoOutcome {
    pub rax: u64,
    pub output: Box<[u8]>,
}

#[derive(Debug)]
pub struct IoReplay {
    /// In `IoFill::SCHEDULE` order. Errors are invalid trials, never differences.
    pub trials: [Result<[IoOutcome; 2], String>; 3],
}

impl IoReplay {
    pub fn divergent_fills(&self) -> impl Iterator<Item = IoFill> + '_ {
        IoFill::SCHEDULE
            .into_iter()
            .zip(&self.trials)
            .filter_map(|(fill, trial)| matches!(trial, Ok([a, b]) if a != b).then_some(fill))
    }

    /// A single legal witness refutes universal equality, independent of the
    /// experiment's optional higher threshold for reproducibility.
    pub fn refutes(&self) -> bool {
        self.divergent_fills().next().is_some()
    }
    pub fn robust(&self, minimum: usize) -> bool {
        minimum > 0 && self.divergent_fills().count() >= minimum
    }
}

#[derive(Clone, Copy, Debug)]
pub struct IoSearchLimits {
    pub max_cases: usize,
    /// Experimental allocation limit, not a bound in `DisjointIoDomain`.
    pub max_input_len: usize,
    pub steps_per_run: usize,
    pub max_branch_runs: usize,
}

#[derive(Debug)]
pub struct IoWitness {
    pub input: Vec<u8>,
    pub placement: IoPlacement,
    pub replay: IoReplay,
}

/// Absence of a witness means incomplete, even on an exhausted worklist.
#[derive(Debug, Default)]
pub struct IoSearch {
    pub witness: Option<IoWitness>,
    pub cases: usize,
    pub guided_cases: usize,
    pub branch_runs: usize,
    /// Solver proposals built, including any rejected by queue deduplication.
    pub branch_proposals: usize,
    pub invalid_trials: usize,
    pub first_failure: Option<String>,
}

type RomRegions = Vec<(u64, Arc<[u8]>)>;

/// `Run::alternatives` builds one input map for every feasible uncovered
/// branch goal. Restrict its goal set *before* solving, not after cloning
/// those maps. Reopen further goals when a batch contains infeasible flips.
/// These programs are call-free; only root branch sites can occur.
fn bounded_flips(
    run: &concolic::Run,
    coverage: &Coverage,
    slots: usize,
) -> Result<Vec<concolic::Candidate>, String> {
    let path = run.execution().branches();
    if slots == 0 || !run.has_symbolic_inputs() {
        return Ok(Vec::new());
    }
    if path.len() <= slots {
        return Ok(run.alternatives(coverage, 0)?.branches);
    }

    // Keep exclusions local: unsolved goals are not observed coverage.
    let mut excluded = Coverage::default();
    let mut goals = Vec::new();
    for &branch in path {
        let opposite = concolic::Branch {
            taken: !branch.taken,
            ..branch
        };
        if excluded.branches.insert(opposite) && !coverage.branches.contains(&opposite) {
            goals.push(opposite);
        }
    }
    let mut proposals = Vec::new();
    let mut rest = goals.as_slice();
    while !rest.is_empty() && proposals.len() < slots {
        let (batch, next) = rest.split_at(rest.len().min(slots - proposals.len()));
        for goal in batch {
            excluded.branches.remove(goal);
        }
        let found = run.alternatives(&excluded, 0)?;
        proposals.extend(found.branches);
        excluded.branches.extend(batch);
        rest = next;
    }
    Ok(proposals)
}

pub struct IoDifferential<'a> {
    code: [Executable<'a>; 2],
    sides: &'a [Side<'a>; 2],
    placement: IoPlacement,
    domain: DisjointIoDomain,
    initial: BTreeMap<RegId, Bits>,
    roms: [OnceLock<RomRegions>; 2],
}

impl<'a> IoDifferential<'a> {
    pub fn new(
        functions: [&'a Function; 2],
        contract: &'a Contract<'a>,
        placement: IoPlacement,
    ) -> Result<Self, String> {
        let domain = contract.disjoint_io.ok_or("expected disjoint I/O domain")?;
        let widths = comparison_bank(functions, contract)?;
        placement.validate(domain, domain.min_len(), &contract.sides)?;
        let [left, right] = functions;
        let code = [Executable::new(left)?, Executable::new(right)?];
        let mut initial: BTreeMap<_, _> = widths
            .into_iter()
            .map(|(r, w)| {
                let value = if r == arch_common::registers::x86::MXCSR {
                    0x1f80
                } else {
                    0
                };
                (r, Bits::from_u64(w, value))
            })
            .collect();
        initial.insert(
            domain.input_pointer(),
            Bits::from_u64(Width::B64, placement.input),
        );
        initial.insert(
            domain.output_pointer(),
            Bits::from_u64(Width::B64, placement.output),
        );
        Ok(Self {
            code,
            sides: &contract.sides,
            placement,
            domain,
            initial,
            roms: Default::default(),
        })
    }

    /// Fresh registers, independent scratch, immutable original return slot,
    /// and the same output initialization on each side and every restart.
    fn execute<T>(
        &self,
        input: &[u8],
        side: usize,
        fill: IoFill,
        run: impl FnOnce(&mut Host<'_>) -> Result<(Exit, T), String>,
    ) -> Result<(IoOutcome, T), String> {
        let domain = self.domain;
        let placement = self.placement;
        let sp = placement.stack_pointer[side];
        let len = input.len() as u64;
        let io = io::Concrete {
            domain,
            placement,
            len,
            side,
        };
        let mut registers = self.initial.clone();
        registers.insert(domain.input_length(), Bits::from_u64(Width::B64, len));
        registers.insert(domain.stack_pointer(), Bits::from_u64(Width::B64, sp));
        let mut bytes = BTreeMap::new();
        for i in 0..DisjointIoDomain::OUTPUT_CAPACITY {
            bytes.insert(placement.output + u64::from(i), fill.byte(i));
        }
        for (i, byte) in placement.return_pc[side]
            .to_le_bytes()
            .into_iter()
            .enumerate()
        {
            bytes.insert(sp + i as u64, byte);
        }
        let mut host = Host {
            io: Some(io),
            io_input: Some(input),
            registers,
            memory: ReplayRam {
                bytes: Rc::new(bytes),
                default: 0,
            },
            side: Some(&self.sides[side]),
            canonical_48: true,
            fault: None,
            reads: &BTreeMap::new(),
            host_registers: &BTreeMap::new(),
            events: Vec::new(),
            path: Vec::new(),
            seen_host: BTreeMap::new(),
        };
        let (exit, result) = run(&mut host)?;
        io.check_return(&exit, &self.initial, &host)?;
        let observation = domain.observation();
        let rax = host.registers[&observation.result].low_u64();
        let output = (0..observation.output_bytes)
            .map(|i| host.memory.byte(placement.output + u64::from(i)))
            .collect();
        Ok((IoOutcome { rax, output }, result))
    }

    pub fn replay(&self, input: &[u8], steps_per_run: usize) -> Result<IoReplay, String> {
        self.placement
            .validate(self.domain, input.len() as u64, self.sides)?;
        let trials = IoFill::SCHEDULE.map(|fill| {
            let run = |side: usize| {
                self.execute(input, side, fill, |host| {
                    let exit = self.code[side].start(&[])?.run(host, steps_per_run)?;
                    Ok((exit, ()))
                })
                .map(|(outcome, ())| outcome)
                .map_err(|why| format!("side {side}: {why}"))
            };
            Ok([run(0)?, run(1)?])
        });
        Ok(IoReplay { trials })
    }

    fn alternatives(
        &self,
        input: &[u8],
        side: usize,
        steps: usize,
        coverage: &mut Coverage,
        slots: usize,
    ) -> Result<Vec<concolic::Candidate>, String> {
        let p = self.placement;
        let sp = p.stack_pointer[side];
        let input_range = p.input..=p.input + (input.len() as u64 - 1);
        let seeds = Inputs {
            memory: input_range.clone().zip(input.iter().copied()).collect(),
            ..Default::default()
        };
        let config = concolic::Config {
            ram: vec![
                input_range.clone(),
                p.output..=p.output + u64::from(DisjointIoDomain::OUTPUT_CAPACITY - 1),
                sp - self.domain.stack_bytes()..=sp + 7,
            ],
            symbolic_ram: Some(vec![input_range]),
            ..Default::default()
        };
        let regions = self.roms[side].get_or_init(|| {
            let image = &self.sides[side];
            image
                .image
                .spans()
                .iter()
                .copied()
                .chain(image.table.iter().map(|t| (t.base, t.bytes.as_slice())))
                .map(|(base, bytes)| (base, Arc::from(bytes)))
                .collect()
        });
        let guide = Concolic::new(self.code[side].verified().function(), config)?
            .with_rom_regions(regions.clone())?;
        let (_, run) = self.execute(input, side, IoFill::A5, |host| {
            let run = guide.run(&seeds, host, steps)?;
            Ok((run.execution().exit.clone(), run))
        })?;
        coverage.record(run.execution());
        bounded_flips(&run, coverage, slots)
    }

    /// Deterministic entry seeds, boundary lengths, signed byte extremes and
    /// solver-directed branch flips. No execution is resumed at a synthetic cut.
    pub fn falsify(&self, seeds: &[Vec<u8>], limits: IoSearchLimits) -> IoSearch {
        let mut report = IoSearch::default();
        let mut coverage = [Coverage::default(), Coverage::default()];
        let mut pending = VecDeque::new();
        let mut seen = HashSet::new();
        let maximum = self
            .domain
            .max_len()
            .unwrap_or(u64::MAX)
            .min(limits.max_input_len as u64);
        let min = self.domain.min_len();
        let lengths = [min, min + 1, min + 2, maximum, maximum.saturating_sub(1)]
            .into_iter()
            .chain((0..usize::BITS).flat_map(|i| {
                let n = 1u64 << i;
                [n - 1, n, n + 1]
            }))
            .filter(|&n| {
                min <= n
                    && n <= maximum
                    && self.placement.validate(self.domain, n, self.sides).is_ok()
            });
        let boundaries = lengths.flat_map(|n| {
            [0, 1, 0x7f, 0x80, 0xff].into_iter().map(move |last| {
                let mut input = vec![0; n as usize];
                if let Some(byte) = input.last_mut() {
                    *byte = last;
                }
                input
            })
        });
        let mut inputs = seeds
            .iter()
            .filter(|v| {
                v.len() <= limits.max_input_len && self.domain.admits_length(v.len() as u64)
            })
            .cloned()
            .chain(boundaries);
        while report.cases < limits.max_cases {
            let guided = !pending.is_empty();
            let Some(input) = pending.pop_front().or_else(|| inputs.next()) else {
                break;
            };
            if seen.contains(&input) {
                continue;
            }
            report.cases += 1;
            report.guided_cases += usize::from(guided);
            let replay = match self.replay(&input, limits.steps_per_run) {
                Ok(replay) => replay,
                Err(why) => {
                    report.first_failure.get_or_insert(why);
                    seen.insert(input);
                    continue;
                }
            };
            for why in replay
                .trials
                .iter()
                .filter_map(|trial| trial.as_ref().err())
            {
                report.invalid_trials += 1;
                report.first_failure.get_or_insert_with(|| why.clone());
            }
            if replay.refutes() {
                report.witness = Some(IoWitness {
                    input,
                    placement: self.placement,
                    replay,
                });
                break;
            }
            if !input.is_empty() && replay.trials[0].is_ok() {
                for (side, covered) in coverage.iter_mut().enumerate() {
                    if report.branch_runs >= limits.max_branch_runs
                        || pending.len() >= limits.max_cases - report.cases
                    {
                        break;
                    }
                    report.branch_runs += 1;
                    let slots = limits.max_cases - report.cases - pending.len();
                    let alternatives =
                        match self.alternatives(&input, side, limits.steps_per_run, covered, slots)
                        {
                            Ok(found) => found,
                            Err(why) => {
                                report.first_failure.get_or_insert(why);
                                continue;
                            }
                        };
                    report.branch_proposals += alternatives.len();
                    for proposal in alternatives {
                        let mut next = input.clone();
                        for (&address, &byte) in &proposal.inputs.memory {
                            next[(address - self.placement.input) as usize] = byte;
                        }
                        if next != input && !seen.contains(&next) {
                            pending.push_back(next);
                        }
                    }
                }
            }
            seen.insert(input);
        }
        report
    }
}
