//! A scalar loop against a bulk loop followed by a scalar tail. The RAM
//! executor supplies guarded transitions; the shared phase checker owns the
//! induction, including coverage, non-vacuity and total correctness.
use super::*;
use crate::proof::{
    Annotation, Arm, Boundary, Edge, Error, Execution, Origin, Phase, PhaseGraph, Progress,
    QueryBudget, Unsigned,
};

const ENTRY: usize = 0;
const BULK: usize = 1;
const TAIL: usize = 2;
const EXIT: usize = 3;
const BOTH: [usize; 2] = [1, 1];

/// Proof hints, not premises. At each cut, the two cursors, remaining byte
/// counts and `carried` registers must agree. Other registers and live SSA
/// slots are independently arbitrary. `width` counts scalar advances per
/// bulk iteration; the tail has unit rate.
#[derive(Debug)]
pub struct StreamSchedule {
    pub cursor: RegId,
    pub remaining: RegId,
    pub carried: BTreeSet<RegId>,
    pub width: usize,
}

/// Compare register machines with one scalar and two sequential wide-side
/// loops. Ordinary read-only streams establish a low-half nonwrapping end.
/// Under `disjoint_io` each cut must preserve the remaining input suffix,
/// output equality and ABI frame; only checked writes are allowed. Matched
/// early returns compare the actual projection at any phase. The bound
/// on block visits is per *segment*, never a bound on the input length.
///
/// As for [`crate::compare::compare`], the caller owns machine closure. A
/// failed inductive step is not a divergence: only a replay at entry is.
pub fn compare_stream(
    scalar: &Function,
    wide: &Function,
    c: &Contract,
    schedule: &StreamSchedule,
    limits: RamLimits,
) -> (Verdict, CompareStats) {
    let mut stats = CompareStats::default();
    let verdict = match check([scalar, wide], c, schedule, limits, &mut stats) {
        Ok(Verdict::Equivalent(proof)) if c.assume_default_mxcsr => {
            Verdict::Equivalent(Proof::Conditional {
                premise: receipt::PremiseId::default_mxcsr(),
                proof: Box::new(proof),
            })
        }
        Ok(verdict) => verdict,
        Err(err) => Verdict::Unknown {
            kind: err.failure.kind(),
            reason: err.reason,
        },
    };
    (verdict, stats)
}

/// Cutting every reachable reverse-postorder back edge leaves a DAG. Sort by
/// that same order to propose the bulk/tail order; the proof checks the order.
fn headers(f: &Function, io: bool) -> Result<Vec<usize>, RamError> {
    verify(f)?;
    let ranks = rpo_ranks(f);
    let mut headers = Vec::new();
    for (from, block) in f.blocks.iter().enumerate() {
        if ranks[from] == f.blocks.len() {
            continue;
        }
        if matches!(block.term, ast::Term::Call { .. })
            || block.insts.iter().any(|i| {
                // A lossless memory or RET guard can notify an architectural
                // trap before exiting. No host ordinal may cross a cut.
                !i.op.is_total_pure()
                    && !matches!(i.op, Op::ReadReg(..) | Op::WriteReg(..) | Op::ReadMem(_))
                    && !(io && matches!(i.op, Op::WriteMem(_) | Op::ReadInput(0, Width::B16)))
                    && !matches!(i.op, Op::Trap(TrapReason::Arch(_))
                        if matches!(block.term, ast::Term::TrapExit(_)))
            })
        {
            return Err("ranked streams require host-free code and checked memory effects".into());
        }
        for edge in block.term.edges() {
            let to = edge.block.0 as usize;
            if back_edge(&ranks, from, to) {
                headers.push(to);
            }
        }
    }
    headers.sort_unstable_by_key(|&block| ranks[block]);
    headers.dedup();
    Ok(headers)
}

fn check(
    fs: [&Function; 2],
    c: &Contract,
    schedule: &StreamSchedule,
    mut limits: RamLimits,
    stats: &mut CompareStats,
) -> Result<Verdict, RamError> {
    if c.calls.iter().any(Option::is_some)
        || c.private_stack.is_some()
        || c.canonical_48
        || c.sides.iter().any(|side| {
            side.table.as_ref().is_some_and(|t| {
                t.bytes.is_empty() || t.base.checked_add((t.bytes.len() - 1) as u64).is_none()
            })
        })
        || fs.iter().any(|f| !f.params.is_empty())
        || fs[0].returns != fs[1].returns
    {
        return Err(
            "expected retained address checks, valid images and no calls or legacy private frames"
                .into(),
        );
    }
    let io = c.disjoint_io.is_some();
    if let Some(domain) = c.disjoint_io
        && (schedule.cursor != domain.input_pointer()
            || schedule.remaining != domain.input_length()
            || schedule.carried.contains(&domain.stack_pointer()))
    {
        return Err(RamFailure::Contract.error("stream schedule disagrees with I/O ABI"));
    }
    let [scalar] = headers(fs[0], io)?[..] else {
        return Err("expected one scalar header".into());
    };
    let [bulk, tail] = headers(fs[1], io)?[..] else {
        return Err("expected bulk and tail headers".into());
    };
    let mut plan = EnginePlan::new(fs, c, stats).map_err(|why| RamFailure::Contract.error(why))?;
    let k = schedule.width;
    if !(2..=64).contains(&k)
        || schedule.cursor == schedule.remaining
        || [schedule.cursor, schedule.remaining]
            .iter()
            .any(|r| plan.bank.get(r) != Some(&Width::B64))
        || schedule.carried.iter().any(|r| !plan.bank.contains_key(r))
    {
        return Err(RamFailure::Contract.error("invalid stream register or rate"));
    }
    let rate = [k, 1];
    let edge = |target, steps| Edge { target, steps };
    let graph = PhaseGraph::new(
        vec![
            Phase {
                locations: [0; 2],
                boundary: Boundary::Flow,
                edges: vec![edge(BULK, BOTH), edge(TAIL, BOTH), edge(EXIT, BOTH)],
            },
            Phase {
                locations: [scalar, bulk],
                boundary: Boundary::Cut,
                edges: vec![edge(BULK, rate), edge(TAIL, rate), edge(EXIT, rate)],
            },
            Phase {
                locations: [scalar, tail],
                boundary: Boundary::Cut,
                edges: vec![edge(TAIL, BOTH), edge(EXIT, BOTH)],
            },
            Phase {
                locations: [fs[0].blocks.len(), fs[1].blocks.len()],
                boundary: Boundary::Exit,
                edges: vec![],
            },
        ],
        Progress::Ranked,
    )
    .map_err(kernel_error)?;
    let adapter = Adapter {
        fs,
        c,
        schedule,
        scalar,
        bulk,
        tail,
    };
    let proof = plan.with_engine(&mut limits, None, |e, budget| {
        let machine = adapter.lower(e, budget)?;
        graph.check_with_budget(
            &mut e.s,
            e.domain,
            &machine,
            8,
            QueryBudget::new(budget.max_ticks),
        )?;
        Ok(Verdict::Equivalent(Proof::PhasedLockstep {
            headers: [scalar, bulk],
            strides: rate,
            equalities: schedule.shared().count(),
        }))
    });
    match proof {
        Err(StreamFailure::Probe(_)) if io => super::complete(fs, c, limits, false, stats),
        Err(StreamFailure::Probe(err)) => {
            // No cut terms, abstract bytes or hypotheses enter this engine.
            plan.with_engine(&mut limits, None, |e, budget| {
                adapter.boundary_replay(e, budget)?.ok_or(err)
            })
        }
        Err(StreamFailure::Stop(err)) => Err(err),
        Ok(verdict) => Ok(verdict),
    }
}

// Probe permission is independent of the public diagnostic kind. In particular,
// an unsupported lowering or malformed proof is not evidence of a mismatch.
enum StreamFailure {
    Stop(RamError),
    Probe(RamError),
}

impl From<RamError> for StreamFailure {
    fn from(error: RamError) -> Self {
        Self::Stop(error)
    }
}

impl From<Error> for StreamFailure {
    fn from(error: Error) -> Self {
        if matches!(
            error,
            Error::Refuted {
                goal: Goal::Clipped,
                ..
            }
        ) {
            return Self::Stop(
                RamFailure::SegmentBudget.error(format!("ranked stream: {error:?}")),
            );
        }
        if matches!(error, Error::Refuted { .. }) {
            return Self::Probe(format!("ranked stream: {error:?}").into());
        }
        Self::Stop(kernel_error(error))
    }
}

fn kernel_error(error: Error) -> RamError {
    if let Error::Solver(reason) = error {
        return solver_error(reason);
    }
    let failure = if matches!(error, Error::PathBudget { .. }) {
        RamFailure::SegmentBudget
    } else {
        RamFailure::Contract
    };
    failure.error(format!("ranked stream: {error:?}"))
}

impl StreamSchedule {
    fn shared(&self) -> impl Iterator<Item = RegId> + '_ {
        let pair = [self.cursor, self.remaining];
        pair.into_iter().chain(
            self.carried
                .iter()
                .copied()
                .filter(move |r| !pair.contains(r)),
        )
    }
}

/// A read-only shared image and RAM admit this stronger abstraction: at a
/// cut, the next k bytes may have *any* bit pattern. Only syntactically
/// identical addresses share a byte. A possible alias with a different
/// address expression (including a table lookup) loses correlation, never
/// adds it. Access checks are still performed by `Engine::segment`.
pub(in crate::equiv::ram) struct StreamFrontier {
    pub(in crate::equiv::ram) budget: QueryBudget,
    second: Option<usize>,
    state: Option<State>,
    bytes: HashMap<Term, Term>,
}

impl StreamFrontier {
    pub(in crate::equiv::ram) fn frontier(&mut self, block: usize) -> Option<&mut Option<State>> {
        (self.second == Some(block)).then_some(&mut self.state)
    }

    pub(in crate::equiv::ram) fn read(
        &self,
        s: &mut Terms,
        address: Term,
        access: Access,
    ) -> Option<Term> {
        let mut word = *self.bytes.get(&address)?;
        for i in 1..access.width.bits() / 8 {
            let offset = s.bv_u64(u64::from(i), 64);
            let byte = *self.bytes.get(&s.bvadd(address, offset))?;
            word = match access.endian {
                Endian::Little => s.concat(byte, word),
                Endian::Big => s.concat(word, byte),
            };
        }
        Some(word)
    }
}

#[derive(Clone, Copy)]
struct Live {
    remaining: Term,
    predicate: Term,
}

struct Transition {
    edge: Edge<2>,
    guard: Term,
    live: Live,
    assertion: Term,
}

struct Step {
    start: Live,
    clipped: Term,
    arms: Vec<Transition>,
}

struct Machine([Step; 3]);

// Engine::segment needs a Solver (not just Terms), so lower the three
// independent origins before entering the kernel. No flow node except entry
// is expandable here. Every other incoming state is a postcondition.
impl Execution<2> for Machine {
    type Live = Live;

    fn start(&self, _: &mut Terms, from: Origin, _: [usize; 2]) -> Result<Live, Error> {
        let index = match from {
            Origin::Entry => ENTRY,
            Origin::Cut(i) => i,
        };
        Ok(self.0[index].start)
    }

    fn execute(
        &self,
        s: &mut Terms,
        at: Cut<&Live, 2>,
        _: Term,
    ) -> Result<Vec<Arm<Live, 2>>, Error> {
        let step = &self.0[at.phase];
        step.arms
            .iter()
            .enumerate()
            .map(|(i, a)| {
                let mut arm = Arm::new(i, a.edge, a.guard, a.live);
                arm.clipped(s, step.clipped)?;
                arm.require(s, a.assertion)?;
                Ok(arm)
            })
            .collect()
    }

    fn annotation(&self, s: &mut Terms, at: Cut<&Live, 2>) -> Result<Annotation, Error> {
        Ok(Annotation {
            predicate: at.live.predicate,
            rank: vec![Unsigned::word(s, at.live.remaining)?],
        })
    }
}

struct Adapter<'a> {
    fs: [&'a Function; 2],
    c: &'a Contract<'a>,
    schedule: &'a StreamSchedule,
    scalar: usize,
    bulk: usize,
    tail: usize,
}

impl<'a> Adapter<'a> {
    fn valid(s: &mut Terms, ptr: Term, n: Term) -> Term {
        let end = s.bvadd(ptr, n);
        let no_wrap = s.bvuge(end, ptr);
        let max = s.bv_u64((1 << 47) - 1, 64);
        let low = s.bvule(end, max);
        s.and2(no_wrap, low)
    }

    fn live(
        &self,
        s: &mut Terms,
        phase: usize,
        ptr: Term,
        n: Term,
        equal: Term,
        io: Option<io::Layout>,
    ) -> Live {
        let valid = match io {
            Some(layout) => layout.suffix(s, ptr, n),
            None => Self::valid(s, ptr, n),
        };
        let k = s.bv_u64(self.schedule.width as u64, 64);
        let range = if phase == BULK {
            s.bvuge(n, k)
        } else {
            s.bvult(n, k)
        };
        Live {
            remaining: n,
            predicate: s.and(&[valid, range, equal]),
        }
    }

    fn lower(&self, e: &mut Engine<'a>, limits: RamLimits) -> Result<Machine, StreamFailure> {
        let entry = self.run(e, limits, ENTRY, None)?;
        // Every SSA use live at a header is dominated by a definition on
        // each entry path to that header. Only their widths are reused.
        let seed = |i: usize| {
            entry.cuts[i]
                .as_ref()
                .ok_or_else(|| RamError::from("missing entry frontier"))
        };
        let bulk = self.run(e, limits, BULK, Some([seed(0)?, seed(1)?]))?;
        let tail = self.run(e, limits, TAIL, Some([seed(0)?, seed(2)?]))?;
        Ok(Machine([entry.step, bulk.step, tail.step]))
    }

    fn run(
        &self,
        e: &mut Engine<'a>,
        limits: RamLimits,
        phase: usize,
        seed: Option<[&State; 2]>,
    ) -> Result<Lowered, StreamFailure> {
        let mut starts = [None, None];
        let mut bytes = HashMap::new();
        let k = self.schedule.width;
        let steps = if phase == BULK { [k, 1] } else { BOTH };
        let cursor = self.schedule.cursor;
        let remaining = self.schedule.remaining;
        let (ptr, n) = if let Some([a, b]) = seed {
            let mut left = fresh(&mut e.s, a, 0, e.memory);
            let mut right = fresh(&mut e.s, b, 1, e.memory);
            for id in self.schedule.shared() {
                right.registers.insert(id, left.registers[&id]);
            }
            let ptr = left.registers[&cursor];
            let n = left.registers[&remaining];
            if let Some(pair) = e.io {
                // Both fresh states start on one arbitrary RAM: equal output
                // bytes and independent contents of the disjoint stack spans.
                for (state, layout) in [&mut left, &mut right].into_iter().zip(pair) {
                    for (&reg, &value) in &e.initial {
                        if io::preserved(reg) {
                            let saved = io::at_cut(&mut e.s, reg, value, state.registers[&reg]);
                            state.registers.insert(reg, saved);
                        }
                    }
                    state
                        .registers
                        .insert(layout.domain.stack_pointer(), layout.sp);
                    state
                        .registers
                        .insert(layout.domain.output_pointer(), layout.output);
                }
            } else if self.c.sides[0].image == self.c.sides[1].image
                && self.c.sides.iter().all(|side| side.table.is_none())
            {
                for i in 0..steps[0] {
                    let offset = e.s.bv_u64(i as u64, 64);
                    bytes.insert(
                        e.s.bvadd(ptr, offset),
                        e.s.declare_bv(&format!("input{i}"), 8),
                    );
                }
            }
            starts = [Some(left), Some(right)];
            (ptr, n)
        } else {
            (e.initial[&cursor], e.initial[&remaining])
        };
        let [a, b] = starts;
        let budget = QueryBudget::new(limits.max_ticks);
        let all = e.s.tt();
        let start = if phase == ENTRY {
            Live {
                remaining: n,
                predicate: all,
            }
        } else {
            self.live(&mut e.s, phase, ptr, n, all, e.io.map(|p| p[0]))
        };
        e.stream = Some(StreamFrontier {
            budget,
            second: None,
            state: None,
            bytes,
        });
        let check_segment = |e: &mut Engine<'_>, clipped: Term| {
            // A clipped path need not reach any arm. Check the entire origin
            // before a missing frontier or coverage refutation can mask it.
            if !is_false(&e.s, clipped)
                && budget
                    .query(&mut e.s, &[e.domain, start.predicate, clipped])
                    .map_err(solver_error)?
                    .is_some()
            {
                return Err(StreamFailure::Stop(RamFailure::SegmentBudget.error(
                    format!("ranked stream: clipped execution at phase {phase}"),
                )));
            }
            if e.io.is_none() && e.roms.rejected_affine() {
                return Err(StreamFailure::Probe(
                    "stream ROM failed exhaustive affine verification".into(),
                ));
            }
            Ok(())
        };
        let mut l = e.run_one(
            self.fs[0],
            self.c,
            limits,
            Some((self.scalar, steps[0])),
            a,
            0,
        )?;
        check_segment(e, l.clipped)?;
        let (primary, second) = if phase == TAIL {
            (self.tail, self.bulk)
        } else {
            (self.bulk, self.tail)
        };
        e.stream.as_mut().expect("stream").second = Some(second);
        let mut r = e.run_one(self.fs[1], self.c, limits, Some((primary, steps[1])), b, 1)?;
        check_segment(e, r.clipped)?;
        let second = e.stream.take().expect("stream").state;
        let (bulk, tail) = if phase == TAIL {
            (second, r.cut.take())
        } else {
            (r.cut.take(), second)
        };
        let cuts = [l.cut.take(), bulk, tail];
        let s = &mut e.s;
        let clipped = s.or2(l.clipped, r.clipped);
        let mut arms = Vec::new();
        let delta = s.bv_u64(if phase == ENTRY { 0 } else { steps[0] as u64 }, 64);
        let next_ptr = s.bvadd(ptr, delta);
        let next_n = s.bvsub(n, delta);
        for target in (if phase == TAIL { TAIL } else { BULK })..=TAIL {
            let edge = Edge { target, steps };
            let (Some(a), Some(b)) = (&cuts[0], &cuts[target]) else {
                arms.push(Transition {
                    edge,
                    guard: s.ff(),
                    live: start,
                    assertion: all,
                });
                continue;
            };
            let guard = s.and2(a.path, b.path);
            let mut equal = all;
            for id in self.schedule.shared() {
                let lhs = a.registers[&id];
                let rhs = b.registers[&id];
                if lhs == rhs {
                    continue;
                }
                // Discharge unconditional data equalities separately so a
                // linear map need not be bit-blasted alongside branch guards.
                let different = unequal(s, lhs, rhs);
                if budget
                    .query(s, &[different])
                    .map_err(solver_error)?
                    .is_some()
                {
                    let same = s.not(different);
                    equal = s.and2(equal, same);
                }
            }
            if let Some(pair) = e.io {
                for (state, layout) in [a, b].into_iter().zip(pair) {
                    for (&reg, &entry) in &e.initial {
                        if io::preserved(reg)
                            || reg == layout.domain.output_pointer()
                            || reg == layout.domain.stack_pointer()
                        {
                            let expected = if reg == layout.domain.stack_pointer() {
                                layout.sp
                            } else {
                                entry
                            };
                            let restored = io::restored(s, reg, expected, state.registers[&reg]);
                            equal = s.and2(equal, restored);
                        }
                    }
                }
                // Compare all bytes at cuts: even an unobserved byte may be read later.
                if a.memory != b.memory {
                    let bytes = crate::compare::DisjointIoDomain::OUTPUT_CAPACITY;
                    let lhs = pair[0].output_bytes(s, a.memory, bytes);
                    let rhs = pair[1].output_bytes(s, b.memory, bytes);
                    for (x, y) in lhs.into_iter().zip(rhs) {
                        let same = s.eq(x, y);
                        equal = s.and2(equal, same);
                    }
                }
            }
            let live = self.live(
                s,
                target,
                a.registers[&cursor],
                a.registers[&remaining],
                equal,
                e.io.map(|p| p[0]),
            );
            let advanced = s.eq(a.registers[&cursor], next_ptr);
            let consumed = s.eq(a.registers[&remaining], next_n);
            arms.push(Transition {
                edge,
                guard,
                live,
                assertion: s.and2(advanced, consumed),
            });
        }
        // Only matched exit/exit or cut/cut paths count toward coverage.
        // Projected memory is already in the result vector for I/O, so this
        // negation never inverts an existential byte-difference witness.
        let guard = s.and2(l.covered, r.covered);
        debug_assert_eq!(l.memory, r.memory);
        let different = engine_difference(s, &l, &r, None, unequal);
        arms.push(Transition {
            edge: Edge {
                target: EXIT,
                steps,
            },
            guard,
            live: Live {
                remaining: n,
                predicate: s.not(different),
            },
            assertion: all,
        });
        Ok(Lowered {
            step: Step {
                start,
                clipped,
                arms,
            },
            cuts,
        })
    }

    fn boundary_replay(
        &self,
        e: &mut Engine<'a>,
        limits: RamLimits,
    ) -> Result<Option<Verdict>, RamError> {
        let k = self.schedule.width;
        let budget = QueryBudget::new(limits.max_ticks);
        // Zero prefixes and a final nonzero byte probe bulk/tail boundaries
        // without unrolling a failed universal obligation into a SAT miter.
        for (base, n) in [
            (0x10000, 1),
            (0x10000, k),
            (0x10000, k + 1),
            (0x10000, 2 * k),
            (u64::MAX, 1),
        ] {
            let s = &mut e.s;
            let length = s.bv_u64(n as u64, 64);
            let ptr = s.bv_u64(base, 64);
            let mut goals = vec![
                e.domain,
                s.eq(e.initial[&self.schedule.remaining], length),
                s.eq(e.initial[&self.schedule.cursor], ptr),
            ];
            for i in 0..n {
                let addr = s.bv_u64(base + i as u64, 64);
                let byte = s.select(e.memory, addr);
                let expected = s.bv_u64(u64::from(i + 1 == n), 8);
                goals.push(s.eq(byte, expected));
            }
            if let Some(model) = budget.query(s, &goals).map_err(solver_error)?
                && let verdict @ Verdict::Divergent(_) = replay(e, &model, self.fs, self.c, limits)?
            {
                return Ok(Some(verdict));
            }
        }
        Ok(None)
    }
}

struct Lowered {
    step: Step,
    cuts: [Option<State>; 3],
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn non_refutations_keep_their_failure_and_never_request_replay() {
        for (error, failure) in [
            (Error::AmbientAssertions, RamFailure::Contract),
            (Error::EmptyDomain(Origin::Entry), RamFailure::Contract),
            (Error::UncutCycle(vec![1, 1]), RamFailure::Contract),
            (Error::InvalidBoundary(2), RamFailure::Contract),
            (Error::MissingRank { from: 1, to: 2 }, RamFailure::Contract),
            (Error::PathBudget { phase: 1 }, RamFailure::SegmentBudget),
            (
                Error::Refuted {
                    from: Origin::Entry,
                    goal: Goal::Clipped,
                },
                RamFailure::SegmentBudget,
            ),
            (
                Error::Solver(sat_smt::Reason::GateLimit),
                RamFailure::SolverBudget,
            ),
            (
                Error::Solver(sat_smt::Reason::Internal("diagnostic".into())),
                RamFailure::SolverInternal,
            ),
        ] {
            let StreamFailure::Stop(err) = StreamFailure::from(error) else {
                panic!("non-refutation scheduled a boundary probe");
            };
            assert_eq!(err.failure, failure);
        }
    }

    #[test]
    fn a_stream_solver_cannot_spend_the_same_ticks_twice() {
        let mut s = Solver::new();
        let x = s.declare_bv("x", 32);
        let factor = s.bv_u64(13, 32);
        let product = s.bvmul(x, factor);
        let target = s.bv_u64(0xabcdef01, 32);
        let goal = s.eq(product, target);
        assert!(matches!(s.check_sat_assuming(&[goal]), SolveResult::Sat(_)));
        let spent = QueryBudget::spent(&s);
        assert!(spent > 0);
        let checks = s.stats().checks;
        let all = s.tt();
        let never = s.ff();
        let done = proof::Frontier {
            exit: all,
            cut: None,
            clipped: never,
        };
        let segment = Segment::product(&mut s, all, [done; 2], never);
        // One positive tick suffices for the trivial miter. Its witness
        // still needs to solve the linear constraint in the same allowance.
        let error = segment
            .discharge(&mut s, all, goal, QueryBudget::new(spent + 1))
            .err()
            .expect("the witness has only one tick left");
        assert_eq!(solver_error(error).failure, RamFailure::SolverBudget);
        assert_eq!(s.stats().checks, checks + 2);
    }

    #[test]
    fn missing_frontier_cannot_be_overridden_by_a_divergent_boundary() -> Result<(), String> {
        // Both exit immediately with different results. A boundary probe
        // would succeed, but there is no inductive step to refute.
        let read = "entry:
              %p:bv64 = read_reg[0,bv64]
              %i:bv64 = and %p, 255:bv64
              %a:bv64 = add %i, 4096:bv64
              %x:bv8 = read_mem[bv8, le, align=1] %a";
        let scalar = ir_core::text::parse(&format!(
            "fn @scalar() -> bv8 {{
            {read}
            br_if 0:bv1, head, exit
            head: jump head
            exit: ret %x
        }}"
        ))?;
        let wide = ir_core::text::parse(&format!(
            "fn @wide() -> bv8 {{
            {read}
            %y:bv8 = add %x, 1:bv8
            br_if 0:bv1, bulk, exit
            bulk: br_if 0:bv1, bulk, tail
            tail: jump tail
            exit: ret %y
        }}"
        ))?;
        let schedule = StreamSchedule {
            cursor: RegId(0),
            remaining: RegId(1),
            carried: BTreeSet::new(),
            width: 2,
        };
        let mut bytes = [0; 256];
        bytes[247] = 1;
        let ranges = [(4096, bytes.as_slice())];
        let image = ir_passes::ReadOnlyImage::new(&ranges)?;
        let mut c = Contract {
            entry_widths: [(RegId(0), Width::B64), (RegId(1), Width::B64)].into(),
            ..Contract::default()
        };
        let run =
            |c: &Contract| compare_stream(&scalar, &wide, c, &schedule, RamLimits::default()).0;
        assert!(
            matches!(run(&c), Verdict::Unknown { kind: "unsupported", reason }
            if reason.contains("missing entry frontier"))
        );
        let clipped = RamLimits {
            max_states: 0,
            ..RamLimits::default()
        };
        assert!(
            matches!(compare_stream(&scalar, &wide, &c, &schedule, clipped).0,
            Verdict::Unknown { kind: "budget", reason } if reason.contains("clipped"))
        );
        c.entry_widths.insert(schedule.cursor, Width::B32);
        assert!(
            matches!(run(&c), Verdict::Unknown { kind: "contract", reason }
            if reason.contains("disagrees with ABI width"))
        );
        c.entry_widths.remove(&schedule.remaining);
        c.entry_widths.insert(schedule.cursor, Width::B64);
        assert!(
            matches!(run(&c), Verdict::Unknown { kind: "contract", reason }
            if reason.contains("invalid stream register"))
        );
        c.entry_widths.insert(schedule.remaining, Width::B64);
        c.zero_extend.insert(schedule.cursor, 64);
        assert!(
            matches!(run(&c), Verdict::Unknown { kind: "contract", reason }
            if reason.contains("zero-extension"))
        );

        // A rejected scalar ROM, unlike a missing cut, permits a real
        // replay. Don't symbolically lower the second load in that case.
        c.zero_extend.clear();
        c.sides = std::array::from_fn(|_| Side {
            image: (&image).into(),
            table: None,
        });
        let exhausted = RamLimits {
            max_ticks: 0,
            ..RamLimits::default()
        };
        assert!(
            matches!(compare_stream(&scalar, &wide, &c, &schedule, exhausted).0,
            Verdict::Unknown { kind: "budget", reason } if reason.contains("tick"))
        );
        let (verdict, stats) = compare_stream(&scalar, &wide, &c, &schedule, RamLimits::default());
        assert!(matches!(verdict, Verdict::Divergent(_)), "{verdict:?}");
        assert_eq!(
            (stats.affine_checks, stats.affine_reads, stats.whole_reads),
            (1, 0, 1)
        );
        Ok(())
    }
}
