use ir_core::ast::{Access, Endian, Width};
use ir_sat::{
    footprint::{ByteRange, Commit, Footprint},
    proof::{
        Annotation, Arm, Boundary, Checked, Cut, Edge, Error, Execution, Goal, Origin, Phase,
        PhaseGraph, Progress, QueryPurpose, Unsigned, WitnessKind,
    },
};
use sat_smt::{MAX_WIDTH, Reason, Solver, Term, Terms};

fn edge<const N: usize>(target: usize, steps: [usize; N]) -> Edge<N> {
    Edge { target, steps }
}

fn phase<const N: usize>(
    locations: [usize; N],
    boundary: Boundary,
    edges: Vec<Edge<N>>,
) -> Phase<N> {
    Phase {
        locations,
        boundary,
        edges,
    }
}

fn check<const N: usize>(
    graph: &PhaseGraph<N>,
    execution: &impl Execution<N>,
    budget: usize,
) -> Result<Checked, Error> {
    let mut s = Solver::new();
    let domain = s.tt();
    graph.check(&mut s, domain, execution, budget)
}

#[test]
fn malformed_phase_graphs_fail_before_execution() {
    assert_eq!(
        PhaseGraph::<1>::new(vec![], Progress::Ranked).expect_err("no entry"),
        Error::EmptyGraph
    );
    let cut = phase([0], Boundary::Cut, vec![edge(1, [1])]);
    assert_eq!(
        PhaseGraph::new(vec![cut], Progress::Matched).expect_err("invalid successor"),
        Error::InvalidTarget {
            phase: 0,
            target: 1
        }
    );
    for node in [
        phase([0], Boundary::Flow, vec![]),
        phase([0], Boundary::Cut, vec![]),
        phase([0], Boundary::Exit, vec![edge(0, [1])]),
    ] {
        assert_eq!(
            PhaseGraph::new(vec![node], Progress::Ranked).expect_err("invalid boundary"),
            Error::InvalidBoundary(0)
        );
    }
}

#[test]
fn a_single_side_cycle_has_a_closed_witness() {
    let graph = PhaseGraph::new(
        vec![
            phase([10], Boundary::Flow, vec![edge(1, [1])]),
            phase([11], Boundary::Flow, vec![edge(1, [1]), edge(2, [1])]),
            phase([12], Boundary::Exit, vec![]),
        ],
        Progress::Ranked,
    );
    assert_eq!(
        graph.expect_err("uncut self-loop"),
        Error::UncutCycle(vec![1, 1])
    );
}

#[test]
fn an_outer_cut_does_not_cover_a_nested_product_cycle() {
    // The full SCC contains the cut at 0. Only the left side moves on the
    // inner cycle; a check looking only at outer backedges would miss it.
    let graph = PhaseGraph::new(
        vec![
            phase([10, 4], Boundary::Cut, vec![edge(1, [1, 1])]),
            phase([11, 5], Boundary::Flow, vec![edge(2, [1, 0])]),
            phase(
                [12, 5],
                Boundary::Flow,
                vec![edge(0, [1, 1]), edge(1, [1, 0])],
            ),
        ],
        Progress::Matched,
    );
    assert_eq!(
        graph.expect_err("uncut inner loop"),
        Error::UncutCycle(vec![1, 2, 1])
    );
}

struct Stutters<'a> {
    steps: &'a [[usize; 2]],
    credits: &'a [u128],
}

impl Execution<2> for Stutters<'_> {
    type Live = ();

    fn start(&self, _: &mut Terms, _: Origin, _: [usize; 2]) -> Result<(), Error> {
        Ok(())
    }

    fn execute(&self, s: &mut Terms, at: Cut<&(), 2>, _: Term) -> Result<Vec<Arm<(), 2>>, Error> {
        let next = (at.phase + 1) % self.steps.len();
        Ok(vec![Arm::new(
            0,
            edge(next, self.steps[at.phase]),
            s.tt(),
            (),
        )])
    }

    fn annotation(&self, s: &mut Terms, at: Cut<&(), 2>) -> Result<Annotation, Error> {
        let rank = self
            .credits
            .get(at.phase)
            .map(|&n| Unsigned::constant(s, n))
            .into_iter()
            .collect();
        Ok(Annotation {
            predicate: s.tt(),
            rank,
        })
    }
}

fn stutters(steps: &[[usize; 2]], credits: &[u128], progress: Progress) -> Result<Checked, Error> {
    let phases = steps
        .iter()
        .enumerate()
        .map(|(i, &moves)| {
            phase(
                [0, 0],
                Boundary::Cut,
                vec![edge((i + 1) % steps.len(), moves)],
            )
        })
        .collect();
    check(
        &PhaseGraph::new(phases, progress)?,
        &Stutters { steps, credits },
        steps.len(),
    )
}

#[test]
fn mutual_and_alternating_stutter_cannot_replenish_credit() -> Result<(), Error> {
    assert_eq!(
        stutters(&[[0, 0]], &[], Progress::Matched).expect_err("unranked"),
        Error::MissingRank { from: 0, to: 0 }
    );
    assert_eq!(
        stutters(&[[0, 0]], &[8], Progress::Matched).expect_err("idle"),
        Error::Refuted {
            from: Origin::Cut(0),
            goal: Goal::Descent { from: 0, to: 0 }
        }
    );
    assert_eq!(
        stutters(&[[1, 0], [0, 1]], &[1, 0], Progress::Matched).expect_err("reset"),
        Error::Refuted {
            from: Origin::Cut(1),
            goal: Goal::Descent { from: 1, to: 0 }
        }
    );
    // Only the matched 4:1 transition can reset the finite stutter budget.
    let steps = [[1, 0], [0, 1], [4, 1]];
    let checked = stutters(&steps, &[2, 1, 0], Progress::Matched)?;
    assert_eq!(checked.progress(), Progress::Matched);
    assert_eq!(
        stutters(&steps, &[2, 1, 0], Progress::Ranked).expect_err("not terminating"),
        Error::Refuted {
            from: Origin::Cut(2),
            goal: Goal::Descent { from: 2, to: 0 }
        }
    );
    Ok(())
}

#[test]
fn a_stuttering_side_cannot_change_locations() {
    let graph = PhaseGraph::new(
        vec![
            phase([0, 9], Boundary::Cut, vec![edge(1, [1, 0])]),
            phase([1, 10], Boundary::Exit, vec![]),
        ],
        Progress::Matched,
    );
    assert_eq!(
        graph.expect_err("unreported right step"),
        Error::MovingStutter { phase: 0, side: 1 }
    );
}

#[derive(Clone, Copy, PartialEq)]
enum Schedule {
    Correct,
    NoShort,
    NoTail,
    ExtraArm,
    GuardGap,
    CutGuardGap,
    WrongRate,
    Clipped,
    BadBulk,
    BadExit,
}

const K: usize = 4;
const BOTH: [usize; 2] = [1, 1];

fn sequential() -> Result<PhaseGraph<2>, Error> {
    PhaseGraph::new(
        vec![
            phase([0, 10], Boundary::Flow, vec![edge(2, BOTH), edge(1, BOTH)]),
            phase([1, 11], Boundary::Flow, vec![edge(5, BOTH)]), // short
            phase([1, 12], Boundary::Cut, vec![edge(3, BOTH)]),  // prologue
            phase(
                [1, 13],
                Boundary::Cut,
                vec![edge(3, [K, 1]), edge(4, [K, 1])],
            ),
            phase([1, 14], Boundary::Cut, vec![edge(4, BOTH), edge(5, BOTH)]),
            phase([2, 15], Boundary::Exit, vec![]),
        ],
        Progress::Ranked,
    )
}

// remaining input length and the two live accumulators. The driver reports
// actual transitions independently of the plan above.
impl Execution<2> for Schedule {
    type Live = [Term; 3];

    fn start(&self, s: &mut Terms, from: Origin, _: [usize; 2]) -> Result<Self::Live, Error> {
        let n = s.declare_bv("n", 8);
        Ok(match from {
            Origin::Entry => [n, s.bv_zero(8), s.bv_zero(8)],
            Origin::Cut(_) => [n, s.declare_bv("scalar", 8), s.declare_bv("wide", 8)],
        })
    }

    fn execute(
        &self,
        s: &mut Terms,
        at: Cut<&Self::Live, 2>,
        _: Term,
    ) -> Result<Vec<Arm<Self::Live, 2>>, Error> {
        let [n, left, right] = *at.live;
        let zero = s.bv_zero(8);
        let one = s.bv_u64(1, 8);
        let k = s.bv_u64(K as u64, 8);
        let arms = match at.phase {
            0 => {
                let long = s.bvugt(n, k);
                let mut out = vec![Arm::new(0, edge(2, BOTH), long, *at.live)];
                if *self != Self::NoShort {
                    let short = if *self == Self::GuardGap {
                        s.bvult(n, k)
                    } else {
                        s.not(long)
                    };
                    out.push(Arm::new(1, edge(1, BOTH), short, *at.live));
                }
                out
            }
            1 => {
                let result = if *self == Self::BadExit {
                    s.bvadd(n, one)
                } else {
                    n
                };
                vec![Arm::new(0, edge(5, BOTH), s.tt(), [zero, n, result])]
            }
            2 => {
                let next = [s.bvsub(n, one), s.bvadd(left, one), s.bvadd(right, one)];
                vec![Arm::new(0, edge(3, BOTH), s.tt(), next)]
            }
            3 => {
                let rest = s.bvsub(n, k);
                let more = s.bvuge(rest, k);
                let scalar = (0..K).fold(left, |acc, _| s.bvadd(acc, one));
                let width = if *self == Self::BadBulk { one } else { k };
                let next = [rest, scalar, s.bvadd(right, width)];
                let rate = if *self == Self::WrongRate { 1 } else { K };
                let mut out = vec![Arm::new(0, edge(3, [rate, 1]), more, next)];
                if *self != Self::NoTail {
                    out.push(Arm::new(1, edge(4, [K, 1]), s.not(more), next));
                }
                if *self == Self::ExtraArm {
                    out.push(Arm::new(2, edge(4, [K, 1]), s.ff(), next));
                }
                out
            }
            4 => {
                let done = s.eq(n, zero);
                let more = if *self == Self::CutGuardGap {
                    s.bvugt(n, one)
                } else {
                    s.not(done)
                };
                let next = [s.bvsub(n, one), s.bvadd(left, one), s.bvadd(right, one)];
                let mut tail = Arm::new(0, edge(4, BOTH), more, next);
                if *self == Self::Clipped {
                    tail.clipped(s, more)?;
                }
                vec![tail, Arm::new(1, edge(5, BOTH), done, *at.live)]
            }
            _ => return Err(Error::InvalidBoundary(at.phase)),
        };
        Ok(arms)
    }

    fn annotation(&self, s: &mut Terms, at: Cut<&Self::Live, 2>) -> Result<Annotation, Error> {
        let [n, left, right] = *at.live;
        let equal = s.eq(left, right);
        let k = s.bv_u64(K as u64, 8);
        let range = match at.phase {
            2 => s.bvugt(n, k),
            3 => s.bvuge(n, k),
            4 => s.bvult(n, k),
            5 => {
                let zero = s.bv_zero(8);
                s.eq(n, zero)
            }
            _ => return Err(Error::InvalidBoundary(at.phase)),
        };
        Ok(Annotation {
            predicate: s.and2(equal, range),
            rank: vec![
                Unsigned::constant(s, (5 - at.phase) as u128),
                Unsigned::word(s, n)?,
            ],
        })
    }
}

#[test]
fn empty_requested_domain_needs_no_spare_term_for_coverage() -> Result<(), Error> {
    let mut s = Solver::with_config(sat_smt::Config {
        term_limit: 2, // false and the fresh proposal; no room for its negation
        ..Default::default()
    });
    let requested = s.ff();
    let proposed = s.declare_bool("proposed");
    assert_eq!(s.len() as u64, s.config().term_limit);
    assert_eq!(
        sequential()?
            .check_exact(&mut s, requested, proposed, &Schedule::Correct, 8)
            .expect_err("empty domain"),
        Error::EmptyDomain(Origin::Entry)
    );
    Ok(())
}

#[test]
fn short_or_prologue_bulk_tail_covers_every_length() -> Result<(), Error> {
    let plan = sequential()?;
    let proof = check(&plan, &Schedule::Correct, 8)?;
    assert_eq!(proof.progress(), Progress::Ranked);
    let records = proof.plan();
    let mut members = records
        .queries()
        .iter()
        .filter(|query| matches!(query.purpose(), QueryPurpose::RejectAny(_)))
        .flat_map(|query| query.obligations().iter().copied());
    for obligation in records.obligations().iter().filter(|o| {
        !matches!(
            o.evidence,
            ir_sat::proof::EvidenceKind::Satisfiable | ir_sat::proof::EvidenceKind::SampledWitness
        )
    }) {
        assert_eq!(
            members.next(),
            Some(obligation.id),
            "missing or reordered violation"
        );
    }
    assert_eq!(members.next(), None);
    let witnesses = records
        .queries()
        .iter()
        .filter_map(|query| match query.purpose() {
            QueryPurpose::Witness { kind, obligation } => {
                Some((*kind, records.get(*obligation).expect("witness").from))
            }
            QueryPurpose::Conjunction | QueryPurpose::RejectAny(_) => None,
        });
    assert!(witnesses.eq([
        (WitnessKind::Entry, Origin::Entry),
        (WitnessKind::GroundCut, Origin::Cut(2)),
        (WitnessKind::GroundCut, Origin::Cut(3)),
        (WitnessKind::GroundCut, Origin::Cut(4)),
    ]));
    assert_eq!(
        proof
            .evidence()
            .iter()
            .map(|&(from, _)| from)
            .collect::<Vec<_>>(),
        [
            Origin::Entry,
            Origin::Cut(2),
            Origin::Cut(3),
            Origin::Cut(4)
        ]
    );
    assert_eq!(
        check(&plan, &Schedule::Correct, 7).expect_err("cannot drop the last arm"),
        Error::PathBudget { phase: 4 }
    );
    Ok(())
}

#[test]
fn missing_edges_guard_gaps_wrong_stride_and_clipping_fail_closed() -> Result<(), Error> {
    let plan = sequential()?;
    for (mutation, expected) in [
        (Schedule::NoShort, Error::MissingEdge { phase: 0, arm: 1 }),
        (Schedule::NoTail, Error::MissingEdge { phase: 3, arm: 1 }),
        (
            Schedule::ExtraArm,
            Error::UnexpectedEdge { phase: 3, arm: 2 },
        ),
        (
            Schedule::CutGuardGap,
            Error::Refuted {
                from: Origin::Cut(4),
                goal: Goal::Coverage(4),
            },
        ),
        (
            Schedule::GuardGap,
            Error::Refuted {
                from: Origin::Entry,
                goal: Goal::Coverage(0),
            },
        ),
        (
            Schedule::WrongRate,
            Error::UnexpectedEdge { phase: 3, arm: 0 },
        ),
        (
            Schedule::Clipped,
            Error::Refuted {
                from: Origin::Cut(4),
                goal: Goal::Clipped,
            },
        ),
    ] {
        assert_eq!(
            check(&plan, &mutation, 8).expect_err("incomplete schedule"),
            expected
        );
    }
    let omitted = PhaseGraph::new(
        vec![
            phase([0, 0], Boundary::Flow, vec![edge(2, BOTH)]),
            phase([1, 1], Boundary::Cut, vec![edge(2, BOTH)]),
            phase([2, 2], Boundary::Exit, vec![]),
        ],
        Progress::Ranked,
    );
    assert_eq!(
        omitted.expect_err("detached phase"),
        Error::UnreachablePhase(1)
    );
    Ok(())
}

#[test]
fn a_cut_countermodel_is_not_an_entry_counterexample() -> Result<(), Error> {
    let plan = sequential()?;
    assert!(matches!(
        check(&plan, &Schedule::BadBulk, 8),
        Err(Error::Refuted {
            from: Origin::Cut(3),
            goal: Goal::Invariant(3 | 4),
        })
    ));
    assert_eq!(
        check(&plan, &Schedule::BadExit, 8).expect_err("wrong short result"),
        Error::Refuted {
            from: Origin::Entry,
            goal: Goal::Exit(5)
        }
    );
    Ok(())
}

#[derive(PartialEq)]
enum Nested {
    Correct,
    StallInner,
    StallOuter,
    IncreaseOuter,
}

impl Execution<1> for Nested {
    type Live = [Term; 2];

    fn start(&self, s: &mut Terms, _: Origin, _: [usize; 1]) -> Result<Self::Live, Error> {
        Ok([s.declare_bv("outer", 8), s.declare_bv("inner", 8)])
    }

    fn execute(
        &self,
        s: &mut Terms,
        at: Cut<&Self::Live, 1>,
        _: Term,
    ) -> Result<Vec<Arm<Self::Live, 1>>, Error> {
        let [outer, inner] = *at.live;
        let zero = s.bv_zero(8);
        let one = s.bv_u64(1, 8);
        if at.phase == 0 {
            let end = s.eq(outer, zero);
            let init = [outer, s.bv_ones(8)];
            return Ok(vec![
                Arm::new(0, edge(1, [1]), s.not(end), init),
                Arm::new(1, edge(2, [1]), end, *at.live),
            ]);
        }
        let end = s.eq(inner, zero);
        let next = [
            if *self == Self::IncreaseOuter {
                // Raise the outer rank without wrapping to zero and
                // independently violating the inner cut's invariant.
                s.bv_ones(8)
            } else {
                outer
            },
            if *self == Self::StallInner {
                inner
            } else {
                s.bvsub(inner, one)
            },
        ];
        let exit = if *self == Self::StallOuter {
            outer
        } else {
            s.bvsub(outer, one)
        };
        Ok(vec![
            Arm::new(0, edge(1, [1]), s.not(end), next),
            Arm::new(1, edge(0, [1]), end, [exit, zero]),
        ])
    }

    fn annotation(&self, s: &mut Terms, at: Cut<&Self::Live, 1>) -> Result<Annotation, Error> {
        let [outer, inner] = *at.live;
        let zero = s.bv_zero(8);
        let predicate = match at.phase {
            0 => s.tt(),
            1 => s.bvugt(outer, zero),
            _ => s.eq(outer, zero),
        };
        let inner = if at.phase == 0 {
            // Entering an inner loop may initialize to any machine byte.
            Unsigned::constant(s, 256)
        } else {
            Unsigned::word(s, inner)?
        };
        Ok(Annotation {
            predicate,
            rank: vec![Unsigned::word(s, outer)?, inner],
        })
    }
}

#[test]
fn nested_rank_orders_inner_steps_and_outer_resets() -> Result<(), Error> {
    let plan = PhaseGraph::new(
        vec![
            phase([10], Boundary::Cut, vec![edge(1, [1]), edge(2, [1])]),
            phase([11], Boundary::Cut, vec![edge(1, [1]), edge(0, [1])]),
            phase([12], Boundary::Exit, vec![]),
        ],
        Progress::Ranked,
    )?;
    check(&plan, &Nested::Correct, 4)?;
    for (mutation, to) in [
        (Nested::StallInner, 1),
        (Nested::StallOuter, 0),
        (Nested::IncreaseOuter, 1),
    ] {
        assert_eq!(
            check(&plan, &mutation, 4).expect_err("non-decreasing loop"),
            Error::Refuted {
                from: Origin::Cut(1),
                goal: Goal::Descent { from: 1, to }
            }
        );
    }
    Ok(())
}

struct Ranks([Vec<Unsigned>; 2]);

impl Execution<1> for Ranks {
    type Live = ();

    fn start(&self, _: &mut Terms, _: Origin, _: [usize; 1]) -> Result<(), Error> {
        Ok(())
    }

    fn execute(&self, s: &mut Terms, at: Cut<&(), 1>, _: Term) -> Result<Vec<Arm<(), 1>>, Error> {
        Ok(vec![Arm::new(0, edge(at.phase + 1, [1]), s.tt(), ())])
    }

    fn annotation(&self, s: &mut Terms, at: Cut<&(), 1>) -> Result<Annotation, Error> {
        let rank = self.0.get(at.phase).cloned().unwrap_or_default();
        Ok(Annotation {
            predicate: s.tt(),
            rank,
        })
    }
}

#[test]
fn carries_at_64_and_128_bits_are_not_decreases() -> Result<(), Error> {
    let graph = PhaseGraph::new(
        vec![
            phase([0], Boundary::Cut, vec![edge(1, [1])]),
            phase([1], Boundary::Cut, vec![edge(2, [1])]),
            phase([2], Boundary::Exit, vec![]),
        ],
        Progress::Ranked,
    )?;
    let mut s = Solver::new();
    let domain = s.tt();
    let zero = Unsigned::constant(&mut s, 0);
    let one = Unsigned::constant(&mut s, 1);
    let two = Unsigned::constant(&mut s, 2);
    let failure = Error::Refuted {
        from: Origin::Cut(0),
        goal: Goal::Descent { from: 0, to: 1 },
    };
    for max in [u128::from(u64::MAX), u128::MAX] {
        let max = Unsigned::constant(&mut s, max);
        for larger in [max.plus(&mut s, one)?, max.times(&mut s, two)?] {
            let increase = Ranks([vec![max], vec![larger]]);
            assert_eq!(
                graph
                    .check(&mut s, domain, &increase, 2)
                    .expect_err("wrapped rank"),
                failure
            );
            graph.check(&mut s, domain, &Ranks([vec![larger], vec![max]]), 2)?;
        }
    }
    let negative = zero.minus(&mut s, one)?;
    let bad_suffix = Ranks([vec![one, one], vec![zero, negative]]);
    assert_eq!(
        graph
            .check(&mut s, domain, &bad_suffix, 2)
            .expect_err("negative suffix"),
        failure
    );
    let largest = s.bv_zero(MAX_WIDTH);
    let largest = Unsigned::word(&mut s, largest)?;
    assert_eq!(
        largest.plus(&mut s, one).expect_err("cannot widen"),
        Error::RankWidth
    );
    Ok(())
}

#[derive(PartialEq)]
enum Store {
    Masked,
    Restored(u32),
    ConditionalRestore(Term),
    OutOfFrame,
    BadSlice,
    FalseSlice(u64),
}

impl Execution<1> for Store {
    type Live = Term;

    fn start(&self, s: &mut Terms, _: Origin, _: [usize; 1]) -> Result<Term, Error> {
        Ok(s.declare_array("ram", 64, 8))
    }

    fn execute(
        &self,
        s: &mut Terms,
        at: Cut<&Term, 1>,
        _: Term,
    ) -> Result<Vec<Arm<Term, 1>>, Error> {
        let entry = *at.live;
        let last = s.bv_ones(64);
        let value = s.bv_u64(42, 8);
        let exit = s.store(entry, last, value);
        let mut arm = Arm::new(0, edge(1, [1]), s.tt(), exit);
        let low = ByteRange::checked(0, 1).map_err(Error::Footprint)?;
        let high = ByteRange::checked(u64::MAX, 1).map_err(Error::Footprint)?;
        let allowed = if *self == Self::OutOfFrame { low } else { high };
        arm.frame(s, entry, exit, &[allowed])?;
        let access = Access {
            width: Width::B16,
            endian: Endian::Big,
            align: 1,
        };
        let (start, wrap) = match *self {
            Self::Restored(width) => (s.bv_ones(width), s.tt()),
            Self::ConditionalRestore(commit) => (last, commit),
            Self::Masked | Self::OutOfFrame | Self::BadSlice | Self::FalseSlice(_) => {
                (last, s.ff())
            }
        };
        let lanes = Footprint::new(access, Commit::Masked(Box::new([s.tt(), wrap])))
            .map_err(Error::Footprint)?;
        // The second byte wraps to zero. The exit image restores it even
        // when it committed, so only exclusion can catch the temporal hit.
        arm.exclude(s, start, &lanes, &[low])?;
        if let Self::FalseSlice(n) = *self {
            let bound = s.bv_u64(n, 8);
            arm.for_all(s, bound, |s, _| Ok(s.ff()))?;
        }
        let length = s.declare_bv("length", 8);
        arm.for_all(s, length, |s, i| {
            let index = s.zext(i, 56);
            let before = s.select(entry, index);
            let after = if *self == Self::BadSlice {
                value
            } else {
                s.select(exit, index)
            };
            Ok(s.eq(before, after))
        })?;
        Ok(vec![arm])
    }

    fn annotation(&self, s: &mut Terms, _: Cut<&Term, 1>) -> Result<Annotation, Error> {
        Ok(Annotation::assertion(s.tt()))
    }
}

fn store_plan() -> Result<PhaseGraph<1>, Error> {
    PhaseGraph::new(
        vec![
            phase([0], Boundary::Flow, vec![edge(1, [1])]),
            phase([1], Boundary::Exit, vec![]),
        ],
        Progress::Ranked,
    )
}

#[test]
fn ambient_assertions_cannot_hide_a_feasible_violation() -> Result<(), Error> {
    let plan = store_plan()?;
    let mut s = Solver::new();
    let all = s.tt();
    let p = s.declare_bool("commit_protected_byte");
    let not_p = s.not(p);
    let store = Store::ConditionalRestore(p);

    s.push();
    s.assert(not_p);
    assert_eq!(
        plan.check(&mut s, all, &store, 1)
            .expect_err("hidden premise"),
        Error::AmbientAssertions
    );
    assert_eq!(s.assertions(), &[not_p]);
    s.pop(1);

    assert_eq!(
        plan.check(&mut s, all, &store, 1)
            .expect_err("p is feasible"),
        Error::Refuted {
            from: Origin::Entry,
            goal: Goal::Exclusion,
        }
    );
    plan.check(&mut s, not_p, &store, 1)?;
    Ok(())
}

#[test]
fn for_all_is_vacuous_only_when_the_bound_is_zero() -> Result<(), Error> {
    let plan = store_plan()?;
    check(&plan, &Store::FalseSlice(0), 1)?;
    assert_eq!(
        check(&plan, &Store::FalseSlice(1), 1).expect_err("index zero violates the assertion"),
        Error::Refuted {
            from: Origin::Entry,
            goal: Goal::Assertion
        }
    );
    Ok(())
}

#[test]
fn physical_frame_temporal_exclusion_and_symbolic_slice_are_distinct_goals() -> Result<(), Error> {
    let plan = store_plan()?;
    check(&plan, &Store::Masked, 1)?;
    assert!(matches!(
        check(&plan, &Store::Restored(16), 1),
        Err(Error::Footprint(_))
    ));
    for (case, goal) in [
        (Store::Restored(32), Goal::Exclusion),
        (Store::Restored(64), Goal::Exclusion),
        (Store::OutOfFrame, Goal::Frame),
        (Store::BadSlice, Goal::Assertion),
    ] {
        assert_eq!(
            check(&plan, &case, 1).expect_err("invalid store summary"),
            Error::Refuted {
                from: Origin::Entry,
                goal
            }
        );
    }
    let mut s = Solver::new();
    let empty = s.ff();
    assert_eq!(
        plan.check(&mut s, empty, &Store::Masked, 1)
            .expect_err("vacuous"),
        Error::EmptyDomain(Origin::Entry)
    );
    let all = s.tt();
    s.set_limit(Some(0));
    assert_eq!(
        plan.check(&mut s, all, &Store::Masked, 1)
            .expect_err("exhaustion"),
        Error::Solver(Reason::TermLimit)
    );
    Ok(())
}
