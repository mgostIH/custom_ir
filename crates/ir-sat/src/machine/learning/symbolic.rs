//! Counterexample-guided guard synthesis. Training rows are concrete access-word
//! replays, not the reference relation. Only an UNSAT IR miter closes a state.
use super::super::Domain;
use super::{Basis, HistoryBudget, State, tree};
use crate::machine::{Comparison, Hypothesis, Label, Oracle, Predicate};
use ir_core::ast::Width;
use std::collections::VecDeque;
use std::collections::{BTreeMap, BTreeSet};

type Sample = (Vec<u64>, Label);

fn fit(
    rows: &[&Sample],
    hints: &BTreeSet<Predicate>,
    widths: &[Width],
    default: &Label,
) -> Result<Hypothesis, String> {
    let Some((_, label)) = rows.first().copied() else {
        return Ok(Hypothesis::Leaf(default.clone()));
    };
    if rows.iter().all(|r| r.1 == *label) {
        return Ok(Hypothesis::Leaf(label.clone()));
    }
    // Maximize separated unlike pairs; among ties, retain like pairs together.
    let score = |p: &Predicate| {
        let mut same = 0;
        let mut different = 0;
        for (i, a) in rows.iter().enumerate() {
            let side = p.holds(&a.0, widths);
            for b in &rows[..i] {
                if p.holds(&b.0, widths) != side {
                    if a.1 == b.1 {
                        same += 1;
                    } else {
                        different += 1;
                    }
                }
            }
        }
        (different, std::cmp::Reverse(same))
    };
    let pick = |set: &BTreeSet<Predicate>| {
        set.iter()
            .map(|p| (score(p), p))
            .filter(|(s, _)| s.0 != 0)
            .max_by_key(|(s, p)| (*s, std::cmp::Reverse(**p)))
            .map(|(_, p)| *p)
    };
    let p = if let Some(p) = pick(hints) {
        p
    } else {
        let mut splits = BTreeSet::new();
        for axis in 0..widths.len() {
            let mut values: Vec<_> = rows.iter().map(|r| r.0[axis]).collect();
            values.sort_unstable();
            values.dedup();
            for pair in values.windows(2) {
                splits.insert(Predicate {
                    axis,
                    comparison: Comparison::Less,
                    constant: pair[0] + (pair[1] - pair[0]).div_ceil(2),
                });
            }
        }
        pick(&splits).ok_or("inconsistent replay observations")?
    };
    let (yes, no): (Vec<_>, Vec<_>) = rows.iter().copied().partition(|r| p.holds(&r.0, widths));
    Ok(Hypothesis::Split(
        p,
        Box::new([
            fit(&no, hints, widths, default)?,
            fit(&yes, hints, widths, default)?,
        ]),
    ))
}
fn observation(state: State, label: &Label) -> tree::Observation {
    tree::Observation {
        next: state.with_cells(&label.next),
        observed: label.observed.clone(),
        emits: label
            .calls
            .iter()
            .map(|pc| format!("call {pc:#x}"))
            .collect(),
    }
}
#[derive(Clone, Debug)]
pub struct Guard {
    pub axis: usize,
    pub operator: &'static str,
    pub value: u64,
    pub signed: bool,
    pub mask: Option<u64>,
}
#[derive(Debug)]
pub struct Row {
    pub state: State,
    pub guard: Vec<Guard>,
    pub output: tree::Observation,
}
fn emit(
    h: &Hypothesis,
    state: State,
    alphabet: &Alphabet<'_>,
    path: &mut Vec<Guard>,
    rows: &mut Vec<Row>,
    budget: &mut HistoryBudget,
) -> Result<(), String> {
    match h {
        Hypothesis::Leaf(label) => {
            budget.charge(
                32 + 4 * label.calls.len()
                    + path
                        .iter()
                        .map(|g| 16 + alphabet.names[g.axis].len())
                        .sum::<usize>(),
            )?;
            rows.push(Row {
                state,
                guard: path.clone(),
                output: observation(state, label),
            });
        }
        Hypothesis::Split(p, kids) => {
            for (side, kid) in kids.iter().enumerate() {
                let (operator, value) = match (p.comparison, side) {
                    (Comparison::Eq, _) if alphabet.axes[p.axis].0 == Width::B1 => (
                        "==",
                        if side == 1 {
                            p.constant
                        } else {
                            1 - p.constant
                        },
                    ),
                    (Comparison::Eq, 1) => ("==", p.constant),
                    (Comparison::Eq, _) => ("!=", p.constant),
                    (Comparison::BitSet, _) => ("==", if side == 1 { p.constant } else { 0 }),
                    (_, 1) => ("<", p.constant),
                    _ => (">=", p.constant),
                };
                path.push(Guard {
                    axis: p.axis,
                    operator,
                    value,
                    signed: p.comparison == Comparison::SignedLess,
                    mask: (p.comparison == Comparison::BitSet).then_some(p.constant),
                });
                emit(kid, state, alphabet, path, rows, budget)?;
                path.pop();
            }
        }
    }
    Ok(())
}
#[derive(Debug)]
pub struct Replay {
    pub state: State,
    pub word: Vec<Vec<u64>>,
    pub hypothesis: tree::Observation,
    pub observed: tree::Observation,
}
#[derive(Default, Debug)]
pub struct Learned {
    pub states: Vec<State>,
    pub transitions: Vec<Row>,
    pub replayed_counterexamples: Vec<Replay>,
    pub membership_queries: usize,
    pub equivalence_queries: usize,
}

pub struct Alphabet<'a> {
    pub names: &'a [String],
    pub axes: &'a [(Width, Domain)],
}

/// Refine against the SAT oracle; accept a distinguishing word only after
/// concrete replay from the declared reset state.
pub fn learn(
    basis: Basis,
    alphabet: Alphabet<'_>,
    mut oracle_for: impl FnMut(State) -> Result<Oracle, String>,
    mut step: impl FnMut(State, &[u64]) -> Result<tree::Observation, String>,
) -> Result<Learned, String> {
    if alphabet.names.len() != alphabet.axes.len() {
        return Err("one name per input axis required".into());
    }
    let mut out = Learned::default();
    let mut budget = HistoryBudget::new();
    let mut access = BTreeMap::from([(basis.initial, None::<usize>)]);
    let mut queue = VecDeque::from([basis.initial]);
    let widths: Vec<_> = alphabet.axes.iter().map(|(w, _)| *w).collect();
    while let Some(state) = queue.pop_front() {
        let mut oracle = oracle_for(state)?;
        let mut rows: Vec<Sample> = Vec::new();
        let default = Label {
            next: state.cells().to_vec(),
            observed: vec![0; basis.observations],
            calls: vec![],
        };
        loop {
            let h = fit(
                &rows.iter().collect::<Vec<_>>(),
                oracle.hints(),
                &widths,
                &default,
            )?;
            out.equivalence_queries += 1;
            let Some((letter, expected)) = oracle.distinguish(&h)? else {
                emit(
                    &h,
                    state,
                    &alphabet,
                    &mut vec![],
                    &mut out.transitions,
                    &mut budget,
                )?;
                break;
            };
            if letter.len() != alphabet.axes.len()
                || !alphabet
                    .axes
                    .iter()
                    .zip(&letter)
                    .all(|((_, d), &n)| d.contains(n))
            {
                return Err("SAT model outside declared domain".into());
            }
            let mut actual = basis.initial;
            let prefix =
                access[&state].map_or(&[][..], |i| out.replayed_counterexamples[i].word.as_slice());
            budget.replay(prefix.len(), 1 + letter.len())?;
            for l in prefix {
                actual = step(actual, l)?.next;
                out.membership_queries += 1;
            }
            let observed = step(actual, &letter)?;
            out.membership_queries += 1;
            let predicted = h.get(&letter, &widths);
            if actual != state
                || observed != observation(state, &expected)
                || &expected == predicted
            {
                return Err("symbolic counterexample did not replay from initial".into());
            }
            budget.charge(4 * (observed.emits.len() + predicted.calls.len()))?;
            let mut word = Vec::with_capacity(prefix.len() + 1);
            word.extend_from_slice(prefix);
            word.push(letter.clone());
            if access.len() >= basis.max_states && !access.contains_key(&observed.next) {
                return Err(format!(
                    "reachable state cap exceeded (max_states={})",
                    basis.max_states
                ));
            }
            access.entry(observed.next).or_insert_with(|| {
                queue.push_back(observed.next);
                Some(out.replayed_counterexamples.len())
            });
            out.replayed_counterexamples.push(Replay {
                state,
                word,
                hypothesis: observation(state, predicted),
                observed,
            });
            rows.push((letter, expected));
            // A byte copied into a counter or return register can distinguish
            // every letter. Permit that many refinements on a single byte axis.
            if rows.len() > basis.max_refinements {
                return Err("incomplete equivalence: guard refinement budget exceeded".into());
            }
        }
        out.states.push(state);
    }
    Ok(out)
}
