//! Observation tree with a basis of reachable, externally visible state labels.
//! Each state's experiment is one input letter; distinct output labels separate
//! its input partitions. Longer access words establish that a state belongs in
//! the basis. Non-state memory is reset by contract, so row equivalence implies
//! equivalence of arbitrary words by induction. Not a whole-program claim.
use super::{Basis, HistoryBudget, State};
use ir_core::ast::{Binding, Bits, Block, Function, Inst, Op, Operand, Term, ValueId, Width};

use std::collections::{BTreeMap, VecDeque};

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Observation {
    pub next: State,
    pub emits: Vec<String>,
    pub observed: Vec<u64>,
}

impl std::fmt::Display for Observation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}; emits: {}", self.next, self.emits.join(", "))?;
        if !self.observed.is_empty() {
            write!(f, "; observed: {:?}", self.observed)?;
        }
        Ok(())
    }
}
#[derive(Debug)]
pub struct Transition {
    pub state: State,
    pub guard: BTreeMap<String, Vec<u64>>,
    pub output: Observation,
}
#[derive(Debug)]
pub struct ResultTree {
    pub states: Vec<State>,
    pub transitions: Vec<Transition>,
    pub membership_queries: usize,
    pub equivalence_queries: usize,
    pub replayed_counterexamples: Vec<Vec<usize>>,
}

enum Tree {
    Leaf(Observation),
    Split(usize, BTreeMap<u64, Tree>, Observation),
}
impl Tree {
    fn fit(rows: &[(usize, Observation)], letters: &[Vec<u64>], fallback: Observation) -> Self {
        let Some((_, first)) = rows.first() else {
            return Self::Leaf(fallback);
        };
        if rows.iter().all(|(_, obs)| obs == first) {
            return Self::Leaf(first.clone());
        }
        let axis = (0..letters[0].len())
            .filter(|&j| {
                rows.iter()
                    .any(|(i, _)| letters[*i][j] != letters[rows[0].0][j])
            })
            .min_by_key(|&j| {
                let mut collisions = BTreeMap::<_, std::collections::BTreeSet<_>>::new();
                for (i, o) in rows {
                    collisions.entry(letters[*i][j]).or_default().insert(o);
                }
                collisions.values().map(|s| s.len() - 1).sum::<usize>()
            })
            .expect("distinct observations require distinct letters");
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for (i, o) in rows {
            groups
                .entry(letters[*i][axis])
                .or_default()
                .push((*i, o.clone()));
        }
        Self::Split(
            axis,
            groups
                .into_iter()
                .map(|(k, rs)| (k, Self::fit(&rs, letters, first.clone())))
                .collect(),
            first.clone(),
        )
    }
    fn get(&self, letter: &[u64]) -> &Observation {
        match self {
            Self::Leaf(o) => o,
            Self::Split(j, m, d) => m.get(&letter[*j]).map_or(d, |n| n.get(letter)),
        }
    }
    fn emit(
        &self,
        state: State,
        axes: &[(String, Vec<u64>)],
        guard: &mut BTreeMap<String, Vec<u64>>,
        rows: &mut Vec<Transition>,
        budget: &mut HistoryBudget,
    ) -> Result<(), String> {
        let cost = |guard: &BTreeMap<String, Vec<u64>>, o: &Observation| {
            32 + 4 * o.emits.len() + guard.iter().map(|(k, v)| k.len() + v.len()).sum::<usize>()
        };
        match self {
            Self::Leaf(o) => {
                budget.charge(cost(guard, o))?;
                rows.push(Transition {
                    state,
                    guard: guard.clone(),
                    output: o.clone(),
                });
            }
            Self::Split(j, m, default) => {
                let (name, domain) = &axes[*j];
                for (&k, node) in m {
                    guard.insert(name.clone(), vec![k]);
                    node.emit(state, axes, guard, rows, budget)?;
                }
                let others: Vec<_> = domain
                    .iter()
                    .filter(|v| !m.contains_key(v))
                    .copied()
                    .collect();
                if !others.is_empty() {
                    guard.insert(name.clone(), others);
                    budget.charge(cost(guard, default))?;
                    rows.push(Transition {
                        state,
                        guard: guard.clone(),
                        output: default.clone(),
                    });
                }
                guard.remove(name);
            }
        }
        Ok(())
    }
}

/// Encode a bounded output function as a mux tree on symbolic letter bits.
/// Both sides use the same padding, which cannot become a counterexample.
fn lut(entries: &[u64], width: Width) -> Function {
    let bind = |id, w| Binding {
        id: ValueId(id),
        width: w,
    };
    let mut row: Vec<_> = entries
        .iter()
        .map(|&v| Operand::Imm(Bits::from_u64(Width::B32, v)))
        .collect();
    row.resize(
        row.len().next_power_of_two().max(2),
        Operand::Imm(Bits::from_u64(Width::B32, u32::MAX.into())),
    );
    let mut ops = Vec::new();
    let mut next = 1;
    for i in 0..width.bits() {
        let bit = bind(next, Width::B1);
        next += 1;
        ops.push(Inst {
            op: Op::Extract {
                lo: i,
                width: Width::B1,
            },
            args: vec![Operand::Value(ValueId(0))],
            results: vec![bit],
        });
        let n = row.len() / 2;
        for k in 0..n {
            row[k] = if row[2 * k] == row[2 * k + 1] {
                row[2 * k].clone()
            } else {
                let value = bind(next, Width::B32);
                next += 1;
                ops.push(Inst {
                    op: Op::Select,
                    args: vec![
                        Operand::Value(bit.id),
                        row[2 * k + 1].clone(),
                        row[2 * k].clone(),
                    ],
                    results: vec![value],
                });
                Operand::Value(value.id)
            };
        }
        row.truncate(n);
    }
    Function {
        name: "transition".into(),
        params: vec![bind(0, width)],
        returns: vec![Width::B32],
        blocks: vec![Block {
            params: vec![],
            insts: ops,
            term: Term::Return(row),
        }],
    }
}

pub fn learn(
    basis: Basis,
    axes: &[(String, Vec<u64>)],
    mut step: impl FnMut(State, &[u64]) -> Result<Observation, String>,
) -> Result<ResultTree, String> {
    let initial = basis.initial;
    let mut letters = vec![vec![]];
    for (_, values) in axes {
        if values.is_empty() || letters.len().saturating_mul(values.len()) > 1024 {
            return Err("finite input combinations must total 1 to 1024 including abstract helper results; check the input domains".into());
        }
        letters = letters
            .into_iter()
            .flat_map(|x| {
                values.iter().map(move |v| {
                    let mut a = x.clone();
                    a.push(*v);
                    a
                })
            })
            .collect();
    }
    let width = Width::new(letters.len().next_power_of_two().max(2).ilog2() as u16)
        .expect("positive alphabet index width");
    let mut budget = HistoryBudget::new();
    let mut access = BTreeMap::from([(initial, None::<usize>)]);
    let mut pending = VecDeque::from([initial]);
    let mut result = ResultTree {
        states: vec![],
        transitions: vec![],
        membership_queries: 0,
        equivalence_queries: 0,
        replayed_counterexamples: vec![],
    };
    while let Some(state) = pending.pop_front() {
        result.states.push(state);
        let mut experiments = Vec::new();
        let mut symbols = BTreeMap::new();
        let default = Observation {
            next: state,
            emits: vec![],
            observed: vec![0; basis.observations],
        };
        symbols.insert(default.clone(), 0);
        for letter in &letters {
            let o = step(state, letter)?;
            result.membership_queries += 1;
            let id = symbols.len() as u64;
            symbols.entry(o.clone()).or_insert(id);
            experiments.push(o);
        }
        let reference = lut(
            &experiments.iter().map(|o| symbols[o]).collect::<Vec<_>>(),
            width,
        );
        let mut rows = Vec::new();
        loop {
            let tree = Tree::fit(&rows, &letters, default.clone());
            let hypothesis = lut(
                &letters
                    .iter()
                    .map(|l| symbols[tree.get(l)])
                    .collect::<Vec<_>>(),
                width,
            );
            result.equivalence_queries += 1;
            let Some(ce) = crate::equiv::equivalence(&reference, &hypothesis)? else {
                tree.emit(
                    state,
                    axes,
                    &mut BTreeMap::new(),
                    &mut result.transitions,
                    &mut budget,
                )?;
                break;
            };
            let letter = ce.inputs[0].low_u64() as usize;
            let expected = experiments.get(letter).ok_or("SAT returned padding")?;
            let prefix =
                access[&state].map_or(&[][..], |i| result.replayed_counterexamples[i].as_slice());
            budget.replay(prefix.len(), 1)?;
            let mut actual = initial;
            for &l in prefix {
                actual = step(actual, &letters[l])?.next;
                result.membership_queries += 1;
            }
            let o = step(actual, &letters[letter])?;
            result.membership_queries += 1;
            if actual != state || &o != expected || &o == tree.get(&letters[letter]) {
                return Err("equivalence counterexample did not replay".into());
            }
            if access.len() >= basis.max_states && !access.contains_key(&o.next) {
                return Err(format!(
                    "reachable state cap exceeded (max_states={})",
                    basis.max_states
                ));
            }
            let mut word = Vec::with_capacity(prefix.len() + 1);
            word.extend_from_slice(prefix);
            word.push(letter);
            access.entry(o.next).or_insert_with(|| {
                pending.push_back(o.next);
                Some(result.replayed_counterexamples.len())
            });
            result.replayed_counterexamples.push(word);
            rows.push((letter, o));
        }
    }
    Ok(result)
}
