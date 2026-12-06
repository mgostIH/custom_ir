//! Observation tree with a basis of reachable, externally visible state labels.
//! Each state's experiment is one input letter; distinct output labels separate
//! its input partitions. Longer access words establish that a state belongs in
//! the basis. Non-state memory is reset by contract, so row equivalence implies
//! equivalence of arbitrary words by induction. Not a whole-program claim.
use ir_core::ast::{Binding, Bits, Block, Function, Inst, Op, Operand, Term, ValueId, Width};
use serde::Serialize;
use std::collections::{BTreeMap, VecDeque};

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
pub(super) struct Observation {
    pub next: u64,
    pub emits: Vec<String>,
}
#[derive(Serialize)]
pub(super) struct Transition {
    pub state: u64,
    pub guard: BTreeMap<String, Vec<u64>>,
    pub output: Observation,
}
#[derive(Serialize)]
pub(super) struct ResultTree {
    pub states: Vec<u64>,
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
        state: u64,
        axes: &[(String, Vec<u64>)],
        guard: &mut BTreeMap<String, Vec<u64>>,
        rows: &mut Vec<Transition>,
    ) {
        match self {
            Self::Leaf(o) => rows.push(Transition {
                state,
                guard: guard.clone(),
                output: o.clone(),
            }),
            Self::Split(j, m, default) => {
                let (name, domain) = &axes[*j];
                for (&k, node) in m {
                    guard.insert(name.clone(), vec![k]);
                    node.emit(state, axes, guard, rows);
                }
                let others: Vec<_> = domain
                    .iter()
                    .filter(|v| !m.contains_key(v))
                    .copied()
                    .collect();
                if !others.is_empty() {
                    guard.insert(name.clone(), others);
                    rows.push(Transition {
                        state,
                        guard: guard.clone(),
                        output: default.clone(),
                    });
                }
                guard.remove(name);
            }
        }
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

pub(super) fn learn(
    initial: u64,
    axes: &[(String, Vec<u64>)],
    mut step: impl FnMut(u64, &[u64]) -> Result<Observation, String>,
) -> Result<ResultTree, String> {
    let mut letters = vec![vec![]];
    for (_, values) in axes {
        if values.is_empty() || letters.len().saturating_mul(values.len()) > 1024 {
            return Err("empty alphabet or alphabet exceeds 1024 letters".into());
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
    let mut access = BTreeMap::from([(initial, Vec::new())]);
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
            let Some(ce) = ir_sat::equiv::equivalence(&reference, &hypothesis)? else {
                tree.emit(state, axes, &mut BTreeMap::new(), &mut result.transitions);
                break;
            };
            let letter = ce.inputs[0].low_u64() as usize;
            let expected = experiments.get(letter).ok_or("SAT returned padding")?;
            let mut word = access[&state].clone();
            word.push(letter);
            let mut actual = initial;
            for &l in &word[..word.len() - 1] {
                actual = step(actual, &letters[l])?.next;
                result.membership_queries += 1;
            }
            let o = step(actual, &letters[letter])?;
            result.membership_queries += 1;
            if actual != state || &o != expected || &o == tree.get(&letters[letter]) {
                return Err("equivalence counterexample did not replay".into());
            }
            if !access.contains_key(&o.next) && access.len() >= 64 {
                return Err("reachable state budget (64) exceeded".into());
            }
            access.entry(o.next).or_insert_with(|| {
                pending.push_back(o.next);
                word.clone()
            });
            result.replayed_counterexamples.push(word);
            rows.push((letter, o));
        }
    }
    Ok(result)
}
