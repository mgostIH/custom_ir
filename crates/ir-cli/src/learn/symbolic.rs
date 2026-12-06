//! Counterexample-guided guard synthesis. Training rows are concrete access-word
//! replays, not the reference relation. Only an UNSAT IR miter closes a state.
use super::*;
use ir_sat::machine::{Comparison, Hypothesis, Label, Oracle, Predicate, Tick};
use std::collections::VecDeque;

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
fn observation(label: &Label) -> tree::Observation {
    tree::Observation {
        next: label.next,
        emits: label
            .calls
            .iter()
            .map(|pc| format!("call {pc:#x}"))
            .collect(),
    }
}
#[derive(Clone, Serialize)]
struct Guard<'a> {
    input: &'a str,
    operator: &'static str,
    value: u64,
    signed: bool,
}
#[derive(Serialize)]
struct Row<'a> {
    state: u64,
    guard: Vec<Guard<'a>>,
    output: tree::Observation,
}
fn emit<'a>(
    h: &Hypothesis,
    state: u64,
    m: &'a Machine<'_>,
    path: &mut Vec<Guard<'a>>,
    rows: &mut Vec<Row<'a>>,
) {
    match h {
        Hypothesis::Leaf(label) => rows.push(Row {
            state,
            guard: path.clone(),
            output: observation(label),
        }),
        Hypothesis::Split(p, kids) => {
            for (side, kid) in kids.iter().enumerate() {
                let (operator, value) = match (p.comparison, side) {
                    (Comparison::Eq, _) if m.axes[p.axis].0 == Width::B1 => (
                        "==",
                        if side == 1 {
                            p.constant
                        } else {
                            1 - p.constant
                        },
                    ),
                    (Comparison::Eq, 1) => ("==", p.constant),
                    (Comparison::Eq, _) => ("!=", p.constant),
                    (_, 1) => ("<", p.constant),
                    _ => (">=", p.constant),
                };
                path.push(Guard {
                    input: &m.names[p.axis],
                    operator,
                    value,
                    signed: p.comparison == Comparison::SignedLess,
                });
                emit(kid, state, m, path, rows);
                path.pop();
            }
        }
    }
}
#[derive(Serialize)]
struct Replay {
    state: u64,
    word: Vec<Vec<u64>>,
    hypothesis: tree::Observation,
    observed: tree::Observation,
}
#[derive(Default, Serialize)]
struct Learned<'a> {
    states: Vec<u64>,
    transitions: Vec<Row<'a>>,
    replayed_counterexamples: Vec<Replay>,
    membership_queries: usize,
    equivalence_queries: usize,
}

fn learn<'a>(m: &'a Machine<'_>) -> Result<Learned<'a>, String> {
    let c = m.contract;
    let mut out = Learned::default();
    let mut access = BTreeMap::from([(c.initial, Vec::<Vec<u64>>::new())]);
    let mut queue = VecDeque::from([c.initial]);
    let widths: Vec<_> = m.axes.iter().map(|(w, _)| *w).collect();
    let cells: Vec<_> = c.inputs.iter().map(|i| i.address).collect();
    let memory: Vec<_> = c
        .memory
        .iter()
        .map(|r| (r.address, Width::new(r.width).expect("validated"), r.value))
        .collect();
    let abstract_calls = m
        .mode
        .iter()
        .filter_map(|(&pc, k)| (!matches!(k, Helper::Execute)).then_some(pc))
        .collect();
    while let Some(state) = queue.pop_front() {
        let entry = *usize::try_from(state)
            .ok()
            .and_then(|i| m.program.handlers.get(i))
            .ok_or_else(|| format!("open state {state}: outside declared table"))?;
        let mut oracle = Oracle::encode(&Tick {
            entry,
            bodies: &m.program.bodies,
            abstract_calls: &abstract_calls,
            results: &m.predicates,
            link: RegId(m.link),
            result: RegId(m.result),
            registers: &m.registers,
            state: (
                c.state.address,
                Width::new(c.state.width).expect("validated"),
            ),
            initial_state: state,
            endian: if c.big_endian {
                Endian::Big
            } else {
                Endian::Little
            },
            memory: &memory,
            cells: &cells,
            axes: &m.axes,
            immutable: &m.program.immutable,
        })
        .map_err(|e| format!("state {state} handler {entry:#x}: {e}"))?;
        let mut rows: Vec<Sample> = Vec::new();
        let default = Label {
            next: state,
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
                emit(&h, state, m, &mut vec![], &mut out.transitions);
                break;
            };
            if letter.len() != m.axes.len()
                || !m.axes.iter().zip(&letter).all(|((_, d), &n)| d.contains(n))
            {
                return Err("SAT model outside declared domain".into());
            }
            let mut actual = c.initial;
            let mut word = access[&state].clone();
            for l in &word {
                actual = m.step(actual, l)?.next;
                out.membership_queries += 1;
            }
            let observed = m.step(actual, &letter)?;
            out.membership_queries += 1;
            let predicted = h.get(&letter, &widths);
            if actual != state || observed != observation(&expected) || &expected == predicted {
                return Err("symbolic counterexample did not replay from initial".into());
            }
            word.push(letter.clone());
            if !access.contains_key(&observed.next) && access.len() >= 64 {
                return Err("reachable state budget exceeded".into());
            }
            access.entry(observed.next).or_insert_with(|| {
                queue.push_back(observed.next);
                word.clone()
            });
            out.replayed_counterexamples.push(Replay {
                state,
                word,
                hypothesis: observation(predicted),
                observed,
            });
            rows.push((letter, expected));
            if rows.len() > 64 {
                return Err("incomplete equivalence: guard refinement budget exceeded".into());
            }
        }
        out.states.push(state);
    }
    Ok(out)
}
pub(super) fn run(
    m: &Machine<'_>,
    helpers: BTreeMap<String, &str>,
    format: &str,
    out: &mut impl Write,
) -> Result<(), String> {
    let tree = learn(m)?;
    let scope = "PROVED for lifted handler IR under the declared reset machine: only state persists; unspecified RAM/registers reset to zero, admitted ROM bytes are immutable. Abstract helpers return normally, emit ordered call tags, preserve other memory/registers, and return a per-target per-tick Boolean. This is not equivalence to unrestricted firmware.";
    match format {
        "json" => {
            serde_json::to_writer_pretty(&mut *out, &json!({
                "format": "custom-ir-machine-v2", "scope": scope, "equivalence": "unsat-lifted-ir",
                "contract": m.contract, "axis_order": m.names, "helpers": helpers, "machine": tree
            })).map_err(|e| e.to_string())?;
            writeln!(out)
        }
        "text" => {
            writeln!(out, "{scope}\n{} membership queries; {} SAT equivalence queries; {} replayed counterexamples",
                tree.membership_queries, tree.equivalence_queries, tree.replayed_counterexamples.len()).map_err(|e|e.to_string())?;
            for (pc, kind) in helpers {
                writeln!(out, "helper {pc}: {kind}").map_err(|e|e.to_string())?;
            }
            for row in tree.transitions {
                let guard = if row.guard.is_empty() { "true".into() } else {
                    row.guard.iter().map(|g| format!("{} {} {}{}", g.input, g.operator, g.value,
                        if g.signed { " (signed)" } else { "" })).collect::<Vec<_>>().join(" && ")
                };
                writeln!(out, "{} -- {guard} --> {}; emits: {}", row.state, row.output.next,
                    row.output.emits.join(", ")).map_err(|e| e.to_string())?;
            }
            Ok(())
        }
        _ => return Err("expected --format text or json".into()),
    }.map_err(|e: std::io::Error| e.to_string())
}
