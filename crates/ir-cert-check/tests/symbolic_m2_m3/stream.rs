use super::*;

fn streams(progress: Progress) -> Packet {
    let mut a = raw();
    let (_, ram) = variable(&mut a, map(8), Ownership::ImmutableFormal);
    let (_, initial) = var(&mut a, 8, Ownership::ImmutableFormal);
    let (state, x) = local(&mut a, bv(8));
    let (byte, y) = local(&mut a, bv(8));
    let base = bits(&mut a, 64, u64::MAX.into());
    let length = bits(&mut a, 65, 1);
    let zero = bits(&mut a, 65, 0);
    let (idle, stutter) = build(&mut a, |b| {
        b.stream(ram, base, length, zero, 0).expect("stutter")
    });
    let (consume, bound) = build(&mut a, |b| {
        b.stream(ram, base, length, zero, 1).expect("consume")
    });
    let actual = consume[1];
    let entry = Environment {
        memory: vec![ram],
        regs: vec![actual],
        ssa: vec![(0, actual)],
        ..Default::default()
    };
    for i in [3, 9] {
        two(&mut a, entry.clone(), entry.clone(), zero);
        let p = a.problem.subjects.last_mut().expect("subject");
        p.original.parameters.push(bind(0, 8));
        p.original.image = Some(Image {
            base: 0,
            bytes: vec![i],
        });
        p.progress = progress;
        if progress == Progress::Matched {
            let trace = a.inductions.last_mut().expect("trace");
            for phase in &mut trace.phases {
                phase.rank = None;
            }
            let Conclusion::Next { descent, .. } = &mut trace.phases[0].outgoing[0].conclusion
            else {
                panic!("next")
            };
            *descent = None;
        }
    }
    a.problem.goal = Goal::Simulation { left: 0, right: 1 };
    let mut t = packet(a, &[11, 22]);
    for i in [0, 1] {
        t.machines[i].ram = Some(Ram {
            slices: vec![Slice {
                base,
                length,
                read: true,
                write: false,
            }],
            post: None,
        });
        t.contracts[i].stream = Some(StreamMonitor {
            entry_snapshot: ram,
            base,
            length,
            initial,
            state,
            byte,
            step: y,
            observe: x,
            result: 0,
        });
        let phases = &mut t.derivations[i].phases;
        for q in &mut *phases {
            q.stream = Some(StreamPoint {
                cursor: zero,
                state: initial,
            });
        }
        phases[0].arms[0].stream = Some(StreamAdvance {
            consume: vec![],
            cursor: idle[0],
            bounds: fact(stutter),
            finish: None,
        });
        phases[1].arms[0].stream = Some(StreamAdvance {
            consume: vec![Consume {
                actual: V(0),
                snapshot_byte: actual,
                equal: Evidence::Direct,
                next: actual,
            }],
            cursor: consume[0],
            bounds: fact(bound),
            finish: Some(Finish {
                absorbing: None,
                consumed: Some(Evidence::Direct),
                observe: actual,
                result: Evidence::Direct,
            }),
        });
    }
    t
}

#[test]
fn shared_reference_consumes_symbolic_entry_at_last_address() {
    let t = streams(Progress::Ranked);
    assert_eq!(
        verify_v3(&t)
            .expect("separate images at same VA")
            .progress(),
        Some(Progress::Ranked)
    );
    let s = t.contracts[0].stream.as_ref().expect("stream");
    bad(&t, |m| m.image_namespaces[1] = 11);
    bad(&t, |m| m.derivations[0].phases[0].arms[0].stream = None);
    bad(&t, |m| {
        m.derivations[0].phases[1]
            .stream
            .as_mut()
            .expect("point")
            .cursor = s.length
    });
    bad(&t, |m| {
        m.derivations[0].phases[1]
            .stream
            .as_mut()
            .expect("point")
            .state = m.theorem.problem.subjects[0].entry.regs[0]
    });
    bad(&t, |m| {
        m.derivations[0].phases[1].arms[0]
            .stream
            .as_mut()
            .expect("monitor")
            .consume[0]
            .snapshot_byte = s.initial
    });
    bad(&t, |m| {
        m.derivations[0].phases[1].arms[0]
            .stream
            .as_mut()
            .expect("monitor")
            .consume[0]
            .next = s.initial
    });
    bad(&t, |m| {
        m.derivations[0].phases[1].arms[0]
            .stream
            .as_mut()
            .expect("monitor")
            .finish = None
    });
    bad(&t, |m| {
        // Both independently type-check, but the transducers differ.
        let old = m.contracts[1].stream.as_ref().expect("stream").observe;
        m.contracts[1].stream.as_mut().expect("stream").step = old;
        let point = m.theorem.problem.subjects[1].entry.regs[0];
        m.contracts[1].stream.as_mut().expect("stream").initial = point;
        for q in &mut m.derivations[1].phases {
            q.stream.as_mut().expect("point").state = point;
        }
    });
}

#[test]
fn absorbing_finish_requires_a_fresh_arbitrary_byte() {
    let mut t = streams(Progress::Ranked);
    let mut a = t.theorem;
    a.problem.subjects.pop();
    a.inductions.pop();
    a.problem.goal = Goal::Procedure(0);
    let witness = fresh(&mut a, bv(8));
    let mut subject = packet(a, &[11]);
    subject.machines[0] = t.machines.remove(0);
    subject.contracts[0] = t.contracts.remove(0);
    subject.derivations[0] = t.derivations.remove(0);
    let monitor = subject.contracts[0].stream.as_mut().expect("monitor");
    let initial = subject.theorem.problem.subjects[0].entry.regs[0];
    monitor.initial = initial;
    monitor.step = monitor.observe;
    let phases = &mut subject.derivations[0].phases;
    for q in &mut *phases {
        q.stream.as_mut().expect("point").state = initial;
    }
    let mut done = phases[0].arms[0].stream.clone().expect("stutter");
    done.finish = Some(Finish {
        absorbing: Some(Absorbing {
            byte: witness,
            next: initial,
            fixed: Evidence::Direct,
        }),
        consumed: None,
        observe: initial,
        result: Evidence::Direct,
    });
    phases[1].arms[0].stream = Some(done);
    verify_v3(&subject).expect("absorbing finish without consumption");
    bad(&subject, |m| {
        m.derivations[0].phases[1].arms[0]
            .stream
            .as_mut()
            .expect("proof")
            .finish
            .as_mut()
            .expect("finish")
            .absorbing
            .as_mut()
            .expect("absorbing")
            .byte = initial
    });
}

#[test]
fn widened_cursor_cannot_wrap_to_a_short_length() {
    let mut a = raw();
    let ram = array(&mut a, 8, 0);
    let zero = bits(&mut a, 64, 0);
    let max = bits(&mut a, 64, u64::MAX.into());
    let (results, safe) = build(&mut a, |b| {
        b.stream(ram, zero, zero, max, 1).expect("widened bound")
    });
    let wrapped = expr(&mut a, Sort::Bool, Op::Eq, &[results[0], zero]);
    let mut p = procedure(
        vec![block(vec![], Terminator::Return(vec![]))],
        Default::default(),
    );
    p.domain = Some(wrapped);
    add(
        &mut a,
        p,
        vec![phase(0, Default::default(), zero, &[], vec![exit(0)])],
    );
    let t = packet(a, &[0]);
    verify_v3(&t).expect("physical conversion alone wraps");
    bad(&t, |m| m.theorem.problem.subjects[0].domain = Some(safe));
}

fn node(
    left: Option<u32>,
    right: Option<u32>,
    cut: bool,
    movement: u16,
    rank: ExprId,
    edge: ProductEdge,
) -> ProductNode {
    ProductNode {
        left,
        right,
        cut,
        movement,
        rank: vec![Unsigned {
            value: rank,
            nonnegative: vec![],
        }],
        edges: vec![edge],
    }
}
fn edge(target: u32, rank: ExprId, strict: bool) -> ProductEdge {
    ProductEdge {
        target,
        rank: vec![rank],
        descent: strict.then_some(Evidence::Direct),
    }
}
fn terminal() -> ProductNode {
    ProductNode {
        left: None,
        right: None,
        cut: false,
        movement: 0,
        rank: vec![],
        edges: vec![],
    }
}

#[test]
fn product_bitset_and_unilateral_progress_are_not_totality() {
    let mut t = streams(Progress::Matched);
    let one = t.contracts[0].stream.as_ref().expect("stream").length;
    let zero = t.derivations[0].phases[0].stream.expect("point").cursor;
    t.product = Some(ProductGraph {
        nodes: vec![
            node(Some(0), Some(0), true, 1, one, edge(1, zero, true)),
            node(Some(1), Some(0), true, 3, zero, edge(2, zero, false)),
            node(
                None,
                Some(1),
                true,
                2,
                zero,
                ProductEdge {
                    target: 3,
                    rank: vec![],
                    descent: None,
                },
            ),
            terminal(),
        ],
    });
    assert_eq!(
        verify_v3(&t).expect("matched scheduling").progress(),
        Some(Progress::Matched)
    );
    bad(&t, |m| {
        m.product.as_mut().expect("graph").nodes[0].edges[0].descent = None
    });
    bad(&t, |m| {
        m.product.as_mut().expect("graph").nodes[0].movement = 3
    });
    bad(&t, |m| {
        m.product.as_mut().expect("graph").nodes[0].movement = 0
    });
    bad(&t, |m| {
        m.product.as_mut().expect("graph").nodes[1].edges.clear()
    });
    bad(&t, |m| {
        m.product.as_mut().expect("graph").nodes[1].edges[0].target = 1
    });
    bad(&t, |m| {
        let ranked = streams(Progress::Ranked);
        m.theorem = ranked.theorem;
    });
}

fn alternating(zero: ExprId) -> ProductGraph {
    ProductGraph {
        nodes: vec![
            node(Some(0), Some(0), true, 1, zero, edge(1, zero, false)),
            node(Some(1), Some(0), false, 2, zero, edge(2, zero, false)),
            node(
                Some(1),
                Some(1),
                true,
                3,
                zero,
                ProductEdge {
                    target: 3,
                    rank: vec![],
                    descent: None,
                },
            ),
            terminal(),
        ],
    }
}

#[test]
fn product_charges_each_immutable_projection_and_stutter_slot() {
    let extra_work = |n| {
        let mut t = streams(Progress::Matched);
        let zero = t.derivations[0].phases[0].stream.expect("point").cursor;
        for i in [0, 1] {
            t.theorem.problem.subjects[i].entry.ghosts.resize(n, zero);
            for phase in &mut t.theorem.inductions[i].phases {
                phase.entry_env.ghosts.resize(n, zero);
            }
        }
        let plain = verify_v3(&t).expect("projections").budget().work();
        t.product = Some(alternating(zero));
        verify_v3(&t).expect("product").budget().work() - plain
    };
    // Three active pairs, with one stuttering projection on each of two edges.
    assert!(extra_work(64) >= extra_work(0) + 64 * (6 + 2));
}

#[test]
fn finite_and_stream_products_cannot_combine_contradictory_local_facts() {
    for stream in [false, true] {
        let mut t = streams(Progress::Matched);
        let a = &mut t.theorem;
        let zero = bits(a, 8, 0);
        let one = bits(a, 8, 1);
        let (d, x) = local(a, bv(8));
        let (e, y) = local(a, bv(8));
        for (i, id, var, value) in [(0, d, x, zero), (1, e, y, one)] {
            let inv = expr(a, Sort::Bool, Op::Eq, &[var, value]);
            let image = expr(a, Sort::Bool, Op::Eq, &[value, value]);
            let evidence = Evidence::Core(proof(a, value, value, Rule::Refl));
            let p = &mut a.problem.subjects[i];
            let spec = t.contracts[i].stream.as_mut().expect("stream");
            let phases = &mut a.inductions[i].phases;
            if stream {
                spec.initial = zero;
                let points = &mut t.derivations[i].phases;
                points[0].stream.as_mut().expect("entry").state = zero;
                // The left parameter is visible only through the stream.
                points[1].stream.as_mut().expect("next").state = if i == 0 { x } else { zero };
            } else {
                t.machines[i].ram = None;
                p.entry.memory.clear();
                let initial = p.entry.regs[0];
                p.entry.monitor = Some(Point {
                    cursor: 0,
                    state: initial,
                });
                p.reference = Some(Reference {
                    base: 0,
                    length: 0,
                    initial,
                    state: spec.state,
                    byte: spec.byte,
                    step: spec.step,
                    observe: spec.observe,
                    result: 0,
                });
                phases[1].outgoing[0] = exit(1);
            }
            p.entry.ghosts = vec![zero, one];
            phases[0].entry_env.clone_from(&p.entry);
            phases[1].entry_env.clone_from(&p.entry);
            if !stream || i == 1 {
                phases[1].entry_env.ghosts[i] = var;
            }
            phases[1].invariant = Some(inv);
            phases[0].outgoing[0].conclusion = Conclusion::Next {
                phase: 1,
                bindings: vec![(id, value)],
                invariant: Some((image, evidence)),
                descent: None,
            };
        }
        if !stream {
            t.contracts.clear();
            t.derivations.clear();
        }
        let mut graph = alternating(zero);
        graph.nodes[1].rank[0].value = x;
        graph.nodes[1].edges[0].rank[0] = x;
        graph.nodes[2].rank[0].value = x;
        t.product = Some(graph);
        verify_v3(&t).expect("independent phase parameters including the stuttering state");

        let a = &mut t.theorem;
        let left = a.inductions[0].phases[1].invariant.expect("left");
        let right = expr(a, Sort::Bool, Op::Eq, &[x, one]);
        let phases = &mut a.inductions[1].phases;
        phases[1].entry_env.ghosts[1] = x;
        phases[1].invariant = Some(right);
        let Conclusion::Next { bindings, .. } = &mut phases[0].outgoing[0].conclusion else {
            panic!("next")
        };
        bindings[0].0 = d;
        // A genuine refutation of x=0, x=1, !(1<=0) cannot justify the
        // underflow: the two x's belong to independent subjects.
        let diff = expr(a, bv(8), Op::Sub, &[zero, one]);
        let term = expr(a, Sort::Bool, Op::Ule, &[one, zero]);
        let neg = expr(a, Sort::Bool, Op::Not, &[term]);
        let formula = expr(a, Sort::Bool, Op::And, &[left, right, neg]);
        use ir_cert_check::exchange::{Algebraic, Contradiction, RowOrigin};
        use ir_cert_check::gf2::{Gf2Row, Gf2Rule, Gf2System};
        let row = |expr, rhs| Gf2Row {
            origin: RowOrigin::Input { expr, bit: 0 },
            rule: Gf2Rule::PositiveWordEquality,
            coefficients: vec![1],
            rhs,
        };
        let evidence = Evidence::Core(ProofId(a.proofs.len() as u32));
        a.proofs.push(ProofNode {
            conclusion: Judgment::Refutation { formula },
            rule: Rule::Algebraic(Algebraic {
                exchanges: vec![],
                contradiction: Contradiction::Gf2 {
                    system: Gf2System {
                        round: 1,
                        columns: vec![Bit { expr: x, bit: 0 }],
                        rows: vec![row(left, false), row(right, true)],
                    },
                    lambda: vec![3],
                },
            }),
        });
        let nodes = &mut t.product.as_mut().expect("product").nodes;
        nodes[1].rank[0].value = zero;
        nodes[1].edges[0].rank[0] = diff;
        nodes[2].rank[0] = Unsigned {
            value: diff,
            nonnegative: vec![Fact { term, evidence }],
        };
        assert_eq!(
            verify_v3(&t).expect_err("shared parameter").reason,
            "shared phase-local declaration"
        );
        if !stream {
            // Without a derivation table, the left invariant must not
            // smuggle a free parameter through an extra edge binding.
            t.theorem.inductions[0].phases[1].entry_env.ghosts[0] = zero;
            assert_eq!(
                verify_v3(&t).expect_err("foreign invariant").reason,
                "declaration outside lexical scope"
            );
        }
    }
}

#[test]
fn stutter_coalesces_only_same_phase_variable_slots() {
    let mut both = streams(Progress::Matched);
    let initial = both.contracts[0].stream.as_ref().expect("stream").initial;
    let actual = both.theorem.problem.subjects[0].entry.regs[0];
    let (d, x) = local(&mut both.theorem, bv(8));
    let alias = expr(&mut both.theorem, bv(8), Op::Var(d), &[]);
    let ghosts = [initial, initial, initial, actual];
    for i in [0, 1] {
        both.theorem.problem.subjects[i].entry.ghosts.extend(ghosts);
        for phase in &mut both.theorem.inductions[i].phases {
            phase.entry_env.ghosts.extend(ghosts);
        }
    }
    let left = &mut both.theorem.inductions[0].phases;
    left[1].entry_env.ghosts[..3].copy_from_slice(&[x, x, alias]);
    let Conclusion::Next { bindings, .. } = &mut left[0].outgoing[0].conclusion else {
        panic!("next")
    };
    bindings.push((d, initial));
    let mut graph = alternating(initial);
    graph.nodes[2].cut = false;
    for node in &mut graph.nodes[..3] {
        let values = if node.left == Some(0) {
            [initial; 2]
        } else {
            [x, alias]
        };
        node.rank = values
            .map(|value| Unsigned {
                value,
                nonnegative: vec![],
            })
            .into();
    }
    graph.nodes[0].edges[0].rank = vec![initial; 2];
    graph.nodes[1].edges[0].rank = vec![alias, x];
    both.product = Some(graph);
    verify_v3(&both).expect("distinct variable nodes denote one unchanged in-flight value");
    let mut wrong_moving = both.clone();
    // The moving arm maps d to initial, not to an arbitrary Var(d).
    wrong_moving.product.as_mut().expect("graph").nodes[0].edges[0].rank[1] = alias;
    let err = verify_v3(&wrong_moving).expect_err("wrong moving binding must fail");
    assert!(
        err.to_string().contains("wrong parameter image"),
        "expected 'wrong parameter image', got: {err}"
    );
    bad(&both, |m| {
        // The right move cannot bind the left stuttering variable to a different value.
        let right = &mut m.theorem.inductions[1].phases;
        right[1].entry_env.ghosts[3] = alias;
        let Conclusion::Next { bindings, .. } = &mut right[0].outgoing[0].conclusion else {
            panic!("next")
        };
        bindings.push((d, actual));
    });
    bad(&both, |m| {
        m.theorem.problem.goal = Goal::Simulation { left: 0, right: 0 }
    });
}

#[test]
fn endless_matched_and_hidden_trap_do_not_close_a_symbolic_theorem() {
    let mut a = raw();
    let zero = bits(&mut a, 1, 0);
    let env = Environment::default();
    let mut looping = procedure(vec![block(vec![], jump(0))], env.clone());
    looping.progress = Progress::Matched;
    let mut q = phase(0, env.clone(), zero, &[], vec![next(0, 0)]);
    q.rank = None;
    if let Conclusion::Next { descent, .. } = &mut q.outgoing[0].conclusion {
        *descent = None;
    }
    add(&mut a, looping, vec![q]);
    a.inductions[0].cuts.push(0);
    let looping = packet(a, &[0]);
    assert!(verify_v3(&looping).is_err());
    let mut a = raw();
    let cond = bits(&mut a, 1, 0);
    two(&mut a, env.clone(), env, cond);
    let t = packet(a, &[0]);
    verify_v3(&t).expect("complete original");
    bad(&t, |m| {
        m.theorem.problem.subjects[0].original.blocks[1].term = Terminator::Trap(7)
    });
    bad(&t, |m| {
        m.theorem.problem.subjects[0].original.blocks[0].term = Terminator::Branch {
            condition: Imm(cond),
            yes: Edge {
                block: 1,
                args: vec![],
            },
            no: Edge {
                block: 1,
                args: vec![],
            },
        }
    });
}
