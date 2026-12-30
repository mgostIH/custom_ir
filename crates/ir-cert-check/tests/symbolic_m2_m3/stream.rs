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

#[test]
fn stutter_coalesces_only_same_phase_variable_slots() {
    let mut both = streams(Progress::Matched);
    let zero = both.derivations[0].phases[0].stream.expect("point").cursor;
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
    both.product = Some(ProductGraph {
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
    });
    verify_v3(&both).expect("both projections moved across the whole segment");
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
