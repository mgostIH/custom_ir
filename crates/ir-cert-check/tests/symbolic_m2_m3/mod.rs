use super::*;
use ir_cert_check::call::{Application, Relation, ReturnProof, StackProof};
use ir_cert_check::monitor::{
    Absorbing, Consume, Finish, StreamAdvance, StreamMonitor, StreamPoint,
};
use theorem_v3::Artifact as Packet;

mod calls;
mod stream;

fn map(w: u16) -> Sort {
    Sort::Array {
        index: nz(64),
        value: nz(w),
    }
}
fn variable(a: &mut Artifact, sort: Sort, ownership: Ownership) -> (DeclId, ExprId) {
    let id = DeclId(a.problem.declarations.len() as u32);
    a.problem.declarations.push(Declaration {
        name: format!("d{}", id.0),
        sort,
        ownership,
    });
    (id, expr(a, sort, Op::Var(id), &[]))
}
fn local(a: &mut Artifact, sort: Sort) -> (DeclId, ExprId) {
    variable(a, sort, Ownership::Mutable)
}
fn fresh(a: &mut Artifact, sort: Sort) -> ExprId {
    variable(a, sort, Ownership::Auxiliary).1
}
fn yes(a: &mut Artifact) -> ExprId {
    expr(a, Sort::Bool, Op::Bool(true), &[])
}
fn fact(term: ExprId) -> Fact {
    Fact {
        term,
        evidence: Evidence::Direct,
    }
}
fn pred(scalar: ExprId) -> Predicate {
    Predicate {
        scalar,
        universal: vec![],
    }
}
fn entails(term: ExprId) -> Entailment {
    Entailment {
        scalar: fact(term),
        universal: vec![],
    }
}
fn array(a: &mut Artifact, w: u16, n: u128) -> ExprId {
    let byte = bits(a, w, n);
    expr(a, map(w), Op::ConstArray, &[byte])
}
fn build(a: &mut Artifact, f: impl FnOnce(Builder<'_>) -> Expansion) -> (Vec<ExprId>, ExprId) {
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    let dag = TypedDag::check(&a.problem.declarations, &a.problem.expressions, &mut budget)
        .expect("typed expansion");
    let expansion = f(Builder::for_dag(&dag, &mut budget));
    a.problem.expressions.extend(expansion.nodes);
    (expansion.results, expansion.safe.expect("obligation"))
}
fn packet(mut a: Artifact, namespaces: &[u32]) -> Packet {
    let aux = a
        .problem
        .declarations
        .iter()
        .position(|d| d.ownership == Ownership::Auxiliary)
        .unwrap_or(a.problem.declarations.len());
    let suffix = a
        .problem
        .expressions
        .iter()
        .position(|e| matches!(e.op, Op::Var(d) if d.0 as usize >= aux))
        .unwrap_or(a.problem.expressions.len());
    a.extension = a.problem.expressions.split_off(suffix);
    let declarations = a.problem.declarations.split_off(aux);
    let mut t = v3(a, namespaces);
    t.proof_declarations = declarations;
    t.contracts = vec![Contract::default(); namespaces.len()];
    t.derivations = t
        .theorem
        .inductions
        .iter()
        .map(|d| Derivation {
            inhabitation: None,
            phases: d
                .phases
                .iter()
                .map(|q| PhaseProof {
                    arms: vec![ArmProof::default(); q.outgoing.len()],
                    ..Default::default()
                })
                .collect(),
        })
        .collect();
    t
}
fn bad(t: &Packet, change: impl FnOnce(&mut Packet)) {
    let mut m = t.clone();
    change(&mut m);
    let bytes = symbolic::encode(&m).expect("encode semantic mutant");
    let err = theorem_v3::verify(&statement_v3(&m), &bytes, CheckerLimits::default())
        .expect_err("rejected semantic mutant");
    assert!(
        matches!(err.kind, ErrorKind::InvalidRule | ErrorKind::Malformed),
        "{err}"
    );
}
fn two(a: &mut Artifact, e: Environment, last: Environment, zero: ExprId) {
    let p = procedure(
        vec![
            block(vec![], jump(1)),
            block(vec![], Terminator::Return(vec![])),
        ],
        e.clone(),
    );
    add(
        a,
        p,
        vec![
            phase(0, e, zero, &[], vec![next(1, 1)]),
            phase(1, last, zero, &[], vec![exit(0)]),
        ],
    );
}

#[test]
fn seed_implications_requested_instances_and_sample_are_disjoint() {
    let mut a = raw();
    let (ram_id, ram) = variable(&mut a, map(8), Ownership::ImmutableFormal);
    let (word_id, word) = var(&mut a, 257, Ownership::ImmutableFormal);
    let mut le = vec![0; 33];
    le[32] = 1;
    let wide = expr(
        &mut a,
        bv(257),
        Op::Bits(CheckedBitVector::new(nz(257), le).expect("wide")),
        &[],
    );
    let all = yes(&mut a);
    let last = bits(&mut a, 64, u64::MAX.into());
    let zero = bits(&mut a, 64, 0);
    let value = bits(&mut a, 8, 7);
    let empty = array(&mut a, 8, 0);
    let store = expr(&mut a, map(8), Op::Store, &[empty, last, value]);
    let selected = expr(&mut a, bv(8), Op::Select, &[ram, last]);
    let byte_ok = expr(&mut a, Sort::Bool, Op::Eq, &[selected, value]);
    let wide_ok = expr(&mut a, Sort::Bool, Op::Eq, &[word, wide]);
    let seed = expr(&mut a, Sort::Bool, Op::And, &[byte_ok, wide_ok]);
    let (j, index) = local(&mut a, bv(64));
    let range = expr(&mut a, Sort::Bool, Op::Ult, &[index, last]);
    let u = Forall {
        index_sort: bv(64),
        binder: j,
        guard: range,
        body: range,
    };
    let guard = expr(&mut a, Sort::Bool, Op::Ult, &[zero, last]);
    let implication = expr(&mut a, Sort::Bool, Op::Implies, &[guard, guard]);
    let out = expr(&mut a, Sort::Bool, Op::Ult, &[last, last]);
    let outside = expr(&mut a, Sort::Bool, Op::Implies, &[out, out]);
    let instance = Instance {
        premise: 0,
        index: zero,
        implication,
        guard: Evidence::Direct,
    };
    two(&mut a, Environment::default(), Environment::default(), zero);
    a.problem.subjects[0].domain = Some(seed);
    a.inductions[0].seed = vec![(ram_id, store), (word_id, wide)];
    a.inductions[0].cuts.push(1);
    let eigen = fresh(&mut a, bv(64));
    let g = expr(&mut a, Sort::Bool, Op::Ult, &[eigen, last]);
    let goal = Generalization {
        eigen,
        guard: g,
        instances: vec![],
        body: fact(g),
    };
    let foreign = fresh(&mut a, bv(64));
    let mut t = packet(a, &[0]);
    t.contracts[0].plan = Some(ContractPlan {
        requested: vec![u],
        required: pred(guard),
    });
    t.derivations[0].inhabitation = Some(Inhabitation {
        kind: WitnessKind::Entry,
        seed,
        scalar: Evidence::Direct,
        requested: vec![goal],
        instances: vec![instance],
        required: entails(guard),
    });
    t.derivations[0].phases[1].sample = Some(CutSample {
        kind: WitnessKind::SampledCut,
        assignment: t.theorem.inductions[0].seed.clone(),
        instances: vec![instance],
    });
    verify_v3(&t).expect("concrete seed + guarded eigenvariable + scoped sample");
    bad(&t, |m| m.theorem.inductions[0].seed[0].1 = empty);
    bad(&t, |m| {
        m.theorem.inductions[0].seed.pop().map(drop).expect("seed")
    });
    bad(&t, |m| {
        m.derivations[0].inhabitation.as_mut().expect("seed").kind = WitnessKind::SampledCut
    });
    bad(&t, |m| {
        m.derivations[0].phases[1]
            .sample
            .as_mut()
            .expect("sample")
            .kind = WitnessKind::GroundCut
    });
    bad(&t, |m| {
        m.derivations[0].inhabitation.as_mut().expect("seed").seed = all
    });
    bad(&t, |m| {
        m.derivations[0]
            .inhabitation
            .as_mut()
            .expect("seed")
            .requested
            .clear()
    });
    bad(&t, |m| {
        m.derivations[0]
            .inhabitation
            .as_mut()
            .expect("seed")
            .requested[0]
            .eigen = index
    });
    bad(&t, |m| {
        m.derivations[0]
            .inhabitation
            .as_mut()
            .expect("seed")
            .requested[0]
            .body
            .term = all
    });
    bad(&t, |m| {
        m.derivations[0]
            .inhabitation
            .as_mut()
            .expect("seed")
            .required
            .scalar
            .term = all
    });
    for (x, implication) in [
        (last, outside),
        (foreign, implication),
        (index, implication),
        (value, implication),
        (zero, guard),
    ] {
        bad(&t, |m| {
            m.derivations[0]
                .inhabitation
                .as_mut()
                .expect("seed")
                .instances[0] = Instance {
                index: x,
                implication,
                ..instance
            }
        });
    }
}

#[test]
fn checked_undefined_choice_crosses_an_ssa_edge_only_by_binding() {
    let mut a = raw();
    let zero = bits(&mut a, 8, 0);
    let (d, param) = local(&mut a, bv(8));
    let choice = fresh(&mut a, bv(8));
    let foreign = fresh(&mut a, bv(8));
    let read = Operation::ReadInput {
        id: 3,
        kind: InputKind::Undefined,
    };
    let start = block(
        vec![instr(read, &[], Some(bind(0, 8)))],
        Terminator::Jump(Edge {
            block: 1,
            args: vec![V(0)],
        }),
    );
    let mut end = block(vec![], Terminator::Return(vec![]));
    end.params.push(bind(1, 8));
    let p = procedure(vec![start, end], Environment::default());
    let mut step = next(1, 1);
    step.arguments.push(choice);
    let Conclusion::Next { bindings, .. } = &mut step.conclusion else {
        panic!("next")
    };
    bindings.push((d, choice));
    let target = Environment {
        ssa: vec![(1, param)],
        ..Environment::default()
    };
    add(
        &mut a,
        p,
        vec![
            phase(0, Environment::default(), zero, &[Some(choice)], vec![step]),
            phase(1, target, zero, &[], vec![exit(0)]),
        ],
    );
    let t = packet(a, &[0]);
    verify_v3(&t).expect("fresh read bound to a successor parameter");
    for hidden in [choice, foreign] {
        bad(&t, |m| {
            m.theorem.inductions[0].phases[1].entry_env.ssa[0].1 = hidden
        });
    }
    bad(&t, |m| {
        m.theorem.problem.subjects[0].original.blocks[1]
            .instructions
            .push(instr(read, &[], Some(bind(2, 8))));
        m.theorem.inductions[0].phases[1]
            .instructions
            .push(InstructionDerivation {
                ordinal: 0,
                results: vec![choice],
                access: vec![],
            });
    });
}

#[test]
fn parallel_array_updates_use_frozen_ghost_slots() {
    let mut a = raw();
    let zero = bits(&mut a, 64, 0);
    let one = bits(&mut a, 64, 1);
    let bytes = array(&mut a, 8, 7);
    let first = array(&mut a, 64, 0);
    let second = array(&mut a, 64, 1);
    let (param, x) = local(&mut a, map(64));
    let template = expr(&mut a, map(64), Op::Store, &[x, zero, one]);
    let expected = expr(&mut a, map(64), Op::Store, &[first, zero, one]);
    let stale = expr(&mut a, map(64), Op::Store, &[second, zero, one]);
    let before = Environment {
        ghosts: vec![bytes, first, second],
        ..Default::default()
    };
    let after = Environment {
        ghosts: vec![bytes, second, expected],
        ..Default::default()
    };
    two(&mut a, before, after, zero);
    a.problem.subjects[0].imports = 1;
    a.problem.subjects[0].original.blocks[0]
        .updates
        .push(Update {
            ordinal: 0,
            slot: 1,
            from: Source::Ghost(2),
        });
    a.inductions[0].phases[0].outgoing[0].ghosts = vec![(1, second), (2, expected)];
    let mut t = packet(a, &[0]);
    t.contracts[0].updates.push(GhostUpdate {
        block: 0,
        ordinal: 0,
        slot: 2,
        parameters: vec![(param, Source::Ghost(1))],
        value: template,
    });
    verify_v3(&t).expect("parallel maps");
    bad(&t, |m| {
        m.theorem.inductions[0].phases[0].outgoing[0].ghosts[1].1 = stale
    });
    bad(&t, |m| m.contracts[0].updates[0].slot = 0);
    bad(&t, |m| {
        m.contracts[0].updates[0].parameters[0].1 = Source::Ghost(0)
    });
    bad(&t, |m| {
        m.theorem.inductions[0].phases[1].invariant = Some(template)
    });
}

#[test]
fn tuple_descent_checks_widening_and_every_suffix() {
    let mut a = raw();
    let zero = bits(&mut a, 8, 0);
    let one = bits(&mut a, 8, 1);
    let max = bits(&mut a, 8, 255);
    let z = expr(&mut a, bv(9), Op::ZeroExtend(1), &[max]);
    let add = expr(&mut a, bv(9), Op::Add, &[z, z]);
    let wide = expr(&mut a, bv(16), Op::ZeroExtend(8), &[max]);
    let mul = expr(&mut a, bv(16), Op::Mul, &[wide, wide]);
    let wrapped = expr(&mut a, bv(8), Op::Add, &[max, max]);
    let diff = expr(&mut a, bv(8), Op::Sub, &[one, zero]);
    let ok = expr(&mut a, Sort::Bool, Op::Ule, &[zero, one]);
    let under = expr(&mut a, bv(8), Op::Sub, &[zero, one]);
    let no = expr(&mut a, Sort::Bool, Op::Ule, &[one, zero]);
    two(&mut a, Default::default(), Default::default(), zero);
    a.inductions[0].cuts = vec![0, 1];
    for q in &mut a.inductions[0].phases {
        q.rank = None;
    }
    let mut t = packet(a, &[0]);
    let u = |value| Unsigned {
        value,
        nonnegative: vec![],
    };
    let phases = &mut t.derivations[0].phases;
    phases[0].rank = vec![u(mul), u(add), u(zero)];
    phases[1].rank = vec![
        u(mul),
        u(max),
        Unsigned {
            value: diff,
            nonnegative: vec![fact(ok)],
        },
    ];
    phases[0].arms[0].rank = vec![mul, max, diff];
    verify_v3(&t).expect("second component strictly descends");
    bad(&t, |m| {
        m.derivations[0].phases[0].arms[0].rank.pop();
    });
    bad(&t, |m| {
        m.derivations[0].phases[1].rank.pop();
        m.derivations[0].phases[0].arms[0].rank.pop();
    });
    bad(&t, |m| m.derivations[0].phases[0].rank[1] = u(wrapped));
    bad(&t, |m| {
        m.derivations[0].phases[1].rank[2].nonnegative.clear()
    });
    bad(&t, |m| {
        m.derivations[0].phases[1].rank[2] = Unsigned {
            value: under,
            nonnegative: vec![fact(no)],
        };
        m.derivations[0].phases[0].arms[0].rank[2] = under;
    });
    bad(&t, |m| m.derivations[0].phases[0].rank[1] = u(one));
}
