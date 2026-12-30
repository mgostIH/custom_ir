//! W4 progression: positive theorems, invalid derivations of the SAME
//! statement, and separately checked statement/subject mismatches.
use ir_cert_check::call::{Abi, Invocation, Site, Summary};
use ir_cert_check::circuit::{self, BooleanRefutation};
use ir_cert_check::gf2::{AffineConclusion, AffineEquality, Bit};
use ir_cert_check::induction::*;
use ir_cert_check::lrat::{LratProof, LratStep};
use ir_cert_check::machine::Operand::{Immediate as Imm, Value as V};
use ir_cert_check::machine::*;
use ir_cert_check::monitor::{Consumption, Point, Reference};
use ir_cert_check::theorem_v2::{self, Artifact, Evidence, Goal, Grade, Problem, Verified};
use ir_cert_check::wire::theorem_v2::{decode, encode, encode_problem};
use ir_cert_check::{
    CheckedBitVector, CheckerBudget, CheckerLimits, ContextId, ContextNode, DeclId, Declaration,
    ErrorKind, ErrorLocation, Expr, ExprId, Judgment, Op, Ownership, ProofId, ProofNode, Rule,
    Section, Sort, TypedDag,
};
use ir_cert_check::{slr1::LratProfile, theorem_v3, wire::theorem_v3 as symbolic};
use std::num::NonZeroU16;

mod symbolic_m2_m3;
mod symbolic_machine;

fn nz(w: u16) -> NonZeroU16 {
    NonZeroU16::new(w).expect("nonzero width")
}
fn bv(w: u16) -> Sort {
    Sort::Bv(nz(w))
}
fn raw() -> Artifact {
    Artifact {
        problem: Problem {
            declarations: vec![],
            expressions: vec![],
            subjects: vec![],
            goal: Goal::Procedure(0),
        },
        extension: vec![],
        contexts: vec![ContextNode::Root],
        proofs: vec![],
        inductions: vec![],
        equation: None,
    }
}
fn expr(a: &mut Artifact, sort: Sort, op: Op, args: &[ExprId]) -> ExprId {
    let id = ExprId(a.problem.expressions.len() as u32);
    a.problem.expressions.push(Expr {
        sort,
        op,
        args: args.to_vec(),
    });
    id
}
fn bits(a: &mut Artifact, w: u16, n: u128) -> ExprId {
    let value = CheckedBitVector::new(
        nz(w),
        n.to_le_bytes()[..usize::from(w).div_ceil(8)].to_vec(),
    )
    .expect("word");
    expr(a, bv(w), Op::Bits(value), &[])
}
fn var(a: &mut Artifact, w: u16, owner: Ownership) -> (DeclId, ExprId) {
    let id = DeclId(a.problem.declarations.len() as u32);
    a.problem.declarations.push(Declaration {
        name: format!("v{}", id.0),
        sort: bv(w),
        ownership: owner,
    });
    (id, expr(a, bv(w), Op::Var(id), &[]))
}
fn proof(a: &mut Artifact, lhs: ExprId, rhs: ExprId, rule: Rule) -> ProofId {
    let p = ProofId(a.proofs.len() as u32);
    a.proofs.push(ProofNode {
        conclusion: Judgment::TermEq {
            ctx: ContextId(0),
            lhs,
            rhs,
        },
        rule,
    });
    p
}
fn affine(
    a: &mut Artifact,
    left: ExprId,
    right: ExprId,
    w: u16,
    shared_atoms: Vec<Bit>,
) -> ProofId {
    let demanded_roots = [left, right]
        .into_iter()
        .flat_map(|expr| (0..w).rev().map(move |bit| Bit { expr, bit }))
        .collect();
    proof(
        a,
        left,
        right,
        Rule::Affine(AffineEquality {
            assertion: None,
            left,
            right,
            conclusion: AffineConclusion::Equal,
            demanded_roots,
            shared_atoms,
        }),
    )
}
fn expected(a: &Artifact) -> Vec<u8> {
    encode_problem(&a.problem).expect("statement")
}
fn accept(a: &Artifact) -> Verified {
    let packet = encode(a).expect("packet");
    assert_eq!(
        decode(&packet, &mut CheckerBudget::new(CheckerLimits::default())).expect("decode"),
        *a
    );
    theorem_v2::verify(&expected(a), &packet, CheckerLimits::default()).expect("valid theorem")
}
fn reject(a: &Artifact, mutate: impl FnOnce(&mut Artifact)) {
    let mut bad = a.clone();
    mutate(&mut bad);
    let e = theorem_v2::verify(
        &expected(a),
        &encode(&bad).expect("mutant"),
        CheckerLimits::default(),
    )
    .expect_err("rejected mutant");
    if bad.problem != a.problem {
        assert_eq!(e.kind, ErrorKind::ExpectedMismatch);
    } else {
        assert!(
            matches!(e.kind, ErrorKind::InvalidRule | ErrorKind::Malformed),
            "{e}"
        );
    }
}
fn semantic_bad(a: &Artifact, mutate: impl FnOnce(&mut Artifact)) {
    let mut bad = a.clone();
    mutate(&mut bad);
    let e = theorem_v2::verify(
        &expected(&bad),
        &encode(&bad).expect("mutant"),
        CheckerLimits::default(),
    )
    .expect_err("rejected semantically");
    assert_eq!(e.kind, ErrorKind::InvalidRule, "{e}");
}
fn bind(id: u32, width: u16) -> Binding {
    Binding { id, width }
}
fn instr(op: Operation, args: &[Operand], result: Option<Binding>) -> Instruction {
    Instruction {
        op,
        args: args.to_vec(),
        results: result.into_iter().collect(),
    }
}
fn block(instructions: Vec<Instruction>, term: Terminator) -> Block {
    Block {
        params: vec![],
        instructions,
        term,
        updates: vec![],
    }
}
fn jump(block: u32) -> Terminator {
    Terminator::Jump(Edge {
        block,
        args: vec![],
    })
}
fn procedure(blocks: Vec<Block>, entry: Environment) -> Procedure {
    Procedure {
        original: Original {
            pc: 0,
            context: 0,
            image: None,
            abi: None,
            parameters: vec![],
            returns: vec![],
            blocks,
        },
        progress: Progress::Ranked,
        registers: (0..entry.regs.len() as u16).collect(),
        cells: vec![],
        entry,
        domain: None,
        imports: 0,
        exports: vec![],
        post_regs: vec![],
        post_memory: vec![],
        post_return: vec![],
        reference: None,
    }
}
fn arm(target: Option<u32>, conclusion: Conclusion) -> ArmDerivation {
    ArmDerivation {
        ordinal: 0,
        guard: None,
        target,
        arguments: vec![],
        ghosts: vec![],
        consume: vec![],
        call: None,
        conclusion,
    }
}
fn next(block: u32, phase: u32) -> ArmDerivation {
    arm(
        Some(block),
        Conclusion::Next {
            phase,
            bindings: vec![],
            invariant: None,
            descent: Some(Evidence::Direct),
        },
    )
}
fn exit(n: usize) -> ArmDerivation {
    arm(None, Conclusion::Exit(vec![Evidence::Direct; n]))
}
fn phase(
    block: u32,
    entry_env: Environment,
    measure: ExprId,
    outputs: &[Option<ExprId>],
    outgoing: Vec<ArmDerivation>,
) -> BlockDerivation {
    let instructions = outputs
        .iter()
        .enumerate()
        .map(|(i, x)| InstructionDerivation {
            ordinal: i as u32,
            results: x.iter().copied().collect(),
            access: vec![],
        })
        .collect();
    BlockDerivation {
        block,
        entry_env,
        invariant: None,
        rank: Some(Rank {
            major: 100 - block,
            measure,
            minor: 0,
        }),
        instructions,
        outgoing,
    }
}
fn add(a: &mut Artifact, p: Procedure, phases: Vec<BlockDerivation>) {
    a.problem.goal = Goal::Procedure(a.problem.subjects.len() as u32);
    a.problem.subjects.push(p);
    a.inductions.push(Induction {
        seed: vec![],
        cuts: vec![],
        phases,
        summary: None,
    });
}

fn v3(theorem: Artifact, image_namespaces: &[u32]) -> theorem_v3::Artifact {
    theorem_v3::Artifact {
        theorem,
        image_namespaces: image_namespaces.into(),
        machines: vec![Default::default(); image_namespaces.len()],
        contracts: vec![],
        derivations: vec![],
        product: None,
        faults: vec![],
        lrat_profile: LratProfile::RupOnly,
        proof_declarations: vec![],
    }
}

fn statement_v3(a: &theorem_v3::Artifact) -> Vec<u8> {
    symbolic::encode_problem(
        &a.theorem.problem,
        &a.image_namespaces,
        &a.machines,
        &a.contracts,
        a.lrat_profile,
    )
    .expect("v3 statement")
}

fn verify_v3(a: &theorem_v3::Artifact) -> Result<Verified, ir_cert_check::CheckError> {
    let bytes = symbolic::encode(a)?;
    assert_eq!(
        symbolic::decode(&bytes, &mut CheckerBudget::new(CheckerLimits::default()))?,
        *a
    );
    theorem_v3::verify(&statement_v3(a), &bytes, CheckerLimits::default())
}

#[test]
fn symbolic_scope_is_disjoint_and_profiles_do_not_cross_decode() {
    let mut t = raw();
    let (_, x) = var(&mut t, 8, Ownership::ImmutableFormal);
    let yes = expr(&mut t, Sort::Bool, Op::Bool(true), &[]);
    t.problem.goal = Goal::Equation { left: x, right: x };
    t.equation = Some(proof(&mut t, x, x, Rule::Refl));
    accept(&t);
    let finite = encode(&t).expect("v2");
    let mut a = v3(t, &[]);
    verify_v3(&a).expect("v3");
    assert!(theorem_v3::verify(&statement_v3(&a), &finite, CheckerLimits::default()).is_err());
    assert!(
        theorem_v2::verify(
            &expected(&a.theorem),
            &symbolic::encode(&a).expect("v3"),
            CheckerLimits::default()
        )
        .is_err()
    );
    for (name, ownership) in [
        ("aux", Ownership::Auxiliary),
        ("local", Ownership::Local),
        ("skolem", Ownership::Witness),
    ] {
        a.proof_declarations.push(Declaration {
            name: name.into(),
            sort: bv(8),
            ownership,
        });
    }
    a.theorem.extension = vec![
        Expr {
            sort: bv(8),
            op: Op::Var(DeclId(3)),
            args: vec![],
        },
        Expr {
            sort: Sort::Bool,
            op: Op::Eq,
            args: vec![ExprId(2), x],
        },
        Expr {
            sort: Sort::Bool,
            op: Op::And,
            args: vec![yes, ExprId(3)],
        },
        Expr {
            sort: bv(8),
            op: Op::Var(DeclId(2)),
            args: vec![],
        },
    ];
    a.theorem.contexts.extend([
        ContextNode::Introduce {
            parent: ContextId(0),
            declaration: DeclId(2),
        },
        ContextNode::OpenWitness {
            parent: ContextId(0),
            declaration: DeclId(3),
            theorem: ProofId(0),
        },
    ]);
    a.theorem.proofs.insert(
        0,
        ProofNode {
            conclusion: Judgment::DefExt {
                from: yes,
                to: ExprId(4),
                fresh: DeclId(3),
            },
            rule: Rule::Define,
        },
    );
    a.theorem.equation = Some(ProofId(1));
    verify_v3(&a).expect("scoped suffix");
    let mut shadow = a.clone();
    shadow.proof_declarations[0].name = "v0".into();
    assert_eq!(
        verify_v3(&shadow).expect_err("name shadow").kind,
        ErrorKind::InvalidRule
    );
    let mut changed = a.clone();
    changed.theorem.problem.declarations[0].ownership = Ownership::Mutable;
    assert_eq!(
        theorem_v3::verify(
            &statement_v3(&a),
            &symbolic::encode(&changed).expect("changed"),
            CheckerLimits::default()
        )
        .expect_err("declaration mutation")
        .kind,
        ErrorKind::ExpectedMismatch
    );
    let mut leak = a.clone();
    leak.theorem.proofs.insert(
        1,
        ProofNode {
            conclusion: Judgment::TermEq {
                ctx: ContextId(2),
                lhs: ExprId(5),
                rhs: ExprId(5),
            },
            rule: Rule::Refl,
        },
    );
    leak.theorem.equation = Some(ProofId(2));
    assert_eq!(
        verify_v3(&leak).expect_err("sibling leak").kind,
        ErrorKind::InvalidRule
    );
    a.theorem.contexts[1] = ContextNode::Introduce {
        parent: ContextId(0),
        declaration: DeclId(0),
    };
    assert_eq!(
        verify_v3(&a).expect_err("input rebound").kind,
        ErrorKind::InvalidRule
    );
}

#[test]
fn symbolic_code_identity_binds_namespaces_bodies_and_observations() {
    let mut a = v3(scalar_and_packed_simulation(), &[10, 11]);
    for (i, p) in a.theorem.problem.subjects.iter_mut().enumerate() {
        p.original.pc = 0x20000000;
        p.original.image = Some(Image {
            base: 0x20000000,
            bytes: vec![0x90 + i as u8],
        });
    }
    assert_eq!(
        verify_v3(&a).expect("separate ELFs").grade(),
        Grade::LiftedIr
    );
    let statement = statement_v3(&a);
    for change in 0..3 {
        let mut bad = a.clone();
        let p = &mut bad.theorem.problem.subjects[0];
        match change {
            0 => p.original.blocks[0].instructions.clear(),
            1 => p.reference.as_mut().expect("monitor").result = 1,
            _ => bad.image_namespaces.swap(0, 1),
        }
        assert_eq!(
            theorem_v3::verify(
                &statement,
                &symbolic::encode(&bad).expect("packet"),
                CheckerLimits::default()
            )
            .expect_err("changed original")
            .kind,
            ErrorKind::ExpectedMismatch
        );
    }
    a.image_namespaces[1] = 10;
    assert_eq!(
        verify_v3(&a).expect_err("conflicting image").kind,
        ErrorKind::InvalidRule
    );
    a.theorem.problem.subjects[1].original.image =
        a.theorem.problem.subjects[0].original.image.clone();
    assert_eq!(
        verify_v3(&a).expect_err("conflicting body").reason,
        "conflicting original bodies for one call target"
    );
    let mut call = v3(calls(1, false), &[3, 3]);
    verify_v3(&call).expect("same namespace call");
    call.image_namespaces[0] = 4;
    assert_eq!(
        verify_v3(&call).expect_err("cross-namespace call").kind,
        ErrorKind::InvalidRule
    );
}

#[test]
fn symbolic_wide_seed_machine_carry_and_observation_are_exact() {
    for w in [129, 256, 512] {
        let mut a = raw();
        let n = usize::from(w).div_ceil(8);
        let mut max = vec![255; n];
        max[n - 1] = 255 >> (7 - (w - 1) % 8);
        assert!(CheckedBitVector::new(nz(w), vec![0; n - 1]).is_err());
        if w == 129 {
            assert!(CheckedBitVector::new(nz(w), vec![255; n]).is_err());
        }
        let make = |a: &mut Artifact, bytes| {
            expr(
                a,
                bv(w),
                Op::Bits(CheckedBitVector::new(nz(w), bytes).expect("LE bits")),
                &[],
            )
        };
        let all = make(&mut a, max);
        let zero = make(&mut a, vec![0; n]);
        let observed = make(&mut a, vec![0; n]);
        let mut lo = vec![0; n];
        lo[0] = 1;
        let one = make(&mut a, lo);
        let carry = bits(&mut a, 1, 1);
        let no = bits(&mut a, 1, 0);
        let (d, x) = var(&mut a, w, Ownership::ImmutableFormal);
        let sum = expr(&mut a, bv(w), Op::Add, &[x, one]);
        let domain = expr(&mut a, Sort::Bool, Op::Eq, &[sum, zero]);
        let code = Instruction {
            op: Operation::AddCarry,
            args: vec![Imm(all), Imm(zero), Imm(carry)],
            results: vec![bind(0, w), bind(1, 1), bind(2, 1)],
        };
        let mut p = procedure(
            vec![block(vec![code], Terminator::Return(vec![V(0)]))],
            Environment::default(),
        );
        p.domain = Some(domain);
        p.original.returns = vec![w];
        p.post_return = vec![observed];
        let mut node = phase(0, Environment::default(), all, &[Some(zero)], vec![exit(1)]);
        node.instructions[0].results.extend([carry, no]);
        add(&mut a, p, vec![node]);
        a.inductions[0].seed.push((d, all));
        assert!(
            theorem_v2::verify(
                &expected(&a),
                &encode(&a).expect("finite"),
                CheckerLimits::default()
            )
            .is_err()
        );
        let mut a = v3(a, &[0]);
        verify_v3(&a).expect("wide wrapping sum and carry");
        a.theorem.inductions[0].seed[0].1 = one;
        assert_eq!(
            verify_v3(&a).expect_err("wrong wide seed").kind,
            ErrorKind::InvalidRule
        );
        a.theorem.inductions[0].seed[0].1 = all;
        a.theorem.inductions[0].phases[0].instructions[0].results[1] = no;
        assert_eq!(
            verify_v3(&a).expect_err("missing carry").kind,
            ErrorKind::InvalidRule
        );
    }
}

#[test]
fn borrowed_monitor_roots_pay_for_each_wide_comparison() {
    fn cost(width: u16, steps: usize, literal_observation: bool) -> usize {
        let mut a = raw();
        let zero = |a: &mut Artifact| {
            let bytes = vec![0; usize::from(width).div_ceil(8)];
            let value = CheckedBitVector::new(nz(width), bytes).expect("word");
            expr(a, bv(width), Op::Bits(value), &[])
        };
        let initial = zero(&mut a);
        let other = zero(&mut a);
        let (state, x) = var(&mut a, width, Ownership::Mutable);
        let (byte, _) = var(&mut a, 8, Ownership::Mutable);
        let octet = bits(&mut a, 8, 0);
        let entry = Environment {
            regs: vec![initial],
            memory: vec![octet; steps],
            monitor: Some(Point {
                cursor: 0,
                state: initial,
            }),
            ..Environment::default()
        };
        let mut p = procedure(
            vec![block(vec![], Terminator::Return(vec![]))],
            entry.clone(),
        );
        p.cells = cells(100, steps, false);
        p.reference = Some(Reference {
            base: 100,
            length: steps as u32,
            initial,
            state,
            byte,
            step: x,
            observe: if literal_observation { other } else { x },
            result: 0,
        });
        let mut end = exit(1);
        end.consume = (0..steps)
            .map(|i| Consumption {
                address: 100 + i as u64,
                next: if i % 2 == 0 { other } else { initial },
            })
            .collect();
        add(&mut a, p, vec![phase(0, entry, octet, &[], vec![end])]);
        let checked = verify_v3(&v3(a, &[0])).expect("unchanged state");
        let budget = checked.budget();
        // Wire work includes the variable-length statement size prefix.
        budget.work() - budget.certificate_bytes()
    }

    // Subtract the same-width baseline to isolate repeated comparisons.
    let extra_steps = |w| cost(w, 4, false) - cost(w, 0, false);
    let extra_observation = |w| cost(w, 0, true) as isize - cost(w, 0, false) as isize;
    assert_eq!(extra_steps(u16::MAX) - extra_steps(8), 4 * (8192 - 1));
    assert_eq!(extra_observation(u16::MAX) - extra_observation(8), 8192 - 1);
}

#[test]
fn symbolic_refutation_regenerates_cnf_and_aggregates_embedded_slr1() {
    let mut t = raw();
    let x = expr(&mut t, Sort::Bool, Op::Bool(true), &[]);
    let eq = expr(&mut t, Sort::Bool, Op::Eq, &[x, x]);
    let formula = expr(&mut t, Sort::Bool, Op::Not, &[eq]);
    t.problem.goal = Goal::Equation { left: x, right: x };
    let mut bytes = b"SLR1".to_vec();
    let digest = "ac42a371b5a124286c410ed5dfa2e3be7ee7d5b1feac6f08e7e1715f0c3669a8";
    for i in (0..64).step_by(2) {
        bytes.push(u8::from_str_radix(&digest[i..i + 2], 16).expect("digest"));
    }
    bytes.extend(1u32.to_le_bytes());
    bytes.extend(2u64.to_le_bytes());
    bytes.push(1);
    for n in [3u64, 0, 2, 1, 2] {
        bytes.extend(n.to_le_bytes());
    }
    t.proofs = vec![
        ProofNode {
            conclusion: Judgment::Refutation { formula },
            rule: Rule::Slr1 {
                split_top_and: false,
                bytes
            },
        };
        2
    ];
    t.equation = Some(ProofId(1));
    let mut a = v3(t, &[]);
    let packet = symbolic::encode(&a).expect("SLR1 theorem");
    let limits = CheckerLimits {
        max_certificate_bytes: packet.len(),
        ..CheckerLimits::default()
    };
    let result = theorem_v3::verify(&statement_v3(&a), &packet, limits)
        .expect("do not double-charge nested wire");
    assert_eq!(result.budget().certificate_bytes(), packet.len());
    assert_eq!(
        theorem_v3::verify(
            &statement_v3(&a),
            &packet,
            CheckerLimits {
                max_lrat_steps: 1,
                ..limits
            }
        )
        .expect_err("two subproofs")
        .kind,
        ErrorKind::BudgetExceeded
    );
    let Rule::Slr1 { bytes, .. } = &mut a.theorem.proofs[1].rule else {
        unreachable!()
    };
    bytes[4] ^= 1;
    assert_eq!(
        verify_v3(&a).expect_err("wrong regenerated digest").kind,
        ErrorKind::InvalidRule
    );
}

#[test]
fn one_open_arithmetic_lemma_and_hostile_packets() {
    let mut a = raw();
    let (_, x) = var(&mut a, 8, Ownership::ImmutableFormal);
    let zero = bits(&mut a, 8, 0);
    let y = expr(&mut a, bv(8), Op::BvXor, &[x, x]);
    let atoms = (0..8).rev().map(|bit| Bit { expr: x, bit }).collect();
    a.equation = Some(affine(&mut a, y, zero, 8, atoms));
    a.problem.goal = Goal::Equation {
        left: y,
        right: zero,
    };
    assert_eq!(accept(&a).grade(), Grade::Mathematical);
    reject(&a, |m| {
        let Rule::Affine(p) = &mut m.proofs[0].rule else {
            panic!("affine")
        };
        p.shared_atoms.swap(0, 1);
    });
    reject(&a, |m| m.equation = None);
    let bytes = encode(&a).expect("encode");
    let statement = expected(&a);
    for i in 0..bytes.len() {
        assert!(theorem_v2::verify(&statement, &bytes[..i], CheckerLimits::default()).is_err());
    }
    let mut hostile = theorem_v2::PROFILE.as_bytes().to_vec();
    hostile.extend([255, 255, 255, 255, 15]);
    for input in [
        &hostile[..],
        br#"{"profile":"custom-ir-theorem-cert-v2","version":2}"#,
    ] {
        assert!(theorem_v2::verify(&statement, input, CheckerLimits::default()).is_err());
    }
    for limits in [
        CheckerLimits {
            max_work: bytes.len(),
            ..CheckerLimits::default()
        },
        CheckerLimits {
            max_allocated_bytes: 16,
            ..CheckerLimits::default()
        },
    ] {
        assert_eq!(
            theorem_v2::verify(&statement, &bytes, limits)
                .expect_err("budget")
                .kind,
            ErrorKind::BudgetExceeded
        );
    }
}

#[test]
fn two_straight_line_lemma_application_binds_the_actual_machine_goal() {
    let mut a = raw();
    let (formal, x) = var(&mut a, 32, Ownership::ImmutableFormal);
    let (_, input) = var(&mut a, 32, Ownership::ImmutableFormal);
    let zero = bits(&mut a, 32, 0);
    let lhs = expr(&mut a, bv(32), Op::BvXor, &[x, zero]);
    let actual = expr(&mut a, bv(32), Op::BvXor, &[input, zero]);
    let atoms = (0..32).rev().map(|bit| Bit { expr: x, bit }).collect();
    let lemma = affine(&mut a, lhs, x, 32, atoms);
    let application = proof(
        &mut a,
        actual,
        input,
        Rule::Instantiate {
            proof: lemma,
            bindings: vec![(formal, input)],
        },
    );
    let e = Environment {
        ssa: vec![(0, input)],
        ..Environment::default()
    };
    let b = block(
        vec![instr(
            Operation::Word(15),
            &[V(0), Imm(zero)],
            Some(bind(1, 32)),
        )],
        Terminator::Return(vec![V(1)]),
    );
    let mut p = procedure(vec![b], e.clone());
    p.original.parameters.push(bind(0, 32));
    p.original.returns.push(32);
    p.post_return.push(input);
    let mut out = exit(1);
    out.conclusion = Conclusion::Exit(vec![Evidence::Core(application)]);
    add(
        &mut a,
        p,
        vec![phase(0, e, zero, &[Some(actual)], vec![out])],
    );
    let verified = accept(&a);
    assert_eq!(verified.grade(), Grade::SuppliedIr);
    assert_eq!(verified.progress(), Some(Progress::Ranked));
    reject(&a, |m| {
        m.inductions[0].phases[0].outgoing[0].conclusion =
            Conclusion::Exit(vec![Evidence::Core(lemma)])
    });
    reject(&a, |m| {
        m.inductions[0].phases[0].outgoing[0].conclusion = Conclusion::Exit(vec![])
    });
    reject(&a, |m| {
        m.problem.subjects[0].original.blocks[0].instructions[0].op = Operation::Word(16)
    });
    semantic_bad(&a, |m| {
        m.problem.subjects[0].original.blocks[0].instructions[0].op = Operation::Word(16)
    });
    reject(&a, |m| {
        m.inductions[0].phases[0].instructions[0].ordinal = 1
    });
    reject(&a, |m| m.problem.subjects[0].post_return[0] = zero);
    // An alternative valid proof of the same equation is not a mutation failure.
    let repeated = proof(&mut a, actual, input, Rule::Weaken(application));
    a.inductions[0].phases[0].outgoing[0].conclusion =
        Conclusion::Exit(vec![Evidence::Core(repeated)]);
    accept(&a);
}

// Derive the empty clause by unit propagation. The independent verifier
// regenerates CNF and checks the actual hint sequence, not a SAT status bit.
fn rup(a: &mut Artifact, formula: ExprId) -> ProofId {
    let mut budget = CheckerBudget::new(CheckerLimits::default());
    let dag =
        TypedDag::check(&a.problem.declarations, &a.problem.expressions, &mut budget).expect("DAG");
    let cnf = circuit::encode_roots(
        &dag,
        &[formula],
        &mut budget,
        ErrorLocation {
            section: Section::Proofs,
            node: None,
            step: None,
            byte_offset: None,
        },
    )
    .expect("CNF");
    let mut hints = vec![];
    let mut values = vec![0i32; cnf.num_vars as usize + 1];
    'propagate: loop {
        let before = hints.len();
        for (i, c) in cnf.clauses.iter().enumerate() {
            if c.iter()
                .any(|&v| values[v.unsigned_abs() as usize] == v.signum())
            {
                continue;
            }
            let mut unset = c
                .iter()
                .copied()
                .filter(|v| values[v.unsigned_abs() as usize] == 0)
                .collect::<Vec<_>>();
            unset.sort_unstable();
            unset.dedup();
            if unset.len() <= 1 {
                hints.push(i as u32 + 1);
                if let Some(&v) = unset.first() {
                    values[v.unsigned_abs() as usize] = v.signum();
                } else {
                    break 'propagate;
                }
            }
        }
        assert_ne!(before, hints.len(), "not RUP");
    }
    let id = ProofId(a.proofs.len() as u32);
    let lrat = LratProof {
        num_vars: cnf.num_vars,
        steps: vec![LratStep::AddRup {
            id: cnf.clauses.len() as u32 + 1,
            clause: vec![],
            hints,
        }],
    };
    a.proofs.push(ProofNode {
        conclusion: Judgment::Refutation { formula },
        rule: Rule::BooleanRefutation(BooleanRefutation { lrat }),
    });
    id
}

#[test]
fn three_symbolic_register_loop_actual_backedge_rank_and_partial_mode() {
    let mut a = raw();
    let (_, input) = var(&mut a, 1, Ownership::ImmutableFormal);
    let (d, x) = var(&mut a, 1, Ownership::Mutable);
    let z = bits(&mut a, 1, 0);
    let one = bits(&mut a, 1, 1);
    let guard = expr(&mut a, Sort::Bool, Op::Eq, &[x, one]);
    let other = expr(&mut a, Sort::Bool, Op::Eq, &[x, z]);
    let lt = expr(&mut a, Sort::Bool, Op::Ult, &[z, x]);
    let not = expr(&mut a, Sort::Bool, Op::Not, &[lt]);
    let counter = expr(&mut a, Sort::Bool, Op::And, &[guard, not]);
    let rank = rup(&mut a, counter);
    let entry = Environment {
        regs: vec![input],
        ..Environment::default()
    };
    let header = Environment {
        regs: vec![x],
        ..Environment::default()
    };
    let end = Environment {
        regs: vec![z],
        ..Environment::default()
    };
    let mut p = procedure(
        vec![
            block(vec![], jump(1)),
            block(
                vec![
                    instr(Operation::ReadReg(0), &[], Some(bind(0, 1))),
                    instr(Operation::WriteReg(0), &[Imm(z)], None),
                ],
                Terminator::Branch {
                    condition: V(0),
                    yes: Edge {
                        block: 1,
                        args: vec![],
                    },
                    no: Edge {
                        block: 2,
                        args: vec![],
                    },
                },
            ),
            block(vec![], Terminator::Return(vec![])),
        ],
        entry.clone(),
    );
    p.post_regs.push((0, z));
    let invariant = expr(&mut a, Sort::Bool, Op::Bool(true), &[]);
    let to_header = |image, evidence| {
        arm(
            Some(1),
            Conclusion::Next {
                phase: 1,
                bindings: vec![(d, image)],
                invariant: Some((invariant, Evidence::Direct)),
                descent: Some(evidence),
            },
        )
    };
    let mut back = to_header(z, Evidence::Core(rank));
    back.guard = Some(guard);
    let mut leave = next(2, 2);
    leave.ordinal = 1;
    leave.guard = Some(other);
    let mut head = phase(1, header, x, &[Some(x), None], vec![back, leave]);
    head.invariant = Some(invariant);
    add(
        &mut a,
        p,
        vec![
            phase(
                0,
                entry,
                input,
                &[],
                vec![to_header(input, Evidence::Direct)],
            ),
            head,
            phase(2, end, z, &[], vec![exit(1)]),
        ],
    );
    a.inductions[0].cuts.push(1);
    accept(&a);
    reject(&a, |m| m.inductions[0].cuts.clear());
    reject(&a, |m| {
        m.inductions[0].phases[1].outgoing.pop();
    });
    reject(&a, |m| {
        if let Conclusion::Next { descent, .. } =
            &mut m.inductions[0].phases[1].outgoing[0].conclusion
        {
            *descent = None;
        }
    });
    reject(&a, |m| {
        if let Conclusion::Next { invariant, .. } =
            &mut m.inductions[0].phases[0].outgoing[0].conclusion
        {
            *invariant = None;
        }
    });
    reject(&a, |m| {
        m.inductions[0].phases[1].outgoing[0].guard = Some(other)
    });
    reject(&a, |m| {
        if let Rule::BooleanRefutation(v) = &mut m.proofs[0].rule {
            v.lrat.steps.clear();
        }
    });
    a.problem.subjects[0].progress = Progress::Matched;
    for p in &mut a.inductions[0].phases {
        p.rank = None;
        for arm in &mut p.outgoing {
            if let Conclusion::Next { descent, .. } = &mut arm.conclusion {
                *descent = None;
            }
        }
    }
    assert_eq!(accept(&a).progress(), Some(Progress::Matched));
}

fn access(width: u16) -> Access {
    Access {
        width,
        align: 1,
        big_endian: false,
    }
}
fn cells(base: u64, n: usize, write: bool) -> Vec<Cell> {
    (0..n)
        .map(|i| Cell {
            address: base + i as u64,
            read: true,
            write,
        })
        .collect()
}

#[test]
fn four_symbolic_byte_copy_universal_footprint_and_frame() {
    let mut a = raw();
    let (_, x) = var(&mut a, 8, Ownership::ImmutableFormal);
    let zero = bits(&mut a, 8, 0);
    let src = bits(&mut a, 64, 100);
    let dst = bits(&mut a, 64, 101);
    let e = Environment {
        memory: vec![x, zero],
        ..Environment::default()
    };
    let b = block(
        vec![
            instr(Operation::Load(access(8)), &[Imm(src)], Some(bind(1, 8))),
            instr(Operation::Store(access(8)), &[Imm(dst), V(1)], None),
        ],
        Terminator::Return(vec![]),
    );
    let mut p = procedure(vec![b], e.clone());
    p.cells = cells(100, 2, true);
    p.cells[0].write = false;
    p.post_memory.push(Universal {
        base: 101,
        bound: 1,
        values: vec![x],
    });
    let mut node = phase(0, e, zero, &[Some(x), None], vec![exit(1)]);
    for inst in &mut node.instructions {
        inst.access.push(x);
    }
    add(&mut a, p, vec![node]);
    accept(&a);
    reject(&a, |m| {
        m.inductions[0].phases[0].instructions[1].access.clear()
    });
    reject(&a, |m| {
        m.inductions[0].phases[0].instructions.remove(0);
    });
    reject(&a, |m| m.problem.subjects[0].post_memory[0].bound = 2);
    semantic_bad(&a, |m| m.problem.subjects[0].post_memory[0].bound = 2);
    semantic_bad(&a, |m| m.problem.subjects[0].cells[1].write = false);
}

#[test]
fn five_multiple_cycles_and_parallel_successor_arguments() {
    let mut a = raw();
    let z = bits(&mut a, 8, 0);
    let one = bits(&mut a, 8, 1);
    let off = bits(&mut a, 1, 0);
    let mut blocks = Vec::new();
    let mut phases = Vec::new();
    for i in 0..2 {
        let edge = |block| Edge {
            block,
            args: vec![Imm(z), Imm(one)],
        };
        let mut b = block(
            vec![],
            Terminator::Branch {
                condition: Imm(off),
                yes: edge(i + 1),
                no: edge(i + 1),
            },
        );
        if i == 1 {
            b.params = vec![bind(0, 8), bind(1, 8)];
            if let Terminator::Branch { yes, .. } = &mut b.term {
                yes.block = 1;
            }
        }
        blocks.push(b);
        let mut no = next(i + 1, i + 1);
        no.ordinal = 1;
        no.arguments = vec![z, one];
        let mut yes = arm(Some(1), Conclusion::Unreachable(Evidence::Direct));
        yes.arguments = vec![z, one];
        let mut env = Environment::default();
        if i == 1 {
            env.ssa = vec![(0, z), (1, one)];
        }
        phases.push(phase(i, env, z, &[], vec![yes, no]));
    }
    let mut b = block(
        vec![],
        Terminator::Branch {
            condition: Imm(off),
            yes: Edge {
                block: 2,
                args: vec![V(2), V(3)],
            },
            no: Edge {
                block: 3,
                args: vec![],
            },
        },
    );
    b.params = vec![bind(2, 8), bind(3, 8)];
    blocks.push(b);
    let mut yes = arm(Some(2), Conclusion::Unreachable(Evidence::Direct));
    yes.arguments = vec![z, one];
    let mut no = next(3, 3);
    no.ordinal = 1;
    phases.push(phase(
        2,
        Environment {
            ssa: vec![(2, z), (3, one)],
            ..Environment::default()
        },
        z,
        &[],
        vec![yes, no],
    ));
    blocks.push(block(vec![], Terminator::Return(vec![])));
    phases.push(phase(3, Environment::default(), z, &[], vec![exit(0)]));
    add(&mut a, procedure(blocks, Environment::default()), phases);
    a.inductions[0].cuts = vec![1, 2];
    accept(&a);
    reject(&a, |m| {
        m.inductions[0].cuts.pop();
    });
    reject(&a, |m| {
        m.inductions[0].phases[0].outgoing[1].arguments.swap(0, 1)
    });
    reject(&a, |m| m.inductions[0].phases[0].outgoing[1].ordinal = 0);
}

#[test]
fn trap_edge_still_needs_an_exclusion_and_nested_lengths_pay_before_allocation() {
    let mut a = raw();
    let z = bits(&mut a, 1, 0);
    let entry = Environment::default();
    let split = Terminator::Branch {
        condition: Imm(z),
        yes: Edge {
            block: 1,
            args: vec![],
        },
        no: Edge {
            block: 2,
            args: vec![],
        },
    };
    let p = procedure(
        vec![
            block(vec![], split),
            block(vec![], Terminator::Trap(3)),
            block(vec![], Terminator::Return(vec![])),
        ],
        entry.clone(),
    );
    let yes = arm(Some(1), Conclusion::Unreachable(Evidence::Direct));
    let mut no = next(2, 1);
    no.ordinal = 1;
    add(
        &mut a,
        p,
        vec![
            phase(0, entry.clone(), z, &[], vec![yes, no]),
            phase(2, entry, z, &[], vec![exit(0)]),
        ],
    );
    accept(&a);
    reject(&a, |m| {
        m.inductions[0].phases[0].outgoing.remove(0);
    });
    reject(&a, |m| {
        m.inductions[0].phases[0].outgoing[0].conclusion = Conclusion::Exit(vec![])
    });
    let packet = encode(&a).expect("packet");
    let statement = expected(&a);
    for i in 0..packet.len() {
        let mut bad = packet.clone();
        bad[i] = 0xff;
        let mut b = CheckerBudget::new(CheckerLimits {
            max_allocated_bytes: 16_384,
            max_work: 24_576,
            ..CheckerLimits::default()
        });
        let _ = decode(&bad, &mut b);
        assert!(b.allocated_bytes() <= 16_384 && b.work() <= 24_576);
    }
    let verified = accept(&a);
    let limits = CheckerLimits {
        max_work: verified.budget().work() - 1,
        ..CheckerLimits::default()
    };
    assert_eq!(
        theorem_v2::verify(&statement, &packet, limits)
            .expect_err("metered final check")
            .kind,
        ErrorKind::BudgetExceeded
    );
}

#[test]
fn empty_memory_ranges_are_metered_again_at_each_terminal_phase() {
    let mut a = raw();
    let (_, input) = var(&mut a, 1, Ownership::ImmutableFormal);
    let z = bits(&mut a, 1, 0);
    let one = bits(&mut a, 1, 1);
    let mut yes = next(1, 1);
    yes.guard = Some(expr(&mut a, Sort::Bool, Op::Eq, &[input, one]));
    let mut no = next(1, 2);
    no.ordinal = 1;
    no.guard = Some(expr(&mut a, Sort::Bool, Op::Eq, &[input, z]));
    let entry = Environment {
        ssa: vec![(0, input)],
        ..Environment::default()
    };
    let edge = Edge {
        block: 1,
        args: vec![],
    };
    let split = Terminator::Branch {
        condition: V(0),
        yes: edge.clone(),
        no: edge,
    };
    let mut p = procedure(
        vec![
            block(vec![], split),
            block(vec![], Terminator::Return(vec![])),
        ],
        entry.clone(),
    );
    p.original.parameters.push(bind(0, 1));
    let end = phase(1, Environment::default(), z, &[], vec![exit(0)]);
    add(
        &mut a,
        p,
        vec![phase(0, entry, z, &[], vec![yes, no]), end.clone(), end],
    );

    // Compare the incremental cost of empty ranges with two exits vs one.
    // This cancels statement decoding, entry checks and the second phase.
    let mut shared = a.clone();
    shared.inductions[0].phases.pop();
    let Conclusion::Next { phase, .. } = &mut shared.inductions[0].phases[0].outgoing[1].conclusion
    else {
        panic!("branch")
    };
    *phase = 1;
    let two_base = accept(&a).budget().work();
    let one_base = accept(&shared).budget().work();
    const COUNT: usize = 64;
    let ranges = vec![
        Universal {
            base: 100,
            bound: 0,
            values: vec![]
        };
        COUNT
    ];
    shared.problem.subjects[0].post_memory = ranges.clone();
    a.problem.subjects[0].post_memory = ranges;
    let once = accept(&shared).budget().work() - one_base;
    let twice = accept(&a).budget().work() - two_base;
    assert!(twice >= once + COUNT);
    let limits = CheckerLimits {
        max_work: two_base + once + COUNT - 1,
        ..CheckerLimits::default()
    };
    let packet = encode(&a).expect("two exits");
    assert_eq!(
        theorem_v2::verify(&expected(&a), &packet, limits)
            .expect_err("second visit must pay")
            .kind,
        ErrorKind::BudgetExceeded
    );
}

fn calls(n: usize, decode: bool) -> Artifact {
    calls_with_returns(n, decode, 0x11, 0x3333)
}

fn calls_with_returns(n: usize, decode: bool, resume_base: u64, outer_address: u64) -> Artifact {
    let mut a = raw();
    let z = bits(&mut a, 8, 0);
    let two = bits(&mut a, 8, 2);
    let seed = bits(&mut a, 8, 0x42);
    let (_, value) = var(&mut a, 8, Ownership::ImmutableFormal);
    let empty = expr(&mut a, Sort::Bool, Op::Eq, &[value, z]);
    let domain = expr(&mut a, Sort::Bool, Op::Not, &[empty]);
    let mode = bits(&mut a, 32, 0);
    let sp = bits(&mut a, 64, 0x100);
    let top = bits(&mut a, 64, 0x108);
    let popped = bits(&mut a, 64, 0x110);
    let outer = bits(&mut a, 64, outer_address.into());
    let abi = Abi {
        stack: 0,
        alignment: 8,
        residue: 0,
        arguments: vec![1, 2],
        preserved: vec![1, 2],
    };
    let mut base = Environment {
        regs: vec![top, two, value],
        memory: vec![z; 22],
        ghosts: vec![value, z, z],
        ..Environment::default()
    };
    base.memory[20] = value;
    base.memory[21] = value;
    base.memory[8..16].copy_from_slice(
        &outer_address
            .to_le_bytes()
            .map(|x| bits(&mut a, 8, x.into())),
    );
    let mut caller = base.clone();
    let mut caller_blocks = vec![];
    let mut caller_phases = vec![];
    for i in 0..n {
        let decoder = decode && i == 1;
        let pc = if decoder { 0x70 } else { 0x60 };
        let address = bits(&mut a, 64, pc);
        let resume = resume_base + i as u64;
        let token = bits(&mut a, 64, u128::from(resume));
        let mut input = caller.clone();
        input.memory[..8].copy_from_slice(&resume.to_le_bytes().map(|x| bits(&mut a, 8, x.into())));
        input.regs[0] = sp;
        input.ghosts = vec![value, z];
        let mut env = input.clone();
        let mut code = vec![];
        let mut trace = vec![];
        let mut emit = |instruction: Instruction, result: Option<ExprId>, access: Vec<ExprId>| {
            code.push(instruction);
            trace.push(InstructionDerivation {
                ordinal: trace.len() as u32,
                results: result.into_iter().collect(),
                access,
            });
        };
        let src = bits(&mut a, 64, if decoder { 0x111 } else { 0x114 });
        emit(
            instr(Operation::Load(access(8)), &[Imm(src)], Some(bind(1, 8))),
            Some(value),
            vec![value],
        );
        let dst = if decoder { 18 } else { 16 };
        for j in 0..2 {
            let at = bits(&mut a, 64, 0x100 + (dst + j) as u128);
            let (arg, x) = if j == 0 && !decoder {
                (Imm(two), two)
            } else {
                (V(1), value)
            };
            emit(
                instr(Operation::Store(access(8)), &[Imm(at), arg], None),
                None,
                vec![x],
            );
            env.memory[dst + j] = x;
        }
        emit(
            instr(Operation::Load(access(64)), &[Imm(sp)], Some(bind(2, 64))),
            Some(token),
            input.memory[..8].to_vec(),
        );
        emit(
            instr(Operation::WriteReg(0), &[Imm(top)], None),
            None,
            vec![],
        );
        env.regs[0] = top;
        let mut body = block(
            code,
            Terminator::Transfer {
                context: Imm(bits(&mut a, 32, 0)),
                target: V(2),
            },
        );
        body.updates.push(Update {
            ordinal: 0,
            slot: 1,
            from: if decoder {
                Source::Ghost(0)
            } else {
                Source::Register(2)
            },
        });
        let mut callee = procedure(vec![body], input.clone());
        callee.domain = Some(domain);
        callee.imports = 1;
        callee.exports.push(1);
        callee.original.pc = pc as u64;
        callee.original.abi = Some(abi.clone());
        callee.cells = cells(0x100, 22, false);
        callee.cells[dst].write = true;
        callee.cells[dst + 1].write = true;
        callee.post_memory.push(Universal {
            base: 0x100 + dst as u64,
            bound: 2,
            values: env.memory[dst..dst + 2].to_vec(),
        });
        let mut ret = exit(2);
        ret.ghosts.push((1, value));
        let mut child = phase(0, input, z, &[], vec![ret]);
        child.instructions = trace;
        add(&mut a, callee, vec![child]);
        let summary = Summary {
            registers: env.regs.clone(),
            memory: env.memory.clone(),
            exports: vec![value],
        };
        a.inductions[i].summary = Some(summary.clone());
        a.inductions[i].seed.push((DeclId(0), seed));
        let cont = i as u32 + 1;
        let site = Site {
            resume,
            dependencies: vec![i as u32],
            imports: vec![i as u32],
            exports: vec![cont],
        };
        let call = Terminator::Call {
            context: Imm(mode),
            target: Imm(address),
            continuation: Edge {
                block: cont,
                args: vec![],
            },
            site,
        };
        caller_blocks.push(block(
            vec![
                instr(Operation::WriteReg(0), &[Imm(sp)], None),
                instr(Operation::Store(access(64)), &[Imm(sp), Imm(token)], None),
            ],
            call,
        ));
        let mut outgoing = next(cont, cont);
        outgoing.call = Some(Invocation {
            callee: i as u32,
            context: i as u32,
            actuals: vec![two, value],
            imports: vec![value],
            bindings: vec![],
            requires: Some((domain, Evidence::Direct)),
            post: summary,
        });
        let mut node = phase(i as u32, caller.clone(), z, &[None, None], vec![outgoing]);
        node.instructions[1].access = env.memory[..8].to_vec();
        caller_phases.push(node);
        caller.memory = env.memory;
        caller.ghosts[i + 1] = value;
    }
    caller_blocks.push(block(
        vec![instr(Operation::WriteReg(0), &[Imm(popped)], None)],
        Terminator::Transfer {
            context: Imm(mode),
            target: Imm(outer),
        },
    ));
    caller_phases.push(phase(n as u32, caller.clone(), z, &[None], vec![exit(2)]));
    let mut p = procedure(caller_blocks, base);
    p.domain = Some(domain);
    p.original.pc = 0x90;
    p.original.abi = Some(abi);
    p.cells = cells(0x100, 22, false);
    for cell in &mut p.cells[..8] {
        cell.write = true;
    }
    for cell in &mut p.cells[16..20] {
        cell.write = true;
    }
    let dst = if decode { 18 } else { 16 };
    p.post_memory.push(Universal {
        base: 0x100 + dst as u64,
        bound: 2,
        values: if decode {
            vec![value, value]
        } else {
            vec![two, value]
        },
    });
    add(&mut a, p, caller_phases);
    a.inductions[n].seed.push((DeclId(0), seed));
    a
}

fn lift(a: &mut Artifact) {
    for p in &mut a.problem.subjects {
        p.original.image = Some(Image {
            base: 0,
            bytes: vec![0x90; 0x100],
        });
    }
}

#[test]
fn root_cannot_shadow_its_callee_with_a_different_body() {
    let mut a = calls(1, false);
    let alias = |m: &mut Artifact| {
        m.problem.subjects[1].original.pc = m.problem.subjects[0].original.pc;
    };
    accept(&a);
    semantic_bad(&a, alias);
    lift(&mut a);
    accept(&a);
    semantic_bad(&a, alias);
}

#[test]
fn one_target_can_have_two_contracts_but_not_two_original_bodies() {
    let mut repeated = calls(2, false);
    let subjects = &mut repeated.problem.subjects;
    subjects[1].original = subjects[0].original.clone();
    assert_ne!(subjects[0].entry, subjects[1].entry);
    accept(&repeated);

    // Both calls and both summaries check independently, but the encoder
    // and decoder cannot occupy the very same address in this program.
    let mut pair = calls(2, true);
    for lifted in [false, true] {
        if lifted {
            lift(&mut pair);
        }
        accept(&pair);
        semantic_bad(&pair, |m| {
            m.problem.subjects[1].original.pc = m.problem.subjects[0].original.pc;
            let blocks = &mut m.problem.subjects[2].original.blocks;
            let Terminator::Call {
                target: address, ..
            } = blocks[0].term
            else {
                panic!("first call")
            };
            let Terminator::Call { target, site, .. } = &mut blocks[1].term else {
                panic!("second call")
            };
            *target = address;
            site.dependencies = vec![0, 1];
        });
    }
}

#[test]
fn target_literals_compare_by_width_and_bits_but_ssa_names_are_nominal() {
    let mut a = calls(2, false);
    let address = |i: usize| {
        let Imm(id) = a.problem.subjects[i].original.blocks[0].instructions[0].args[0] else {
            panic!("load address")
        };
        id
    };
    let (x, y) = (address(0), address(1));
    assert_ne!(x, y);
    assert_eq!(
        a.problem.expressions[x.0 as usize],
        a.problem.expressions[y.0 as usize]
    );
    accept(&a);

    // Both addresses hold the same symbolic byte. Changing the address or
    // just the width (with identical little-endian bytes) changes the body.
    for (width, address) in [(64, 0x115), (63, 0x114)] {
        semantic_bad(&a, |m| {
            let alias = bits(m, width, address);
            m.problem.subjects[1].original.blocks[0].instructions[0].args[0] = Imm(alias);
        });
    }

    // Two SSA definitions of the same value are not interchangeable when
    // identifying the body, even if they return the same machine context.
    for i in 0..2 {
        let zero = bits(&mut a, 32, 0);
        let b = &mut a.problem.subjects[i].original.blocks[0];
        let steps = &mut a.inductions[i].phases[0].instructions;
        for id in [3, 4] {
            b.instructions
                .push(instr(Operation::Constant(zero), &[], Some(bind(id, 32))));
            steps.push(InstructionDerivation {
                ordinal: steps.len() as u32,
                results: vec![zero],
                access: vec![],
            });
        }
        let Terminator::Transfer { context, .. } = &mut b.term else {
            panic!("return")
        };
        *context = V(3);
    }
    accept(&a);
    semantic_bad(&a, |m| {
        let Terminator::Transfer { context, .. } =
            &mut m.problem.subjects[1].original.blocks[0].term
        else {
            panic!("return")
        };
        *context = V(4);
    });
}

#[test]
fn call_export_cannot_overwrite_an_edge_update() {
    let mut a = calls(1, false);
    let zero = a.problem.subjects[1].entry.ghosts[2];
    a.problem.subjects[1].original.blocks[0]
        .updates
        .push(Update {
            ordinal: 0,
            slot: 2,
            from: Source::Ghost(2),
        });
    a.inductions[1].phases[0].outgoing[0].ghosts.push((2, zero));
    accept(&a);
    // The witness used to overwrite this correctly derived zero before
    // preservation, leaving the continuation equal to the expected state.
    semantic_bad(&a, |m| {
        m.problem.subjects[1].original.blocks[0].updates[0].slot = 1;
        m.inductions[1].phases[0].outgoing[0].ghosts[0].0 = 1;
    });
}

#[test]
fn lifted_resumes_and_return_targets_must_be_canonical_even_with_matching_tokens() {
    const BAD: u64 = 0x0000_8000_0000_0011;
    for (resume, outer) in [(BAD, 0x3333), (0x11, BAD)] {
        let a = calls_with_returns(1, false, resume, outer);
        assert_eq!(accept(&a).grade(), Grade::SuppliedIr);
        semantic_bad(&a, lift);
    }
    let mut a = calls_with_returns(1, false, 0x0000_7fff_ffff_ffff, 0xffff_8000_0000_0000);
    lift(&mut a);
    assert_eq!(accept(&a).grade(), Grade::LiftedIr);
    // Check the site itself independently of the return-token check.
    let blocks = &mut a.problem.subjects[1].original.blocks;
    blocks.push(blocks[0].clone());
    accept(&a);
    semantic_bad(&a, |m| {
        let Terminator::Call { site, .. } = &mut m.problem.subjects[1].original.blocks[2].term
        else {
            panic!("unused call")
        };
        site.resume = BAD;
    });
}

#[test]
fn finite_cell_call_rejects_quantified_requested_precondition() {
    use ir_cert_check::induction::{
        Contract, ContractPlan, Derivation, Entailment, Fact, Forall, Generalization,
        Inhabitation, PhaseProof, Predicate, WitnessKind,
    };
    let mut a = calls(1, false);
    let yes = expr(&mut a, Sort::Bool, Op::Bool(true), &[]);
    let j = DeclId(a.problem.declarations.len() as u32);
    a.problem.declarations.push(Declaration {
        name: "j".into(),
        sort: bv(64),
        ownership: Ownership::Mutable,
    });
    let index = expr(&mut a, bv(64), Op::Var(j), &[]);
    let one = bits(&mut a, 64, 1);
    let guard = expr(&mut a, Sort::Bool, Op::Ult, &[index, one]);
    let u = Forall {
        index_sort: bv(64),
        binder: j,
        guard,
        body: guard,
    };
    let eigen_id = DeclId(a.problem.declarations.len() as u32);
    let eigen_decl = Declaration {
        name: "e".into(),
        sort: bv(64),
        ownership: Ownership::Auxiliary,
    };
    let eigen = Expr {
        sort: bv(64),
        op: Op::Var(eigen_id),
        args: vec![],
    };
    let eigen_expr = ExprId(a.problem.expressions.len() as u32);
    let g = Expr {
        sort: Sort::Bool,
        op: Op::Ult,
        args: vec![eigen_expr, one],
    };
    let g_expr = ExprId(eigen_expr.0 + 1);
    let domain = a.problem.subjects[0].domain.expect("callee domain");
    let mut t = v3(a, &[0, 0]);
    t.proof_declarations.push(eigen_decl);
    t.theorem.extension = vec![eigen, g];
    t.contracts = vec![Contract::default(); 2];
    t.contracts[0].plan = Some(ContractPlan {
        requested: vec![u],
        required: Predicate {
            scalar: yes,
            universal: vec![],
        },
    });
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
                    arms: vec![Default::default(); q.outgoing.len()],
                    ..Default::default()
                })
                .collect(),
        })
        .collect();
    t.derivations[0].inhabitation = Some(Inhabitation {
        kind: WitnessKind::Entry,
        seed: domain,
        scalar: Evidence::Direct,
        requested: vec![Generalization {
            eigen: eigen_expr,
            guard: g_expr,
            instances: vec![],
            body: Fact {
                term: g_expr,
                evidence: Evidence::Direct,
            },
        }],
        instances: vec![],
        required: Entailment {
            scalar: Fact {
                term: yes,
                evidence: Evidence::Direct,
            },
            universal: vec![],
        },
    });
    let err = verify_v3(&t).expect_err("finite-cell call with requested universal must fail");
    assert!(
        err.to_string()
            .contains("quantified precondition on finite-cell call"),
        "unexpected error: {err}"
    );
}

#[test]
fn six_stack_call_target_actuals_precondition_and_dependency() {
    let a = calls(1, false);
    accept(&a);
    semantic_bad(&a, |m| {
        if let Terminator::Call { site, .. } = &mut m.problem.subjects[1].original.blocks[0].term {
            site.dependencies = vec![1];
        }
    });
    semantic_bad(&a, |m| m.problem.goal = Goal::Procedure(0));
    reject(&a, |m| {
        m.inductions[1].phases[0].outgoing[0]
            .call
            .as_mut()
            .expect("call")
            .actuals
            .swap(0, 1)
    });
    reject(&a, |m| {
        m.inductions[1].phases[0].outgoing[0]
            .call
            .as_mut()
            .expect("call")
            .callee = 1
    });
    reject(&a, |m| {
        m.inductions[1].phases[0].outgoing[0]
            .call
            .as_mut()
            .expect("call")
            .requires = None
    });
    reject(&a, |m| m.inductions[0].seed.clear());
    semantic_bad(&a, |m| {
        if let Terminator::Call { site, .. } = &mut m.problem.subjects[1].original.blocks[0].term {
            site.resume += 1;
        }
    });
    semantic_bad(&a, |m| m.problem.subjects[0].original.pc += 1);
}

#[test]
fn seven_repeated_machine_calls_do_not_reopen_the_first_output() {
    let a = calls(2, false);
    accept(&a);
    reject(&a, |m| {
        m.inductions[2].phases[1].outgoing[0]
            .call
            .as_mut()
            .expect("second")
            .context = 0
    });
    reject(&a, |m| {
        let old = m.inductions[2].phases[0].outgoing[0].call.clone();
        m.inductions[2].phases[1].outgoing[0].call = old;
    });
    reject(&a, |m| {
        m.inductions[2].phases[1].outgoing[0]
            .call
            .as_mut()
            .expect("second")
            .post
            .memory
            .swap(0, 1)
    });
}

#[test]
fn eight_export_import_opening_is_not_a_free_assumption() {
    let mut a = calls(2, false);
    // Distinct declaration identities on the two sides. The callee
    // exports its import via a local; the caller must open its image.
    let (d, formal) = var(&mut a, 8, Ownership::ImmutableFormal);
    let value = a.problem.subjects[0].entry.ghosts[0];
    a.problem.subjects[0].entry.ghosts[0] = formal;
    a.problem.subjects[0].original.blocks[0].updates[0].from = Source::Ghost(0);
    a.inductions[0].phases[0].entry_env.ghosts[0] = formal;
    a.inductions[0].phases[0].outgoing[0].ghosts[0].1 = formal;
    a.inductions[0].summary.as_mut().expect("callee").exports[0] = formal;
    a.inductions[2].phases[0].outgoing[0]
        .call
        .as_mut()
        .expect("first")
        .bindings = vec![(d, value)];
    accept(&a);
    reject(&a, |m| {
        m.inductions[2].phases[0].outgoing[0]
            .call
            .as_mut()
            .expect("first")
            .bindings[0]
            .1 = ExprId(0)
    });
    reject(&a, |m| {
        m.inductions[0].phases[0].outgoing[0].ghosts[0].1 = ExprId(0)
    });
    reject(&a, |m| {
        m.inductions[0].summary.as_mut().expect("summary").exports[0] = ExprId(0)
    });
    reject(&a, |m| {
        m.inductions[2].phases[1].outgoing[0]
            .call
            .as_mut()
            .expect("second")
            .imports[0] = ExprId(0)
    });
    reject(&a, |m| {
        m.inductions[2].phases[0].outgoing[0]
            .call
            .as_mut()
            .expect("first")
            .post
            .exports[0] = ExprId(0)
    });
}

#[test]
fn ten_separate_call_rle_two_equal_symbolic_bytes_transport_and_frame() {
    let a = calls(2, true);
    accept(&a);
    semantic_bad(&a, |m| m.problem.subjects[2].cells[18].write = false);
    semantic_bad(&a, |m| m.problem.subjects[1].post_memory[0].bound = 1);
    semantic_bad(&a, |m| {
        m.problem.subjects[2].post_memory[0].values[1] = ExprId(0)
    });
    reject(&a, |m| {
        m.inductions[2].phases[1].outgoing[0]
            .call
            .as_mut()
            .expect("decoder")
            .post
            .memory
            .swap(18, 15)
    });
    reject(&a, |m| {
        m.inductions[2].phases[2].entry_env.memory[20] = ExprId(0)
    });
}

fn crc_step(a: &mut Artifact, state: ExprId, byte: ExprId, one: ExprId, poly: ExprId) -> ExprId {
    let b = expr(a, bv(32), Op::ZeroExtend(24), &[byte]);
    let mut x = expr(a, bv(32), Op::BvXor, &[state, b]);
    for _ in 0..8 {
        let lo = expr(a, bv(1), Op::Extract { high: 0, low: 0 }, &[x]);
        let mask = expr(a, bv(32), Op::SignExtend(31), &[lo]);
        let terms = expr(a, bv(32), Op::BvAnd, &[mask, poly]);
        let shifted = expr(a, bv(32), Op::Lshr, &[x, one]);
        x = expr(a, bv(32), Op::BvXor, &[shifted, terms]);
    }
    x
}
fn crc_lanes(a: &mut Artifact, input: &[ExprId], constants: [ExprId; 4]) -> (ExprId, ExprId) {
    let [init, zero, one, poly] = constants;
    let mut fold = init;
    for (i, &byte) in input.iter().enumerate() {
        let mut lane = crc_step(a, init, byte, one, poly);
        for _ in i + 1..input.len() {
            lane = crc_step(a, lane, zero, one, poly);
        }
        fold = expr(a, bv(32), Op::BvXor, &[fold, lane]);
    }
    let mut serial = init;
    for &byte in input {
        serial = crc_step(a, serial, byte, one, poly);
    }
    (fold, serial)
}

// Producer's atom order for the restricted reflected CRC expression language.
fn crc_atoms(a: &Artifact, root: ExprId) -> Vec<Bit> {
    let mut seen = std::collections::BTreeSet::new();
    let mut atoms = vec![];
    let mut todo = (0..32).map(|bit| (root, bit)).collect::<Vec<_>>();
    while let Some((id, i)) = todo.pop() {
        if !seen.insert((id.0, i)) {
            continue;
        }
        let e = &a.problem.expressions[id.0 as usize];
        if matches!(e.op, Op::Var(_)) {
            atoms.push(Bit { expr: id, bit: i });
        } else if e.op == Op::BvXor {
            todo.push((e.args[1], i));
            todo.push((e.args[0], i));
        } else if e.op == Op::BvAnd {
            if 0x82f6_3b78u32 & (1 << i) != 0 {
                todo.push((e.args[0], i));
            }
        } else if e.op == Op::Lshr {
            if i < 31 {
                todo.push((e.args[0], i + 1));
            }
        } else if e.op == Op::ZeroExtend(24) {
            if i < 8 {
                todo.push((e.args[0], i));
            }
        } else if !matches!(e.op, Op::Bits(_)) {
            todo.push((e.args[0], 0));
        }
    }
    atoms
}

#[test]
fn nine_four_lane_crc32c_open_gf2_lemma_instantiated_at_monitor_exit() {
    let mut a = raw();
    let init = bits(&mut a, 32, 0);
    let zero = bits(&mut a, 8, 0);
    let one = bits(&mut a, 32, 1);
    let poly = bits(&mut a, 32, 0x82f6_3b78);
    let params = (0..4)
        .map(|_| var(&mut a, 8, Ownership::ImmutableFormal))
        .collect::<Vec<_>>();
    let constants = [init, zero, one, poly];
    let (left, right) = crc_lanes(
        &mut a,
        &params.iter().map(|p| p.1).collect::<Vec<_>>(),
        constants,
    );
    let atoms = crc_atoms(&a, left);
    assert_eq!(atoms.len(), 32);
    let lemma = affine(&mut a, left, right, 32, atoms);
    let (s, state) = var(&mut a, 32, Ownership::Mutable);
    let (b, byte) = var(&mut a, 8, Ownership::Mutable);
    let step = crc_step(&mut a, state, byte, one, poly);
    let data = [0x31, 0xb7, 0xa1, 0x05];
    let input = data.map(|n| bits(&mut a, 8, n));
    let first = a.problem.expressions.len();
    let (fold, serial) = crc_lanes(&mut a, &input, constants);
    let application = proof(
        &mut a,
        fold,
        serial,
        Rule::Instantiate {
            proof: lemma,
            bindings: params.iter().zip(input).map(|(p, x)| (p.0, x)).collect(),
        },
    );
    let mut crc = 0u32;
    let mut consume = vec![];
    for (i, x) in data.into_iter().enumerate() {
        crc ^= x as u32;
        for _ in 0..8 {
            crc = (crc >> 1) ^ (0x82f6_3b78 & 0u32.wrapping_sub(crc & 1));
        }
        consume.push(Consumption {
            address: 100 + i as u64,
            next: bits(&mut a, 32, crc.into()),
        });
    }
    let final_state = consume[3].next;
    let evaluate = affine(&mut a, serial, final_state, 32, vec![]);
    let final_eq = proof(
        &mut a,
        fold,
        final_state,
        Rule::Trans(application, evaluate),
    );
    let entry = Environment {
        regs: vec![init],
        memory: input.to_vec(),
        monitor: Some(Point {
            cursor: 0,
            state: init,
        }),
        ..Environment::default()
    };
    let mut code = vec![];
    let mut trace = vec![];
    for (i, x) in input.into_iter().enumerate() {
        let addr = bits(&mut a, 64, 100 + i as u128);
        code.push(instr(
            Operation::Load(access(8)),
            &[Imm(addr)],
            Some(bind(x.0, 8)),
        ));
        trace.push(InstructionDerivation {
            ordinal: i as u32,
            results: vec![x],
            access: vec![x],
        });
    }
    for (i, e) in a.problem.expressions[..=fold.0 as usize]
        .iter()
        .enumerate()
        .skip(first)
    {
        let op = if e.op == Op::ZeroExtend(24) {
            Operation::ZeroExtend
        } else if e.op == Op::SignExtend(31) {
            Operation::SignExtend
        } else if e.op == Op::BvXor {
            Operation::Word(15)
        } else if e.op == Op::BvAnd {
            Operation::Word(13)
        } else if e.op == Op::Lshr {
            Operation::Word(24)
        } else {
            assert!(matches!(e.op, Op::Extract { high: 0, low: 0 }));
            Operation::Extract(0)
        };
        let args = e
            .args
            .iter()
            .map(|&x| {
                if constants.contains(&x) {
                    Imm(x)
                } else {
                    V(x.0)
                }
            })
            .collect::<Vec<_>>();
        let Sort::Bv(w) = e.sort else { panic!("word") };
        code.push(instr(op, &args, Some(bind(i as u32, w.get()))));
        trace.push(InstructionDerivation {
            ordinal: trace.len() as u32,
            results: vec![ExprId(i as u32)],
            access: vec![],
        });
    }
    code.push(instr(Operation::WriteReg(0), &[V(fold.0)], None));
    trace.push(InstructionDerivation {
        ordinal: trace.len() as u32,
        results: vec![],
        access: vec![],
    });
    let mut out = arm(None, Conclusion::Exit(vec![Evidence::Core(final_eq)]));
    out.consume = consume;
    let mut node = phase(0, entry.clone(), init, &[], vec![out]);
    node.instructions = trace;
    let mut p = procedure(vec![block(code, Terminator::Return(vec![]))], entry);
    p.cells = cells(100, 4, false);
    p.reference = Some(Reference {
        base: 100,
        length: 4,
        initial: init,
        state: s,
        byte: b,
        step,
        observe: state,
        result: 0,
    });
    add(&mut a, p, vec![node]);
    accept(&a);
    reject(&a, |m| {
        m.inductions[0].phases[0].outgoing[0].consume[1].next = init
    });
    reject(&a, |m| {
        let Rule::Instantiate { bindings, .. } = &mut m.proofs[1].rule else {
            panic!("lemma")
        };
        let x = bindings[1].1;
        bindings[0].1 = x;
    });
    reject(&a, |m| {
        let Rule::Affine(g) = &mut m.proofs[0].rule else {
            panic!("GF2")
        };
        g.shared_atoms.swap(0, 1);
    });
    semantic_bad(&a, |m| {
        m.problem.subjects[0]
            .reference
            .as_mut()
            .expect("reference")
            .step = state
    });
}

fn scalar_and_packed_simulation() -> Artifact {
    let mut a = raw();
    let initial = bits(&mut a, 8, 0);
    let (s, state) = var(&mut a, 8, Ownership::Mutable);
    let (b, byte) = var(&mut a, 8, Ownership::Mutable);
    let step = expr(&mut a, bv(8), Op::BvXor, &[state, byte]);
    let data: [u8; 16] = std::array::from_fn(|i| (3 * i + 7) as u8);
    let bytes = data.map(|x| bits(&mut a, 8, x.into()));
    let packed = bits(&mut a, 128, u128::from_le_bytes(data));
    let entry = Environment {
        regs: vec![initial],
        memory: bytes.to_vec(),
        monitor: Some(Point {
            cursor: 0,
            state: initial,
        }),
        ..Environment::default()
    };
    for simd in [false, true] {
        let mut code = vec![];
        let mut trace = vec![];
        let mut emit = |instruction, result: Option<ExprId>, access: Vec<ExprId>| {
            code.push(instruction);
            trace.push(InstructionDerivation {
                ordinal: trace.len() as u32,
                results: result.into_iter().collect(),
                access,
            });
        };
        if simd {
            let at = bits(&mut a, 64, 100);
            emit(
                instr(Operation::Load(access(128)), &[Imm(at)], Some(bind(0, 128))),
                Some(packed),
                bytes.to_vec(),
            );
        }
        let mut x = 0u8;
        let mut acc = Imm(initial);
        let mut out = exit(1);
        for (i, y) in data.iter().enumerate() {
            let id = i as u32 * 2 + 1;
            if simd {
                emit(
                    instr(
                        Operation::Extract((i * 8) as u16),
                        &[V(0)],
                        Some(bind(id, 8)),
                    ),
                    Some(bytes[i]),
                    vec![],
                );
            } else {
                let address = bits(&mut a, 64, 100 + i as u128);
                emit(
                    instr(
                        Operation::Load(access(8)),
                        &[Imm(address)],
                        Some(bind(id, 8)),
                    ),
                    Some(bytes[i]),
                    vec![bytes[i]],
                );
            }
            x ^= y;
            let next = bits(&mut a, 8, x.into());
            emit(
                instr(Operation::Word(15), &[acc, V(id)], Some(bind(id + 1, 8))),
                Some(next),
                vec![],
            );
            acc = V(id + 1);
            out.consume.push(Consumption {
                address: 100 + i as u64,
                next,
            });
        }
        emit(instr(Operation::WriteReg(0), &[acc], None), None, vec![]);
        let mut p = procedure(vec![block(code, Terminator::Return(vec![]))], entry.clone());
        p.cells = cells(100, 16, false);
        p.original.pc = if simd { 0x20 } else { 0x10 };
        p.reference = Some(Reference {
            base: 100,
            length: 16,
            initial,
            state: s,
            byte: b,
            step,
            observe: state,
            result: 0,
        });
        let mut node = phase(0, entry.clone(), initial, &[], vec![out]);
        node.instructions = trace;
        add(&mut a, p, vec![node]);
    }
    a.problem.goal = Goal::Simulation { left: 0, right: 1 };
    a
}

#[test]
fn call_free_simulation_roots_can_share_an_entry_pc() {
    let mut a = scalar_and_packed_simulation();
    a.problem.subjects[1].original.pc = a.problem.subjects[0].original.pc;
    assert_eq!(accept(&a).grade(), Grade::SuppliedIr);
}

#[test]
fn eleven_scalar_and_packed_simulation_requires_the_same_deterministic_reference() {
    let mut a = scalar_and_packed_simulation();
    accept(&a);
    reject(&a, |m| {
        m.inductions[1].phases[0].outgoing[0].consume.swap(3, 4)
    });
    let reference = a.problem.subjects[0].reference.as_ref().expect("reference");
    let initial = reference.initial;
    let [state, byte] = a.problem.expressions[reference.step.0 as usize].args[..] else {
        panic!("binary reference step")
    };
    let alternate = expr(&mut a, bv(8), Op::BvXor, &[byte, state]);
    // Both refinements remain valid; nominal reference identity still differs.
    semantic_bad(&a, |m| {
        m.problem.subjects[1]
            .reference
            .as_mut()
            .expect("reference")
            .step = alternate
    });
    semantic_bad(&a, |m| m.problem.subjects[1].original.context = 1);
    reject(&a, |m| {
        m.problem.subjects[1]
            .reference
            .as_mut()
            .expect("reference")
            .observe = initial
    });
}
