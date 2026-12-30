//! Standalone v3 fixtures: the original op, its operand order, the access
//! contract and observations live in the independent statement frame.
use super::*;
use ir_cert_check::array::ArrayRule;

fn word(a: &mut Artifact, w: u16, bytes: Vec<u8>) -> ExprId {
    expr(
        a,
        bv(w),
        Op::Bits(CheckedBitVector::new(nz(w), bytes).expect("canonical LE")),
        &[],
    )
}

fn dag(a: &Artifact) -> TypedDag<'_> {
    TypedDag::check(
        &a.problem.declarations,
        &a.problem.expressions,
        &mut CheckerBudget::new(CheckerLimits::default()),
    )
    .expect("typed input")
}

fn expanded(a: &mut Artifact, op: Operation, args: &[ExprId]) -> Vec<ExprId> {
    let result = Expansion::scalar(
        &dag(a),
        op,
        args,
        &mut CheckerBudget::new(CheckerLimits::default()),
    )
    .expect("expansion");
    a.problem.expressions.extend(result.nodes);
    result.results
}

fn width(a: &Artifact, x: ExprId) -> u16 {
    let Sort::Bv(w) = a.problem.expressions[x.0 as usize].sort else {
        panic!("word")
    };
    w.get()
}

fn run_scalar(
    op: Operation,
    inputs: &[(u16, Vec<u8>)],
    outputs: &[(u16, Vec<u8>)],
) -> theorem_v3::Artifact {
    let mut a = raw();
    let mut entry = Environment::default();
    let mut seed = Vec::new();
    let mut args = Vec::new();
    for (i, (w, data)) in inputs.iter().enumerate() {
        let (d, x) = var(&mut a, *w, Ownership::ImmutableFormal);
        seed.push((d, word(&mut a, *w, data.clone())));
        entry.ssa.push((i as u32, x));
        args.push(x);
    }
    let results = expanded(&mut a, op, &args);
    let ids = (0..results.len())
        .map(|i| 10 + i as u32)
        .collect::<Vec<_>>();
    let code = Instruction {
        op,
        args: (0..args.len() as u32).map(V).collect(),
        results: ids
            .iter()
            .zip(&results)
            .map(|(&id, &x)| bind(id, width(&a, x)))
            .collect(),
    };
    let mut p = procedure(
        vec![block(
            vec![code],
            Terminator::Return(ids.into_iter().map(V).collect()),
        )],
        entry.clone(),
    );
    p.original.parameters = entry
        .ssa
        .iter()
        .map(|&(i, x)| bind(i, width(&a, x)))
        .collect();
    p.original.returns = results.iter().map(|&x| width(&a, x)).collect();
    p.post_return = results.clone();
    let mut phase = phase(0, entry, args[0], &[None], vec![exit(results.len())]);
    phase.instructions[0].results = results.clone();
    add(&mut a, p, vec![phase]);
    let mut t = v3(a, &[0]);
    // Universal theorem first, with no restriction to the sample.
    verify_v3(&t).expect("universally checked original opcode");
    // Independently computed examples also exercise concrete evaluation of
    // the entire expanded core, including high bits and all output flags.
    assert_eq!(results.len(), outputs.len());
    let mut domain = expr(&mut t.theorem, Sort::Bool, Op::Bool(true), &[]);
    for (&x, (w, data)) in results.iter().zip(outputs) {
        let y = word(&mut t.theorem, *w, data.clone());
        let eq = expr(&mut t.theorem, Sort::Bool, Op::Eq, &[x, y]);
        domain = expr(&mut t.theorem, Sort::Bool, Op::And, &[domain, eq]);
    }
    t.theorem.problem.subjects[0].domain = Some(domain);
    t.theorem.inductions[0].seed = seed;
    verify_v3(&t).expect("checked concrete example");
    t.theorem.problem.subjects[0].domain = None;
    t.theorem.inductions[0].seed.clear();
    t
}

fn invalid(t: &theorem_v3::Artifact) {
    let packet = symbolic::encode(t).expect("packet");
    let e = theorem_v3::verify(&statement_v3(t), &packet, CheckerLimits::default())
        .expect_err("rejected semantic mutation");
    assert!(
        matches!(e.kind, ErrorKind::InvalidRule | ErrorKind::Malformed),
        "{e}"
    );
}

#[test]
fn literal_carry_and_borrow_require_a_representable_extra_bit() {
    for op in [Operation::AddCarry, Operation::SubBorrow] {
        for w in [u16::MAX - 1, u16::MAX] {
            let mut a = raw();
            let zero = word(&mut a, w, vec![0; usize::from(w).div_ceil(8)]);
            let flag = bits(&mut a, 1, 0);
            let code = Instruction {
                op,
                args: vec![Imm(zero), Imm(zero), Imm(flag)],
                results: vec![bind(0, w), bind(1, 1), bind(2, 1)],
            };
            let mut p = procedure(
                vec![block(
                    vec![code],
                    Terminator::Return(vec![V(0), V(1), V(2)]),
                )],
                Environment::default(),
            );
            p.original.returns = vec![w, 1, 1];
            p.post_return = vec![zero, flag, flag];
            let mut ph = phase(
                0,
                Environment::default(),
                flag,
                &[Some(zero)],
                vec![exit(3)],
            );
            ph.instructions[0].results.extend([flag, flag]);
            add(&mut a, p, vec![ph]);
            let result = verify_v3(&v3(a, &[0]));
            if w == u16::MAX {
                assert_eq!(
                    result.expect_err("cannot widen").reason,
                    "carry width overflow"
                );
            } else {
                result.expect("last representable carry width");
            }
        }
    }
}

#[test]
fn adc_sbb_select_and_balanced_popcount_keep_every_bit() {
    for w in [129u16, 256, 512] {
        let size = usize::from(w).div_ceil(8);
        let mut max = vec![255; size];
        max[size - 1] >>= 7 - (w - 1) % 8;
        let zero = (w, vec![0; size]);
        let bit = (1, vec![1]);
        let clear = (1, vec![0]);
        let all = (w, max.clone());
        let mut adc = run_scalar(
            Operation::AddCarry,
            &[all.clone(), zero.clone(), bit.clone()],
            &[zero.clone(), bit.clone(), clear.clone()],
        );
        adc.theorem.inductions[0].phases[0].instructions[0]
            .results
            .swap(1, 2);
        invalid(&adc);
        let mut sbb = run_scalar(
            Operation::SubBorrow,
            &[zero.clone(), zero.clone(), bit.clone()],
            &[all.clone(), bit.clone(), clear.clone()],
        );
        sbb.theorem.problem.subjects[0].original.blocks[0].instructions[0].op = Operation::AddCarry;
        invalid(&sbb);
        let mut min = vec![0; size];
        min[size - 1] = 1 << ((w - 1) % 8);
        let mut positive = max;
        positive[size - 1] ^= min[size - 1];
        run_scalar(
            Operation::AddCarry,
            &[(w, positive.clone()), zero.clone(), bit.clone()],
            &[(w, min.clone()), clear.clone(), bit.clone()],
        );
        run_scalar(
            Operation::SubBorrow,
            &[(w, min), zero.clone(), bit.clone()],
            &[(w, positive), clear.clone(), bit.clone()],
        );
        let mut count = vec![0; size];
        count[..2].copy_from_slice(&w.to_le_bytes());
        let mut pop = run_scalar(
            Operation::PopCount,
            std::slice::from_ref(&all),
            &[(w, count)],
        );
        let root = pop.theorem.problem.subjects[0].post_return[0];
        pop.theorem.problem.expressions[root.0 as usize].op = Op::Sub;
        invalid(&pop);
        let mut sel = run_scalar(
            Operation::Select,
            &[bit.clone(), all.clone(), zero.clone()],
            std::slice::from_ref(&all),
        );
        sel.theorem.problem.subjects[0].original.blocks[0].instructions[0]
            .args
            .swap(1, 2);
        invalid(&sel);
        run_scalar(Operation::NotEqual, &[all, zero], &[bit]);
    }
    let mut a = raw();
    let (_, x) = var(&mut a, u16::MAX, Ownership::ImmutableFormal);
    let c = bits(&mut a, 1, 1);
    for op in [Operation::AddCarry, Operation::SubBorrow] {
        assert_eq!(
            Expansion::scalar(
                &dag(&a),
                op,
                &[x, x, c],
                &mut CheckerBudget::new(CheckerLimits::default())
            )
            .expect_err("no wrapping width")
            .reason,
            "carry width overflow"
        );
    }
}

#[test]
fn byte_selection_is_not_pshufb_and_lane_order_is_observable() {
    for w in [8u16, 256, 512, 2056] {
        let n = usize::from(w / 8);
        let source: Vec<_> = (0..n).map(|i| (i as u8).wrapping_add(17)).collect();
        let indices: Vec<_> = [0, 32, 1, 255, 128, 64, 31, 16]
            .into_iter()
            .cycle()
            .take(n)
            .collect();
        let selected = indices
            .iter()
            .map(|&i| source.get(usize::from(i)).copied().unwrap_or(0))
            .collect();
        let mut t = run_scalar(
            Operation::ByteSelect,
            &[(w, source.clone()), (w, indices.clone())],
            &[(w, selected)],
        );
        let shift = t
            .theorem
            .problem
            .expressions
            .iter_mut()
            .find(|e| e.op == Op::Shl)
            .expect("index times eight");
        shift.op = Op::Lshr;
        invalid(&t);
        if w > 8 {
            let sums = source
                .iter()
                .zip(&indices)
                .map(|(&x, &y)| x.wrapping_add(y))
                .collect();
            let mut t = run_scalar(
                Operation::LaneMap { lane: 8, op: 16 },
                &[(w, source), (w, indices)],
                &[(w, sums)],
            );
            let first = t
                .theorem
                .problem
                .expressions
                .iter_mut()
                .find(|e| e.op == Op::Concat)
                .expect("lanes");
            first.args.reverse();
            invalid(&t);
        }
    }
    let mut a = raw();
    let (_, x) = var(&mut a, 129, Ownership::ImmutableFormal);
    for op in [
        Operation::ByteSelect,
        Operation::LaneMap { lane: 8, op: 16 },
        Operation::LaneMap { lane: 0, op: 16 },
    ] {
        assert!(
            Expansion::scalar(
                &dag(&a),
                op,
                &[x, x],
                &mut CheckerBudget::new(CheckerLimits::default())
            )
            .is_err()
        );
    }
    let mut x = vec![0; 17];
    x[16] = 1;
    run_scalar(
        Operation::LaneMap { lane: 43, op: 15 },
        &[(129, x.clone()), (129, vec![0; 17])],
        &[(129, x)],
    );
}

#[test]
fn machine_and_fault_tables_have_a_distinct_wire_revision() {
    let mut a = raw();
    let x = bits(&mut a, 8, 0);
    a.problem.goal = Goal::Equation { left: x, right: x };
    a.equation = Some(proof(&mut a, x, x, Rule::Refl));
    let t = v3(a, &[]);
    let packet = symbolic::encode(&t).expect("revision 2");
    let payload = packet
        .strip_prefix(b"custom-ir-symbolic-theorem-cert-v3r2")
        .expect("versioned packet");
    verify_v3(&t).expect("revision 2 round trip");

    let old = b"custom-ir-symbolic-theorem-cert-v3";
    let mut legacy = old.to_vec();
    legacy.extend_from_slice(payload);
    let reject_old = |bytes: &[u8]| {
        let err = symbolic::decode(bytes, &mut CheckerBudget::new(CheckerLimits::default()))
            .expect_err("old profile");
        assert_eq!(
            (err.kind, err.location.section),
            (ErrorKind::Malformed, Section::Header)
        );
    };
    reject_old(&legacy); // retagged new tables
    // Restore the R102 equation layout: a one-byte statement length,
    // no machine count, and no fault count before inductions and Some(0).
    let n = usize::from(payload[0]);
    assert!(n < 128);
    assert_eq!(legacy.remove(old.len() + n), 0);
    legacy[old.len()] -= 1;
    assert_eq!(legacy.remove(legacy.len() - 4), 0);
    reject_old(&legacy);
}

fn append_response(t: &mut theorem_v3::Artifact, subject: usize, byte: u8) {
    let x = bits(&mut t.theorem, 8, byte.into());
    t.machines[subject].responses.push((7, x));
    let code = &mut t.theorem.problem.subjects[subject].original.blocks[0].instructions;
    let trace = &mut t.theorem.inductions[subject].phases[0].instructions;
    code.push(instr(
        Operation::ReadInput {
            id: 7,
            kind: InputKind::Host,
        },
        &[],
        Some(bind(100, 8)),
    ));
    trace.push(InstructionDerivation {
        ordinal: trace.len() as u32,
        results: vec![x],
        access: vec![],
    });
}

#[test]
fn host_streams_cannot_reopen_across_calls_or_monitor_simulations() {
    let calls = v3(calls(1, false), &[3, 3]);
    verify_v3(&calls).expect("ordinary ABI call");
    for subject in [0, 1] {
        let mut t = calls.clone();
        append_response(&mut t, subject, 42);
        assert_eq!(
            verify_v3(&t).expect_err("callee or caller stream").reason,
            "host responses require a standalone procedure"
        );
    }
    let mut t = v3(scalar_and_packed_simulation(), &[10, 11]);
    verify_v3(&t).expect("ordinary simulation");
    append_response(&mut t, 1, 7);
    assert_eq!(
        verify_v3(&t).expect_err("one-sided stream").reason,
        "host responses require a standalone procedure"
    );
    append_response(&mut t, 0, 8);
    assert_eq!(
        verify_v3(&t).expect_err("uncoupled responses").reason,
        "host responses require a standalone procedure"
    );
}

#[test]
fn read_input_is_a_dynamic_event_not_an_id_lookup() {
    let mut a = raw();
    let (_, x) = var(&mut a, 256, Ownership::ImmutableFormal);
    let (_, y) = var(&mut a, 256, Ownership::ImmutableFormal);
    let entry = Environment::default();
    let code = [
        InputKind::Host,
        InputKind::Undefined,
        InputKind::Host,
        InputKind::Undefined,
    ]
    .into_iter()
    .enumerate()
    .map(|(i, kind)| {
        instr(
            Operation::ReadInput { id: 7, kind },
            &[],
            Some(bind(
                i as u32,
                if kind == InputKind::Host { 256 } else { 1 },
            )),
        )
    })
    .collect();
    let mut p = procedure(
        vec![block(code, Terminator::Return(vec![V(0), V(2)]))],
        entry.clone(),
    );
    p.original.returns = vec![256, 256];
    p.post_return = vec![x, y];
    let a0 = ExprId(a.problem.expressions.len() as u32);
    let a1 = ExprId(a0.0 + 1);
    add(
        &mut a,
        p,
        vec![phase(
            0,
            entry,
            x,
            &[Some(x), Some(a0), Some(y), Some(a1)],
            vec![exit(2)],
        )],
    );
    let mut t = v3(a, &[0]);
    t.machines[0].responses = vec![(7, x), (7, y)];
    for i in 0..2 {
        t.proof_declarations.push(Declaration {
            name: format!("event{i}"),
            sort: bv(1),
            ownership: Ownership::Auxiliary,
        });
        t.theorem.extension.push(Expr {
            sort: bv(1),
            op: Op::Var(DeclId(2 + i)),
            args: vec![],
        });
    }
    verify_v3(&t).expect("ordered host, independent flags");
    for i in 0..6 {
        let mut m = t.clone();
        match i {
            0 => m.theorem.inductions[0].phases[0].instructions[3].results[0] = a0,
            1 => m.theorem.extension[1].op = Op::Var(DeclId(2)),
            2 => m.machines[0].responses.reverse(),
            3 => m.machines[0].responses[1].0 = 8,
            4 => m.machines[0].responses.push((7, y)),
            _ => {
                m.theorem.problem.subjects[0].original.blocks[0].instructions[0].results[0].width =
                    129
            }
        }
        invalid(&m);
    }
}

fn ram_var(a: &mut Artifact) -> (DeclId, ExprId) {
    let sort = Sort::Array {
        index: nz(64),
        value: nz(8),
    };
    let d = DeclId(a.problem.declarations.len() as u32);
    a.problem.declarations.push(Declaration {
        name: "entry-ram".into(),
        sort,
        ownership: Ownership::ImmutableFormal,
    });
    (d, expr(a, sort, Op::Var(d), &[]))
}

fn transfer(
    a: &mut Artifact,
    access: Access,
    ram: ExprId,
    args: &[ExprId],
    slices: &[Slice],
    coverage: Coverage,
) -> (ExprId, FaultProof) {
    let built = Expansion::transfer(
        &dag(a),
        access,
        ram,
        args,
        slices,
        coverage,
        &mut CheckerBudget::new(CheckerLimits::default()),
    )
    .expect("RAM expansion");
    a.problem.expressions.extend(built.nodes);
    (
        built.results[0],
        FaultProof {
            safe: built.safe.expect("safety"),
            coverage,
            evidence: Evidence::Direct,
        },
    )
}

fn layout(a: &mut Artifact, slices: &[Slice]) -> FaultProof {
    let built = Expansion::layout(
        &dag(a),
        slices,
        &mut CheckerBudget::new(CheckerLimits::default()),
    )
    .expect("entry layout");
    a.problem.expressions.extend(built.nodes);
    FaultProof {
        safe: built.safe.expect("geometry predicate"),
        coverage: Coverage::Layout,
        evidence: Evidence::Direct,
    }
}

fn no_access(a: &mut Artifact, ram: ExprId, measure: ExprId) {
    let entry = Environment {
        memory: vec![ram],
        ..Environment::default()
    };
    let p = procedure(
        vec![block(vec![], Terminator::Return(vec![]))],
        entry.clone(),
    );
    add(a, p, vec![phase(0, entry, measure, &[], vec![exit(0)])]);
}

#[test]
fn entry_requires_canonical_nonwrapping_slices_even_without_transfers() {
    let hole = 1u64 << 47;
    let max = u64::MAX;
    for (start, len, valid) in [
        (max, 0u128, true),
        (max, 1, true),
        (max - 1, 2, true),
        (max, 2, false),
        (hole, 0, false),
        (hole - 1, 2, false),
        (0, u128::from(max), false),
        (0, 1u128 << 64, false),
        (1, (1u128 << 64) + 1, false),
    ] {
        let mut a = raw();
        let (_, ram) = ram_var(&mut a);
        let base = bits(&mut a, 64, start.into());
        let length = bits(&mut a, 65, len);
        no_access(&mut a, ram, base);
        let mut t = v3(a, &[0]);
        t.machines[0].ram = Some(Ram {
            slices: vec![Slice {
                base,
                length,
                read: false,
                write: false,
            }],
            post: None,
        });
        if valid {
            for lifted in [false, true] {
                if lifted {
                    lift(&mut t.theorem);
                }
                let checked = verify_v3(&t).expect("canonical slice");
                assert!(
                    checked
                        .trusted_assumptions()
                        .contains(&"symbolic array RAM")
                );
                assert!(!checked.trusted_assumptions().contains(&"flat byte RAM"));
            }
        } else {
            assert_eq!(
                verify_v3(&t).expect_err("invalid entry geometry").reason,
                "invalid RAM slice geometry"
            );
        }
    }
    let mut finite = raw();
    let z = bits(&mut finite, 1, 0);
    let p = procedure(
        vec![block(vec![], Terminator::Return(vec![]))],
        Environment::default(),
    );
    add(
        &mut finite,
        p,
        vec![phase(0, Environment::default(), z, &[], vec![exit(0)])],
    );
    assert!(
        accept(&finite)
            .trusted_assumptions()
            .contains(&"flat byte RAM")
    );
    assert!(
        verify_v3(&v3(finite, &[0]))
            .expect("finite layout in v3")
            .trusted_assumptions()
            .contains(&"flat byte RAM")
    );
}

#[test]
fn open_entry_layout_requires_universal_evidence_not_a_good_seed() {
    let mut a = raw();
    let (_, ram) = ram_var(&mut a);
    let (d, base) = var(&mut a, 64, Ownership::ImmutableFormal);
    let length = bits(&mut a, 64, 0);
    let allowed = bits(&mut a, 64, 8);
    let forbidden = bits(&mut a, 64, 1 << 47);
    let slices = vec![Slice {
        base,
        length,
        read: true,
        write: true,
    }];
    let proof = layout(&mut a, &slices);
    no_access(&mut a, ram, base);
    a.problem.subjects[0].domain = Some(proof.safe);
    a.inductions[0].seed.push((d, allowed));
    let mut t = v3(a, &[0]);
    t.machines[0].ram = Some(Ram { slices, post: None });
    t.faults.push(proof);
    verify_v3(&t).expect("entry domain proves canonical empty slice");
    t.theorem.inductions[0].seed[0].1 = forbidden;
    invalid(&t);
    t.theorem.inductions[0].seed[0].1 = allowed;
    t.faults.clear();
    invalid(&t);
    t.faults.push(proof);
    let tautology = expr(&mut t.theorem, Sort::Bool, Op::Eq, &[base, base]);
    t.theorem.problem.subjects[0].domain = Some(tautology);
    invalid(&t);
    t.faults[0].safe = tautology;
    invalid(&t);
}

fn memory_case(
    base: u64,
    align: u16,
    coverage: Coverage,
    ranges: &[(u64, u64, bool, bool)],
    big_endian: bool,
) -> theorem_v3::Artifact {
    let mut a = raw();
    let (d, ram) = ram_var(&mut a);
    let address = bits(&mut a, 64, base.into());
    let upper = bits(&mut a, 64, base.wrapping_add(1).into());
    let slices: Vec<_> = ranges
        .iter()
        .map(|&(s, n, read, write)| Slice {
            base: bits(&mut a, 64, s.into()),
            length: bits(&mut a, 64, n.into()),
            read,
            write,
        })
        .collect();
    let data = bits(&mut a, 16, 0x0246);
    let byte = bits(&mut a, 8, 0xab);
    let access = Access {
        width: 16,
        align,
        big_endian,
    };
    let single = Access {
        width: 8,
        align: 1,
        big_endian,
    };
    let (store, s1) = transfer(&mut a, access, ram, &[address, data], &slices, coverage);
    let (overlap, s2) = transfer(&mut a, single, store, &[upper, byte], &slices, coverage);
    let (loaded, s3) = transfer(&mut a, access, overlap, &[address], &slices, coverage);
    let entry = Environment {
        memory: vec![ram],
        ..Environment::default()
    };
    let code = vec![
        instr(Operation::Store(access), &[Imm(address), Imm(data)], None),
        instr(Operation::Store(single), &[Imm(upper), Imm(byte)], None),
        instr(Operation::Load(access), &[Imm(address)], Some(bind(0, 16))),
    ];
    let mut p = procedure(
        vec![block(code, Terminator::Return(vec![V(0)]))],
        entry.clone(),
    );
    p.original.returns = vec![16];
    p.post_return = vec![loaded];
    let mut ph = phase(
        0,
        entry,
        address,
        &[None, None, Some(loaded)],
        vec![exit(2)],
    );
    ph.instructions[0].access = vec![store];
    ph.instructions[1].access = vec![overlap];
    // Latest store wins, but the entry seed and snapshot keep their old byte.
    let old = expr(&mut a, bv(8), Op::Select, &[ram, upper]);
    let snapshot = expr(&mut a, Sort::Bool, Op::Eq, &[old, byte]);
    let expected = bits(&mut a, 16, if big_endian { 0x02ab } else { 0xab46 });
    let check = expr(&mut a, Sort::Bool, Op::Eq, &[loaded, expected]);
    let different = expr(&mut a, Sort::Bool, Op::Not, &[snapshot]);
    p.domain = Some(expr(&mut a, Sort::Bool, Op::And, &[check, different]));
    let sort = a.problem.expressions[ram.0 as usize].sort;
    let zero = bits(&mut a, 8, 0);
    let default = expr(&mut a, sort, Op::ConstArray, &[zero]);
    let seed = expr(&mut a, sort, Op::Store, &[default, upper, byte]);
    let seed = expr(&mut a, sort, Op::Store, &[seed, upper, zero]);
    add(&mut a, p, vec![ph]);
    a.inductions[0].seed.push((d, seed));
    let mut t = v3(a, &[0]);
    t.machines[0].ram = Some(Ram {
        slices,
        post: Some(overlap),
    });
    t.faults = vec![s1, s2, s3];
    t
}

#[test]
fn exact_ram_span_permissions_endianness_and_snapshot() {
    let max = u64::MAX;
    let hole = 1u64 << 47;
    for big in [false, true] {
        let ranges = [
            (max - 1, 1, true, true),
            (max, 1, true, true),
            (max, 0, true, true),
        ];
        let t = memory_case(max - 1, 2, Coverage::Union, &ranges, big);
        verify_v3(&t).expect("two slices cover through maximum address");
        invalid(&memory_case(max - 1, 2, Coverage::Single, &ranges, big));
        verify_v3(&memory_case(
            max - 1,
            2,
            Coverage::Single,
            &[(max - 1, 2, true, true)],
            big,
        ))
        .expect("single-slice containment");
        let mut stale = t.clone();
        let entry = stale.theorem.problem.subjects[0].entry.memory[0];
        let load = stale.theorem.problem.subjects[0].post_return[0];
        let lane = stale.theorem.problem.expressions[load.0 as usize].args[0];
        stale.theorem.problem.expressions[lane.0 as usize].args[0] = entry;
        stale.theorem.problem.subjects[0].domain = None;
        stale.theorem.inductions[0].seed.clear();
        invalid(&stale);
        let mut order = t.clone();
        order.theorem.problem.expressions[load.0 as usize]
            .args
            .reverse();
        invalid(&order);
        let mut fault = t.clone();
        fault.faults[0].safe = fault.faults[1].safe;
        invalid(&fault);
        let mut unauthorized = t.clone();
        unauthorized.machines[0]
            .ram
            .as_mut()
            .expect("layout")
            .slices[0]
            .write = false;
        assert_eq!(
            theorem_v3::verify(
                &statement_v3(&t),
                &symbolic::encode(&unauthorized).expect("wire"),
                CheckerLimits::default()
            )
            .expect_err("changed contract")
            .kind,
            ErrorKind::ExpectedMismatch
        );
    }
    for (base, align, ranges) in [
        (max, 1, vec![(max, 1, true, true), (0, 1, true, true)]),
        (hole - 1, 1, vec![(hole - 1, 2, true, true)]),
        (1, 2, vec![(1, 2, true, true)]),
        (0, 1, vec![(0, 0, true, true)]),
        (0, 1, vec![(0, 2, true, true), (hole, 0, true, true)]),
        (0, 1, vec![(0, max, true, true)]),
        (0, 1, vec![(0, 1, true, true), (1, 1, true, false)]),
        (0, 1, vec![(0, 1, true, true), (1, 1, false, true)]),
    ] {
        invalid(&memory_case(base, align, Coverage::Union, &ranges, false));
    }
    let mut t = memory_case(0, 1, Coverage::Single, &[(0, 2, true, true)], false);
    t.faults.clear();
    invalid(&t);
}

#[test]
fn closed_seed_compares_overrides_extensionally_including_fully_written_domains() {
    let mut a = raw();
    let sort = Sort::Array {
        index: nz(1),
        value: nz(129),
    };
    let d = DeclId(0);
    a.problem.declarations.push(Declaration {
        name: "map".into(),
        sort,
        ownership: Ownership::ImmutableFormal,
    });
    let array = expr(&mut a, sort, Op::Var(d), &[]);
    let zero = word(&mut a, 129, vec![0; 17]);
    let mut hi = vec![0; 17];
    hi[16] = 1;
    let high = word(&mut a, 129, hi);
    let z = bits(&mut a, 1, 0);
    let o = bits(&mut a, 1, 1);
    let zeros = expr(&mut a, sort, Op::ConstArray, &[zero]);
    let default = expr(&mut a, sort, Op::ConstArray, &[high]);
    let cond = expr(&mut a, Sort::Bool, Op::Bool(true), &[]);
    let chosen = expr(&mut a, sort, Op::Ite, &[cond, array, zeros]);
    let domain = expr(&mut a, Sort::Bool, Op::Eq, &[chosen, default]);
    let partial = expr(&mut a, sort, Op::Store, &[zeros, z, high]);
    let complete = expr(&mut a, sort, Op::Store, &[partial, o, high]);
    let mut p = procedure(
        vec![block(vec![], Terminator::Return(vec![]))],
        Environment::default(),
    );
    p.domain = Some(domain);
    add(
        &mut a,
        p,
        vec![phase(0, Environment::default(), zero, &[], vec![exit(0)])],
    );
    a.inductions[0].seed = vec![(d, complete)];
    let mut t = v3(a, &[0]);
    verify_v3(&t).expect("all keys overwritten");
    t.theorem.inductions[0].seed[0].1 = partial;
    invalid(&t);
    t.theorem.inductions[0].seed[0].1 = array;
    invalid(&t);
}

#[test]
fn widened_lengths_cannot_wrap_back_into_the_same_canonical_half() {
    let mut a = raw();
    let (_, ram) = ram_var(&mut a);
    let base = bits(&mut a, 64, 5);
    let len = bits(&mut a, 65, 1);
    let slices = vec![Slice {
        base,
        length: len,
        read: true,
        write: false,
    }];
    let op = Access {
        width: 8,
        align: 1,
        big_endian: false,
    };
    let (result, safe) = transfer(&mut a, op, ram, &[base], &slices, Coverage::Single);
    let entry = Environment {
        memory: vec![ram],
        ..Environment::default()
    };
    let p = procedure(
        vec![block(
            vec![instr(Operation::Load(op), &[Imm(base)], Some(bind(0, 8)))],
            Terminator::Return(vec![]),
        )],
        entry.clone(),
    );
    add(
        &mut a,
        p,
        vec![phase(0, entry, base, &[Some(result)], vec![exit(0)])],
    );
    let mut t = v3(a, &[0]);
    t.machines[0].ram = Some(Ram { slices, post: None });
    t.faults.push(safe);
    verify_v3(&t).expect("BV65 length");
    for length in [(1u128 << 64) + 1, (1u128 << 65) - 1] {
        let bytes = length.to_le_bytes()[..9].to_vec();
        t.theorem.problem.expressions[len.0 as usize].op =
            Op::Bits(CheckedBitVector::new(nz(65), bytes).expect("length"));
        invalid(&t);
    }
}

#[test]
fn symbolic_addresses_require_fault_proofs_separate_from_array_value() {
    let mut a = raw();
    let (_, ram) = ram_var(&mut a);
    let (di, i) = var(&mut a, 64, Ownership::ImmutableFormal);
    let (dj, j) = var(&mut a, 64, Ownership::ImmutableFormal);
    let (_, value) = var(&mut a, 8, Ownership::ImmutableFormal);
    let length = bits(&mut a, 64, 8);
    let slices = vec![Slice {
        base: i,
        length,
        read: true,
        write: true,
    }];
    let op = Access {
        width: 8,
        align: 1,
        big_endian: false,
    };
    let (store, mut write) = transfer(&mut a, op, ram, &[i, value], &slices, Coverage::Single);
    let (read, mut load) = transfer(&mut a, op, store, &[j], &slices, Coverage::Union);
    let mut entry_proof = layout(&mut a, &slices);
    let transfers = expr(&mut a, Sort::Bool, Op::And, &[write.safe, load.safe]);
    let domain = expr(&mut a, Sort::Bool, Op::And, &[entry_proof.safe, transfers]);
    let yes = expr(&mut a, Sort::Bool, Op::Bool(true), &[]);
    let ctx = ContextId(1);
    a.contexts.push(ContextNode::Assume {
        parent: ContextId(0),
        proposition: domain,
    });
    for (lhs, rule) in [
        (domain, Rule::Assumption(ctx)),
        (transfers, Rule::AndElim(ProofId(0))),
        (entry_proof.safe, Rule::AndElim(ProofId(0))),
        (write.safe, Rule::AndElim(ProofId(1))),
        (load.safe, Rule::AndElim(ProofId(1))),
    ] {
        a.proofs.push(ProofNode {
            conclusion: Judgment::TermEq { ctx, lhs, rhs: yes },
            rule,
        });
    }
    entry_proof.evidence = Evidence::Core(ProofId(2));
    write.evidence = Evidence::Core(ProofId(3));
    load.evidence = Evidence::Core(ProofId(4));
    let key = a.problem.expressions[store.0 as usize].args[1];
    let data = a.problem.expressions[store.0 as usize].args[2];
    let index = a.problem.expressions[read.0 as usize].args[1];
    let eq = expr(&mut a, Sort::Bool, Op::Eq, &[key, index]);
    let old = expr(&mut a, bv(8), Op::Select, &[ram, index]);
    let expected = expr(&mut a, bv(8), Op::Ite, &[eq, data, old]);
    let value_proof = proof(
        &mut a,
        read,
        expected,
        Rule::Array(ArrayRule::ReadOverWriteUncond),
    );
    let entry = Environment {
        memory: vec![ram],
        ssa: vec![(0, i), (1, j), (2, value)],
        ..Environment::default()
    };
    let code = vec![
        instr(Operation::Store(op), &[V(0), V(2)], None),
        instr(Operation::Load(op), &[V(1)], Some(bind(3, 8))),
    ];
    let mut p = procedure(
        vec![block(code, Terminator::Return(vec![V(3)]))],
        entry.clone(),
    );
    p.original.parameters = vec![bind(0, 64), bind(1, 64), bind(2, 8)];
    p.original.returns = vec![8];
    p.post_return = vec![expected];
    p.domain = Some(domain);
    let mut ph = phase(
        0,
        entry,
        i,
        &[None, Some(read)],
        vec![arm(
            None,
            Conclusion::Exit(vec![Evidence::Core(value_proof)]),
        )],
    );
    ph.instructions[0].access = vec![store];
    add(&mut a, p, vec![ph]);
    a.inductions[0].seed = vec![(di, length), (dj, length)];
    let mut t = v3(a, &[0]);
    t.machines[0].ram = Some(Ram { slices, post: None });
    t.faults = vec![entry_proof, write, load];
    verify_v3(&t).expect("symbolic RAM hit and miss");
    t.faults[0].evidence = write.evidence;
    invalid(&t);
    t.faults[0] = entry_proof;
    t.faults[1].coverage = Coverage::Layout;
    invalid(&t);
    t.faults[1] = write;
    t.faults[1].evidence = Evidence::Core(value_proof);
    invalid(&t);
    t.faults[1] = write;
    t.theorem.inductions[0].phases[0].outgoing[0].conclusion =
        Conclusion::Exit(vec![load.evidence]);
    invalid(&t);
}
