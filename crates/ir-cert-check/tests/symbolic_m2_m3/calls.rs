use super::*;

// Rebuild only changed paths. Simultaneous images are not visited again.
fn image(a: &mut Artifact, root: ExprId, pairs: &[(ExprId, ExprId)]) -> ExprId {
    fn walk(
        a: &mut Artifact,
        x: ExprId,
        pairs: &[(ExprId, ExprId)],
        seen: &mut [Option<ExprId>],
    ) -> ExprId {
        if let Some((_, y)) = pairs.iter().find(|p| p.0 == x) {
            return *y;
        }
        if let Some(y) = seen[x.0 as usize] {
            return y;
        }
        let e = a.problem.expressions[x.0 as usize].clone();
        let args = e
            .args
            .iter()
            .map(|&id| walk(a, id, pairs, seen))
            .collect::<Vec<_>>();
        let y = if args == e.args {
            x
        } else {
            expr(a, e.sort, e.op, &args)
        };
        seen[x.0 as usize] = Some(y);
        y
    }
    walk(a, root, pairs, &mut vec![None; root.0 as usize + 1])
}

fn frame(a: &mut Artifact, pre: ExprId, post: ExprId, guard: ExprId) -> Forall {
    let (binder, index) = local(a, bv(64));
    let left = expr(a, bv(8), Op::Select, &[post, index]);
    let right = expr(a, bv(8), Op::Select, &[pre, index]);
    let body = expr(a, Sort::Bool, Op::Eq, &[left, right]);
    Forall {
        index_sort: bv(64),
        binder,
        guard,
        body,
    }
}
fn frame_proof(a: &mut Artifact, pre: ExprId, guard: ExprId) -> Generalization {
    let eigen = fresh(a, bv(64));
    let byte = expr(a, bv(8), Op::Select, &[pre, eigen]);
    let body = expr(a, Sort::Bool, Op::Eq, &[byte, byte]);
    Generalization {
        eigen,
        guard,
        body: fact(body),
        instances: vec![],
    }
}
fn env(sp: ExprId, ram: ExprId, k: ExprId, p: ExprId) -> Environment {
    Environment {
        regs: vec![sp],
        memory: vec![ram],
        ghosts: vec![k, p],
        ..Default::default()
    }
}
fn abi() -> Abi {
    Abi {
        stack: 0,
        alignment: 8,
        residue: 0,
        arguments: vec![0],
        preserved: vec![],
    }
}
fn stack(
    a: &mut Artifact,
    sp: ExprId,
    ram: ExprId,
    slices: &[Slice],
    resume: Option<u64>,
) -> StackProof {
    let (ids, safe) = build(a, |b| {
        b.stack(&abi(), sp, ram, slices, resume).expect("stack")
    });
    StackProof {
        token: ids[0],
        valid: fact(safe),
    }
}
fn restore(
    a: &mut Artifact,
    sp: ExprId,
    from: ExprId,
    pop: ExprId,
    to: ExprId,
    pc: ExprId,
) -> ExprId {
    build(a, |b| {
        b.restoration([sp, from], [pop, to], pc, false)
            .expect("restoration")
    })
    .1
}
fn transfer(ctx: ExprId, pc: ExprId) -> Terminator {
    Terminator::Transfer {
        context: Imm(ctx),
        target: Imm(pc),
    }
}
fn call(ctx: ExprId, pc: ExprId, callee: u32) -> Terminator {
    Terminator::Call {
        context: Imm(ctx),
        target: Imm(pc),
        continuation: Edge {
            block: callee + 1,
            args: vec![],
        },
        site: Site {
            resume: 0,
            dependencies: vec![callee],
            imports: if callee == 1 { vec![0, 1] } else { vec![] },
            exports: if callee == 0 { vec![0, 1] } else { vec![] },
        },
    }
}
fn write(sp: ExprId) -> Instruction {
    instr(Operation::WriteReg(0), &[Imm(sp)], None)
}
fn returned(stack: StackProof, target: ExprId) -> ReturnProof {
    ReturnProof {
        stack,
        restored: fact(target),
        preserved: vec![],
    }
}

/// The first summary proves a conjunction over its post-RAM and exports.
/// The second call requires precisely that conjunction on its entry bank.
/// Both summaries also prove complete physical frames and real stack pops.
fn roundtrip() -> Packet {
    let mut a = raw();
    let all = yes(&mut a);
    let ctx = bits(&mut a, 32, 0);
    let zero = bits(&mut a, 64, 0);
    let one = bits(&mut a, 64, 1);
    let sp = bits(&mut a, 64, 0x1000);
    let pop = bits(&mut a, 64, 0x1008);
    let len = bits(&mut a, 64, 8);
    let pc0 = bits(&mut a, 64, 0x2000);
    let pc1 = bits(&mut a, 64, 0x3000);
    let ram = array(&mut a, 8, 0);
    let prefix = array(&mut a, 64, 1);
    let unused = array(&mut a, 64, 0);
    let slices = vec![Slice {
        base: sp,
        length: len,
        read: true,
        write: false,
    }];
    let footprint = fact(
        build(&mut a, |b| {
            b.footprint(&slices, &slices).expect("containment")
        })
        .1,
    );
    let original_stack = stack(&mut a, sp, ram, &slices, None);
    let link0 = stack(&mut a, sp, ram, &slices, Some(0));
    let restored0 = restore(&mut a, sp, ram, pop, ram, zero);
    let (in_ram, r) = variable(&mut a, map(8), Ownership::ImmutableFormal);
    let (in_k, k) = variable(&mut a, bv(64), Ownership::ImmutableFormal);
    let (in_p, p) = variable(&mut a, map(64), Ownership::ImmutableFormal);
    let decoder_stack = stack(&mut a, sp, r, &slices, None);
    let link1 = stack(&mut a, sp, r, &slices, Some(0));
    let restored1 = restore(&mut a, sp, r, pop, r, zero);
    let wrapper = restore(&mut a, sp, ram, pop, r, zero);
    let length = expr(&mut a, Sort::Bool, Op::Eq, &[k, one]);
    let map_eq = expr(&mut a, Sort::Bool, Op::Eq, &[p, prefix]);
    let domain = expr(
        &mut a,
        Sort::Bool,
        Op::And,
        &[
            decoder_stack.valid.term,
            link1.valid.term,
            restored1,
            wrapper,
            length,
            map_eq,
        ],
    );
    let (post_sp0, _) = local(&mut a, bv(64));
    let (post_r0, out0) = local(&mut a, map(8));
    let (exp_k, ek) = local(&mut a, bv(64));
    let (exp_p, ep) = local(&mut a, map(64));
    let (post_sp1, s1) = local(&mut a, bv(64));
    let (post_r1, out1) = local(&mut a, map(8));
    let e0 = image(&mut a, domain, &[(r, out0), (k, ek), (p, ep)]);
    let e1 = image(&mut a, wrapper, &[(r, out1), (pop, s1)]);
    let relation0 = Relation {
        registers: vec![post_sp0],
        ram: post_r0,
        exports: vec![exp_k, exp_p],
        ensures: pred(e0),
        frame: frame(&mut a, ram, out0, all),
    };
    let relation1 = Relation {
        registers: vec![post_sp1],
        ram: post_r1,
        exports: vec![],
        ensures: pred(e1),
        frame: frame(&mut a, r, out1, all),
    };
    let left = a.problem.expressions[relation0.frame.body.0 as usize].args[0];
    let index = a.problem.expressions[left.0 as usize].args[1];
    let endpoint = bits(&mut a, 64, u64::MAX.into());
    expr(&mut a, Sort::Bool, Op::Ult, &[index, endpoint]);
    let ensure0 = image(&mut a, domain, &[(r, ram), (k, one), (p, prefix)]);
    let (ds, mid_sp) = local(&mut a, bv(64));
    let (dr, mid_ram) = local(&mut a, map(8));
    let (dk, mid_k) = local(&mut a, bv(64));
    let (dp, mid_p) = local(&mut a, map(64));
    let (fs, final_sp) = local(&mut a, bv(64));
    let (fr, final_ram) = local(&mut a, map(8));
    let (fk, final_k) = local(&mut a, bv(64));
    let (fp, final_p) = local(&mut a, map(64));
    let mid = [(r, mid_ram), (k, mid_k), (p, mid_p)];
    let middle_inv = image(&mut a, domain, &mid);
    let valid = a.problem.expressions[middle_inv.0 as usize].args[1];
    let linked = a.problem.expressions[valid.0 as usize].args[1];
    let middle_stack = StackProof {
        token: a.problem.expressions[linked.0 as usize].args[0],
        valid: fact(valid),
    };
    let final_inv = image(&mut a, wrapper, &[(r, final_ram), (pop, final_sp)]);
    let initial = env(sp, ram, zero, unused);
    let encoder = env(sp, ram, one, prefix);
    let decoder = env(sp, r, k, p);
    let mut first = procedure(
        vec![block(vec![write(pop)], transfer(ctx, zero))],
        encoder.clone(),
    );
    first.original.pc = 0x2000;
    first.exports = vec![0, 1];
    let mut second = procedure(
        vec![block(vec![write(pop)], transfer(ctx, zero))],
        decoder.clone(),
    );
    second.original.pc = 0x3000;
    second.imports = 2;
    second.domain = Some(domain);
    let mut caller = procedure(
        vec![
            block(vec![], call(ctx, pc0, 0)),
            block(vec![write(sp)], call(ctx, pc1, 1)),
            block(vec![], transfer(ctx, zero)),
        ],
        initial.clone(),
    );
    caller.original.pc = 0x4000;
    for proc in [&mut first, &mut second, &mut caller] {
        proc.original.abi = Some(abi());
    }
    add(
        &mut a,
        first,
        vec![phase(0, encoder, zero, &[None], vec![exit(0)])],
    );
    add(
        &mut a,
        second,
        vec![phase(0, decoder, zero, &[None], vec![exit(0)])],
    );
    a.inductions[1].seed = vec![(in_ram, ram), (in_k, one), (in_p, prefix)];
    let stack0 = fresh(&mut a, bv(64));
    let memory0 = fresh(&mut a, map(8));
    let witness_k = fresh(&mut a, bv(64));
    let witness_p = fresh(&mut a, map(64));
    let stack1 = fresh(&mut a, bv(64));
    let memory1 = fresh(&mut a, map(8));
    let opened0 = image(
        &mut a,
        e0,
        &[(out0, memory0), (ek, witness_k), (ep, witness_p)],
    );
    let opened1 = image(&mut a, e1, &[(out1, memory1), (s1, stack1)]);
    let ret0 = restore(&mut a, sp, ram, stack0, memory0, zero);
    let ret1 = restore(&mut a, sp, mid_ram, stack1, memory1, zero);
    let mut a0 = next(1, 1);
    a0.call = Some(Invocation {
        callee: 0,
        context: 0,
        actuals: vec![sp],
        imports: vec![],
        bindings: vec![],
        requires: None,
        post: Summary {
            registers: vec![stack0],
            memory: vec![memory0],
            exports: vec![witness_k, witness_p],
        },
    });
    a0.conclusion = Conclusion::Next {
        phase: 1,
        bindings: vec![
            (ds, stack0),
            (dr, memory0),
            (dk, witness_k),
            (dp, witness_p),
        ],
        invariant: Some((opened0, Evidence::Direct)),
        descent: Some(Evidence::Direct),
    };
    let mut a1 = next(2, 2);
    a1.call = Some(Invocation {
        callee: 1,
        context: 1,
        actuals: vec![sp],
        imports: vec![mid_k, mid_p],
        bindings: vec![(in_ram, mid_ram), (in_k, mid_k), (in_p, mid_p)],
        requires: Some((middle_inv, Evidence::Direct)),
        post: Summary {
            registers: vec![stack1],
            memory: vec![memory1],
            exports: vec![],
        },
    });
    a1.conclusion = Conclusion::Next {
        phase: 2,
        bindings: vec![(fs, stack1), (fr, memory1), (fk, mid_k), (fp, mid_p)],
        invariant: Some((opened1, Evidence::Direct)),
        descent: Some(Evidence::Direct),
    };
    let mut q1 = phase(
        1,
        env(mid_sp, mid_ram, mid_k, mid_p),
        zero,
        &[None],
        vec![a1],
    );
    q1.invariant = Some(middle_inv);
    let mut q2 = phase(
        2,
        env(final_sp, final_ram, final_k, final_p),
        zero,
        &[],
        vec![exit(0)],
    );
    q2.invariant = Some(final_inv);
    add(
        &mut a,
        caller,
        vec![phase(0, initial, zero, &[], vec![a0]), q1, q2],
    );
    let frame0 = frame_proof(&mut a, ram, all);
    let frame1 = frame_proof(&mut a, r, all);
    let mut t = packet(a, &[4, 4, 4]);
    for m in &mut t.machines {
        m.ram = Some(Ram {
            slices: slices.clone(),
            post: None,
        });
    }
    t.contracts[0].relation = Some(relation0);
    t.contracts[1].relation = Some(relation1);
    let first = &mut t.derivations[0].phases[0].arms[0];
    first.returned = Some(returned(original_stack, restored0));
    first.ensures = Some(entails(ensure0));
    first.frame = Some(frame0);
    let second = &mut t.derivations[1].phases[0].arms[0];
    second.returned = Some(returned(decoder_stack, restored1));
    second.ensures = Some(entails(wrapper));
    second.frame = Some(frame1);
    let phases = &mut t.derivations[2].phases;
    phases[0].arms[0].call = Some(Application {
        requested: vec![],
        slices: slices.clone(),
        footprint,
        stack: link0,
        resume: zero,
        restored: ret0,
        preserved: vec![],
        ensures: opened0,
        instances: vec![],
    });
    phases[1].arms[0].call = Some(Application {
        requested: vec![],
        slices,
        footprint,
        stack: middle_stack,
        resume: zero,
        restored: ret1,
        preserved: vec![],
        ensures: opened1,
        instances: vec![],
    });
    phases[2].arms[0].returned = Some(returned(original_stack, final_inv));
    t
}

#[test]
fn exact_k_and_prefix_map_flow_through_two_relational_calls() {
    let t = roundtrip();
    verify_v3(&t).expect("same exported k and P, checked pre-RAM and stack token");
    for i in [0, 1] {
        bad(&t, |m| {
            let other = m.theorem.problem.subjects[0].entry.ghosts[i];
            let call = m.theorem.inductions[2].phases[1].outgoing[0]
                .call
                .as_mut()
                .expect("decoder");
            call.imports[i] = other;
            call.bindings[i + 1].1 = other;
        });
    }
    bad(&t, |m| {
        let old = m.theorem.inductions[2].phases[0].outgoing[0]
            .call
            .as_ref()
            .expect("encoder")
            .post
            .memory[0];
        m.theorem.inductions[2].phases[1].outgoing[0]
            .call
            .as_mut()
            .expect("decoder")
            .post
            .memory[0] = old;
    });
    bad(&t, |m| {
        let hidden = m.theorem.inductions[2].phases[1].entry_env.ghosts[1];
        let root = m.contracts[0]
            .relation
            .as_ref()
            .expect("relation")
            .ensures
            .scalar;
        let eq = *m.theorem.problem.expressions[root.0 as usize]
            .args
            .last()
            .expect("map equality");
        m.theorem.problem.expressions[eq.0 as usize].args[0] = hidden;
    });
    bad(&t, |m| m.derivations[1].phases[0].arms[0].frame = None);
    bad(&t, |m| {
        m.derivations[2].phases[1].arms[0]
            .call
            .as_mut()
            .expect("decoder")
            .slices[0]
            .write = true
    });
    bad(&t, |m| {
        m.machines[2].ram.as_mut().expect("caller").slices[0].read = false
    });
}

#[test]
fn physical_frame_linkage_namespace_and_dependency_mutants() {
    let t = roundtrip();
    verify_v3(&t).expect("checked closure");
    bad(&t, |m| {
        let frame = &mut m.contracts[0].relation.as_mut().expect("frame").frame;
        let guard = m
            .theorem
            .problem
            .expressions
            .iter()
            .position(|e| e.op == Op::Ult)
            .expect("j < UINT64_MAX");
        frame.guard = ExprId(guard as u32);
    });
    bad(&t, |m| {
        let Terminator::Call { site, .. } =
            &mut m.theorem.problem.subjects[2].original.blocks[0].term
        else {
            panic!("call")
        };
        site.resume = 1;
    });
    bad(&t, |m| {
        let Terminator::Call { site, .. } =
            &mut m.theorem.problem.subjects[2].original.blocks[1].term
        else {
            panic!("call")
        };
        site.dependencies.push(2);
    });
    bad(&t, |m| {
        m.theorem.problem.subjects[0].progress = Progress::Matched;
        m.theorem.inductions[0].phases[0].rank = None;
    });
    bad(&t, |m| m.image_namespaces[1] = 9);
    bad(&t, |m| {
        m.machines[1]
            .responses
            .push((0, m.theorem.problem.subjects[0].entry.regs[0]))
    });
}
