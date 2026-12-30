#![forbid(unsafe_code)]

use arch_common::{abi::SYSV, registers::x86};
use ir_core::{ast::RegId, provenance::Address, text::parse};
use ir_passes::ReadOnlyImage;
use ir_sat::{
    compare::{
        Contract, DisjointIoDomain, IoDifferential, IoObservation, IoPlacement, Side, Verdict,
        compare,
    },
    discovery::{
        ContinuationInterface, ContinuationMemory, FinishCompiler, FinishError, PaddingPolicy,
    },
    equiv::RamLimits,
    proof::{AttemptBudget, Solver, Work},
    receipt::{MachineKind, Program, RamPlan},
};
use ir_workbench::claim::{
    CompareExpectationError, ComparisonBody, ComparisonContract, ComparisonPremise, compare_sealed,
};

#[test]
fn sealed_io_is_conditional_on_the_exact_domain_and_ordered_images() -> Result<(), String> {
    let body = parse(
        "fn @returning() -> () { entry:
        %sp:bv64 = read_reg[4,bv64]
        %pc:bv64 = read_mem[bv64, le, align=1] %sp
        %next:bv64 = add %sp, 8:bv64
        write_reg[4,bv64] %next
        indirect_jump 0:bv32, %pc
    }",
    )?;
    let ir = ComparisonBody::Ir(&body);
    let ranges = [(4096, b"left".as_slice())];
    let other = [(4096, b"right".as_slice())];
    let a = ReadOnlyImage::new(&ranges)?;
    let b = ReadOnlyImage::new(&other)?;
    let domain = DisjointIoDomain::new(1, None)?;
    let mut c = Contract {
        disjoint_io: Some(domain),
        sides: [&a, &b].map(|image| Side {
            image: image.into(),
            table: None,
        }),
        ..Contract::default()
    };
    let (sealed, _) = compare_sealed(ir, ir, &mut c, RamLimits::default())?;
    let contract = ComparisonContract::from_sat_contract(ir, ir, &c, false, Default::default());
    assert!(sealed.require_under(&contract).is_ok(), "{sealed:?}");
    assert!(sealed.require_closed().is_err());
    assert!(
        contract
            .premises()
            .contains(&ComparisonPremise::DisjointIo(domain))
    );
    assert_ne!(contract.side_images[0], contract.side_images[1]);
    for changed in [
        None,
        Some(DisjointIoDomain::new(0, None)?),
        Some(DisjointIoDomain::new(1, Some(64))?),
        Some(domain.with_stack_bytes(128)?),
        Some(domain.with_observation(IoObservation {
            result: SYSV.results[0],
            output_bytes: 63,
        })?),
    ] {
        let mut wrong = contract.clone();
        wrong.disjoint_io = changed;
        assert!(matches!(
            sealed.require_under(&wrong),
            Err(CompareExpectationError::ContractMismatch { .. })
        ));
    }
    c.sides.swap(0, 1);
    let swapped = ComparisonContract::from_sat_contract(ir, ir, &c, false, Default::default());
    assert!(matches!(
        sealed.require_under(&swapped),
        Err(CompareExpectationError::ContractMismatch { .. })
    ));
    Ok(())
}

fn at(offset: u64) -> Address {
    Address {
        context: x86::LONG,
        pc: 0x1000 + offset,
    }
}

fn lift(store: u8, result: u8) -> Program {
    lift_with_prefix([0x31, 0xc0], store, result)
}

fn lift_with_prefix(prefix: [u8; 2], store: u8, result: u8) -> Program {
    linked(&[
        prefix[0], prefix[1], 0x48, 0x85, 0xf6, 0x74, 0x0d, // head: test rsi,rsi; jz done
        0x0f, 0xb6, 0x07, 0x88, store, // movzx eax,[rdi]; mov [rdx],al
        0x48, 0xff, 0xc7, 0x48, 0xff, 0xce, 0xeb, 0xee, // inc rdi; dec rsi; jmp head
        0x48, 0x89, result, 0xc3, // done: mov rax,rdx; ret
    ])
}

fn linked(code: &[u8]) -> Program {
    let windows = arch_x86::instruction_starts(code, at(0).pc)
        .map(|pc| Address {
            context: x86::LONG,
            pc,
        })
        .collect::<Vec<_>>();
    Program::linked(
        MachineKind::X86SysVElf64,
        &SYSV,
        &ir_image::elf::proof_lifter(false),
        at(0).pc,
        code,
        at(0),
        &windows,
    )
    .expect("lossless lift")
}

fn memory() -> ContinuationMemory<'static> {
    ContinuationMemory {
        cursor: 0x3000,
        stack_pointer: 0x8008,
        return_slot: 0x8008,
        return_pc: at(32).pc,
        readonly: &[],
        padding: PaddingPolicy::NoExtraReads,
    }
}

#[test]
fn bound_originals_use_their_own_stack_and_reject_swapped_owners() {
    let left = RamPlan::originals(linked(&[0xc3]), []).expect("left return");
    let right = RamPlan::originals(linked(&[0xc3]), []).expect("right return");
    let c = Contract {
        calls: [Some(&left), Some(&right)],
        disjoint_io: Some(DisjointIoDomain::new(0, None).expect("all lengths")),
        ..Default::default()
    };
    let placement = IoPlacement {
        input: memory().cursor,
        output: 0x5000,
        stack_pointer: [0x8008, 0xa008],
        return_pc: [at(32).pc, at(48).pc],
    };
    assert!(IoDifferential::new([right.original(), left.original()], &c, placement).is_err());
    let runner = IoDifferential::new([left.original(), right.original()], &c, placement)
        .expect("matching bound originals");
    let replay = runner.replay(&[], 50).expect("empty run");
    assert!(replay.trials.iter().all(Result::is_ok));
    let verdict = compare(left.original(), right.original(), &c, RamLimits::default());
    assert!(matches!(verdict, Verdict::Equivalent(_)), "{verdict:?}");
}

#[test]
fn suffix_layout_checks_occupied_bytes_and_keeps_stack_and_image_obligations() {
    let program = lift(0x02, 0xd0);
    let mut budget = AttemptBudget::new(Work::UNLIMITED, 80_000_000);
    let domain = DisjointIoDomain::new(0, None).expect("all lengths");
    let mut recover = |m, limit| {
        ContinuationInterface::recover_io(&program, at(2), m, 0x5000, domain, limit, &mut budget)
    };
    let hole = 1u64 << 47;
    for (cursor, limit) in [(u64::MAX, 1), (hole, 0)] {
        let cut = recover(ContinuationMemory { cursor, ..memory() }, limit).expect("occupied span");
        assert_eq!(cut.memory().cursor, cursor);
        assert_eq!(cut.suffix_limit(), limit);
    }
    let overlap = [(memory().cursor, b"r".as_slice())];
    let unordered = [(0x2001, b"a".as_slice()), (0x2000, b"b".as_slice())];
    for (m, limit) in [
        (
            ContinuationMemory {
                cursor: u64::MAX,
                ..memory()
            },
            2,
        ),
        (
            ContinuationMemory {
                cursor: hole,
                ..memory()
            },
            1,
        ),
        (
            ContinuationMemory {
                return_pc: hole,
                ..memory()
            },
            0,
        ),
        (
            ContinuationMemory {
                return_slot: 0x8009,
                ..memory()
            },
            0,
        ),
        (
            ContinuationMemory {
                return_slot: u64::MAX - 7,
                stack_pointer: u64::MAX - 7,
                ..memory()
            },
            0,
        ),
        (
            ContinuationMemory {
                stack_pointer: 0x8010,
                ..memory()
            },
            0,
        ),
        (
            ContinuationMemory {
                readonly: &overlap,
                ..memory()
            },
            1,
        ),
        (
            ContinuationMemory {
                readonly: &unordered,
                ..memory()
            },
            0,
        ),
    ] {
        assert!(
            matches!(recover(m, limit), Err(FinishError::InvalidLayout)),
            "{m:?}"
        );
    }
}

#[test]
fn a_prefix_fence_invalidates_the_io_cut_register_roles() {
    let program = linked(&[
        0x0f, 0xae, 0xf0, // mfence
        0x88, 0x02, 0x48, 0xff, 0xce, 0x75, 0xf9, 0xc3, // store; dec rsi; jnz store; ret
    ]);
    let domain = DisjointIoDomain::new(1, None).expect("one byte");
    let mut budget = AttemptBudget::new(Work::UNLIMITED, 80_000_000);
    assert!(matches!(
        ContinuationInterface::recover_io(
            &program,
            at(3),
            memory(),
            0x5000,
            domain,
            1,
            &mut budget
        ),
        Err(FinishError::Unsupported(ir_core::provenance::Site::Inst(
            ..
        )))
    ));
}

#[test]
fn a_prefix_clobber_is_not_an_original_entry_saved_value() {
    let domain = DisjointIoDomain::new(0, None).expect("all lengths");
    // mov eax,ebx reads the original cell; xor ebx,ebx destroys it.
    for (prefix, clobber) in [([0x89, 0xd8], false), ([0x31, 0xdb], true)] {
        let program = lift_with_prefix(prefix, 0x02, 0xd0);
        let mut budget = AttemptBudget::new(Work::UNLIMITED, 80_000_000);
        let cut = ContinuationInterface::recover_io(
            &program,
            at(2),
            memory(),
            0x5000,
            domain,
            1,
            &mut budget,
        )
        .expect("loop after prefix");
        let mut s = Solver::new();
        let mut compiler = FinishCompiler::new(cut, &mut s, &mut budget).expect("compiler");
        let rbx = RegId(3);
        let entry = compiler.entry_slots()[&rbx];
        let saved = compiler.input_slots()[&rbx];
        if clobber {
            assert!(matches!(
                compiler.specialize(&[]),
                Err(FinishError::UndefinedTerminal)
            ));
        } else {
            let finish = compiler.specialize(&[]).expect("preserved entry");
            drop(compiler);
            let guard = finish.observation(&s).expect("typed result").guard;
            let same = s.eq(entry, saved);
            let different = s.not(same);
            assert!(s.check_sat_assuming(&[guard, same]).model().is_some());
            let impossible = s.ff();
            assert_eq!(
                s.check_sat_assuming(&[guard, different]).status(),
                s.check_sat_assuming(&[impossible]).status()
            );
        }
    }
}

#[test]
fn lifted_three_argument_finish_preserves_symbolic_addresses_and_all_bytes() {
    let program = lift(0x02, 0xd0);
    let domain = DisjointIoDomain::new(1, None).expect("nonempty input");
    let mut budget = AttemptBudget::new(Work::UNLIMITED, 80_000_000);
    let cut = ContinuationInterface::recover_io(
        &program,
        at(2),
        memory(),
        0x5000,
        domain,
        2,
        &mut budget,
    )
    .expect("loop cut");
    assert_eq!(
        [
            cut.cursor(),
            cut.remaining(),
            cut.output_pointer().expect("third argument")
        ],
        SYSV.args[..3]
    );
    assert!(!cut.history().contains_key(&SYSV.args[2]));
    let mut s = Solver::new();
    let mut compiler = FinishCompiler::new(cut, &mut s, &mut budget).expect("finish compiler");
    let empty = compiler.specialize(&[]).expect("empty suffix");
    let full = compiler.specialize(&[0x35, 0x67]).expect("two-byte suffix");
    drop(compiler);
    let before = empty.observation(&s).expect("initial bytes");
    let after = full.observation(&s).expect("post-store bytes");
    assert!(full.result(&s).is_none());
    assert!(full.observation(&Solver::new()).is_none());
    assert_eq!(after.output.len(), 64);
    assert_eq!(s.width(after.rax), 64);
    assert!(s.bv_value(after.placement.output).is_none());
    for base in [0x5101, 0x1_0000_0000] {
        let p = after.placement;
        let bindings = [
            (p.input, s.bv_u64(0x3000, 64)),
            (p.output, s.bv_u64(base, 64)),
            (p.return_slot, s.bv_u64(0x8008, 64)),
            (p.return_pc, s.bv_u64(at(32).pc, 64)),
        ];
        let terms = s.substitute_pairs(
            &[
                after.guard,
                after.rax,
                after.output[0],
                after.output[63],
                before.output[0],
            ],
            &bindings,
        );
        assert!(s.check_sat_assuming(&[terms[0]]).model().is_some());
        // Read-over-write with symbolic base arrays need not fold syntactically.
        let last = s.bv_u64(base + 63, 64);
        let expected = [
            bindings[1].1,
            s.bv_u64(0x67, 8),
            s.select(p.ram, last),
            s.select(p.ram, bindings[1].1),
        ];
        let equal: Vec<_> = terms[1..]
            .iter()
            .zip(expected)
            .map(|(&actual, value)| s.eq(actual, value))
            .collect();
        let same = s.and(&equal);
        let mismatch = s.not(same);
        let impossible = s.ff();
        assert_eq!(
            s.check_sat_assuming(&[terms[0], mismatch]).status(),
            s.check_sat_assuming(&[impossible]).status()
        );
    }
    let c = Contract {
        disjoint_io: Some(domain),
        ..Default::default()
    };
    let placement = IoPlacement {
        input: 0x3000,
        output: 0x5000,
        stack_pointer: [0x8008, 0xa008],
        return_pc: [at(32).pc, at(48).pc],
    };
    assert!(full.at_remaining(&s, 2).is_none());
    assert!(empty.at_remaining(&s, 1).is_none());
    let runner = IoDifferential::new([program.original().function(); 2], &c, placement)
        .expect("lifted entry");
    let replay = runner.replay(&[0x35, 0x67], 1000).expect("valid placement");
    assert!(!replay.refutes());
    for trial in replay.trials {
        for out in trial.expect("ABI return") {
            assert_eq!(out.rax, placement.output);
            assert_eq!(out.output[0], 0x67);
        }
    }
}

#[test]
fn symbolic_finish_rejects_bad_frames_writes_and_overlapping_witnesses() {
    let domain = DisjointIoDomain::new(0, None).expect("all lengths");
    for program in [lift(0x07, 0xd0), lift(0x02, 0xd3)] {
        let mut budget = AttemptBudget::new(Work::UNLIMITED, 80_000_000);
        let recover = |out, budget: &mut AttemptBudget| {
            ContinuationInterface::recover_io(&program, at(2), memory(), out, domain, 1, budget)
        };
        assert!(matches!(
            recover(memory().cursor, &mut budget),
            Err(FinishError::InvalidLayout)
        ));
        let cut = recover(0x5000, &mut budget).expect("disjoint placement");
        let mut s = Solver::new();
        let mut compiler = FinishCompiler::new(cut, &mut s, &mut budget).expect("finish compiler");
        assert!(matches!(
            compiler.specialize(&[7]),
            Err(FinishError::UndefinedTerminal)
        ));
    }
}
