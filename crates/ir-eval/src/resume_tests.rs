use super::*;
use crate::memory::Ram;
use ir_core::text::parse;

const X: ValueId = ValueId(5);
const P: ValueId = ValueId(7);
const TARGET: BlockId = BlockId(1);

fn two_blocks() -> Result<Function, String> {
    parse(
        "fn @resume() -> bv32 {
            bb0:
                %5: bv32 = const 11
                %42: bv32 = const 33
                jump bb1(7:bv32)
            bb1(%7: bv32):
                %8: bv32 = add %7, %5
                ret %8
        }",
    )
}

fn b32(value: u64) -> Bits {
    Bits::from_u64(Width::B32, value)
}

#[test]
fn resume_requires_both_the_block_parameter_and_the_dominating_definition()
-> Result<(), Box<dyn std::error::Error>> {
    let function = two_blocks()?;
    let executable = Executable::compile(VerifiedFunction::verify(&function)?);
    assert_eq!(executable.block_live_ins(TARGET), Some(vec![X]));
    assert_eq!(
        executable.prepare_resume(TARGET, &[(P, b32(7))]).expect_err("missing live-in"),
        EvalError::MissingLiveIn { block: TARGET, value: X, expected: Width::B32 }
    );
    assert_eq!(
        executable.prepare_resume(TARGET, &[(X, b32(11))]).expect_err("missing parameter"),
        EvalError::MissingBlockParam { block: TARGET, value: P, expected: Width::B32 }
    );
    let prepared = executable.prepare_resume(TARGET, &[(P, b32(7)), (X, b32(11))])?;
    let mut resumed = Executable::resume_prepared(prepared);
    assert_eq!(resumed.site(), Some(Site::Inst(TARGET, 0)));
    let full = executable.start(&[])?.run(&mut Ram::default(), 5)?;
    assert_eq!(full, Exit::Return(vec![b32(18)]));
    assert_eq!(resumed.run(&mut Ram::default(), 2)?, full);
    Ok(())
}

#[test]
fn resume_rejects_out_of_range_duplicate_unexpected_and_wrong_width_bindings() -> Result<(), String> {
    let function = two_blocks()?;
    let executable = Executable::new(&function)?;
    let absent = BlockId(2);
    assert_eq!(
        executable.prepare_resume(absent, &[]).expect_err("nonexistent block"),
        EvalError::BlockOutOfRange { block: absent, block_count: 2 }
    );

    let valid = [(P, b32(7)), (X, b32(11))];
    for value in [ValueId(42), ValueId(99)] {
        let mut extra = valid.to_vec();
        extra.push((value, b32(3)));
        assert_eq!(
            executable.prepare_resume(TARGET, &extra).expect_err("unexpected binding"),
            EvalError::UnexpectedBinding { block: TARGET, value }
        );
    }
    for value in [P, X] {
        let mut duplicate = valid.to_vec();
        duplicate.push((value, b32(3)));
        assert_eq!(
            executable.prepare_resume(TARGET, &duplicate).expect_err("duplicate binding"),
            EvalError::DuplicateBinding { block: TARGET, value }
        );
        let invalid = valid.clone().map(|(id, bits)| {
            (id, if id == value { Bits::from_u64(Width::B8, 3) } else { bits })
        });
        assert_eq!(
            executable.prepare_resume(TARGET, &invalid).expect_err("binding width mismatch"),
            EvalError::BindingWidthMismatch {
                block: TARGET,
                value,
                expected: Width::B32,
                found: Width::B8,
            }
        );
    }
    Ok(())
}

#[test]
fn resume_across_loop_backedges_diamond_arms_and_call_continuation()
-> Result<(), Box<dyn std::error::Error>> {
    let function = parse(
        "fn @resume_loop(%1: bv32, %2: bv1) -> bv32 {
            bb0:
                %10: bv32 = const 7
                jump bb1(0:bv32, 0:bv32)
            bb1(%11: bv32, %12: bv32):
                %13: bv1 = ult %11, %1
                br_if %13, bb2, bb6
            bb2:
                br_if %2, bb3, bb4
            bb3:
                %14: bv32 = add %12, %10
                jump bb5(%14)
            bb4:
                %15: bv32 = add %12, %1
                jump bb5(%15)
            bb5(%16: bv32):
                %17: bv32 = add %11, 1:bv32
                jump bb1(%17, %16)
            bb6:
                call 3:bv32, 99:bv64, bb7(%12)
            bb7(%18: bv32):
                %19: bv32 = add %18, %10
                ret %19
        }",
    )?;
    let executable = Executable::new(&function)?;
    let header = BlockId(1);
    let continuation = BlockId(7);
    assert_eq!(executable.block_live_ins(header), Some(vec![ValueId(1), ValueId(2), ValueId(10)]));
    assert_eq!(executable.block_live_ins(continuation), Some(vec![ValueId(10)]));
    let call = Exit::Call(Address { context: ContextId(3), pc: 99 });
    for (flag, first, final_acc) in [(0, 3, 9), (1, 7, 21)] {
        let flag = Bits::from_u64(Width::B1, flag);
        let mut full = executable.start(&[b32(3), flag.clone()])?;
        let mut env = Ram::default();
        assert_eq!(full.run(&mut env, 40)?, call);
        let expected = Exit::Return(vec![b32(final_acc + 7)]);
        assert_eq!(full.run(&mut env, 2)?, expected);

        let state = executable.prepare_resume(header, &[
            (ValueId(1), b32(3)),
            (ValueId(2), flag),
            (ValueId(10), b32(7)),
            (ValueId(11), b32(1)),
            (ValueId(12), b32(first)),
        ])?;
        let mut resumed = Executable::resume_prepared(state);
        assert_eq!(resumed.run(&mut env, 30)?, call);
        assert_eq!(resumed.site(), Some(Site::Inst(continuation, 0)));
        assert_eq!(resumed.run(&mut env, 2)?, expected);

        let state = executable.prepare_resume(continuation, &[
            (ValueId(10), b32(7)),
            (ValueId(18), b32(final_acc)),
        ])?;
        assert_eq!(Executable::resume_prepared(state).run(&mut env, 2)?, expected);
    }
    Ok(())
}

#[test]
fn resume_self_loop_until_indirect_jump() -> Result<(), Box<dyn std::error::Error>> {
    let function = parse(
        "fn @resume_self_loop() -> () {
            bb0:
                %5: bv64 = const 4096
                jump bb1(1:bv32)
            bb1(%7: bv32):
                %8: bv32 = add %7, 1:bv32
                %9: bv1 = ult %8, 4:bv32
                br_if %9, bb1(%8), bb2
            bb2:
                indirect_jump 3:bv32, %5
        }",
    )?;
    let executable = Executable::new(&function)?;
    assert_eq!(executable.block_live_ins(TARGET), Some(vec![X]));
    assert_eq!(
        executable.prepare_resume(TARGET, &[(P, b32(1))]).expect_err("missing jump target"),
        EvalError::MissingLiveIn { block: TARGET, value: X, expected: Width::B64 }
    );

    let state = executable.prepare_resume(TARGET, &[(P, b32(1)), (X, Bits::from_u64(Width::B64, 4096))])?;
    let mut resumed = Executable::resume_prepared(state);
    assert_eq!(
        resumed.run(&mut Ram::default(), 10)?,
        Exit::IndirectJump(Address { context: ContextId(3), pc: 4096 })
    );
    assert_eq!(resumed.value(P), Some(&b32(3)));
    Ok(())
}

#[test]
fn verify_long_chain_with_many_live_ins() -> Result<(), Box<dyn std::error::Error>> {
    const LAST: u32 = 1999;
    const PARAMS: u32 = 500;
    let ids: Vec<_> = (0..PARAMS).map(ValueId).collect();
    let function = Function {
        name: "chain".into(),
        params: ids.iter().map(|&id| Binding { id, width: Width::B32 }).collect(),
        returns: vec![Width::B32; PARAMS as usize],
        blocks: (0..=LAST)
            .map(|block| Block {
                params: vec![],
                insts: vec![],
                term: if block == LAST {
                    Term::Return(ids.iter().copied().map(Operand::Value).collect())
                } else {
                    Term::Jump(Edge { block: BlockId(block + 1), args: vec![] })
                },
            })
            .collect(),
    };
    let verified = VerifiedFunction::verify(&function)?;
    let executable = Executable::new(&function)?;
    for block in [BlockId(0), BlockId(LAST)] {
        assert_eq!(verified.block_live_ins(block).as_deref(), Some(ids.as_slice()));
        assert_eq!(executable.block_live_ins(block).as_deref(), Some(ids.as_slice()));
    }
    Ok(())
}
