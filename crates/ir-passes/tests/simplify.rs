use ir_core::{
    ast::*,
    provenance::{Address, Bundle, Provenance, Site, SourceInst},
    text::parse,
    verify::verify,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
use ir_passes::{ReadOnlyImage, simplify::simplify};

fn bits(w: Width, n: u64) -> Bits {
    Bits::from_u64(w, n)
}

fn imm(w: Width, n: u64) -> Operand {
    Operand::Imm(bits(w, n))
}

fn optimized(source: &str) -> Result<(Function, Function), String> {
    let before = parse(source)?;
    verify(&before)?;
    let mut after = before.clone();
    simplify(&mut after)?;
    verify(&after)?;
    let mut again = after.clone();
    simplify(&mut again)?;
    assert_eq!(after, again, "simplifying twice changed the result");
    Ok((before, after))
}

fn pure_parity<const N: usize>(
    before: &Function,
    after: &Function,
    cases: impl IntoIterator<Item = [Bits; N]>,
) -> Result<(), String> {
    let before = Executable::new(before)?;
    let after = Executable::new(after)?;
    for args in cases {
        let expected = before.start(&args)?.run(&mut Ram::default(), 1000)?;
        let actual = after.start(&args)?.run(&mut Ram::default(), 1000)?;
        assert_eq!(expected, actual, "{args:?}");
    }
    Ok(())
}

#[test]
fn copies_and_multi_result_literals_cross_non_topological_blocks() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @copies(%x: bv8) -> (bv8, bv8, bv1, bv1, bv8, bv1, bv1) {
        entry:
            jump producer
        consumer(%p: bv8):
            %copy: bv8 = select 1:bv1, %p, %x
            %copy2: bv8 = trunc[bv8] %copy
            ret %copy2, %sum, %c, %v, %diff, %b, %o
        producer:
            %one: bv1 = const 1
            %zero: bv1 = const 0
            %sum: bv8, %c: bv1, %v: bv1 = adc 255:bv8, 0:bv8, %one
            %diff: bv8, %b: bv1, %o: bv1 = sbb 128:bv8, 1:bv8, %zero
            %input: bv8 = or %x, 0:bv8
            %dead: bv8 = xor %x, %diff
            jump consumer(%input)
    }",
    )?;
    assert_eq!(after.blocks.len(), 1);
    assert!(after.blocks[0].insts.is_empty());
    assert_eq!(
        after.blocks[0].term,
        Term::Return(vec![
            Operand::Value(after.params[0].id),
            imm(Width::B8, 0),
            imm(Width::B1, 1),
            imm(Width::B1, 0),
            imm(Width::B8, 127),
            imm(Width::B1, 0),
            imm(Width::B1, 1),
        ])
    );
    pure_parity(&before, &after, [0, 3, 255].map(|x| [bits(Width::B8, x)]))
}

#[test]
fn live_loop_parameters_still_swap_in_parallel_after_pruning_dead_cycles() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @swap(%n: bv8) -> (bv8, bv8) {
        entry:
            jump header(%n, 3:bv8, 7:bv8, 11:bv8, 23:bv8)
        backedge:
            %next: bv8 = sub %i, 1:bv8
            %unused: bv8 = add %q, 3:bv8
            jump header(%next, %b, %a, %unused, %p)
        header(%i: bv8, %a: bv8, %b: bv8, %p: bv8, %q: bv8):
            %more: bv1 = ne %i, 0:bv8
            br_if %more, backedge, done(%a, %b)
        done(%left: bv8, %right: bv8):
            ret %left, %right
    }",
    )?;
    let header = &after.blocks[2];
    assert_eq!(header.params.len(), 3);
    assert_eq!(after.blocks[1].insts.len(), 1);
    let Term::Jump(backedge) = &after.blocks[1].term else {
        panic!("expected a loop backedge")
    };
    assert_eq!(
        &backedge.args[1..],
        &[
            Operand::Value(header.params[2].id),
            Operand::Value(header.params[1].id),
        ]
    );
    assert!(after.blocks[3].params.is_empty());
    pure_parity(
        &before,
        &after,
        [0, 1, 2, 3, 32, 63].map(|n| [bits(Width::B8, n)]),
    )
}

#[test]
fn parallel_edges_and_the_call_continuation_drop_only_dead_arguments() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @parallel(%take: bv1, %arg: bv8) -> bv8 {
        entry:
            br_if %take, invoke(%arg, 1:bv8), invoke(%arg, 2:bv8)
        invoke(%live: bv8, %dead: bv8):
            call 1:bv32, 0x8000000:bv32, resume(%live, %dead)
        resume(%out: bv8, %discard: bv8):
            ret %out
    }",
    )?;
    assert_eq!(after.blocks.len(), 2);
    let Term::Call { continuation, .. } = &after.blocks[0].term else {
        panic!("lost call")
    };
    assert_eq!(continuation.block, BlockId(1));
    assert!(continuation.args.is_empty());
    assert!(after.blocks[1].params.is_empty());
    let before = Executable::new(&before)?;
    let after = Executable::new(&after)?;
    for take in [0, 1] {
        let args = [bits(Width::B1, take), bits(Width::B8, 0x96)];
        let mut a = before.start(&args)?;
        let mut b = after.start(&args)?;
        let first = a.run(&mut Ram::default(), 30)?;
        assert!(matches!(first, Exit::Call(_)));
        assert_eq!(first, b.run(&mut Ram::default(), 30)?);
        let second = a.run(&mut Ram::default(), 30)?;
        assert_eq!(second, Exit::Return(vec![args[1].clone()]));
        assert_eq!(second, b.run(&mut Ram::default(), 30)?);
    }
    Ok(())
}

#[test]
fn forwarding_composes_parallel_edges_and_call_resume_with_exact_sources() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @forward(%call: bv1, %split: bv1, %take: bv1, %a: bv8, %b: bv8)
             -> (bv8, bv8, bv8, bv8) {
         entry:
            br_if %call, invoke, route
         tail(%out: bv8, %tag: bv8, %value: bv8, %ambient: bv8):
            %dead: bv8 = add %out, %tag
            write_mem[bv8, le, align=1] 0:bv32, %out
            device_write[7, bv8] %tag
            ret %out, %tag, %value, %ambient
         relay1(%p: bv8, %q: bv8):
            jump relay2(%q, %p)
         choose:
            br_if %take, relay1(%a, %b), relay1(%b, %a)
         relay2(%r: bv8, %s: bv8):
            jump tail(%s, %r, 9:bv8, %a)
         invoke:
            barrier[3]
            call 1:bv32, 0x8000000:bv32, relay2(%b, %a)
         route:
            br_if %split, choose, tail(%a, %a, 6:bv8, %b)
        }",
    )?;
    let [_, tail, choose, invoke, _] = after.blocks.as_slice() else {
        panic!("expected both empty jumps to be forwarded");
    };
    assert_eq!(tail.params.len(), 4);
    let Term::BranchIf { yes, no, .. } = &choose.term else {
        panic!("lost parallel branch");
    };
    let Term::Call { continuation, .. } = &invoke.term else {
        panic!("lost call");
    };
    let a = Operand::Value(after.params[3].id);
    let b = Operand::Value(after.params[4].id);
    for (edge, args) in [
        (yes, [a.clone(), b.clone(), imm(Width::B8, 9), a.clone()]),
        (no, [b.clone(), a.clone(), imm(Width::B8, 9), a.clone()]),
        (continuation, [a.clone(), b, imm(Width::B8, 9), a]),
    ] {
        assert_eq!(edge.block, BlockId(1));
        assert_eq!(edge.args, args);
    }

    let mut source = Provenance::new();
    let mut pc = 0;
    for (b, block) in before.blocks.iter().enumerate() {
        let b = BlockId(b as u32);
        for site in (0..block.insts.len())
            .map(|i| Site::Inst(b, i))
            .chain([Site::Term(b)])
        {
            let bundle: Bundle = vec![SourceInst {
                address: Address {
                    context: ContextId(1),
                    pc,
                },
                bytes: Box::new([pc as u8; 2]),
            }]
            .into();
            source.insert(site, bundle);
            pc += 2;
        }
    }
    let input = ir_passes::VerifiedBody::canonical(before.clone(), source.clone())?;
    let origins = ir_passes::canonicalize(input, &ReadOnlyImage::new(&[])?)?;
    let (tracked, provenance) = origins.transformed.body.into_parts();
    assert_eq!(tracked, after);
    assert_eq!(origins.terminators, [0, 1, 3, 5, 6].map(BlockId));
    let mut expected = Provenance::new();
    for (b, &origin) in origins.terminators.iter().enumerate() {
        expected.insert(
            Site::Term(BlockId(b as u32)),
            source[&Site::Term(origin)].clone(),
        );
    }
    for (b, i, origin_b, origin_i) in [(1, 0, 1, 1), (1, 1, 1, 2), (3, 0, 5, 0)] {
        expected.insert(
            Site::Inst(BlockId(b), i),
            source[&Site::Inst(BlockId(origin_b), origin_i)].clone(),
        );
    }
    assert_eq!(provenance, expected);

    let original = Executable::new(&before)?;
    let forwarded = Executable::new(&after)?;
    for (call, split, take) in [(0, 0, 0), (0, 1, 0), (0, 1, 1), (1, 0, 0)] {
        let args = [
            bits(Width::B1, call),
            bits(Width::B1, split),
            bits(Width::B1, take),
            bits(Width::B8, 12),
            bits(Width::B8, 34),
        ];
        let host = || Host {
            ram: Ram {
                bytes: vec![0],
                ..Ram::default()
            },
            ..Host::default()
        };
        let (mut original_host, mut forwarded_host) = (host(), host());
        let mut a = original.start(&args)?;
        let mut b = forwarded.start(&args)?;
        if call == 1 {
            let expected = a.run(&mut original_host, 30)?;
            assert!(matches!(expected, Exit::Call(_)));
            assert_eq!(b.run(&mut forwarded_host, 30)?, expected);
            assert_eq!(forwarded_host.trace, original_host.trace);
        }
        assert_eq!(
            b.run(&mut forwarded_host, 30)?,
            a.run(&mut original_host, 30)?,
        );
        assert_eq!(forwarded_host.trace, original_host.trace);
        assert_eq!(forwarded_host.ram.bytes, original_host.ram.bytes);
    }
    Ok(())
}

#[test]
fn forwarding_retains_parameters_that_escape_and_avoids_new_self_edges() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @escaping(%take: bv1, %a: bv8, %b: bv8) -> bv8 {
         entry:
            br_if %take, relay(%a), relay(%b)
         relay(%p: bv8):
            jump header(1:bv1)
         header(%again: bv1):
            br_if %again, back, done
         back:
            jump header(0:bv1)
         done:
            ret %p
        }",
    )?;
    assert_eq!(before, after);
    pure_parity(
        &before,
        &after,
        [0, 1].map(|take| [bits(Width::B1, take), bits(Width::B8, 41), bits(Width::B8, 52)]),
    )
}

#[test]
fn forwarding_does_not_remove_an_empty_loop_header() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @header(%repeat: bv1) -> bv1 {
         entry:
            jump header(1:bv1)
         header(%flag: bv1):
            jump body(%flag)
         body(%more: bv1):
            br_if %more, update, done
         update:
            br_if %repeat, header(0:bv1), body(0:bv1)
         done:
            ret %repeat
        }",
    )?;
    assert_eq!(before, after);
    pure_parity(&before, &after, [0, 1].map(|repeat| [bits(Width::B1, repeat)]))
}

#[test]
fn forwarding_does_not_duplicate_a_join_tuple() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @join(%side: bv1, %finish: bv1, %arg: bv8) -> bv8 {
         entry:
            br_if %side, left, right
         left:
            br_if %finish, tail(0:bv8), relay
         right:
            br_if %finish, tail(1:bv8), relay
         relay:
            jump tail(%arg)
         tail(%out: bv8):
            ret %out
        }",
    )?;
    assert_eq!(before, after);
    Ok(())
}

fn condition_definition(f: &Function) -> &Inst {
    let Operand::Value(cond) = f
        .blocks
        .iter()
        .find_map(|b| {
            if let Term::BranchIf { cond, .. } = &b.term {
                Some(cond)
            } else {
                None
            }
        })
        .expect("expected a conditional branch")
    else {
        panic!("comparison must produce an SSA value")
    };
    f.blocks
        .iter()
        .flat_map(|b| &b.insts)
        .find(|i| i.results.iter().any(|b| b.id == *cond))
        .expect("expected an instruction defining the branch condition")
}

#[test]
fn arm_cmp_flag_idioms_become_direct_signed_unsigned_and_equality_branches() -> Result<(), String> {
    use Binary::*;
    for (cond, op, swapped) in [
        ("%z", Eq, false),
        ("%nz", Ne, false),
        ("%c", ULe, true),
        ("%borrow", ULt, false),
        ("%hi", ULt, true),
        ("%ls", ULe, false),
        ("%ge", SLe, true),
        ("%lt", SLt, false),
        ("%gt", SLt, true),
        ("%le", SLe, false),
    ] {
        // The flag producer occurs later in block numbering and forwards flags on an edge.
        let (before, after) = optimized(&format!(
            "fn @cmp(%4294967295: bv8, %rhs: bv8) -> bv8 {{
            entry:
                jump producer
            check(%sum: bv8, %borrow: bv1, %overflow: bv1):
                %n: bv1 = extract[7, bv1] %sum
                %z: bv1 = eq %sum, 0:bv8
                %c: bv1 = not %borrow
                %nz: bv1 = not %z
                %hi: bv1 = and %c, %nz
                %ls: bv1 = not %hi
                %ge: bv1 = eq %n, %overflow
                %lt: bv1 = xor %n, %overflow
                %gt: bv1 = and %ge, %nz
                %le: bv1 = not %gt
                br_if {cond}, taken, fallthrough
            taken:
                ret 1:bv8
            fallthrough:
                ret 0:bv8
            producer:
                %r: bv8, %b: bv1, %v: bv1 = sbb %4294967295, %rhs, 0:bv1
                jump check(%r, %b, %v)
        }}"
        ))?;
        let test = condition_definition(&after);
        let a = Operand::Value(after.params[usize::from(swapped)].id);
        let b = Operand::Value(after.params[usize::from(!swapped)].id);
        assert_eq!(test.op, Op::Binary(op), "{cond}");
        assert_eq!(test.args, [a, b], "{cond}");
        assert_eq!(
            after.blocks.iter().map(|b| b.insts.len()).sum::<usize>(),
            1,
            "{cond}"
        );
        let samples = [0, 1, 2, 126, 127, 128, 129, 254, 255];
        pure_parity(
            &before,
            &after,
            samples
                .into_iter()
                .flat_map(|a| samples.map(|b| [bits(Width::B8, a), bits(Width::B8, b)])),
        )?;
    }
    Ok(())
}

#[test]
fn adc_and_borrow_in_compare_correctly_including_single_bit_signed_values() -> Result<(), String> {
    use Binary::*;
    for (op, carry, prep, rhs, cond, expected, complement) in [
        ("adc", 1, "%inv: bv1 = not %b", "%inv", "%c", ULe, false),
        ("adc", 0, "", "%b", "%c", ULt, true),
        ("sbb", 1, "", "%b", "%c", ULe, false),
        ("sbb", 1, "", "%b", "%signed", SLe, false),
    ] {
        let (before, after) = optimized(&format!(
            "fn @flag(%a: bv1, %b: bv1) -> bv1 {{
            entry:
                {prep}
                %r: bv1, %c: bv1, %v: bv1 = {op} %a, {rhs}, {carry}:bv1
                %n: bv1 = extract[0, bv1] %r
                %signed: bv1 = ne %n, %v
                br_if {cond}, taken, fallthrough
            taken:
                ret 1:bv1
            fallthrough:
                ret 0:bv1
        }}"
        ))?;
        assert_eq!(condition_definition(&after).op, Op::Binary(expected));
        assert_eq!(after.blocks[0].insts.len(), if complement { 2 } else { 1 });
        pure_parity(
            &before,
            &after,
            [0, 1]
                .into_iter()
                .flat_map(|a| [0, 1].map(|b| [bits(Width::B1, a), bits(Width::B1, b)])),
        )?;
    }
    Ok(())
}

#[test]
fn signed_pattern_requires_both_flags_from_the_same_arithmetic() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @unrelated(%a: bv8, %b: bv8, %c: bv8) -> bv1 {
        entry:
            %r: bv8, %borrow1: bv1, %v1: bv1 = sbb %a, %b, 0:bv1
            %s: bv8, %borrow2: bv1, %v2: bv1 = sbb %b, %c, 0:bv1
            %n: bv1 = extract[7, bv1] %r
            %mixed: bv1 = xor %n, %v2
            br_if %mixed, taken, fallthrough
        taken:
            ret 1:bv1
        fallthrough:
            ret 0:bv1
    }",
    )?;
    assert_eq!(condition_definition(&after).op, Op::Binary(Binary::Xor));
    pure_parity(
        &before,
        &after,
        [[0, 0, 0], [1, 127, 128], [127, 128, 1], [128, 1, 127]]
            .map(|inputs| inputs.map(|v| bits(Width::B8, v))),
    )
}

#[test]
fn dead_flags_do_not_force_multi_result_arithmetic() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @data(%a: bv8, %b: bv8, %carry: bv1) -> (bv8, bv8, bv8) {
        entry:
            %r: bv8, %b0: bv1, %v0: bv1 = sbb %a, %b, 0:bv1
            %s: bv8, %b1: bv1, %v1: bv1 = sbb %a, %r, %carry
            %t: bv8, %c: bv1, %v2: bv1 = adc %b, %s, 1:bv1
            ret %r, %s, %t
    }",
    )?;
    assert!(
        after.blocks[0]
            .insts
            .iter()
            .all(|i| i.results.len() == 1 && !matches!(i.op, Op::Adc | Op::Sbb))
    );
    pure_parity(
        &before,
        &after,
        [[0, 0, 0], [0, 255, 1], [127, 128, 0], [128, 1, 1]]
            .map(|[a, b, c]| [bits(Width::B8, a), bits(Width::B8, b), bits(Width::B1, c)]),
    )
}

#[test]
fn narrowing_mixed_extensions_keeps_the_retained_sign() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @narrow(%x: bv8) -> (bv16, bv16) {
        entry:
            %sx: bv32 = sext[bv32] %x
            %sz: bv64 = zext[bv64] %sx
            %s: bv16 = trunc[bv16] %sz
            %zx: bv32 = zext[bv32] %x
            %zs: bv64 = sext[bv64] %zx
            %z: bv16 = extract[0, bv16] %zs
            ret %s, %z
    }",
    )?;
    let [signed, zero] = after.blocks[0].insts.as_slice() else {
        panic!("expected only the two narrow extensions");
    };
    let source = Operand::Value(after.params[0].id);
    assert_eq!(signed.op, Op::SExt(Width::B16));
    assert_eq!(signed.args, std::slice::from_ref(&source));
    assert_eq!(zero.op, Op::ZExt(Width::B16));
    assert_eq!(zero.args, [source]);
    pure_parity(&before, &after, (0..256).map(|x| [bits(Width::B8, x)]))
}

#[derive(Default)]
struct Host {
    ram: Ram,
    trace: Vec<(String, Option<Bits>)>,
}
impl MachineEnv for Host {
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        let reg = RegId(0);
        self.trace
            .push((format!("{e:?}"), self.ram.regs.get(&reg).cloned()));
        match e {
            Event::Barrier(BarrierReason::Arch(3)) => {
                self.ram.regs.insert(reg, bits(Width::B8, 42));
                Ok(None)
            }
            Event::DeviceWrite(7, _) => Ok(None),
            Event::ReadReg(..)
            | Event::WriteReg(..)
            | Event::ReadMem(..)
            | Event::WriteMem(..)
            | Event::ReadInput(..)
            | Event::Trap(..)
            | Event::Barrier(..)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..) => self.ram.event(e),
        }
    }
}

#[test]
fn addresses_keep_one_modular_offset_and_events_keep_order_on_success_and_fault()
-> Result<(), String> {
    let (before, after) = optimized(
        "fn @effects(%base: bv16) -> bv8 {
        entry:
            %offset: bv16 = add 65530:bv16, %base
            %middle: bv16 = add %offset, 30:bv16
            write_reg[0, bv8] 9:bv8
            jump access
        access:
            %addr: bv16 = sub %middle, 11:bv16
            %same: bv16 = sub %middle, 24:bv16
            write_mem[bv8, le, align=1] %addr, 71:bv8
            barrier[3]
            %reg: bv8 = read_reg[0, bv8]
            %unused: bv8 = read_mem[bv8, le, align=1] %same
            device_write[7, bv8] %reg
            ret %reg
    }",
    )?;
    assert_eq!(after.blocks.len(), 1);
    let insts = &after.blocks[0].insts;
    let adds: Vec<_> = insts.iter().filter(|i| i.op.is_pure()).collect();
    let base = Operand::Value(after.params[0].id);
    let [add] = adds[..] else { panic!("one remaining offset: {adds:?}") };
    assert_eq!((&add.op, &add.args[..]), (&Op::Binary(Binary::Add), &[base.clone(), imm(Width::B16, 13)][..]));
    // A zero total offset is the base itself, not `add base, 0`.
    let read = insts.iter().find(|i| matches!(i.op, Op::ReadMem(_))).expect("read event");
    assert_eq!(read.args, [base]);
    let before = Executable::new(&before)?;
    let after = Executable::new(&after)?;
    for address in [0, 16, 0xfffd] {
        let args = [bits(Width::B16, address)];
        let host = || Host {
            ram: Ram {
                bytes: vec![0; 64],
                ..Ram::default()
            },
            ..Host::default()
        };
        let (mut original, mut simplified) = (host(), host());
        let expected = before.start(&args)?.run(&mut original, 100);
        assert_eq!(expected, after.start(&args)?.run(&mut simplified, 100));
        if address == 0xfffd {
            assert!(expected.is_err());
            assert_eq!(original.trace.len(), 5);
        } else {
            assert_eq!(expected, Ok(Exit::Return(vec![bits(Width::B8, 42)])));
            assert_eq!(original.ram.bytes[(address + 13) as usize], 71);
            assert_eq!(original.trace.len(), 6);
        }
        assert_eq!(original.trace, simplified.trace);
        assert_eq!(original.ram.bytes, simplified.ram.bytes);
        assert_eq!(original.ram.regs, simplified.ram.regs);
    }
    Ok(())
}

#[test]
fn materialized_flags_and_untaken_effects_are_preserved_appropriately() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @observable(%a: bv8, %b: bv8) -> bv1 {
        entry:
            %sum: bv8, %borrow: bv1, %overflow: bv1 = sbb %a, %b, 0:bv1
            write_reg[4, bv1] %overflow
            br_if %borrow, small, large
        small:
            br_if 0:bv1, discarded, done
        discarded:
            trap[7]
            ret 0:bv1
        done:
            ret 1:bv1
        large:
            ret 0:bv1
    }",
    )?;
    assert_eq!(condition_definition(&after).op, Op::Binary(Binary::ULt));
    assert!(after.blocks[0].insts.iter().any(|i| i.op == Op::Sbb));
    assert!(
        !after
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(|i| matches!(i.op, Op::Trap(_)))
    );
    let before = Executable::new(&before)?;
    let after = Executable::new(&after)?;
    for [a, b] in [[0, 1], [0, 0], [127, 255], [128, 1]] {
        let args = [bits(Width::B8, a), bits(Width::B8, b)];
        let (mut original, mut simplified) = (Host::default(), Host::default());
        assert_eq!(
            before.start(&args)?.run(&mut original, 100)?,
            after.start(&args)?.run(&mut simplified, 100)?
        );
        assert_eq!(original.trace, simplified.trace);
        assert_eq!(original.ram.regs, simplified.ram.regs);
        assert!(simplified.ram.regs.contains_key(&RegId(4)));
    }
    Ok(())
}

#[test]
fn cold_chain_sinks_across_blocks_without_moving_events() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @cold(%enter: bv1, %fail: bv1, %a: bv8, %b: bv8) -> bv8 {
        entry:
            %sample: bv8 = read_reg[0, bv8]
            %root: bv8 = add %a, %sample
            br_if %enter, producer, hot
        cold:
            %flag: bv1 = xor %carry, %overflow
            write_reg[0, bv8] %mixed
            write_reg[1, bv1] %flag
            trap_exit[7]
        hot:
            %dead: bv8 = mul %root, %a
            ret %b
        producer:
            %sum: bv8, %carry: bv1, %overflow: bv1 = adc %root, %b, 0:bv1
            %word: bv8 = xor %sum, %a
            barrier[3]
            br_if %fail, relay, hot
        relay:
            %mixed: bv8 = xor %word, %b
            jump cold
    }",
    )?;
    let [entry, hot, producer, trap] = after.blocks.as_slice() else {
        panic!("expected relay and cold to merge");
    };
    assert_eq!(entry.insts, before.blocks[0].insts[..1]);
    assert!(hot.insts.is_empty());
    assert_eq!(producer.insts, before.blocks[3].insts[2..]);
    assert_eq!(trap.term, Term::TrapExit(TrapReason::Arch(7)));
    let expected = before.blocks[0].insts[1..]
        .iter()
        .chain(&before.blocks[3].insts[..2])
        .chain(&before.blocks[4].insts)
        .chain(&before.blocks[1].insts);
    assert!(trap.insts.iter().eq(expected));

    let before = Executable::new(&before)?;
    let after = Executable::new(&after)?;
    let cases = [
        (0, 0, 7, 42),
        (1, 0, 127, 2),
        (1, 1, 127, 2),
        (1, 1, 18, 245),
    ];
    for (enter, fail, a, b) in cases {
        let args = [
            bits(Width::B1, enter),
            bits(Width::B1, fail),
            bits(Width::B8, a),
            bits(Width::B8, b),
        ];
        let host = || {
            let mut host = Host::default();
            host.ram.regs.insert(RegId(0), bits(Width::B8, 63));
            host
        };
        let (mut original, mut sunk) = (host(), host());
        assert_eq!(
            before.start(&args)?.run(&mut original, 100)?,
            after.start(&args)?.run(&mut sunk, 100)?
        );
        assert_eq!(original.trace, sunk.trace);
        assert_eq!(original.ram.regs, sunk.ram.regs);
    }
    Ok(())
}

#[test]
fn hot_result_and_live_trap_edge_argument_keep_their_producers() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @pinned(%cold: bv1, %take: bv1, %x: bv8, %y: bv8, %in: bv1) -> bv1 {
        entry:
            %sum: bv8, %carry: bv1, %overflow: bv1 = adc %x, %y, %in
            %edge: bv8 = add %x, 1:bv8
            br_if %cold, fork, hot
        fork:
            br_if %take, trapped(%edge), trapped(%x)
        trapped(%phi: bv8):
            write_reg[0, bv8] %sum
            write_reg[1, bv8] %phi
            trap_exit[8]
        hot:
            ret %carry
    }",
    )?;
    assert_eq!(before, after);
    Ok(())
}

#[test]
fn separate_traps_can_sink_consumers_but_not_their_shared_producer() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @split(%flip: bv1, %x: bv8, %y: bv8) -> () {
        entry:
            %r: bv8, %carry: bv1, %overflow: bv1 = adc %x, %y, 0:bv1
            %word: bv8 = xor %r, %x
            %flag: bv1 = xor %carry, %flip
            br_if %flip, left, right
        left:
            write_reg[0, bv8] %word
            trap_exit[1]
        right:
            write_reg[1, bv1] %flag
            trap_exit[2]
    }",
    )?;
    assert_eq!(after.blocks[0].insts, before.blocks[0].insts[..1]);
    for block in [1, 2] {
        let insts = &after.blocks[block].insts;
        assert_eq!(insts[0], before.blocks[0].insts[block]);
        assert_eq!(insts[1..], before.blocks[block].insts);
    }
    Ok(())
}

#[test]
fn cold_user_does_not_sink_non_total_fp() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @fp(%cold: bv1, %mode: bv3, %x: bv32) -> bv32 {
        entry:
            write_reg[3, bv32] 7:bv32
            %r: bv32, %flags: bv5 = ffma[f32, ieee] %x, 0:bv32, 0:bv32, %mode
            %word: bv32 = xor %r, %x
            write_reg[3, bv32] 9:bv32
            br_if %cold, fail, done
        fail:
            write_reg[4, bv32] %word
            trap_exit[11]
        done:
            ret %x
    }",
    )?;
    let entry = &before.blocks[0].insts;
    assert!(
        after.blocks[0]
            .insts
            .iter()
            .eq(entry[..2].iter().chain(&entry[3..]))
    );
    assert_eq!(after.blocks[1].insts[0], entry[2]);
    for f in [&before, &after] {
        let code = Executable::new(f)?;
        for cold in [0, 1] {
            let x = bits(Width::B32, 0x3f80_0000);
            for mode in [0, 7] {
                let args = [bits(Width::B1, cold), bits(Width::B3, mode), x.clone()];
                let mut ram = Ram::default();
                let exit = code.start(&args)?.run(&mut ram, 100);
                if mode == 7 {
                    assert!(exit.is_err());
                    assert_eq!(ram.regs[&RegId(3)], bits(Width::B32, 7));
                } else {
                    assert_eq!(
                        exit?,
                        if cold == 0 {
                            Exit::Return(vec![x.clone()])
                        } else {
                            Exit::Trap(TrapReason::Arch(11))
                        }
                    );
                    assert_eq!(ram.regs[&RegId(3)], bits(Width::B32, 9));
                }
            }
        }
    }
    Ok(())
}

#[test]
fn zero_identity_arithmetic_folds_to_its_source_with_constant_flags() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @copies(%x: bv8, %y: bv8, %carry: bv1) -> (bv8, bv8, bv8, bv8, bv1, bv1, bv8, bv1, bv1, bv8, bv8, bv1) {
        entry:
            %a: bv8 = add %x, 0:bv8
            %b: bv8 = sub %y, 0:bv8
            %c: bv8 = add 0:bv8, %x
            %d: bv8, %dc: bv1, %dv: bv1 = adc 0:bv8, %x, 0:bv1
            %e: bv8, %eb: bv1, %ev: bv1 = sbb %y, 0:bv8, 0:bv1
            %neg: bv8, %nb: bv1, %nv: bv1 = sbb 0:bv8, %y, 0:bv1
            %inc: bv8, %ic: bv1, %iv: bv1 = adc %x, 0:bv8, %carry
            ret %a, %b, %c, %d, %dc, %dv, %e, %eb, %ev, %neg, %inc, %ic
    }",
    )?;
    let [x, y, _] = after.params[..] else { panic!("three parameters") };
    let (x, y, zero) = (Operand::Value(x.id), Operand::Value(y.id), imm(Width::B1, 0));
    let Term::Return(values) = &after.blocks[0].term else { panic!("one returning block") };
    assert_eq!(values[..9], [x.clone(), y.clone(), x.clone(), x, zero.clone(), zero.clone(), y, zero.clone(), zero]);
    // Negation and a variable carry-in are not identities.
    let kept: Vec<_> = after.blocks[0].insts.iter().map(|i| i.op.clone()).collect();
    assert_eq!(kept, [Op::Binary(Binary::Sub), Op::Adc]);
    let samples = [0, 1, 127, 128, 255];
    pure_parity(
        &before,
        &after,
        samples.into_iter().flat_map(|x| {
            samples.into_iter().flat_map(move |y| {
                [0, 1].map(|c| [bits(Width::B8, x), bits(Width::B8, y), bits(Width::B1, c)])
            })
        }),
    )
}

/// `xor eax, eax` lifts as `xor` of two separate `extract`s of one register
/// read: once they are shared, the result and every self-comparison is a
/// constant. A borrow-in or distinct operands keep theirs.
#[test]
fn shared_projections_cancel_to_constants() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @zeroes(%y: bv32, %in: bv1, %c: bv1) -> (bv32, bv32, bv1, bv1, bv1, bv1, bv1, bv32, bv32, bv1, bv32) {
        entry:
            %r: bv64 = read_reg[0, bv64]
            %lo: bv32 = extract[0, bv32] %r
            %lo2: bv32 = extract[0, bv32] %r
            %zero: bv32 = xor %lo, %lo2
            %diff: bv32 = sub %lo2, %lo
            %d: bv32, %bo: bv1, %v: bv1 = sbb %lo, %lo2, 0:bv1
            %eq: bv1 = eq %lo, %lo2
            %lt: bv1 = slt %lo2, %lo
            %le: bv1 = ule %lo, %lo2
            %k: bv32, %kb: bv1, %kv: bv1 = sbb %y, %y, %in
            %other: bv32 = xor %y, %zero
            br_if %c, again, done(%zero)
        again:
            %lo3: bv32 = extract[0, bv32] %r
            %p: bv32 = add %lo3, %diff
            jump done(%p)
        done(%q: bv32):
            ret %zero, %diff, %bo, %v, %eq, %lt, %le, %k, %other, %kb, %q
    }",
    )?;
    let Term::Return(values) = &after.blocks.last().ok_or("a block")?.term else { panic!("a returning block") };
    let [y, ..] = after.params[..] else { panic!("three parameters") };
    assert_eq!(values[..7], [
        imm(Width::B32, 0), imm(Width::B32, 0), imm(Width::B1, 0), imm(Width::B1, 0),
        imm(Width::B1, 1), imm(Width::B1, 0), imm(Width::B1, 1),
    ], "{after}");
    assert_eq!(values[8], Operand::Value(y.id), "{after}");
    // Only `sbb %y, %y, %in` and the shared low half for the join survive.
    let kept: Vec<_> = after.blocks.iter().flat_map(|b| &b.insts).map(|i| i.op.clone()).collect();
    assert_eq!(kept, [Op::ReadReg(RegId(0), Width::B64), Op::Extract { lo: 0, width: Width::B32 }, Op::Sbb], "{after}");
    let samples = [0, 1, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff];
    let regs = [0u64, 1, 0x8000_0000_0000_0001, u64::MAX];
    let (before, after) = (Executable::new(&before)?, Executable::new(&after)?);
    for y in samples {
        for (borrow, c) in [(0, 0), (1, 0), (0, 1), (1, 1)] {
            for r in regs {
                let run = |code: &Executable| -> Result<_, String> {
                    let mut ram = Ram::default();
                    ram.regs.insert(RegId(0), bits(Width::B64, r));
                    let args = [bits(Width::B32, y), bits(Width::B1, borrow), bits(Width::B1, c)];
                    Ok((code.start(&args)?.run(&mut ram, 1000)?, ram.regs))
                };
                assert_eq!(run(&before)?, run(&after)?, "y={y:#x} borrow={borrow} c={c} r={r:#x}");
            }
        }
    }
    Ok(())
}

/// Thumb `movs rX, rY` is `adds rX, rY, #0`. Its live CPSR results are the
/// constants carry 0 and overflow 0; replay still sees every register write.
#[test]
fn movs_copy_writes_constant_flags_and_keeps_register_events() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @movs(%x: bv8) -> () {
        entry:
            %r: bv8, %c: bv1, %v: bv1 = adc %x, 0:bv8, 0:bv1
            %n: bv1 = extract[7, bv1] %r
            %z: bv1 = eq %r, 0:bv8
            write_reg[0, bv8] %r
            write_reg[1, bv1] %n
            write_reg[2, bv1] %z
            write_reg[3, bv1] %c
            write_reg[4, bv1] %v
            ret
    }",
    )?;
    assert!(after.blocks[0].insts.iter().all(|i| !matches!(i.op, Op::Adc | Op::Sbb | Op::Binary(Binary::Add))));
    let writes: Vec<_> = after.blocks[0].insts.iter().filter(|i| matches!(i.op, Op::WriteReg(..))).collect();
    assert_eq!(writes.len(), 5);
    assert_eq!(writes[0].args, [Operand::Value(after.params[0].id)]);
    assert_eq!((&writes[3].args[..], &writes[4].args[..]), (&[imm(Width::B1, 0)][..], &[imm(Width::B1, 0)][..]));
    let (before, after) = (Executable::new(&before)?, Executable::new(&after)?);
    for x in [0, 1, 127, 128, 255] {
        let args = [bits(Width::B8, x)];
        let (mut original, mut simplified) = (Host::default(), Host::default());
        assert_eq!(before.start(&args)?.run(&mut original, 100)?, after.start(&args)?.run(&mut simplified, 100)?);
        assert_eq!(original.trace, simplified.trace);
        assert_eq!(original.ram.regs, simplified.ram.regs);
    }
    Ok(())
}

/// `cmp x, #0` lifts to `sbb x, 0, 0`. Its branch idioms must still become
/// direct comparisons, so carry identities fold only after branch rewriting.
#[test]
fn cmp_zero_branch_idioms_still_become_direct_comparisons() -> Result<(), String> {
    use Binary::*;
    for (cond, op, swapped) in [("%lt", SLt, false), ("%ge", SLe, true), ("%z", Eq, false), ("%ls", ULe, false)] {
        let (before, after) = optimized(&format!(
            "fn @cmp(%x: bv8) -> bv8 {{
            entry:
                %sum: bv8, %borrow: bv1, %overflow: bv1 = sbb %x, 0:bv8, 0:bv1
                %n: bv1 = extract[7, bv1] %sum
                %z: bv1 = eq %sum, 0:bv8
                %c: bv1 = not %borrow
                %nz: bv1 = not %z
                %hi: bv1 = and %c, %nz
                %ls: bv1 = not %hi
                %ge: bv1 = eq %n, %overflow
                %lt: bv1 = xor %n, %overflow
                br_if {cond}, taken, fallthrough
            taken:
                ret 1:bv8
            fallthrough:
                ret 0:bv8
        }}"
        ))?;
        let test = condition_definition(&after);
        let (x, zero) = (Operand::Value(after.params[0].id), imm(Width::B8, 0));
        let args = if swapped { [zero, x] } else { [x, zero] };
        assert_eq!((&test.op, &test.args[..]), (&Op::Binary(op), &args[..]), "{cond}");
        assert_eq!(after.blocks.iter().map(|b| b.insts.len()).sum::<usize>(), 1, "{cond}");
        pure_parity(&before, &after, [0, 1, 127, 128, 255].map(|x| [bits(Width::B8, x)]))?;
    }
    Ok(())
}

/// `sub x, 0` is the data result of `cmp x, #0`; folding it before branch
/// rewriting would leave `not(ne(x, 0))` instead of a direct equality.
#[test]
fn zero_subtraction_tests_become_direct_equalities() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @z(%x: bv8) -> bv8 {
        entry:
            %d: bv8 = sub %x, 0:bv8
            %ne: bv1 = ne %d, 0:bv8
            %eq: bv1 = not %ne
            br_if %eq, taken, fallthrough
        taken:
            ret 1:bv8
        fallthrough:
            ret 0:bv8
    }",
    )?;
    let test = condition_definition(&after);
    let x = Operand::Value(after.params[0].id);
    assert_eq!((&test.op, &test.args[..]), (&Op::Binary(Binary::Eq), &[x, imm(Width::B8, 0)][..]));
    pure_parity(&before, &after, [0, 1, 127, 128, 255].map(|x| [bits(Width::B8, x)]))
}

/// A zero carry that only appears once `adc x, 0, 0` folds turns the next
/// `sbb y, 0, carry` into `cmp y, #0`; its signed test must be rewritten
/// before that subtraction folds away.
#[test]
fn carry_identities_exposed_late_still_reach_the_branch_rewriter() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @chain(%x: bv8, %y: bv8) -> bv8 {
        entry:
            %s: bv8, %c: bv1, %v: bv1 = adc %x, 0:bv8, 0:bv1
            %r: bv8, %b: bv1, %o: bv1 = sbb %y, 0:bv8, %c
            %n: bv1 = extract[7, bv1] %r
            %lt: bv1 = xor %n, %o
            br_if %lt, taken, fallthrough
        taken:
            ret %s
        fallthrough:
            ret 0:bv8
    }",
    )?;
    let test = condition_definition(&after);
    let y = Operand::Value(after.params[1].id);
    assert_eq!((&test.op, &test.args[..]), (&Op::Binary(Binary::SLt), &[y, imm(Width::B8, 0)][..]));
    let samples = [0, 1, 127, 128, 255];
    pure_parity(&before, &after, samples.into_iter().flat_map(|x| samples.map(|y| [bits(Width::B8, x), bits(Width::B8, y)])))
}

/// With no branch to rewrite, the identity a late fold exposes still folds
/// within the same `simplify` call (`optimized` checks idempotence).
#[test]
fn late_identities_exposed_without_branches_reach_a_fixed_point() -> Result<(), String> {
    let (before, after) = optimized(
        "fn @chain(%x: bv8, %y: bv8) -> (bv8, bv1) {
        entry:
            %s: bv8, %c: bv1, %v: bv1 = adc %x, 0:bv8, 0:bv1
            %r: bv8, %b: bv1, %o: bv1 = sbb %y, 0:bv8, %c
            ret %r, %b
    }",
    )?;
    assert!(after.blocks[0].insts.is_empty(), "{after}");
    let samples = [0, 1, 127, 128, 255];
    pure_parity(&before, &after, samples.into_iter().flat_map(|x| samples.map(|y| [bits(Width::B8, x), bits(Width::B8, y)])))
}
