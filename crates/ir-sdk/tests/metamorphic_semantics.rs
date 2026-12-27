//! Families of equivalent programs and adjacent mutations. Match the evidence
//! class as well as the result: an inferred target is not an exhaustive set,
//! a failed invariant is not a trace, and a residual must still execute.
use std::{borrow::Cow, collections::BTreeMap};

use ir_analysis::{
    codeptr::flow::{self, Base},
    frame::FrameContract,
    view::PreparedFunction,
};
use ir_core::{
    MemoryContract,
    ast::{Bits, BlockId, Function, RegId, Term, Width},
    provenance::Provenance,
    text::parse,
};
use ir_eval::{Event, Executable, Exit, MachineEnv};
use ir_passes::{ReadOnlyImage, specialize::Budget};
use ir_sat::{
    check::{self, Cmp, Rhs, Scope, Synthesis},
    compare::{Contract, Observe, Proof, Side, Table, Verdict, compare},
    equiv::{PrivateStack, RamExit, RamLimits},
    path::Limits,
};

#[test]
fn private_reload_is_not_a_stable_definition_after_escape_or_alias() -> Result<(), String> {
    for abi in [&arch_common::abi::AAPCS, &arch_common::abi::SYSV] {
        let bits = abi.pointer_width.bits();
        let sp = abi.stack_pointer.0;
        for (reg, depth) in [(1, 16), (2, 32), (3, 64)] {
            for (effect, intact) in [
                ("write_mem[bv8, le, align=1] %below, 1:bv8".to_owned(), true),
                ("write_mem[bv8, le, align=1] %slot, 1:bv8".into(), false),
                (
                    format!("write_reg[{}, bv{bits}] %slot", abi.args[0].0),
                    false,
                ),
                (
                    format!("write_mem[bv{bits}, le, align=1] %value, 1:bv{bits}"),
                    false,
                ),
            ] {
                let f = parse(&format!(
                    "fn @save() -> () {{
                    entry:
                      %value:bv{bits} = read_reg[{reg}, bv{bits}]
                      %sp:bv{bits} = read_reg[{sp}, bv{bits}]
                      %slot:bv{bits} = sub %sp, {depth}:bv{bits}
                      %below:bv{bits} = sub %slot, 1:bv{bits}
                      write_mem[bv{bits}, le, align=1] %slot, %value
                      {effect}
                      %target:bv{bits} = read_mem[bv{bits}, le, align=1] %slot
                      call 0:bv32, %target, done
                    done: ret
                }}"
                ))?;
                ir_core::verify::verify(&f)?;
                let body = flow::collect(
                    &f,
                    abi,
                    FrameContract::AbiPrivateLocals,
                    &Provenance::new(),
                    &|_, _| None,
                )
                .map_err(|e| e.to_string())?;
                let target = body.blocks[0]
                    .target
                    .map(|p| (p.base, p.conditions.stack_frame));
                assert_eq!(
                    target,
                    intact.then_some((Base::Entry(RegId(reg)), true)),
                    "{f}"
                );
            }
        }
    }
    Ok(())
}

fn assert_result(text: &str, cmp: Cmp, rhs: u64) -> Result<(check::Verdict, Synthesis), String> {
    let image = ReadOnlyImage::new(&[])?;
    let subject = PreparedFunction::new(Cow::Owned(parse(text)?), &image, None, false)?;
    let trace = Synthesis::default();
    let scope = Scope::new(&subject, Limits::default()).with_synthesis(&trace);
    let Term::Return(values) = &scope.function().blocks[3].term else {
        return Err("missing result".into());
    };
    let verdict = check::assert(&scope, BlockId(3), &values[0], cmp, Rhs::constant(rhs))?;
    Ok((verdict, trace))
}

#[test]
fn bidirectional_recurrences_and_boundary_mutations() -> Result<(), String> {
    for (bits, stride, reg) in [(8, 3, 1), (16, 6, 2), (32, 4, 7), (64, 8, 11)] {
        for reverse in [false, true] {
            let (step, diff, params, args, next) = if reverse {
                (
                    "sub",
                    "%base, %ptr",
                    format!("%ptr:bv{bits}, %i:bv{bits}"),
                    format!("%base, 0:bv{bits}"),
                    "%q, %j",
                )
            } else {
                (
                    "add",
                    "%ptr, %base",
                    format!("%i:bv{bits}, %ptr:bv{bits}"),
                    format!("0:bv{bits}, %base"),
                    "%j, %q",
                )
            };
            let program = format!(
                "fn @scan(%n:bv{bits}) -> bv{bits} {{
                entry:
                  %base:bv{bits} = read_reg[{reg}, bv{bits}]
                  jump loop({args})
                loop({params}):
                  %more:bv1 = ult %i, %n
                  br_if %more, body, exit
                body:
                  %j:bv{bits} = add %i, 1:bv{bits}
                  %q:bv{bits} = {step} %ptr, {stride}:bv{bits}
                  jump loop({next})
                exit:
                  %delta:bv{bits} = sub {diff}
                  %extent:bv{bits} = mul %i, {stride}:bv{bits}
                  %error:bv{bits} = sub %delta, %extent
                  ret %error
            }}"
            );
            let (result, trace) = assert_result(&program, Cmp::Eq, 0)?;
            assert_eq!(result, check::Verdict::Proved, "{program}");
            assert!(trace.take().iter().any(|s| s.contributed), "{program}");
            let bad = program.replace(
                &format!("mul %i, {stride}"),
                &format!("mul %i, {}", stride + 1),
            );
            let result = assert_result(&bad, Cmp::Eq, 0)?.0;
            assert!(
                matches!(result, check::Verdict::Witnessed(_)),
                "{bad}: {result:?}"
            );
        }
    }
    for (start, end, cmp, rhs) in [(126, 128, Cmp::Sge, 0), (254, 0, Cmp::Uge, 254)] {
        let text = format!(
            "fn @boundary() -> bv8 {{
            entry: jump loop({start}:bv8)
            loop(%i:bv8):
              %more:bv1 = ne %i, {end}:bv8
              br_if %more, step, exit
            step:
              %next:bv8 = add %i, 1:bv8
              jump loop(%next)
            exit: ret %i
        }}"
        );
        let result = assert_result(&text, cmp, rhs)?.0;
        assert!(
            matches!(result, check::Verdict::Witnessed(_)),
            "{text}: {result:?}"
        );
    }
    Ok(())
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Host {
    registers: BTreeMap<RegId, Bits>,
    bytes: BTreeMap<u64, u8>,
}

impl MachineEnv for Host {
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        match e {
            Event::WriteReg(id, b) => {
                self.registers.insert(id, b.clone());
                Ok(None)
            }
            Event::ReadReg(id, _) => self
                .registers
                .get(&id)
                .cloned()
                .map(Some)
                .ok_or("unknown register".into()),
            Event::ReadMem(at, a) if a.width == Width::B8 => {
                Ok(Some(Bits::from_u64(a.width, self.bytes[&at].into())))
            }
            Event::WriteMem(at, a, b) if a.width == Width::B8 => {
                self.bytes.insert(at, b.low_u64() as u8);
                Ok(None)
            }
            Event::ReadMem(..)
            | Event::WriteMem(..)
            | Event::ReadInput(..)
            | Event::Trap(_)
            | Event::Barrier(_)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..) => Err(format!("unexpected {e:?}")),
        }
    }
}

fn execute(f: &Function, mut host: Host, args: &[Bits]) -> Result<(Exit, Host), String> {
    let exit = Executable::new(f)?.start(args)?.run(&mut host, 128)?;
    Ok((exit, host))
}

#[test]
fn state_machines_specialize_only_under_intact_bindings() -> Result<(), String> {
    for (start, end, reg, base, slot) in [
        (0, 1, 2, 4096, 0),
        (19, 3, 5, 8192, 1),
        (254, 127, 11, 16384, 3),
    ] {
        let addr = base + slot;
        let mut bytes = [0; 4];
        bytes[slot as usize] = start;
        let spans = [(base, bytes.as_slice())];
        for mode in ["immutable", "mutable", "alias", "budget"] {
            let image = ReadOnlyImage::new(if mode == "mutable" { &[] } else { &spans })?;
            let effect = if mode == "alias" {
                format!("write_mem[bv8, le, align=1] %address, {end}:bv8")
            } else {
                String::new()
            };
            let f = parse(&format!(
                "fn @dispatch(%x:bv8, %address:bv64) -> bv8 {{
                entry:
                  {effect}
                  %op:bv8 = read_mem[bv8, le, align=1] {addr}:bv64
                  write_reg[{reg}, bv8] %op
                  jump dispatch(%x)
                dispatch(%v:bv8):
                  %pc:bv8 = read_reg[{reg}, bv8]
                  %go:bv1 = eq %pc, {start}:bv8
                  br_if %go, execute, finish
                execute:
                  %next:bv8 = add %v, 17:bv8
                  write_reg[{reg}, bv8] {end}:bv8
                  jump dispatch(%next)
                finish: ret %v
            }}"
            ))?;
            let budget = if mode == "budget" {
                Budget {
                    max_ops: 0,
                    ..Budget::default()
                }
            } else {
                Budget::default()
            };
            let residual = ir_passes::specialize(
                ir_passes::SpecializationInput {
                    function: &f,
                    source: &Provenance::new(),
                    bindings: &BTreeMap::new(),
                    image: &image,
                    budget,
                    calls: None,
                },
                &ir_passes::ObservationContract::canonical(
                    MemoryContract::Normal,
                    ir_passes::HostBus::GenericBus,
                ),
            )?;
            let dynamic = residual
                .function
                .blocks
                .iter()
                .any(|b| matches!(b.term, Term::BranchIf { .. }));
            assert_eq!(
                dynamic,
                mode != "immutable",
                "{mode}: {}",
                residual.function
            );
            assert_eq!(residual.stats.budget_hit, mode == "budget");
            for x in [0, 1, 238, 255] {
                for address in [addr, addr + 8] {
                    let opcode = if mode == "mutable" && address != addr {
                        end
                    } else {
                        start
                    };
                    let host = Host {
                        bytes: BTreeMap::from([(addr, opcode)]),
                        ..Host::default()
                    };
                    let args = [
                        Bits::from_u64(Width::B8, x),
                        Bits::from_u64(Width::B64, address),
                    ];
                    let original = execute(&f, host.clone(), &args)?;
                    let expected = if opcode == end || mode == "alias" && address == addr {
                        x
                    } else {
                        x + 17
                    };
                    assert_eq!(
                        original.0,
                        Exit::Return(vec![Bits::from_u64(Width::B8, expected)])
                    );
                    assert_eq!(
                        execute(&residual.function, host, &args)?,
                        original,
                        "{mode}"
                    );
                }
            }
        }
    }
    Ok(())
}

fn compare_ir(l: &str, r: &str, contract: &Contract) -> Result<Verdict, String> {
    Ok(compare(
        &parse(l)?,
        &parse(r)?,
        contract,
        RamLimits {
            max_blocks: 12,
            ..RamLimits::default()
        },
    ))
}

#[test]
fn relocated_tables_match_branches_until_a_single_bit_changes() -> Result<(), String> {
    let branch = "fn @select(%x:bv64) -> bv8 {
        entry:
          %n:bv64 = and %x, 1:bv64
          %c:bv1 = eq %n, 0:bv64
          br_if %c, even, odd
        even: ret 7:bv8
        odd: ret 42:bv8
    }";
    for base in [4096, 8192, 0x21040] {
        let table = |base| {
            format!(
                "fn @lookup(%x:bv64) -> bv8 {{
            entry:
              %n:bv64 = and %x, 1:bv64
              %a:bv64 = add %n, {base}:bv64
              %y:bv8 = read_mem[bv8, le, align=1] %a
              ret %y
        }}"
            )
        };
        let side = |base, byte| Side {
            table: Some(Table {
                base,
                bytes: vec![7, byte],
            }),
            ..Side::default()
        };
        for lhs in [branch, &table(256)] {
            let left = if lhs == branch {
                Side::default()
            } else {
                side(256, 42)
            };
            let mut c = Contract {
                sides: [left, side(base, 42)],
                observe: Observe::Ram,
                ..Contract::default()
            };
            assert!(matches!(
                compare_ir(lhs, &table(base), &c)?,
                Verdict::Equivalent(_)
            ));
            c.sides[1] = side(base, 43);
            let Verdict::Divergent(d) = compare_ir(lhs, &table(base), &c)? else {
                panic!("missed bit change")
            };
            assert_eq!(d.first, "return[0]");
            assert_eq!(d.replay.inputs[0].low_u64() & 1, 1);
            assert_eq!(
                d.replay.left.exit,
                RamExit::Return(vec![Bits::from_u64(Width::B8, 42)])
            );
            assert_eq!(
                d.replay.right.exit,
                RamExit::Return(vec![Bits::from_u64(Width::B8, 43)])
            );
        }
    }
    Ok(())
}

#[test]
fn renamed_temporaries_and_frame_layouts_preserve_only_public_state() -> Result<(), String> {
    for bits in [32, 64] {
        let spill = |reg, depth| {
            format!(
                "fn @spill(%x:bv{bits}) -> bv{bits} {{
            entry:
              %sp:bv64 = read_reg[4, bv64]
              %a:bv64 = sub %sp, {depth}:bv64
              write_reg[{reg}, bv{bits}] %x
              %tmp:bv{bits} = read_reg[{reg}, bv{bits}]
              write_mem[bv{bits}, le, align=4] %a, %tmp
              %reload:bv{bits} = read_mem[bv{bits}, le, align=4] %a
              ret %reload
        }}"
            )
        };
        let c = Contract {
            observe: Observe::Ram,
            private_stack: Some(PrivateStack {
                sp: RegId(4),
                frame: 48,
                alignment: 8,
            }),
            ..Contract::default()
        };
        for (reg, offset) in [(2, 16), (8, 32), (11, 48)] {
            let v = compare_ir(&spill(1, 8), &spill(reg, offset), &c)?;
            assert!(matches!(v, Verdict::Equivalent(_)), "{v:?}");
        }
        let Verdict::Divergent(d) = compare_ir(&spill(1, 8), &spill(2, 56), &c)? else {
            panic!("missed public byte")
        };
        assert!(d.first.starts_with("exit.ram"));
        assert_ne!(d.replay.left.memory, d.replay.right.memory);
    }
    Ok(())
}

#[test]
fn unbounded_lockstep_and_nearby_loop_mutations() -> Result<(), String> {
    for bits in [8, 32, 64] {
        let program = |increment, cond: &str, reg| {
            format!(
                "fn @loop(%n:bv{bits}) -> bv{bits} {{
            entry:
              write_reg[{reg}, bv{bits}] 0:bv{bits}
              jump header(0:bv{bits})
            header(%i:bv{bits}):
              %more:bv1 = {cond} %i, %n
              br_if %more, body, exit
            body:
              %x:bv{bits} = read_reg[{reg}, bv{bits}]
              %sum:bv{bits} = add %x, {increment}:bv{bits}
              write_reg[{reg}, bv{bits}] %sum
              %next:bv{bits} = add %i, 1:bv{bits}
              jump header(%next)
            exit:
              %out:bv{bits} = read_reg[{reg}, bv{bits}]
              ret %out
        }}"
            )
        };
        let a = program(3, "ult", 1);
        let contract = Contract::default();
        let v = compare_ir(&a, &program(3, "ult", 5), &contract)?;
        assert!(
            matches!(v, Verdict::Equivalent(Proof::Lockstep { .. })),
            "{v:?}"
        );
        for changed in [program(3, "ule", 5), program(2, "ult", 5)] {
            let v = compare_ir(&a, &changed, &contract)?;
            let Verdict::Divergent(d) = v else {
                panic!("{v:?}")
            };
            assert_eq!(d.first, "return[0]");
            for (f, out) in [(&a, &d.replay.left), (&changed, &d.replay.right)] {
                let Exit::Return(values) =
                    execute(&parse(f)?, Host::default(), &d.replay.inputs)?.0
                else {
                    panic!("expected return")
                };
                assert_eq!(RamExit::Return(values), out.exit);
            }
        }
    }
    Ok(())
}

#[test]
fn phased_lockstep_and_nearby_tail_mutation() -> Result<(), String> {
    let scalar = "fn @sum1(%n:bv32) -> bv32 {
        entry:
          jump header(%n, 0:bv32)
        header(%rem:bv32, %acc:bv32):
          %done:bv1 = eq %rem, 0:bv32
          br_if %done, exit, body
        body:
          %next_acc:bv32 = add %acc, 5:bv32
          %next_rem:bv32 = sub %rem, 1:bv32
          jump header(%next_rem, %next_acc)
        exit:
          ret %acc
    }";
    let unrolled = |tail_add: u32| {
        format!(
            "fn @sum2(%n:bv32) -> bv32 {{
        entry:
          jump header(%n, 0:bv32)
        header(%rem:bv32, %acc:bv32):
          %two:bv1 = ule 2:bv32, %rem
          br_if %two, body, check_odd
        body:
          %next_acc:bv32 = add %acc, 10:bv32
          %next_rem:bv32 = sub %rem, 2:bv32
          jump header(%next_rem, %next_acc)
        check_odd:
          %odd:bv1 = eq %rem, 1:bv32
          br_if %odd, tail, exit
        tail:
          %tail_acc:bv32 = add %acc, {tail_add}:bv32
          ret %tail_acc
        exit:
          ret %acc
    }}"
        )
    };
    let contract = Contract::default();
    let good = unrolled(5);
    let forward = compare_ir(scalar, &good, &contract)?;
    assert!(
        matches!(
            forward,
            Verdict::Equivalent(Proof::PhasedLockstep {
                strides: [2, 1],
                ..
            })
        ),
        "{forward:?}"
    );
    let reverse = compare_ir(&good, scalar, &contract)?;
    assert!(
        matches!(
            reverse,
            Verdict::Equivalent(Proof::PhasedLockstep {
                strides: [1, 2],
                ..
            })
        ),
        "{reverse:?}"
    );
    for len in [0u64, 1, 2, 3, 17] {
        let args = [Bits::from_u64(Width::B32, len)];
        let left = execute(&parse(scalar)?, Host::default(), &args)?;
        let right = execute(&parse(&good)?, Host::default(), &args)?;
        assert_eq!(left, right, "concrete mismatch at len={len}");
        assert_eq!(
            left.0,
            Exit::Return(vec![Bits::from_u64(Width::B32, len * 5)])
        );
    }
    let bad = unrolled(4);
    let v = compare_ir(scalar, &bad, &contract)?;
    let Verdict::Divergent(d) = v else {
        panic!("{v:?}")
    };
    assert_eq!(d.first, "return[0]");
    for (f, out) in [(scalar, &d.replay.left), (bad.as_str(), &d.replay.right)] {
        let Exit::Return(values) = execute(&parse(f)?, Host::default(), &d.replay.inputs)?.0 else {
            panic!("expected return")
        };
        assert_eq!(RamExit::Return(values), out.exit);
    }
    Ok(())
}
