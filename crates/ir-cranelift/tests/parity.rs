use ir_core::{
    ast::{Access, BarrierReason, Bits, ContextId, Endian, Function, RegId, TrapReason, Width},
    provenance::Address,
    text::parse,
};
use ir_cranelift::{CompileOptions, Native, compile_object, compile_object_with};
use ir_eval::{
    Event, Executable, Exit, MachineEnv,
    memory::Ram,
    trace::{Record, Recorder, Request},
};
use object::{Object, ObjectSection, ObjectSymbol};

fn bits(width: Width, value: u64) -> Bits {
    Bits::from_u64(width, value)
}

#[derive(Clone, Default)]
struct Host {
    ram: Ram,
    input: Option<Bits>,
    device: u64,
    trap_error: Option<&'static str>,
}

impl MachineEnv for Host {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadInput(u32::MAX, _) => Ok(self.input.clone()),
            Event::DeviceRead(23, width) => Ok(Some(bits(width, self.device))),
            Event::DeviceWrite(23, value) => {
                self.device = value.low_u64();
                Ok(None)
            }
            Event::Trap(_) => self.trap_error.map_or(Ok(None), |err| Err(err.into())),
            other @ (Event::ReadReg(..)
            | Event::WriteReg(..)
            | Event::ReadMem(..)
            | Event::WriteMem(..)
            | Event::ReadInput(..)
            | Event::Barrier(..)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..)) => self.ram.event(other),
        }
    }
}

fn recorder<'a>(host: &'a mut Host, trace: &'a mut Vec<Record>) -> impl MachineEnv + 'a {
    Recorder::new(host, |event, reply| {
        trace.push(Record::capture(event, reply));
        Ok(())
    })
}

#[derive(Debug, Eq, PartialEq)]
struct Run {
    exit: Result<Exit, String>,
    trace: Vec<Record>,
}

struct Pair<'a> {
    reference: Executable<'a>,
    native: Native<'a>,
}

impl<'a> Pair<'a> {
    fn new(f: &'a Function) -> Result<Self, String> {
        Ok(Self {
            reference: Executable::new(f)?,
            native: Native::compile(f)?,
        })
    }

    fn terminal<const N: usize>(
        &self,
        args: &[Bits],
        host: Host,
    ) -> Result<([Run; N], Host), String> {
        let (mut env, mut native_env) = (host.clone(), host);
        let mut reference = self.reference.start(args)?;
        let mut native = self.native.start(args)?;
        let runs = std::array::from_fn(|i| {
            let (mut expected_trace, mut trace) = (Vec::new(), Vec::new());
            let expected = reference.run(&mut recorder(&mut env, &mut expected_trace), 1024);
            let exit = native.run(&mut recorder(&mut native_env, &mut trace), 64);
            assert_eq!(exit, expected, "args {args:?}, run {i}");
            assert_eq!(trace, expected_trace, "args {args:?}, run {i}");
            Run { exit, trace }
        });
        let mut after_stop = Vec::new();
        assert!(
            reference
                .run(&mut recorder(&mut env, &mut after_stop), 1024)
                .is_err()
        );
        assert!(
            native
                .run(&mut recorder(&mut native_env, &mut after_stop), 64)
                .is_err()
        );
        assert!(
            after_stop.is_empty(),
            "terminal machine must not retry a callback"
        );
        assert_eq!(native_env.ram.regs, env.ram.regs);
        assert_eq!(native_env.ram.bytes, env.ram.bytes);
        assert_eq!(native_env.device, env.device);
        Ok((runs, native_env))
    }
}

fn record(request: Request, result: Option<Bits>) -> Record {
    Record {
        request,
        outcome: Ok(result),
    }
}

#[test]
fn loop_copies_parallel_parameters_on_both_branch_edges() -> Result<(), String> {
    let f = parse(
        "fn @cycle(%n: bv32, %first: bv1) -> (bv32, bv32) {
        entry:
            br_if %first, spin(%n, 3:bv32, 7:bv32), spin(%n, 13:bv32, 17:bv32)
        spin(%remaining: bv32, %left: bv32, %right: bv32):
            %zero: bv1 = eq %remaining, 0:bv32
            %next: bv32 = sub %remaining, 1:bv32
            br_if %zero, done(%left, %right), spin(%next, %right, %left)
        done(%a: bv32, %b: bv32):
            ret %a, %b
    }",
    )?;
    let pair = Pair::new(&f)?;
    for (n, first, left, right) in [(0, 0, 13, 17), (1, 0, 17, 13), (2, 1, 3, 7), (9, 1, 7, 3)] {
        let args = [bits(Width::B32, n), bits(Width::B1, first)];
        let ([run], _) = pair.terminal(&args, Host::default())?;
        assert_eq!(
            run.exit,
            Ok(Exit::Return(vec![
                bits(Width::B32, left),
                bits(Width::B32, right)
            ]))
        );
        assert!(run.trace.is_empty());
    }
    Ok(())
}

#[test]
fn call_suspends_at_each_continuation_then_indirect_jumps_or_traps() -> Result<(), String> {
    let f = parse(
        "fn @suspend(%trap: bv1, %dest: bv64) -> () {
        entry:
            %r: bv64 = read_reg[2, bv64]
            call 65537:bv32, %dest, resumed(%r, %dest)
        resumed(%saved: bv64, %last: bv64):
            write_reg[3, bv64] %saved
            %next: bv64 = add %last, %saved
            call 9:bv32, %next, after(%next)
        after(%pc: bv64):
            br_if %trap, stop, dispatch(%pc)
        dispatch(%target: bv64):
            indirect_jump 3735928559:bv32, %target
        stop:
            trap[71]
            trap_exit[72]
    }",
    )?;
    let pair = Pair::new(&f)?;
    let dest = 0xa123_0000_0000_0000;
    let saved = bits(Width::B64, 0x456);
    for trapping in [false, true] {
        let mut host = Host::default();
        host.ram.regs.insert(RegId(2), saved.clone());
        let args = [bits(Width::B1, trapping.into()), bits(Width::B64, dest)];
        let ([first, second, last], _) = pair.terminal(&args, host)?;
        assert_eq!(
            first.exit,
            Ok(Exit::Call(Address {
                context: ContextId(65537),
                pc: dest
            }))
        );
        assert_eq!(
            first.trace,
            [record(
                Request::ReadReg(RegId(2), Width::B64),
                Some(saved.clone())
            )]
        );
        assert_eq!(
            second.exit,
            Ok(Exit::Call(Address {
                context: ContextId(9),
                pc: dest + 0x456
            }))
        );
        assert_eq!(
            second.trace,
            [record(Request::WriteReg(RegId(3), saved.clone()), None)]
        );
        if trapping {
            assert_eq!(last.exit, Ok(Exit::Trap(TrapReason::Arch(72))));
            assert_eq!(
                last.trace,
                [record(Request::Trap(TrapReason::Arch(71)), None)]
            );
        } else {
            assert_eq!(
                last.exit,
                Ok(Exit::IndirectJump(Address {
                    context: ContextId(0xdead_beef),
                    pc: dest + 0x456
                }))
            );
            assert!(last.trace.is_empty());
        }
    }
    Ok(())
}

#[test]
fn architecture_callbacks_match_including_first_rejection_and_reply_width() -> Result<(), String> {
    let f = parse(
        "fn @callbacks(%address: bv64) -> bv16 {
        entry:
            %start: bv16 = read_reg[4, bv16]
            %input: bv16 = read_input[4294967295, bv16]
            %sum: bv16 = add %start, %input
            write_reg[4, bv16] %sum
            write_mem[bv16, be, align=2] %address, %sum
            barrier[fence]
            %loaded: bv16 = read_mem[bv16, le, align=2] %address
            device_write[23, bv16] %loaded
            %device: bv16 = device_read[23, bv16]
            trap[73]
            write_reg[6, bv16] %device
            ret %device
    }",
    )?;
    let pair = Pair::new(&f)?;
    let (b16, base) = (Width::B16, 0x8002);
    let be = Access {
        width: b16,
        endian: Endian::Big,
        align: 2,
    };
    let le = Access {
        endian: Endian::Little,
        ..be
    };
    let word = |n| bits(b16, n);
    let mut host = Host {
        ram: Ram {
            base,
            bytes: vec![0xaa, 0xbb, 0xcc, 0xdd],
            ..Ram::default()
        },
        input: Some(word(0x00ff)),
        ..Host::default()
    };
    host.ram.regs.insert(RegId(4), word(0x1234));
    let prefix = [
        record(Request::ReadReg(RegId(4), b16), Some(word(0x1234))),
        record(Request::ReadInput(u32::MAX, b16), Some(word(0x00ff))),
        record(Request::WriteReg(RegId(4), word(0x1333)), None),
    ];
    let ([run], machine) = pair.terminal(&[bits(Width::B64, base)], host.clone())?;
    let mut expected = prefix.to_vec();
    expected.extend([
        record(Request::WriteMem(base, be, word(0x1333)), None),
        record(Request::Barrier(BarrierReason::Fence), None),
        record(Request::ReadMem(base, le), Some(word(0x3313))),
        record(Request::DeviceWrite(23, word(0x3313)), None),
        record(Request::DeviceRead(23, b16), Some(word(0x3313))),
        record(Request::Trap(TrapReason::Arch(73)), None),
        record(Request::WriteReg(RegId(6), word(0x3313)), None),
    ]);
    assert_eq!(run.trace, expected);
    assert_eq!(run.exit, Ok(Exit::Return(vec![word(0x3313)])));
    assert_eq!(machine.ram.bytes, [0x13, 0x33, 0xcc, 0xdd]);
    assert_eq!(machine.ram.regs[&RegId(6)], word(0x3313));

    let misaligned = base + 1;
    let ([run], machine) = pair.terminal(&[bits(Width::B64, misaligned)], host.clone())?;
    let error = Err("misaligned access at 0x8003".into());
    assert_eq!(run.exit, error);
    assert_eq!(run.trace[..3], prefix);
    assert_eq!(
        run.trace[3..],
        [Record {
            request: Request::WriteMem(misaligned, be, word(0x1333)),
            outcome: Err("misaligned access at 0x8003".into()),
        }]
    );
    assert_eq!(machine.ram.bytes, host.ram.bytes);
    assert_eq!(machine.ram.regs[&RegId(4)], word(0x1333));
    assert!(!machine.ram.regs.contains_key(&RegId(6)));

    let wrong = bits(Width::B1, 1);
    host.input = Some(wrong.clone());
    let ([run], _) = pair.terminal(&[bits(Width::B64, base)], host)?;
    assert_eq!(
        run.exit,
        Err("host supplied wrong result for architectural event".into())
    );
    assert_eq!(
        run.trace,
        [
            prefix[0].clone(),
            record(Request::ReadInput(u32::MAX, b16), Some(wrong))
        ]
    );
    Ok(())
}

#[test]
fn wide_callbacks_and_parallel_edges_preserve_every_limb() -> Result<(), String> {
    let f = parse(
        "fn @wide(%data: bv136, %indexes: bv136, %x: bv130) -> (bv136, bv136, bv130) {
        entry:
            %shuffled: bv136 = byte_select %data, %indexes
            %lanes: bv136 = lane_map[bv8, add] %shuffled, %data
            %sum: bv130 = add %x, 1:bv130
            jump copy(%shuffled, %lanes, %sum)
        copy(%a: bv136, %b: bv136, %c: bv130):
            jump done(%b, %a, %c)
        done(%y: bv136, %z: bv136, %w: bv130):
            ret %y, %z, %w
    }",
    )?;
    let pair = Pair::new(&f)?;
    let (wide, nonword) = (
        Width::new(136).ok_or("width")?,
        Width::new(130).ok_or("width")?,
    );
    let data: [u8; 17] = std::array::from_fn(|i| (241 + i) as u8);
    let indexes = [16, 0, 17, 254, 15, 2, 13, 4, 11, 6, 9, 8, 7, 10, 5, 12, 3];
    let shuffled = indexes.map(|i| data.get(usize::from(i)).copied().unwrap_or(0));
    let summed: [u8; 17] = std::array::from_fn(|i| shuffled[i].wrapping_add(data[i]));
    let args = [
        Bits::from_le_bytes(wide, &data),
        Bits::from_le_bytes(wide, &indexes),
        Bits::low_ones(nonword, 128),
    ];
    let ([run], _) = pair.terminal(&args, Host::default())?;
    assert!(run.trace.is_empty());
    assert_eq!(
        run.exit,
        Ok(Exit::Return(vec![
            Bits::from_le_bytes(wide, &summed),
            Bits::from_le_bytes(wide, &shuffled),
            Bits::one_hot(nonword, 128).ok_or("one-hot result")?,
        ]))
    );
    Ok(())
}

#[test]
fn softfloat_rounds_values_and_flags_and_traps_before_any_result_effect() -> Result<(), String> {
    let f = parse(
        "fn @fused(%a: bv32, %b: bv32, %c: bv32, %rm: bv3) -> (bv32, bv5) {
        entry:
            barrier[fence]
            %r: bv32, %flags: bv5 = ffma[f32, daz=off, ftz=off, nan=first, tininess=after, trap_subnormal=on] %a, %b, %c, %rm
            write_reg[1, bv32] %r
            ret %r, %flags
    }",
    )?;
    let pair = Pair::new(&f)?;
    let b32 = Width::B32;
    let one = 0x3f80_0000;
    let half_ulp = 0x3380_0000;
    let args = |a, b, c, mode| {
        [
            bits(b32, a),
            bits(b32, b),
            bits(b32, c),
            bits(Width::B3, mode),
        ]
    };
    let barrier = record(Request::Barrier(BarrierReason::Fence), None);
    for (mode, expected) in [(0, one), (1, one), (2, one), (3, one + 1)] {
        let ([run], _) = pair.terminal(&args(one, one, half_ulp, mode), Host::default())?;
        let result = bits(b32, expected);
        assert_eq!(
            run.exit,
            Ok(Exit::Return(vec![result.clone(), bits(Width::B5, 1)]))
        );
        assert_eq!(
            run.trace,
            [
                barrier.clone(),
                record(Request::WriteReg(RegId(1), result), None)
            ]
        );
    }
    for (args, reason) in [
        (args(one, one, half_ulp, 7), TrapReason::FpRoundingMode),
        (args(1, one, 0, 0), TrapReason::FpSubnormal),
        (
            args(0x0080_0000, 0x3f00_0000, 0, 0),
            TrapReason::FpSubnormal,
        ),
    ] {
        let ([run], host) = pair.terminal(&args, Host::default())?;
        assert_eq!(run.exit, Ok(Exit::Trap(reason)));
        assert_eq!(
            run.trace,
            [barrier.clone(), record(Request::Trap(reason), None)]
        );
        assert!(host.ram.regs.is_empty());
    }
    let message = "guest FP exception handler refused the trap";
    let host = Host {
        trap_error: Some(message),
        ..Host::default()
    };
    let ([run], _) = pair.terminal(&args(1, one, 0, 0), host)?;
    assert_eq!(run.exit, Err(message.into()));
    assert_eq!(
        run.trace,
        [
            barrier,
            Record {
                request: Request::Trap(TrapReason::FpSubnormal),
                outcome: Err(message.into()),
            }
        ]
    );
    Ok(())
}

#[test]
fn object_contains_a_defined_executable_entry_point() -> Result<(), String> {
    let f = parse(
        "fn @load(%x: bv64) -> bv64 {\nentry:\n %r: bv64 = read_mem[bv64, le, align=1] %x\n ret %r\n}",
    )?;
    for bytes in [
        compile_object(&f)?,
        compile_object_with(&f, CompileOptions { fast_regions: 2 })?,
    ] {
        check_entry(&bytes)?;
    }
    Ok(())
}

fn check_entry(bytes: &[u8]) -> Result<(), String> {
    let object = object::File::parse(bytes).map_err(|error| error.to_string())?;
    assert_eq!(object.kind(), object::ObjectKind::Relocatable);
    let entry = object
        .symbols()
        .find(|symbol| {
            matches!(symbol.name(), Ok("ir_entry" | "_ir_entry")) && symbol.is_definition()
        })
        .ok_or("missing ir_entry definition")?;
    assert!(entry.is_global());
    let text = object
        .section_by_index(entry.section_index().ok_or("missing text section index")?)
        .map_err(|error| error.to_string())?;
    assert_eq!(text.kind(), object::SectionKind::Text);
    assert!(!text.data().map_err(|error| error.to_string())?.is_empty());
    Ok(())
}
