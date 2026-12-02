use std::ops::ControlFlow;

use ir_core::{ast::*, provenance::Site, text::parse};
use ir_eval::trace::{Record, Recorder, Replay};
use ir_eval::{Event, Executable, Exit, MachineEnv, MachineEvent, Step, execute_op, memory::Ram};

#[test]
fn replay_selects_the_recorded_edge_arguments_without_the_original_host() -> Result<(), String> {
    let f = parse(
        "fn @choose() -> bv8 {
        entry:
            %flag: bv1 = read_reg[7, bv1]
            br_if %flag, join(26:bv8), join(35:bv8)
        join(%out: bv8):
            write_reg[3, bv8] %out
            ret %out
        }",
    )
    .map_err(|e| e.to_string())?;
    let exec = Executable::new(&f)?;
    for (taken, byte) in [(true, 26), (false, 35)] {
        let mut ram = Ram::default();
        ram.regs
            .insert(RegId(7), Bits::from_u64(Width::B1, taken.into()));
        let mut trace = Vec::new();
        let mut tap = Recorder::new(&mut ram, |event, reply| {
            trace.push(Record::capture(event, reply));
            Ok(())
        });
        let expected = Exit::Return(vec![Bits::from_u64(Width::B8, byte)]);
        assert_eq!(exec.start(&[])?.run(&mut tap, 4)?, expected);
        let mut replay = Replay::new(trace.into_iter());
        let mut machine = exec.start(&[])?;
        let mut edges = Vec::new();
        let exit = loop {
            let step = machine.step_with_branch(&mut replay, |decision| {
                assert_eq!(decision.condition, &Operand::Value(ValueId(0)));
                assert_eq!(
                    decision.edge.args,
                    [Operand::Imm(Bits::from_u64(Width::B8, byte))]
                );
                edges.push((decision.site, decision.taken));
            })?;
            if let Step::Exit(exit) = step {
                break exit;
            }
        };
        assert_eq!(exit, expected);
        assert_eq!(edges, [(Site::Term(BlockId(0)), taken)]);
        replay.finish()?;
    }
    Ok(())
}

#[test]
fn imported_trace_checks_access_attributes_writes_and_both_ends_of_stream() -> Result<(), String> {
    let m = Access {
        width: Width::B16,
        endian: Endian::Big,
        align: 2,
    };
    let value = Bits::from_u64(Width::B16, 0xabcd);
    let store = Record {
        request: MachineEvent::WriteMem(0x10, m, value.clone()),
        outcome: Ok(None),
    };
    let reject = Record {
        request: MachineEvent::ReadMem(0x12, m),
        outcome: Err("bus fault".into()),
    };
    for wrong in [
        Event::WriteMem(
            0x10,
            Access {
                endian: Endian::Little,
                ..m
            },
            &value,
        ),
        Event::WriteMem(0x10, Access { align: 1, ..m }, &value),
        Event::WriteMem(0x12, m, &value),
        Event::WriteMem(0x10, m, &Bits::from_u64(Width::B16, 0xcdab)),
        Event::ReadMem(0x10, m),
    ] {
        let mut replay = Replay::new([store.clone(), reject.clone()].into_iter());
        assert!(replay.event(wrong).is_err());
        assert!(replay.event(Event::ReadMem(0x12, m)).is_err());
        assert!(replay.finish().is_err());
    }
    let mut extra = Replay::new([store.clone(), reject.clone()].into_iter());
    extra.event(Event::WriteMem(0x10, m, &value))?;
    assert!(extra.finish().is_err());
    let mut short = Replay::new([store].into_iter());
    short.event(Event::WriteMem(0x10, m, &value))?;
    assert!(short.event(Event::ReadMem(0x12, m)).is_err());
    assert!(short.finish().is_err());
    let mut fault = Replay::new([reject].into_iter());
    assert_eq!(
        fault.event(Event::ReadMem(0x12, m)),
        Err("bus fault".into())
    );
    fault.finish()
}

#[test]
fn backend_fallback_appends_flags_but_not_results_for_a_synchronous_fault() -> Result<(), String> {
    let op = Op::Fp(FpInst {
        kind: FpKind::Div,
        format: FpFormat::F32,
        policy: FpPolicy {
            nan: NanPolicy::FirstNegative,
            ..FpPolicy::default()
        },
    });
    let zero = Bits::from_u64(Width::B32, 0);
    let mut out = vec![Bits::from_u64(Width::B1, 1)];
    let mut host = Replay::new(
        [Record {
            request: MachineEvent::Trap(TrapReason::FpRoundingMode),
            outcome: Ok(None),
        }]
        .into_iter(),
    );
    for (mode, expected) in [
        (0, ControlFlow::Continue(())),
        (7, ControlFlow::Break(TrapReason::FpRoundingMode)),
    ] {
        let rm = Bits::from_u64(Width::B3, mode);
        assert_eq!(
            execute_op(&op, &[&zero, &zero, &rm], &mut out, &mut host)?,
            expected
        );
        assert_eq!(
            out,
            [
                Bits::from_u64(Width::B1, 1),
                Bits::from_u64(Width::B32, 0xffc00000),
                Bits::from_u64(Width::B5, 16)
            ]
        );
    }
    host.finish()
}
