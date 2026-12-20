use ir_core::ast::*;
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
use ir_passes::canonical_body;

fn imm(w: Width, v: u64) -> Operand {
    Operand::Imm(Bits::from_u64(w, v))
}
#[derive(Default)]
struct Catch {
    ram: Ram,
    faults: Vec<(TrapReason, u64)>,
}
impl MachineEnv for Catch {
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        if let Event::Trap(reason) = e {
            self.faults
                .push((reason, self.ram.regs[&RegId(3)].low_u64()));
            Ok(None)
        } else {
            self.ram.event(e)
        }
    }
}
#[test]
fn dead_fp_results_do_not_remove_or_reorder_a_fault() -> Result<(), String> {
    let mode = Binding {
        id: ValueId(0),
        width: Width::B3,
    };
    let result = Binding {
        id: ValueId(1),
        width: Width::B32,
    };
    let flags = Binding {
        id: ValueId(2),
        width: Width::B5,
    };
    let write = |v| Inst {
        op: Op::WriteReg(RegId(3), Width::B32),
        results: vec![],
        args: vec![imm(Width::B32, v)],
    };
    let f = Function {
        name: "fault".into(),
        params: vec![mode],
        returns: vec![],
        blocks: vec![Block {
            params: vec![],
            insts: vec![
                write(7),
                Inst {
                    op: Op::Fp(FpInst {
                        kind: FpKind::Fma,
                        format: FpFormat::F32,
                        policy: FpPolicy::default(),
                    }),
                    results: vec![result, flags],
                    args: vec![
                        imm(Width::B32, 0),
                        imm(Width::B32, 0),
                        imm(Width::B32, 0),
                        Operand::Value(mode.id),
                    ],
                },
                write(9),
            ],
            term: Term::Return(vec![]),
        }],
    };
    for code in [&f, &canonical_body(&f, &ir_passes::CANONICAL)?] {
        let exe = Executable::new(code)?;
        for (m, expected) in [(0, 9), (7, 7)] {
            let mut env = Catch::default();
            let exit = exe
                .start(&[Bits::from_u64(Width::B3, m)])?
                .run(&mut env, 10)?;
            if m == 0 {
                assert_eq!(exit, Exit::Return(vec![]));
                assert!(env.faults.is_empty());
            } else {
                assert_eq!(exit, Exit::Trap(TrapReason::FpRoundingMode));
                assert_eq!(env.faults, [(TrapReason::FpRoundingMode, 7)]);
            }
            assert_eq!(env.ram.regs[&RegId(3)].low_u64(), expected);
        }
    }
    Ok(())
}
