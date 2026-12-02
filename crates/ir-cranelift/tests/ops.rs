use ir_core::{ast::*, verify::result_widths};
use ir_cranelift::Native;
use ir_eval::{Event, Executable, Exit, MachineEnv};

struct NoEvents;

impl MachineEnv for NoEvents {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        Err(format!("unexpected event in scalar test: {event:?}"))
    }
}

#[derive(Default)]
struct Probes {
    next_id: u32,
    insts: Vec<Inst>,
    outputs: Vec<Operand>,
    labels: Vec<String>,
}

impl Probes {
    fn emit<const N: usize>(&mut self, op: Op, args: &[Binding]) -> [Binding; N] {
        let widths: Vec<_> = args.iter().map(|arg| arg.width).collect();
        let widths: [Width; N] = result_widths(&op, &widths)
            .expect("valid probe")
            .try_into()
            .expect("probe result arity");
        let results = widths.map(|width| {
            let id = ValueId(self.next_id);
            self.next_id += 1;
            Binding { id, width }
        });
        self.insts.push(Inst {
            results: results.to_vec(),
            op,
            args: args.iter().map(|arg| Operand::Value(arg.id)).collect(),
        });
        results
    }

    fn probe<const N: usize>(&mut self, op: Op, args: &[Binding]) -> [Binding; N] {
        let name = format!("{op:?}");
        let results = self.emit(op, args);
        for (index, &result) in results.iter().enumerate() {
            // Return the entire carrier via an IR zero-extension, so decoding a narrow
            // result at the native boundary cannot hide dirty bits above its width.
            let wide = if result.width == Width::B64 {
                result
            } else {
                let [wide] = self.emit(Op::ZExt(Width::B64), &[result]);
                wide
            };
            self.outputs.push(Operand::Value(wide.id));
            self.labels.push(format!("{name} result {index}"));
        }
        results
    }
}

fn width(bits: u16) -> Width {
    Width::new(bits).expect("positive probe width")
}

fn scalar_probes(bits: u16) -> (Function, Vec<String>) {
    let w = width(bits);
    let widths = [w, w, Width::B1];
    let params = std::array::from_fn(|i| Binding {
        id: ValueId(i as u32),
        width: widths[i],
    });
    let [a, b, input] = params;
    let mut p = Probes {
        next_id: params.len() as u32,
        ..Probes::default()
    };
    p.probe::<1>(Op::Const(Bits::from_u64(w, 0xa5a5_a5a5_a5a5_a5a5)), &[]);
    for &op in Unary::ALL {
        p.probe::<1>(Op::Unary(op), &[a]);
    }
    for &op in Binary::ALL {
        p.probe::<1>(Op::Binary(op), &[a, b]);
    }
    p.probe::<3>(Op::Adc, &[a, b, input]);
    p.probe::<3>(Op::Sbb, &[a, b, input]);
    p.probe::<1>(Op::Select, &[input, a, b]);

    p.probe::<1>(Op::ZExt(w), &[input]);
    p.probe::<1>(Op::SExt(w), &[input]);
    p.probe::<1>(Op::SExt(Width::B64), &[a]);
    p.probe::<1>(
        Op::Extract {
            lo: bits - 1,
            width: Width::B1,
        },
        &[a],
    );
    p.probe::<1>(Op::Trunc(Width::B1), &[a]);
    if bits > 1 {
        let short = width(bits - 1);
        let [lo] = p.probe(Op::Trunc(short), &[a]);
        let [hi] = p.probe(
            Op::Extract {
                lo: 1,
                width: short,
            },
            &[b],
        );
        p.probe::<1>(Op::Concat, &[input, lo]);
        p.probe::<1>(Op::Concat, &[hi, input]);
    }
    if bits > 2 {
        p.probe::<1>(
            Op::Extract {
                lo: 1,
                width: width(bits - 2),
            },
            &[a],
        );
    }

    let function = Function {
        name: format!("scalar_bv{bits}"),
        params: params.to_vec(),
        returns: vec![Width::B64; p.outputs.len()],
        blocks: vec![Block {
            params: Vec::new(),
            insts: p.insts,
            term: Term::Return(p.outputs),
        }],
    };
    (function, p.labels)
}

fn samples(bits: u16) -> Vec<u64> {
    // Run the entire input product for small widths, including bv1.
    if bits <= 4 {
        return (0..1 << bits).collect();
    }
    let sign = 1u64 << (bits - 1);
    let mask = u64::MAX >> (64 - bits);
    let n = u64::from(bits);
    let mut samples = vec![
        0,
        1,
        2,
        3,
        sign - 1,
        sign,
        sign + 1,
        mask - 1,
        mask,
        n - 1,
        n,
        n + 1,
        63,
        64,
        65,
        0x5555_5555_5555_5555,
        0xaaaa_aaaa_aaaa_aaaa,
    ];
    for value in &mut samples {
        *value &= mask;
    }
    samples.sort_unstable();
    samples.dedup();
    samples
}

#[test]
fn native_scalar_ops_match_the_interpreter_at_every_width() -> Result<(), String> {
    for bits in 1..=64 {
        let (function, labels) = scalar_probes(bits);
        let native = Native::compile(&function)?;
        let interpreted = Executable::new(&function)?;
        let interpreter_fuel = function.blocks[0].insts.len() + 1;
        let samples = samples(bits);
        let w = width(bits);
        for &a in &samples {
            for &b in &samples {
                for carry in 0..=1 {
                    let args = [
                        Bits::from_u64(w, a),
                        Bits::from_u64(w, b),
                        Bits::from_u64(Width::B1, carry),
                    ];
                    let actual = native.start(&args)?.run(&mut NoEvents, 1)?;
                    let expected = interpreted
                        .start(&args)?
                        .run(&mut NoEvents, interpreter_fuel)?;
                    let (Exit::Return(actual), Exit::Return(expected)) = (actual, expected) else {
                        panic!("expected returns from both backends");
                    };
                    assert_eq!(actual.len(), labels.len());
                    assert_eq!(expected.len(), labels.len());
                    for ((actual, expected), label) in actual.iter().zip(&expected).zip(&labels) {
                        assert_eq!(
                            actual, expected,
                            "bv{bits} {label} at a={a:#x}, b={b:#x}, input={carry}"
                        );
                    }
                }
            }
        }
    }
    Ok(())
}
