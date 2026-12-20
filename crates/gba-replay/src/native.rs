use ir_core::ast::{Access, Binding, Block, Endian, Function, Inst, Op, Operand, ValueId, Width};
use ir_cranelift::{CompileOptions, FastMemoryEnv, MAX_FAST_REGIONS, Native};
use ir_eval::Exit;

const BLOCK_BUDGET: u64 = 1_024;
// In this private observer namespace bit 3 selects stores; bits 0..2 are bytes.
const MARKER_BASE: u32 = 0xfffd_3900;

pub(super) fn compile(function: &Function) -> Result<Native<'_>, String> {
    // NaturalOnly windows enforce address alignment, not these CPU bus shapes.
    for inst in function.blocks.iter().flat_map(|b| &b.insts) {
        memory_op(&inst.op)?;
    }
    Native::compile_with(
        function,
        CompileOptions {
            fast_regions: MAX_FAST_REGIONS,
        },
    )
}

pub(super) fn run<'mem>(
    code: &Native<'_>,
    host: &mut impl FastMemoryEnv<'mem>,
) -> Result<Exit, String> {
    code.start(&[])?.run_fast(host, BLOCK_BUDGET)
}

pub(super) fn decode_marker(device: u32) -> Option<(bool, Width)> {
    if device & !0xf != MARKER_BASE {
        return None;
    }
    let width = match device & 7 {
        1 => Width::B8,
        2 => Width::B16,
        4 => Width::B32,
        _ => return None,
    };
    Some((device & 8 != 0, width))
}

fn memory_op(op: &Op) -> Result<Option<(bool, Width)>, String> {
    let (write, access) = match *op {
        Op::ReadMem(access) => (false, access),
        Op::WriteMem(access) => (true, access),
        Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
        | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
        | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadReg(..) | Op::WriteReg(..)
        | Op::ReadInput(..) | Op::Havoc(_) | Op::Observe(_) | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..)
        | Op::DeviceWrite(..) => return Ok(None),
    };
    let Access {
        width,
        endian,
        align,
    } = access;
    if endian != Endian::Little || align != 1 || !matches!(width, Width::B8 | Width::B16 | Width::B32)
    {
        return Err(format!("unsupported native GBA memory access {access:?}"));
    }
    Ok(Some((write, width)))
}

/// Separate IR for native memory auditing only. Markers do not replace memory ops:
/// the address is the executed operand and the payload is the executed store value or
/// load result, before subsequent IR can rotate, extend, or discard that result.
pub(super) fn instrument(function: &Function) -> Result<Function, String> {
    let mut next = function
        .params
        .iter()
        .chain(function.blocks.iter().flat_map(|block| {
            block
                .params
                .iter()
                .chain(block.insts.iter().flat_map(|inst| &inst.results))
        }))
        .map(|binding| u64::from(binding.id.0) + 1)
        .max()
        .unwrap_or(0);
    let mut blocks = Vec::with_capacity(function.blocks.len());
    for block in &function.blocks {
        let extra: usize = block
            .insts
            .iter()
            .filter_map(|inst| {
                if let Op::ReadMem(access) | Op::WriteMem(access) = inst.op {
                    Some(2 + usize::from(access.width != Width::B32))
                } else { None }
            })
            .sum();
        let mut insts = Vec::with_capacity(block.insts.len() + extra);
        for inst in &block.insts {
            if let Op::DeviceRead(id, _) | Op::DeviceWrite(id, _) = inst.op
                && decode_marker(id).is_some()
            {
                return Err(format!(
                    "guest device {id:#x} collides with native audit markers"
                ));
            }
            insts.push(inst.clone());
            let Some((write, width)) = memory_op(&inst.op)? else {
                continue;
            };
            let address = inst
                .args
                .first()
                .ok_or("missing GBA memory address")?
                .clone();
            let payload = if write {
                inst.args.get(1).ok_or("missing GBA store payload")?.clone()
            } else {
                Operand::Value(inst.results.first().ok_or("missing GBA load result")?.id)
            };
            let payload = if width == Width::B32 {
                payload
            } else {
                bind(
                    &mut insts,
                    &mut next,
                    Op::ZExt(Width::B32),
                    Width::B32,
                    vec![payload],
                )?
            };
            // Concatenation also requires a 32-bit address: never truncate it.
            let packed = bind(
                &mut insts,
                &mut next,
                Op::Concat,
                Width::B64,
                vec![payload, address],
            )?;
            let device = MARKER_BASE | (u32::from(write) << 3) | u32::from(width.bits() / 8);
            insts.push(Inst {
                op: Op::DeviceWrite(device, Width::B64),
                results: Vec::new(),
                args: vec![packed],
            });
        }
        blocks.push(Block {
            params: block.params.clone(),
            term: block.term.clone(),
            insts,
        });
    }
    Ok(Function {
        name: function.name.clone(),
        params: function.params.clone(),
        returns: function.returns.clone(),
        blocks,
    })
}

fn bind(
    insts: &mut Vec<Inst>,
    next: &mut u64,
    op: Op,
    width: Width,
    args: Vec<Operand>,
) -> Result<Operand, String> {
    let id = ValueId(u32::try_from(*next).map_err(|_| "native audit exhausted SSA IDs")?);
    *next += 1;
    insts.push(Inst {
        op,
        results: vec![Binding { id, width }],
        args,
    });
    Ok(Operand::Value(id))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{audit_test, fast_test};
    use arch_common::registers::gba::{PC, THUMB};
    use arch_gba::trace::Trace;
    use ir_core::ast::{Bits, Term};
    fn imm(width: Width, value: u32) -> Operand {
        Operand::Imm(Bits::from_u64(width, value.into()))
    }

    fn access(width: Width) -> Access {
        Access {
            width,
            endian: Endian::Little,
            align: 1,
        }
    }

    fn read(id: u32, width: Width, address: u32) -> Inst {
        Inst {
            op: Op::ReadMem(access(width)),
            args: vec![imm(Width::B32, address)],
            results: vec![Binding {
                id: ValueId(id),
                width,
            }],
        }
    }

    fn write(width: Width, address: u32, value: u32) -> Inst {
        Inst {
            op: Op::WriteMem(access(width)),
            args: vec![imm(Width::B32, address), imm(width, value)],
            results: vec![],
        }
    }

    fn program() -> Function {
        Function {
            name: "mixed_native_audit".into(),
            params: vec![],
            returns: vec![],
            blocks: vec![Block {
                params: vec![],
                insts: vec![
                    write(Width::B8, 0x0200_0000, 0xa5),
                    // This access misses the naturally aligned window. Its slow
                    // callback must see the preceding inline store on the same cells.
                    read(0, Width::B32, 0x0200_0001),
                    // Equal values and unused results cannot hide addresses or order.
                    read(1, Width::B16, 0x0200_0004),
                    read(2, Width::B16, 0x0400_0130),
                    read(3, Width::B16, 0x0200_0006),
                    // The next store restores these bytes before the final snapshot.
                    write(Width::B8, 0x0200_0001, 0x7f),
                    write(Width::B32, 0x0200_0000, 0),
                    Inst {
                        op: Op::WriteReg(PC, Width::B32),
                        args: vec![imm(Width::B32, 0x0800_0002)],
                        results: vec![],
                    },
                ],
                term: Term::IndirectJump {
                    context: imm(Width::B32, THUMB.0),
                    target: imm(Width::B32, 0x0800_0002),
                },
            }],
        }
    }

    fn trace() -> Trace {
        // The helper substitutes our test IR for this synthetic no-op opcode.
        Trace::parse(
            concat!(
                "mgba-trace 1 gba-le\n",
                "meta synthetic-native-audit 5a166a6a126b08766cdfdff4f90357217798b1d0 0 0\n",
                "initial 3f 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 8000000\n",
                "ram 2000000 0000000034123412\n",
                "ram 3000000 00000000\n",
                "step 8000000 t 46c0\n",
                "write 1 2000000 a5\n",
                "read 4 2000000 a5\n",
                "read 2 2000004 1234\n",
                "read 2 4000130 3ff\n",
                "read 2 2000006 1234\n",
                "write 1 2000001 7f\n",
                "write 4 2000000 0\n",
                "state 3f 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 8000002\n",
                "final 3f 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 8000002\n",
                "endram 2000000 0000000034123412\n",
                "endram 3000000 00000000\n",
                "end\n",
            )
            .as_bytes(),
        )
        .expect("valid synthetic audit trace")
    }

    #[test]
    fn mixed_audit_counts_hits_and_rejects_state_invisible_changes() {
        let trace = trace();
        let function = program();
        let hits = audit_test(&function, &trace).expect("reference hot/cold audit");
        assert_eq!(hits, [0, 2, 4, 5, 6]);

        let mut wrong_address = function.clone();
        wrong_address.blocks[0].insts[2].args[0] = imm(Width::B32, 0x0200_0006);
        let mut wrong_order = function.clone();
        wrong_order.blocks[0].insts.swap(2, 4);
        let mut wrong_value = function;
        wrong_value.blocks[0].insts[5].args[1] = imm(Width::B8, 0x80);
        for (defect, function) in [
            ("address", wrong_address),
            ("order", wrong_order),
            ("value", wrong_value),
        ] {
            fast_test(&function, &trace, &hits).expect("final state alone misses this defect");
            assert!(
                audit_test(&function, &trace).is_err(),
                "missed hot {defect}"
            );
        }
    }

    #[test]
    fn guest_cannot_emit_a_native_audit_marker() {
        let mut function = program();
        function.blocks[0].insts.push(Inst {
            op: Op::DeviceWrite(MARKER_BASE | 9, Width::B8),
            args: vec![imm(Width::B8, 0)],
            results: vec![],
        });
        assert!(instrument(&function).expect_err("reserved marker").contains("collides"));
    }
}
