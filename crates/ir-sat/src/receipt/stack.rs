//! Strict affine replay obligation for an ordinary machine return.
use super::*;
use crate::spec::{BinaryExit, Bus, Byte, Contract, Output, Region, RegionKind, Source, WordInit};
use ir_analysis::frame::check_stack_return;
use ir_core::ast::{Op, Operand, Term, Width};

/// Rebase only memory operands proved affine in SP. The physical SP used in
/// computations and the entry slot's *contents* stay independent symbolic
/// values. The aliases and relative alignment of every original access stay
/// the same under the mapped, contiguous ordinary-stack premise.
pub fn stack_obligation(
    program: &Program,
    spec: &Function,
    contract: &mut Contract,
    max_bytes: usize,
) -> Result<Function, String> {
    let abi = program.stack_abi().ok_or("wrong stack ABI")?;
    let machine = program.machine_body().ok_or("missing machine provenance")?;
    let mut f = program.original().function().clone();
    let adjust = i64::from(abi.call_return_stack_adjust);
    let frame = check_stack_return(&f, abi)?;
    if contract.binary_exit != BinaryExit::Return
        || contract.binary_bus != Bus::Flat
        || contract.spec_bus != Bus::Flat
        || !contract.regions.is_empty()
        || !contract.binary_args.is_empty()
    {
        return Err("stack-return receipts require a flat scalar contract with return exit and no explicit memory or binary arguments".into());
    }
    let width_of = |reg| {
        machine
            .registers
            .get(&reg)
            .copied()
            .ok_or_else(|| format!("unknown register {reg:?}"))
    };
    let guarded_regs: BTreeSet<RegId> = contract
        .postcondition
        .as_ref()
        .map(|p| {
            p.arguments()
                .iter()
                .filter_map(|arg| match arg {
                    ValueSource::Register { when: Moment::Entry, reg } => Some(*reg),
                    ValueSource::Register { when: Moment::Exit, .. }
                    | ValueSource::Bytes { .. }
                    | ValueSource::Parameter(_)
                    | ValueSource::Constant(_) => None,
                })
                .collect()
        })
        .unwrap_or_default();
    for (&reg, init) in &contract.registers {
        let max_hi = |w: Width| u64::MAX >> (64 - w.bits());
        let ok = match init {
            WordInit::Range { width, lo: 0, hi } => {
                *width == width_of(reg)? && width.bits() <= 64 && *hi == max_hi(*width)
            }
            WordInit::Range { width, lo: _, hi } if guarded_regs.contains(&reg) => {
                *width == width_of(reg)? && width.bits() <= 64 && *hi == max_hi(*width)
            }
            WordInit::Fixed(_) | WordInit::Range { .. } => false,
        };
        if !ok {
            return Err(format!(
                "stack-return receipt needs an unrestricted entry domain for register {}",
                reg.0
            ));
        }
    }
    contract.registers.entry(abi.stack_pointer).or_insert(WordInit::Range {
        width: Width::B64,
        lo: 0,
        hi: u64::MAX,
    });
    let binding = |reg: RegId, bits: Width| {
        if width_of(reg)? != bits {
            return Err(format!("receipt binding width differs from register {}", reg.0));
        }
        Ok(())
    };
    if contract.postcondition.is_some() {
        if !contract.outputs.is_empty() {
            return Err("guarded stack-return receipt must not also specify outputs".into());
        }
    } else if contract.spec_args.len() != spec.params.len() || contract.outputs.len() != spec.returns.len() {
        return Err("receipt needs one binding per spec argument and result".into());
    }
    contract
        .spec_args
        .iter()
        .zip(&spec.params)
        .map(|(source, arg)| {
            let &Source::Register(reg) = source else {
                return Err("receipt inputs bind ABI argument registers".into());
            };
            if !abi.args.contains(&reg) {
                return Err("receipt inputs bind ABI argument registers".into());
            }
            binding(reg, arg.width)
        })
        .collect::<Result<Vec<_>, String>>()?;
    if contract.postcondition.is_none() {
        let mut results = vec![None; spec.returns.len()];
        for &(binary, value) in &contract.outputs {
            let (Output::Register(reg), Output::Return(index)) = (binary, value) else {
                return Err("receipt outputs bind ABI result registers".into());
            };
            if !abi.results.contains(&reg) {
                return Err("receipt outputs bind ABI result registers".into());
            }
            let width = *spec.returns.get(index).ok_or("invalid receipt result index")?;
            if results[index].replace(binding(reg, width)?).is_some() {
                return Err("duplicate receipt result index".into());
            }
        }
        results
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or("missing receipt result")?;
    }
    let registers_written: BTreeSet<_> = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter_map(|inst| {
            if let Op::WriteReg(reg, _) = inst.op {
                Some(reg)
            } else {
                None
            }
        })
        .collect();
    if contract.preserved.contains(&abi.stack_pointer)
        || abi.program_counter.is_some_and(|pc| contract.preserved.contains(&pc))
    {
        return Err("a stack return does not preserve SP or the program counter".into());
    }
    for &reg in &contract.preserved {
        width_of(reg)?;
    }
    let preserved: BTreeSet<_> = abi
        .callee_saved
        .iter()
        .copied()
        .chain(contract.preserved.iter().copied())
        .filter(|&reg| reg != abi.stack_pointer)
        .collect();
    // Untouched registers and exact ABI spill restorations were proved by the
    // frame check. The remaining preservation obligations go in the miter.
    contract.preserved = preserved
        .iter()
        .copied()
        .filter(|reg| registers_written.contains(reg) && !frame.preserved_registers.contains(reg))
        .collect();
    let mut offsets = BTreeMap::new();
    let mut lowest = 0;
    for slot in frame.slots.values() {
        let end = slot
            .offset
            .checked_add(i64::from(slot.width.bits().div_ceil(8)))
            .ok_or("stack access overflows")?;
        if end > 0 && (slot.offset != 0 || end != adjust || !slot.writes.is_empty()) {
            return Err("access outside private locals or the read-only return-address slot".into());
        }
        lowest = lowest.min(slot.offset);
        offsets.extend(slot.reads.iter().chain(&slot.writes).map(|&site| (site, slot.offset)));
    }
    let below_sp = lowest.unsigned_abs();
    let size = usize::try_from(below_sp.checked_add(adjust as u64).ok_or("proof frame too large")?)
        .ok()
        .filter(|&size| size <= max_bytes)
        .ok_or("proof frame exceeds --max-bytes")?;
    let proof_sp = below_sp.next_multiple_of(u64::from(abi.stack_alignment));
    for (n, block) in f.blocks.iter_mut().enumerate() {
        let id = BlockId(n as u32);
        for (i, inst) in block.insts.iter_mut().enumerate() {
            if let Op::ReadMem(access) | Op::WriteMem(access) = inst.op {
                let offset = *offsets
                    .get(&Site::Inst(id, i))
                    .ok_or("memory access is not proved affine in entry SP")?;
                if !abi.stack_alignment.is_multiple_of(access.align) || offset.rem_euclid(i64::from(access.align)) != 0
                {
                    return Err("stack access alignment is not implied by the ABI".into());
                }
                inst.args[0] = Operand::Imm(Bits::from_u64(
                    Width::B64,
                    proof_sp.checked_add_signed(offset).ok_or("invalid proof offset")?,
                ));
            }
        }
        if frame.machine_returns.contains_key(&id) {
            if !machine.ordinary_ret(Site::Term(id)) {
                return Err("not an ordinary near RET".into());
            }
            block.term = Term::Return(vec![]);
        }
    }
    contract.symbolic_undefined_flags = matches!(
        program.machine(),
        MachineKind::X86SysVElf64 | MachineKind::X86Win64Pe32Plus
    );
    contract.regions.push(Region {
        base: proof_sp - below_sp,
        bytes: vec![Byte::ANY; size],
        kind: RegionKind::Ram,
    });
    Ok(f)
}
