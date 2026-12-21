//! Derive invocation geometry from a live machine ABI. The original memory
//! operands, transfer and instruction provenance remain untouched.
use super::*;
use crate::spec::{BinaryExit, Bus, Byte, Contract, Region, RegionKind, WordInit};
use arch_common::call::ReturnStorage;
use ir_core::ast::Op;

/// Bind an interface to its unmodified executable. A bare return in a machine
/// interface denotes the ABI return, never an SSA return or a fixed target.
pub fn bind_machine(program: &Program, contract: &mut Contract, max_bytes: usize) -> Result<(), String> {
    let allowed_undef = matches!(program.machine(), MachineKind::X86SysVElf64 | MachineKind::X86Win64Pe32Plus);
    let Some(body) = program.machine_body() else {
        if contract.binary_exit == BinaryExit::MachineReturn || contract.machine.is_some() {
            return Err("MachineReturn requires a machine program".into());
        }
        if contract.symbolic_undefined_flags != allowed_undef {
            return Err("symbolic undefined flags policy does not match the machine kind".into());
        }
        return Ok(());
    };
    contract.machine = Some(program.clone());
    contract.symbolic_undefined_flags = allowed_undef;
    if matches!(contract.binary_exit, BinaryExit::Indirect(_)) { return Ok(()); }
    let boundary = program.boundary().ok_or("missing return boundary")?;
    let abi = boundary.target().abi();
    if (contract.binary_bus == Bus::Gba) != (program.machine() == MachineKind::GbaAapcs) {
        return Err("machine return bus does not match the ABI".into());
    }
    contract.binary_exit = BinaryExit::MachineReturn;
    let mut required = BTreeSet::from([body.sp]);
    required.extend(contract.preserved.iter().copied());
    if let ReturnStorage::Link { reg } = boundary.storage() {
        required.insert(reg);
    } else {
        let abi = program.stack_abi().ok_or("wrong stack ABI")?;
        if contract.preserved.contains(&body.sp) || abi.program_counter.is_some_and(|pc| contract.preserved.contains(&pc)) {
            return Err("a stack return does not preserve SP or the program counter".into());
        }
        // Static recovery is only a way to propose private local storage.
        // The miter checks every real access, even if recovery found nothing.
        let below = ir_analysis::frame::check_stack_return(program.original().function(), abi).ok()
            .and_then(|frame| frame.slots.values().map(|s| s.offset).min())
            .unwrap_or(0).min(0).unsigned_abs();
        let above = u64::from(abi.call_return_stack_adjust) + u64::from(body.home);
        let size = below.checked_add(above).filter(|&n| n <= max_bytes as u64).ok_or("proof frame exceeds --max-bytes")?;
        let span = ByteSpan { base: Base::EntrySp, displacement: -(below as i64), len: size.try_into().map_err(|_| "empty return window")? };
        if !contract.regions.iter().any(|r| r.span == span && matches!(r.kind, RegionKind::Ram | RegionKind::ObservedRam)) {
            let existing = contract.regions.iter().try_fold(0usize, |sum, r| sum.checked_add(r.bytes.len()));
            if existing.and_then(|n| n.checked_add(size as usize)).is_none_or(|n| n > max_bytes) {
                return Err("proof frame exceeds --max-bytes".into());
            }
            contract.regions.push(Region { span, bytes: vec![Byte::ANY; size as usize], kind: RegionKind::Ram });
        }
    }
    // Calls are linked only after constructing the domain. A child can
    // clobber any nonvolatile on its original complement, even if its own
    // narrower proof preserved it. Quantify all such cells in a caller.
    let calls = program.original().function().blocks.iter().any(|b| matches!(b.term, ir_core::ast::Term::Call { .. }));
    if calls {
        for &reg in abi.callee_saved {
            if reg != body.sp && !contract.preserved.contains(&reg) { contract.preserved.push(reg); }
        }
        required.extend(contract.preserved.iter().copied());
    }
    for inst in program.original().function().blocks.iter().flat_map(|b| &b.insts) {
        if let Op::ReadReg(reg, _) = inst.op { required.insert(reg); }
        if !calls && let Op::WriteReg(reg, _) = inst.op && reg != body.sp && abi.callee_saved.contains(&reg) {
            required.insert(reg);
            if !contract.preserved.contains(&reg) { contract.preserved.push(reg); }
        }
    }
    for reg in required {
        let width = *body.registers.get(&reg).ok_or_else(|| format!("unknown register {reg:?}"))?;
        contract.registers.entry(reg).or_insert(WordInit::Full(width));
    }
    Ok(())
}
