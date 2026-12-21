use std::collections::{BTreeMap, BTreeSet};
use arch_common::{Lifter, Window};
use ir_core::{ast::*, provenance::{Address, Site, SourceInst}, text::parse};
use ir_eval::{Event, Executable, Exit, MachineEnv};
use super::*;

mod cleanup;

const GBA_CALLER: Address = Address { context: arch_common::registers::gba::THUMB, pc: 0x0800_0100 };
const GBA_HELPER: Address = Address { context: arch_common::registers::gba::THUMB, pc: 0x0800_0120 };
#[derive(Default)]
struct Probe {
    regs: BTreeMap<RegId, Bits>,
    stores: Vec<(u64, Bits)>,
    snapshots: Vec<BTreeMap<RegId, Bits>>,
}

impl MachineEnv for Probe {
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        match e {
            Event::ReadReg(r, w) => Ok(Some(self.regs.get(&r).cloned().unwrap_or(Bits::from_u64(w, 0)))),
            Event::WriteReg(r, value) => { self.regs.insert(r, value.clone()); Ok(None) }
            Event::WriteMem(addr, _, value) => { self.stores.push((addr, value.clone())); Ok(None) }
            Event::Trap(_) | Event::Barrier(_) => {
                self.snapshots.push(self.regs.clone());
                Ok(None)
            }
            e @ (Event::ReadMem(..) | Event::ReadInput(..) | Event::DeviceRead(..) | Event::DeviceWrite(..)) =>
                Err(format!("unexpected fixture event {e:?}")),
        }
    }
}

fn provenance(site: Site, at: Address) -> Provenance {
    Provenance::from([(site, vec![SourceInst { address: at, bytes: Box::from([0, 0]) }].into())])
}

#[test]
fn actual_native_leaf_can_narrow_call_inputs_unless_discovery_is_incomplete() -> Result<(), String> {
    let abi = &arch_common::abi::AAPCS;
    let external = Address { pc: 0x0800_0140, ..GBA_HELPER };
    let next = Address { pc: external.pc + 2, ..external };
    let units = BTreeMap::from([
        (external, arch_gba::Gba.lift(Window { address: external, bytes: &[0, 0x21] })?), // movs r1,#0
        (next, arch_gba::Gba.lift(Window { address: next, bytes: &[0x70, 0x47] })?), // bx lr
    ]);
    let mut support = crate::discover::Discovery::default();
    support.insert_standalone(external, crate::view::link_calls(external, units, abi)?, Default::default()).expect("verified fixture");
    let inputs = CalleeInputs::recover(&support, abi)?;
    assert_eq!(inputs.get(&external), Some(&BTreeSet::new()));
    support.graph.diagnostics.push(crate::discover::Diagnostic {
        function: external, source: external, target: None, kind: crate::discover::DiagnosticKind::BlockLimit,
    });
    assert!(CalleeInputs::recover(&support, abi)?.get(&external).is_none());
    Ok(())
}

#[test]
fn support_inputs_follow_forwarded_arguments_and_fail_closed_at_opaque_boundaries() -> Result<(), String> {
    let abi = &arch_common::abi::AAPCS;
    let at = |pc| Address { pc, ..GBA_HELPER };
    let mut support = crate::discover::Discovery::default();
    for (pc, body) in [
        (0x08000140, "call 1:bv32, 0x08000150:bv32, done\n done:\n ret"),
        (0x08000150, "%incoming: bv32 = read_reg[2, bv32]\n ret"),
        (0x08000160, "indirect_jump 1:bv32, 0x08000150:bv32"),
        (0x08000170, "barrier[fence]\n ret"),
        (0x08000180, "call 1:bv32, 0x08000190:bv32, done\n done:\n ret"),
    ] {
        support.insert_standalone(at(pc), parse(&format!("fn @support() -> () {{\n entry:\n {body}\n}}"))?, Default::default()).expect("verified fixture");
    }
    let inputs = CalleeInputs::recover(&support, abi)?;
    assert_eq!(inputs.get(&at(0x08000140)), Some(&BTreeSet::from([RegId(2)])));
    assert_eq!(inputs.get(&at(0x08000150)), Some(&BTreeSet::from([RegId(2)])));
    for pc in [0x08000160, 0x08000170, 0x08000180] {
        assert!(inputs.get(&at(pc)).is_none());
    }
    Ok(())
}

#[test]
fn an_unavailable_nested_call_does_not_hide_preceding_overwrites() -> Result<(), String> {
    let abi = &arch_common::abi::AAPCS;
    let at = |pc| Address { pc, ..GBA_HELPER };
    let wrapper = at(0x0800_0140);
    let child = at(0x0800_0160);
    // movs r2,#0; movs r3,#0; bl child; bx lr. The unadmitted child
    // may read every register, but it receives the freshly assigned r2/r3.
    let code: [u8; 10] = [0, 0x22, 0, 0x23, 0, 0xf0, 0x0c, 0xf8, 0x70, 0x47];
    for max_functions in [1, 2] {
        let found = crate::discover::discover(
            &[wrapper], abi, &[], crate::discover::Limits { max_functions, ..Default::default() }, |address| {
                let Some(offset) = address.pc.checked_sub(wrapper.pc).filter(|&n| n < code.len() as u64) else {
                    return Ok(None);
                };
                arch_gba::Gba.lift(Window { address, bytes: &code[offset as usize..] }).map(Some)
            }, None,
        )?;
        assert!(found.graph.diagnostics.iter().any(|d| d.function == wrapper && d.target == Some(child)));
        let inputs = CalleeInputs::recover(&found, abi)?;
        assert_eq!(inputs.get(&wrapper), Some(&BTreeSet::from([RegId(0), RegId(1)])));
        assert_eq!(inputs.get(&child), None);
    }
    Ok(())
}

fn thumb_switch(arms: usize) -> (Address, Vec<u8>, Vec<u8>, Vec<u8>) {
    const SWITCH: u64 = 0x0800_0200;
    const TABLE: u32 = 0x0800_1000;
    let mut code: Vec<u16> = vec![
        0x2800 | (arms as u16 - 1), // cmp r0, #arms-1
        0xd803,                     // bhi fallback
        0x0080,                     // lsls r0, r0, #2
        0x4902,                     // ldr r1, [pc, #8]
        0x5808,                     // ldr r0, [r1, r0]
        0x4700,                     // bx r0
        0x4770,                     // fallback: bx lr
        0x46c0,                     // nop
        0, 0,                       // literal (readonly below)
        0x46c0, 0x46c0, 0x46c0, 0x46c0, 0x46c0, 0x46c0,
    ];
    let first_arm = SWITCH + 2 * code.len() as u64;
    let mut table = Vec::new();
    for k in 0..arms {
        table.extend(((first_arm + 4 * k as u64) as u32 | 1).to_le_bytes());
        code.extend([0x2000 | k as u16, 0x4770]); // movs r0, #k; bx lr
    }
    let bytes = code.into_iter().flat_map(u16::to_le_bytes).collect();
    (Address { context: arch_common::registers::gba::THUMB, pc: SWITCH }, bytes, TABLE.to_le_bytes().to_vec(), table)
}

#[test]
fn wide_switch_tables_close_in_the_auxiliary_scan() -> Result<(), String> {
    let abi = &arch_common::abi::AAPCS;
    for arms in [17, 70] {
        let (switch, code, literal, table) = thumb_switch(arms);
        let readonly: &[(u64, &[u8])] = &[(switch.pc + 16, &literal), (0x0800_1000, &table)];
        let decode = |address: Address| -> Result<Option<arch_common::Lifted>, String> {
            let Some(offset) = address.pc.checked_sub(switch.pc).filter(|&o| (o as usize) < code.len()) else {
                return Ok(None);
            };
            arch_gba::Gba.lift(Window { address, bytes: &code[offset as usize..] }).map(Some)
        };
        // The old 16-target auxiliary bound fails closed: every ABI argument may be read.
        let narrow = crate::discover::Limits { max_indirect_targets: 16, ..crate::view::SUPPORT_LIMITS };
        let found = crate::discover::discover(&[switch], abi, readonly, narrow, decode, None)?;
        assert!(CalleeInputs::recover(&found, abi)?.get(&switch).is_none(), "{arms} arms");
        // The current bound closes the table and proves only r0 is consumed.
        let mut caller = crate::discover::Discovery::default();
        caller.insert_standalone(GBA_CALLER, parse(&format!("fn @caller() -> () {{
            entry:
                call 1:bv32, 0x08000120:bv32, second
            second:
                write_reg[14, bv32] 0x08000105:bv32
                call 1:bv32, {:#x}:bv32, after
            after:
                ret
        }}", switch.pc))?, Default::default()).expect("verified fixture");
        let support = crate::view::support_inputs(&caller, abi, crate::frame::FrameContract::AbiPrivateLocals,
            |roots, limits| crate::discover::discover(roots, abi, readonly, limits, decode, None));
        assert_eq!(support.diagnostic, None);
        assert_eq!(support.limits, Some(crate::view::SUPPORT_LIMITS));
        assert_eq!(support.direct, [(switch, vec![0])], "{arms} arms");
        let found = crate::discover::discover(&[switch], abi, readonly, crate::view::SUPPORT_LIMITS, decode, None)?;
        let inputs = CalleeInputs::recover(&found, abi)?;
        assert_eq!(inputs.get(&switch), Some(&BTreeSet::from([RegId(0)])));
    }
    Ok(())
}
