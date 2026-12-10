use arch_common::{Abi, Lifter, ReturnAddress, Window};
use ir_core::{ast::Op, provenance::{Address, Site}};
use serde::{Deserialize, Serialize};

use super::{SummaryStack, sha1};
use crate::{discover::{Limits, Tails, discover_scoped}, frame::{FrameContract, check_stack_return}};

/// The ABI and strict frame judgment of the original machine body, not the
/// normalized scalar miter. Admission recomputes both from the bound bytes.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct StackReturnEvidence {
    pub adjust: u16,
    pub abi_sha1: String,
    pub frame_sha1: String,
}

impl StackReturnEvidence {
    pub fn abi_digest(abi: &Abi<'_>) -> Result<String, String> {
        let ReturnAddress::Stack { context, endian } = abi.return_address else {
            return Err("stack-return receipt used with a non-stack return ABI".into());
        };
        // V1 binds the integer calling convention only. Receipt admission
        // rejects FP/vector bindings separately; those banks do not change this proof.
        digest(&(
            "ir-analysis-stack-return-abi-v1", abi.name, abi.stack_pointer, abi.program_counter,
            abi.stack_alignment, abi.call_return_stack_adjust, abi.call_stack_home, abi.pointer_width,
            abi.pointer_displacement.word_width(abi.pointer_width), context, endian,
            abi.args, abi.results, abi.callee_saved,
        ))
    }

    pub fn replay(entry: Address, bytes: &[u8], abi: &Abi<'_>, stack: SummaryStack) -> Result<Self, String> {
        let lifter = arch_x86::assume_canonical_memory_and_control_targets();
        let limits = Limits { max_functions: 1, ..Limits::default() };
        let found = discover_scoped(&[entry], abi, &[], limits, |_, at| {
            if at.context != entry.context { return Ok(None); }
            let Some(window) = at.pc.checked_sub(entry.pc).and_then(|off| usize::try_from(off).ok())
                .and_then(|off| bytes.get(off..)).filter(|window| !window.is_empty()) else { return Ok(None); };
            lifter.lift(Window { address: at, bytes: window }).map(Some)
        }, None, Tails { starts: &|_| false, contract: FrameContract::StrictFlatMemory })?;
        let body = found.functions.get(&entry).ok_or("missing original stack-return body")?;
        let frame = check_stack_return(body, abi)?;
        let adjust = abi.call_return_stack_adjust;
        let mut lowest = 0;
        let mut memory_count = 0;
        for slot in frame.slots.values() {
            let end = slot.offset.checked_add(i64::from(slot.width.bits().div_ceil(8))).ok_or("stack access overflows")?;
            if end > 0 && (slot.offset != 0 || end != i64::from(adjust) || !slot.writes.is_empty()) {
                return Err("access outside private locals or the read-only return-address slot".into());
            }
            lowest = lowest.min(slot.offset);
            for &site in slot.reads.iter().chain(&slot.writes) {
                let Site::Inst(block, index) = site else { return Err("stack access is not an instruction".into()); };
                let (Op::ReadMem(access) | Op::WriteMem(access)) = body.blocks[block.0 as usize].insts[index].op else {
                    return Err("stack access is not ordinary memory".into());
                };
                if !abi.stack_alignment.is_multiple_of(access.align) || slot.offset.rem_euclid(i64::from(access.align)) != 0 {
                    return Err("stack access alignment is not implied by the ABI".into());
                }
                memory_count += 1;
            }
        }
        if memory_count != body.blocks.iter().flat_map(|b| &b.insts)
            .filter(|inst| matches!(inst.op, Op::ReadMem(_) | Op::WriteMem(_))).count()
        {
            return Err("memory access is not proved affine in entry SP".into());
        }
        let expected = if lowest == 0 { SummaryStack::None } else { SummaryStack::AbiPrivate { below_sp: lowest.unsigned_abs() } };
        if stack != expected { return Err("stack-return receipt extent disagrees with the original frame".into()); }
        let returns: Vec<_> = frame.machine_returns.iter().map(|(block, ret)| (block, ret.scratch)).collect();
        let slots: Vec<_> = frame.slots.values().map(|slot| (slot.offset, slot.width, &slot.reads, &slot.writes)).collect();
        let frame_sha1 = digest(&("ir-analysis-strict-stack-return-v1", entry, adjust, returns, slots, frame.preserved_registers))?;
        Ok(Self { adjust, abi_sha1: Self::abi_digest(abi)?, frame_sha1 })
    }
}

fn digest(value: &impl Serialize) -> Result<String, String> {
    serde_json::to_vec(value).map(|bytes| sha1(&bytes)).map_err(|error| error.to_string())
}
