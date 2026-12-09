//! Conservative straight-line Win64 leaf/thunk recognizer for structural recovery.
use iced_x86::{Code, Decoder, DecoderOptions, EncodingKind, InstructionInfoFactory, Mnemonic as M, OpAccess, OpKind, Register as R};

/// The transfer after a bounded leaf body; the loader must corroborate its destination.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LeafExit {
    Return,
    Tail(u64),
    ImportSlot(u64),
}

/// Decode forward from a trusted instruction boundary before `entry`. A distinct
/// candidate must follow alignment padding or a terminal transfer, not merely
/// spell a different valid instruction inside another instruction. The caller
/// must exclude unwind ranges and give file-backed bytes from one code section.
/// The result is structural evidence, not an execution or no-fault claim.
pub fn win64_leaf(bytes: &[u8], boundary: u64, entry: u64) -> Option<(u64, LeafExit)> {
    const MAX_BODY_BYTES: usize = 96;
    const MAX_BODY_INSTRUCTIONS: usize = 24;
    let body = usize::try_from(entry.checked_sub(boundary)?).ok()?;
    let mut decoder = Decoder::with_ip(64, bytes.get(..bytes.len().min(body.checked_add(MAX_BODY_BYTES)?))?, boundary, DecoderOptions::NONE);
    let mut after_body_or_padding = true;
    while decoder.ip() < entry {
        let inst = decoder.decode();
        if inst.is_invalid() { return None; }
        after_body_or_padding = matches!(inst.code(), Code::Int3 | Code::Retnq | Code::Jmp_rel8_64 | Code::Jmp_rel32_64 | Code::Jmp_rm64)
            || inst.mnemonic() == M::Nop;
    }
    if decoder.ip() != entry || !after_body_or_padding { return None; }

    let mut info = InstructionInfoFactory::new();
    for _ in 0..MAX_BODY_INSTRUCTIONS {
        let inst = decoder.decode();
        if inst.is_invalid() || inst.encoding() != EncodingKind::Legacy || inst.has_lock_prefix()
            || inst.segment_prefix() != R::None
        {
            return None;
        }
        if inst.code() == Code::Endbr64 { continue; }
        if inst.has_rep_prefix() || inst.has_repne_prefix() { return None; }
        let end = inst.next_ip();
        if inst.code() == Code::Retnq && inst.len() == 1 { return Some((end, LeafExit::Return)); }
        if matches!(inst.code(), Code::Jmp_rel8_64 | Code::Jmp_rel32_64) {
            return Some((end, LeafExit::Tail(inst.near_branch_target())));
        }
        if inst.code() == Code::Jmp_rm64 && inst.memory_base() == R::RIP {
            return Some((end, LeafExit::ImportSlot(inst.ip_rel_memory_address())));
        }
        // An allowlist rules out implicit system state changes, non-returning
        // instructions, calls, conditional control flow and implicit stack actions.
        if !matches!(inst.mnemonic(), M::Nop | M::Mov | M::Movsx | M::Movsxd | M::Movzx | M::Lea
            | M::Add | M::Sub | M::And | M::Or | M::Xor | M::Not | M::Neg | M::Test | M::Cmp
            | M::Inc | M::Dec | M::Shl | M::Shr | M::Sar | M::Imul | M::Movss | M::Movsd
            | M::Movaps | M::Movups | M::Movd | M::Movq | M::Xorps | M::Xorpd | M::Pxor)
        {
            return None;
        }
        let info = info.info(&inst);
        let writes = |access| matches!(access, OpAccess::Write | OpAccess::CondWrite | OpAccess::ReadWrite | OpAccess::ReadCondWrite);
        // Reject direct uses of RSP (including LEA) except reads through `[rsp+k]`
        // above the return address. In particular no nonvolatile GPR or XMM write.
        if inst.op_kinds().enumerate().any(|(i, kind)| kind == OpKind::Register && inst.op_register(i as u32).full_register() == R::RSP)
            || (inst.mnemonic() == M::Lea && inst.memory_base().full_register() == R::RSP)
            || info.used_registers().iter().any(|reg| {
                let reg_class = reg.register().full_register();
                // MOV to/from segment, debug and control registers also has mnemonic MOV.
                !(matches!(reg_class, R::RAX | R::RBX | R::RCX | R::RDX | R::RSP | R::RBP | R::RSI | R::RDI
                    | R::R8 | R::R9 | R::R10 | R::R11 | R::R12 | R::R13 | R::R14 | R::R15 | R::RIP)
                    || (R::ZMM0..=R::ZMM15).contains(&reg_class))
                || (writes(reg.access()) && !(matches!(reg_class, R::RAX | R::RCX | R::RDX | R::R8 | R::R9 | R::R10 | R::R11)
                    || (R::ZMM0..=R::ZMM5).contains(&reg_class)))
            })
            || info.used_memory().iter().any(|mem| {
                mem.base().full_register() == R::RSP && (writes(mem.access()) || mem.index() != R::None
                    || !(8..=i32::MAX as u64).contains(&mem.displacement()))
            })
        {
            return None;
        }
    }
    None
}
