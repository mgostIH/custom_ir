//! Conservative straight-line Win64 leaf/thunk recognizer for structural recovery.
use iced_x86::{Code, Decoder, DecoderOptions, EncodingKind, Instruction, InstructionInfoFactory, Mnemonic as M, OpAccess, OpKind, Register as R};

/// The transfer after a bounded leaf body. Only direct tails and import
/// slots have a destination the loader can validate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LeafExit {
    Return,
    Tail(u64),
    ImportSlot(u64),
    /// Receiver-based forwarding; no claim about the dynamic destination.
    VirtualTail,
}

/// Track only the straight-line prefix of a virtual tail, independently of
/// the broader rules for ordinary leaves. RCX is the incoming Win64 receiver.
#[derive(Default)]
struct VirtualPrefix {
    adjusted: bool,
    vptr: Option<R>,
}

impl VirtualPrefix {
    fn step(&mut self, inst: &Instruction) -> bool {
        let dst = inst.op0_register();
        let src = inst.op1_kind();
        if inst.mnemonic() == M::Nop { return true; }
        if self.vptr.is_none() && inst.code() == Code::Mov_r64_rm64 && src == OpKind::Memory
            && matches!(dst, R::RAX | R::RDX | R::R8 | R::R9 | R::R10 | R::R11)
            && inst.memory_base() == R::RCX && inst.memory_index() == R::None && inst.memory_displacement64() == 0
        {
            self.vptr = Some(dst);
            return true;
        }
        if self.vptr.is_none() && !self.adjusted && dst == R::RCX
            && ((matches!(inst.mnemonic(), M::Add | M::Sub)
                && matches!(src, OpKind::Immediate8to64 | OpKind::Immediate32to64))
                || (inst.code() == Code::Lea_r64_m && inst.memory_base() == R::RCX && inst.memory_index() == R::None))
        {
            self.adjusted = true;
            return true;
        }
        // A forwarding stub may supply a constant argument, but not overwrite
        // the receiver or the vptr (even via a partial-register write).
        let arg = dst.full_register();
        inst.mnemonic() == M::Mov && inst.op0_kind() == OpKind::Register
            && matches!(arg, R::RDX | R::R8 | R::R9) && self.vptr != Some(arg)
            && matches!(src, OpKind::Immediate8 | OpKind::Immediate16 | OpKind::Immediate32 | OpKind::Immediate32to64 | OpKind::Immediate64)
    }

    fn jumps_through_vptr(&self, inst: &Instruction) -> bool {
        let offset = inst.memory_displacement64();
        inst.op0_kind() == OpKind::Memory && self.vptr == Some(inst.memory_base())
            && inst.memory_index() == R::None && offset <= i32::MAX as u64 && offset.is_multiple_of(8)
    }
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
    let mut virtual_prefix = Some(VirtualPrefix::default());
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
        if inst.code() == Code::Jmp_rm64 {
            if inst.memory_base() == R::RIP {
                return Some((end, LeafExit::ImportSlot(inst.ip_rel_memory_address())));
            }
            // Intel decoding ignores 0x66 here, but AMD permits a 16-bit
            // near target. Check prefixes only: a displacement can contain 0x66.
            let end_pos = decoder.position();
            if bytes[end_pos - inst.len()..end_pos].iter().take_while(|&&byte| byte != 0xff).any(|&byte| byte == 0x66) {
                return None;
            }
            return virtual_prefix.filter(|prefix| prefix.jumps_through_vptr(&inst)).map(|_| (end, LeafExit::VirtualTail));
        }
        if virtual_prefix.as_mut().is_some_and(|prefix| !prefix.step(&inst)) {
            virtual_prefix = None;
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

#[cfg(test)]
mod tests {
    use super::*;

    const VIRTUAL: &[u8] = &[0x48, 0x8b, 0x01, 0xff, 0x60, 0x18]; // mov rax,[rcx]; jmp [rax+24]

    #[test]
    fn recognizes_bounded_virtual_forwarding_bodies() {
        for bytes in [
            VIRTUAL,
            &[0x48, 0x8b, 0x01, 0xff, 0xa0, 0x00, 0x66, 0x00, 0x00], // 0x66 in the displacement, not a prefix
            &[0x48, 0x83, 0xe9, 0x20, 0x4c, 0x8b, 0x19, 0x41, 0xff, 0x23], // sub rcx,32; mov r11,[rcx]; jmp [r11]
            &[0x48, 0x81, 0xc1, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x01, 0xb2, 1, 0xff, 0x60, 0x18],
            &[0xf3, 0x0f, 0x1e, 0xfa, 0x48, 0x8d, 0x49, 0x20, 0x48, 0x8b, 0x11, 0xff, 0x62, 0x10],
        ] {
            let code = [&[0xc3, 0xcc][..], bytes, &[0xcc, 0xc3]].concat();
            assert_eq!(win64_leaf(&code, 0x1000, 0x1002), Some((0x1002 + bytes.len() as u64, LeafExit::VirtualTail)));
            assert_eq!(win64_leaf(&code, 0x1000, 0x1003), None);
            assert_eq!(win64_leaf(&code[..1 + bytes.len()], 0x1000, 0x1002), None);
        }
        for padding in [22, 23] {
            let code = [&[0x90; 23][..padding], VIRTUAL].concat();
            assert_eq!(win64_leaf(&code, 0, 0), (padding == 22).then_some((code.len() as u64, LeafExit::VirtualTail)));
        }
    }

    #[test]
    fn refuses_indirect_jumps_without_an_intact_receiver_vptr_chain() {
        for bytes in [
            &[0xff, 0x60, 0x18][..], // no vptr load
            &[0x48, 0x8b, 0x02, 0xff, 0x60, 0x18], // wrong receiver
            &[0x48, 0x8b, 0x41, 0x08, 0xff, 0x60, 0x18], // arbitrary receiver field
            &[0x48, 0x8b, 0x05, 0, 0, 0, 0, 0xff, 0x60, 0x18], // global
            &[0x48, 0x8b, 0x01, 0xff, 0xe0], // register-indirect
            &[0x48, 0x8b, 0x01, 0xff, 0x24, 0xd0], // indexed jump
            &[0x48, 0x8b, 0x01, 0x67, 0xff, 0x60, 0x18], // 32-bit address
            &[0x48, 0x8b, 0x01, 0x66, 0xff, 0x60, 0x08], // 16-bit near target on AMD
            &[0x48, 0x8b, 0x01, 0xff, 0x60, 0xf8], // negative offset
            &[0x48, 0x8b, 0x01, 0xff, 0x60, 0x01], // not a pointer slot
            &[0x48, 0x8b, 0x11, 0xb2, 1, 0xff, 0x62, 0x18], // partial vptr overwrite
            &[0x48, 0x8b, 0x19, 0xff, 0x63, 0x18], // clobber RBX
        ] {
            assert_eq!(win64_leaf(bytes, 0, 0), None, "{bytes:02x?}");
        }
        for prelude in [
            &[0x50, 0x58][..], // balanced push/pop still touches the frame
            &[0x48, 0x83, 0xec, 0x08], // adjust RSP
            &[0x48, 0x89, 0x01], // store through receiver
            &[0x33, 0xc9], // destroy receiver
            &[0x75, 0xfe], // conditional backward edge
            &[0x0f, 0xa2], // CPUID
        ] {
            assert_eq!(win64_leaf(&[prelude, VIRTUAL].concat(), 0, 0), None, "{prelude:02x?}");
        }
    }
}
