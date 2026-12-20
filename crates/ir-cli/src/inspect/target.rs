//! Inspection-specific decoder views and presentation.
use arch_common::{Isa, Lifter, MachineTarget};
use ir_passes::saturate::RulePacks;

pub(super) fn lifter(target: MachineTarget) -> &'static dyn Lifter {
    match target.profile().isa() {
        Isa::Gba => &arch_gba::Gba,
        Isa::X86_64 => &arch_x86::X86,
        Isa::MipsO32 => &arch_mips::Vr4300,
    }
}

pub(super) fn rule_packs(target: MachineTarget) -> RulePacks {
    match target.profile().isa() {
        Isa::Gba => RulePacks::for_gba(),
        Isa::X86_64 => RulePacks::for_x86(),
        Isa::MipsO32 => RulePacks::for_mips(),
    }
}

pub(super) fn fixture_origin(target: MachineTarget) -> &'static str {
    match target.profile().isa() {
        Isa::Gba => "embedded ARMv4T fixture; manifest authorizes code windows and immutable data separately",
        Isa::X86_64 => "embedded x86-64 fixture; assumes 48-bit canonical dynamic data memory spans and canonical dynamic near control targets; other host faults and static noncanonical guards retained",
        Isa::MipsO32 => "embedded VR4300 fixture",
    }
}

pub fn hex_digest(digest: [u8; 20]) -> String {
    let mut repr = String::with_capacity(40);
    for byte in digest {
        use std::fmt::Write;
        let _ = write!(repr, "{byte:02x}");
    }
    repr
}
