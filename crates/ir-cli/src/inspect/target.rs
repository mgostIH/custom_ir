//! Image identity and lifting assumptions shared by fixture loading and inspection.
use arch_common::Lifter;
use ir_report::dossier::RegNameFn;
use ir_core::ast::RegId;

#[derive(Clone, Copy)]
pub enum Target {
    Gba,
    X86,
    Win64,
}

impl Target {
    pub const fn identity(self) -> (&'static str, &'static str) {
        match self {
            Self::Gba => ("gba", "aapcs"),
            Self::X86 => ("x86", "sysv"),
            Self::Win64 => ("x86", "win64"),
        }
    }

    pub(crate) const fn abi(self) -> &'static arch_common::Abi<'static> {
        match self {
            Self::Gba => &arch_gba::AAPCS,
            Self::X86 => &arch_x86::SYSV,
            Self::Win64 => &arch_x86::WIN64,
        }
    }

    pub fn reg_names(self) -> &'static RegNameFn<'static> {
        match self {
            Self::Gba => &gba_register,
            Self::X86 | Self::Win64 => &x86_register,
        }
    }

    pub(crate) fn lifter(self) -> &'static dyn Lifter {
        match self {
            Self::Gba => &arch_gba::Gba,
            Self::X86 | Self::Win64 => &arch_x86::X86,
        }
    }

    pub fn register_width(self, id: RegId) -> Option<ir_core::ast::Width> {
        match self {
            Self::Gba => arch_gba::Gba.register(id),
            Self::X86 | Self::Win64 => arch_x86::X86.register(id),
        }.map(|register| register.width)
    }

    pub const fn fixture_origin(self) -> &'static str {
        match self {
            Self::Gba => "embedded ARMv4T fixture; manifest authorizes code windows and immutable data separately",
            Self::X86 | Self::Win64 => "embedded x86-64 fixture; assumes 48-bit canonical dynamic data memory spans and canonical dynamic near control targets; other host faults and static noncanonical guards retained",
        }
    }
}

fn gba_register(id: RegId) -> Option<&'static str> {
    arch_gba::Gba.register(id).map(|reg| reg.name)
}

fn x86_register(id: RegId) -> Option<&'static str> {
    arch_x86::X86.register(id).map(|reg| reg.name)
}

pub fn hex_digest(digest: [u8; 20]) -> String {
    let mut repr = String::with_capacity(40);
    for byte in digest {
        use std::fmt::Write;
        let _ = write!(repr, "{byte:02x}");
    }
    repr
}
