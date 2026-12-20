//! Analyst-supplied guest coordinates, never architectural values or recorded state.
use arch_common::{Abi, PointerDisplacement};
use ir_core::{ast::Width, provenance::Address};
use crate::{Header, overlay::PcSelector};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GuestDataAddr(u64);

impl GuestDataAddr {
    pub fn resolve(abi: &Abi<'_>, raw: u64) -> Result<Self, String> {
        let address = match (abi.pointer_width, abi.pointer_displacement) {
            (Width::B64, PointerDisplacement::SignExtended(Width::B32)) => {
                let extended = raw as i32 as i64 as u64;
                if raw > u64::from(u32::MAX) && raw != extended {
                    return Err(format!("non-canonical sign-extended guest address {raw:#x}"));
                }
                extended
            }
            (Width::B32, PointerDisplacement::Native) if u32::try_from(raw).is_ok() => raw,
            (Width::B64, PointerDisplacement::Native) if arch_common::registers::x86::canonical(raw) => raw,
            _ => return Err(format!("address {raw:#x} outside the guest pointer domain")),
        };
        Ok(Self(address))
    }

    pub fn get(self) -> u64 { self.0 }

    /// Check the *canonical* span; a short literal for the last byte must not
    /// turn a range crossing the sign-extension gap into two disjoint spans.
    pub fn span(abi: &Abi<'_>, raw: u64, bytes: u64) -> Result<Self, String> {
        let start = Self::resolve(abi, raw)?;
        let last = start.0.checked_add(bytes.saturating_sub(1)).ok_or("guest address range overflows")?;
        // The canonical halves of both sign-extended and x86-64 address
        // spaces differ in bit 63. Checking the endpoints alone is not enough.
        if start.0 >> 63 != last >> 63 || Self::resolve(abi, last)? != Self(last) {
            return Err("guest address range crosses the sign-extension gap".into());
        }
        Ok(start)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GuestCodePc(Address);

impl GuestCodePc {
    pub fn resolve(abi: &Abi<'_>, selector: PcSelector) -> Result<Self, String> {
        let mut pointer = selector.pc;
        if abi.name == arch_common::abi::AAPCS.name && let Some(ctx) = selector.context {
            if pointer & 1 != 0 { return Err(format!("conflicting instruction context at {selector}")); }
            if ctx == arch_common::registers::gba::THUMB.0 { pointer |= 1; }
        }
        let at = abi.code_pointer.decode(pointer).ok_or_else(|| format!("invalid or misaligned guest code pointer {selector}"))?;
        if selector.context.is_some_and(|ctx| ctx != at.context.0) {
            return Err(format!("invalid instruction context at {selector} for {}", abi.name));
        }
        Ok(Self(at))
    }

    pub fn address(self) -> Address { self.0 }
}

/// A provenance or symbol selector need not specify an ARM/Thumb mode.
/// Do not silently force ARM on an untagged address: the mapping or the
/// retained instruction can supply the mode (and can still be ambiguous).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GuestSite {
    code: GuestCodePc,
    qualified: bool,
}

impl GuestSite {
    pub fn resolve(abi: &Abi<'_>, mut selector: PcSelector) -> Result<Self, String> {
        let arm = abi.name == arch_common::abi::AAPCS.name;
        let qualified = selector.context.is_some() || arm && selector.pc & 1 != 0;
        if arm && !qualified && selector.pc & 2 != 0 { selector.context = Some(arch_common::registers::gba::THUMB.0); }
        Ok(Self { code: GuestCodePc::resolve(abi, selector)?, qualified })
    }

    pub fn code(self) -> GuestCodePc { self.code }

    pub fn selector(self) -> PcSelector {
        let at = self.code.address();
        PcSelector { pc: at.pc, context: self.qualified.then_some(at.context.0) }
    }

    pub fn matches(self, at: Address) -> bool {
        let s = self.selector();
        s.pc == at.pc && s.context.is_none_or(|ctx| ctx == at.context.0)
    }
}

#[test]
fn a_span_cannot_jump_over_the_noncanonical_interval() {
    for (abi, high) in [(&arch_common::abi::O32, 0xffff_ffff_8000_0000), (&arch_common::abi::SYSV, 0xffff_8000_0000_0000)] {
        assert_eq!(GuestDataAddr::span(abi, high, 1).expect("first high byte").get(), high);
        assert!(GuestDataAddr::span(abi, 0, high + 1).is_err());
    }
}

impl Header {
    pub fn guest_abi(&self) -> Option<&'static Abi<'static>> {
        crate::query::register_model(self).map(|(_, abi)| abi).or(match self.semantic_contract.isa.as_str() {
            "mips" => Some(&arch_common::abi::O32),
            "gba" | "arm" => Some(&arch_common::abi::AAPCS),
            "x86" => Some(&arch_common::abi::SYSV),
            _ => None,
        })
    }
}
