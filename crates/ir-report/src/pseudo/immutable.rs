//! A constant read value is not a license to discard a memory event. In
//! particular neither a `Normal` register policy nor immutable bytes alone
//! say anything about callbacks, address translation, or faults.
use super::{plan::PseudoPlan, schedule::ImmutableRead};
use crate::dossier::ReadonlyContract;
use ir_core::{
    MemoryContract,
    ast::{Access, Endian, Operand, Width},
    observation::{Addressing, CommitPoint, HostBus, IoPolicy, ObservationContract, ReadPolicy},
};
use ir_index::{BootMemory, ImagePlacement};

pub(super) fn ordinary(policy: &ObservationContract, assumed: bool) -> bool {
    policy.memory() == MemoryContract::Normal
        && policy.reads() == ReadPolicy::Total
        && policy.addressing() == Addressing::Flat
        && policy.io() == IoPolicy::Ordinary
        && policy.commits() == CommitPoint::Exit
        && policy.layout().is_none()
        && (policy.host_bus() == HostBus::PlainRam || assumed)
}

impl PseudoPlan<'_> {
    pub(super) fn immutable_read(
        &self,
        address: &Operand,
        access: Access,
    ) -> Option<ImmutableRead> {
        let input = self.input;
        let image = input.image;
        if self.opts.strict
            || self.image.is_empty()
            || input.memory != MemoryContract::Normal
            || self.values.width(address) != input.abi.pointer_width
            || !matches!(
                access.width,
                Width::B8 | Width::B16 | Width::B32 | Width::B64
            )
        {
            return None;
        }
        let pc = self.values.small(address)?;
        let bytes = u64::from(access.width.bits() / 8);
        let end = pc.checked_add(bytes)?;
        if input.abi.pointer_width.bits() < 64 && end > 1u64 << input.abi.pointer_width.bits() {
            return None;
        }
        let owner = input.functions.owner(&self.entry)?;
        if owner.address() != self.entry
            || !std::ptr::eq(owner.function(), self.body)
            || !input
                .provenance
                .owner(&self.entry)
                .is_some_and(|p| std::sync::Arc::ptr_eq(p, owner))
            || !ordinary(
                owner.observation(),
                self.opts.assume_unobserved_immutable_reads,
            )
        {
            return None;
        }
        let assumed = owner.observation().host_bus() != HostBus::PlainRam;
        if assumed && image.digest.is_none_or(str::is_empty) {
            return None;
        }
        // LoadBound is the static-dispatch view; e.g. a PE eager IAT
        // word may be a synthetic target, not a byte seen at runtime.
        // Observer exclusion never upgrades that view to numeric evidence.
        match image.readonly_contract {
            ReadonlyContract::Eval {
                initial_data: false,
                ..
            } => {}
            ReadonlyContract::Supplied if !assumed => {}
            ReadonlyContract::LoadBound
            | ReadonlyContract::Supplied
            | ReadonlyContract::Eval { .. } => return None,
        }
        match image.placement {
            ImagePlacement::MappedBoot {
                memory: BootMemory::Mutable,
                ..
            } => return None,
            ImagePlacement::Cartridge {
                load_base: 0x0800_0000,
            } if input.isa == "gba" => {
                // Exclude the header/GPIO, aliases, backup bus and EEPROM.
                if pc < 0x0800_0100
                    || end > 0x09ff_ff00
                    || access.endian != Endian::Little
                    || bytes > 4
                    || !(access.align == 1 || u64::from(access.align) == bytes)
                {
                    return None;
                }
            }
            ImagePlacement::Pe32Plus { .. } | ImagePlacement::Elf64 { .. }
                if input.isa == "x86" && access.endian == Endian::Little => {}
            ImagePlacement::MappedBoot { .. } | ImagePlacement::Unmapped if !assumed => {}
            ImagePlacement::Pe32Plus { .. }
            | ImagePlacement::Elf64 { .. }
            | ImagePlacement::MappedBoot { .. }
            | ImagePlacement::Unmapped
            | ImagePlacement::Cartridge { .. } => return None,
        }
        let mapping = image.mappings.iter().find(|m| {
            m.guest.context == self.entry.context
                && m.guest.pc <= pc
                && m.guest
                    .pc
                    .checked_add(m.len)
                    .is_some_and(|limit| end <= limit)
        })?;
        if let ImagePlacement::Cartridge { load_base } = image.placement
            && load_base.checked_add(mapping.file_offset) != Some(mapping.guest.pc)
        {
            return None;
        }
        // read() checks natural and explicit alignment and a single immutable
        // span before interpreting *all* bytes with the L1 access endian.
        let word = self.image.read(pc, access)?;
        Some(ImmutableRead {
            address: pc,
            word,
            mapped_start: mapping.guest.pc,
            mapped_length: mapping.len,
            assumed,
        })
    }
}
