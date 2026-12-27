//! Thin CLI adapter re-exporting guest concolic host helpers from `ir_sdk::concolic`.

pub(crate) use ir_sdk::concolic::{MAX_SYM_RAM_REGION, MAX_SYM_RAM_TOTAL};
pub(super) use ir_sdk::concolic::SymRamSpec;
#[cfg(test)]
pub(super) use ir_sdk::concolic::{GuestLayout, MemRegion, validate_memory_inputs};

#[cfg(test)]
mod tests {
    use std::{
        collections::{BTreeMap, BTreeSet},
        sync::{Arc, atomic::AtomicU64},
    };

    use ir_core::ast::{Access, Bits, Endian, Width};
    use ir_eval::{Event, MachineEnv};
    use ir_sat::concolic::Inputs;

    use super::*;

    #[test]
    fn guest_host_spans_adjacent_writable_regions_and_rejects_nested_mem_overlap() {
        let err = validate_memory_inputs(
            &[SymRamSpec { start: 0x100, len: 2 }],
            &[(0x100, vec![1, 2]), (0x101, vec![3])],
        )
        .expect_err("expected overlapping --mem inside --sym-ram rejection");
        assert!(err.contains("overlapping --mem"), "unexpected error: {err}");

        let layout = GuestLayout {
            initial_regs: BTreeMap::new(),
            immutable: Arc::new(Vec::new()),
            writable_base: vec![
                MemRegion {
                    start: 0x2000,
                    bytes: vec![0x42],
                    writable: true,
                },
                MemRegion {
                    start: 0x2001,
                    bytes: vec![0xab],
                    writable: true,
                },
            ],
            ram_ranges: Vec::new(),
            sym_ram_addrs: Vec::new(),
            seed_memory: BTreeMap::new(),
            sign_extended_pointers: false,
            link_reg: None,
            pc_reg: None,
            assume_default_mxcsr: false,
            record_traps: false,
            x86_undefined_flags: false,
            undefined_flags_reads: Arc::new(AtomicU64::new(0)),
            sym_regs: BTreeSet::new(),
            sym_reg_widths: BTreeMap::new(),
        };
        let mut host = layout.spawn(&Inputs::default()).expect("spawn host");
        let access = Access {
            width: Width::B16,
            endian: Endian::Little,
            align: 1,
        };
        let got = host
            .event(Event::ReadMem(0x2000, access))
            .expect("spanning read")
            .expect("value");
        assert_eq!(got, Bits::from_u64(Width::B16, 0xab42));
        host.event(Event::WriteMem(0x2000, access, &Bits::from_u64(Width::B16, 0xcdef)))
            .expect("spanning write");
        assert_eq!(
            host.event(Event::ReadMem(0x2000, access))
                .expect("readback")
                .expect("value"),
            Bits::from_u64(Width::B16, 0xcdef)
        );
        // Partial unmapped spanning write must fail without mutating byte 0x2001.
        assert!(
            host.event(Event::WriteMem(0x2001, access, &Bits::from_u64(Width::B16, 0x1234)))
                .is_err()
        );
        assert_eq!(
            host.event(Event::ReadMem(
                0x2001,
                Access {
                    width: Width::B8,
                    endian: Endian::Little,
                    align: 1,
                },
            ))
            .expect("byte 0x2001")
            .expect("value"),
            Bits::from_u64(Width::B8, 0xcd)
        );
    }
}
