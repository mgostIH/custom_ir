//! Thin CLI adapter re-exporting multi-function concolic lifting from `ir_sdk::concolic`.

#[cfg(test)]
pub(super) use ir_sdk::concolic::{LiftedProgram, lift_program};

#[cfg(test)]
mod tests {
    use std::{
        collections::{BTreeMap, BTreeSet},
        sync::{Arc, atomic::AtomicU64},
    };

    use ir_core::{
        ast::ContextId,
        provenance::{Address, Provenance},
    };
    use ir_eval::sandbox::ResolvedFunction;

    use super::*;
    use crate::concolic::host::{GuestLayout, MemRegion};
    use crate::eval::Guest;

    fn synthetic_call_nop_elf() -> Vec<u8> {
        let mut buf = vec![0u8; 0x1020];
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2;
        buf[5] = 1;
        buf[6] = 1;
        buf[16..18].copy_from_slice(&2u16.to_le_bytes());
        buf[18..20].copy_from_slice(&62u16.to_le_bytes());
        buf[20..24].copy_from_slice(&1u32.to_le_bytes());
        buf[24..32].copy_from_slice(&0x401000u64.to_le_bytes());
        buf[32..40].copy_from_slice(&64u64.to_le_bytes());
        buf[52..54].copy_from_slice(&64u16.to_le_bytes());
        buf[54..56].copy_from_slice(&56u16.to_le_bytes());
        buf[56..58].copy_from_slice(&1u16.to_le_bytes());
        let ph = 64;
        buf[ph..ph + 4].copy_from_slice(&1u32.to_le_bytes());
        buf[ph + 4..ph + 8].copy_from_slice(&5u32.to_le_bytes());
        buf[ph + 8..ph + 16].copy_from_slice(&0u64.to_le_bytes());
        buf[ph + 16..ph + 24].copy_from_slice(&0x400000u64.to_le_bytes());
        buf[ph + 24..ph + 32].copy_from_slice(&0x400000u64.to_le_bytes());
        buf[ph + 32..ph + 40].copy_from_slice(&0x1020u64.to_le_bytes());
        buf[ph + 40..ph + 48].copy_from_slice(&0x1020u64.to_le_bytes());
        buf[ph + 48..ph + 56].copy_from_slice(&0x1000u64.to_le_bytes());
        let code = [
            0xe8, 0x0b, 0x00, 0x00, 0x00,
            0x90,
            0xb8, 0x01, 0x00, 0x00, 0x00,
            0xc3,
        ];
        buf[0x1000..0x1000 + code.len()].copy_from_slice(&code);
        buf[0x1010] = 0xc3;
        buf
    }

    #[test]
    fn lift_program_records_architectural_return_pc_at_nop_after_call() {
        let path = std::env::temp_dir().join(format!(
            "custom_ir_call_nop_{}_{}.elf",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .expect("clock")
                .as_nanos()
        ));
        std::fs::write(&path, synthetic_call_nop_elf()).expect("write synthetic elf");
        let mut opts = crate::concolic::ImageOptions::default();
        let args = vec![path.to_str().expect("utf8 path").to_owned()];
        let mut it = args.into_iter().peekable();
        assert!(opts.take("--elf", &mut it).expect("take --elf"));
        let image = opts.load().expect("load").expect("some image");
        let guest = Guest::new(&image, None).expect("guest");
        let entry = Address {
            context: ContextId(0),
            pc: 0x401000,
        };
        let program = lift_program(&image, guest.inner(), entry, 1).expect("lift_program");
        let _ = std::fs::remove_file(&path);
        assert_eq!(program.call_returns.len(), 1, "{:?}", program.call_returns);
        let &resume = program.call_returns.values().next().expect("resume");
        assert_eq!(resume.pc, 0x401005, "call must resume at nop (0x401005), not mov");

        let layout = GuestLayout {
            initial_regs: BTreeMap::new(),
            immutable: Arc::new(Vec::new()),
            writable_base: vec![MemRegion {
                start: 0x401004,
                bytes: vec![0; 4],
                writable: true,
            }],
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
        let err = program
            .check_writable_code_overlap(&layout)
            .expect_err("expected writable code overlap rejection");
        assert!(err.contains("overlaps executable code"), "unexpected error: {err}");

        let mut prov_empty: LiftedProgram = program;
        prov_empty.root = ResolvedFunction {
            function: prov_empty.root.function,
            provenance: Arc::new(Provenance::new()),
        };
        prov_empty.callee_provenance.clear();
        prov_empty.decoded_windows = vec![(0x500000, 8)];
        let window_layout = GuestLayout {
            writable_base: vec![MemRegion {
                start: 0x500004,
                bytes: vec![0; 4],
                writable: true,
            }],
            ..layout
        };
        let err = prov_empty
            .check_writable_code_overlap(&window_layout)
            .expect_err("expected pre-link decoded window overlap rejection");
        assert!(err.contains("0x500004"), "unexpected error: {err}");
    }

    #[test]
    fn failed_optional_callee_lift_does_not_commit_decoded_windows() {
        let mut buf = synthetic_call_nop_elf();
        let new_size = 0x2200usize;
        buf.resize(new_size, 0x90);
        let ph = 64;
        buf[ph + 32..ph + 40].copy_from_slice(&(new_size as u64).to_le_bytes());
        buf[ph + 40..ph + 48].copy_from_slice(&(new_size as u64).to_le_bytes());
        buf[0x1010] = 0x90;
        let path = std::env::temp_dir().join(format!(
            "custom_ir_failed_callee_{}_{}.elf",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .expect("clock")
                .as_nanos()
        ));
        std::fs::write(&path, buf).expect("write synthetic elf");
        let mut opts = crate::concolic::ImageOptions::default();
        let args = vec![path.to_str().expect("utf8 path").to_owned()];
        let mut it = args.into_iter().peekable();
        assert!(opts.take("--elf", &mut it).expect("take --elf"));
        let image = opts.load().expect("load").expect("some image");
        let guest = Guest::new(&image, None).expect("guest");
        let entry = Address {
            context: ContextId(0),
            pc: 0x401000,
        };
        let program = lift_program(&image, guest.inner(), entry, 1).expect("lift_program");
        let _ = std::fs::remove_file(&path);
        assert!(program.callees.is_empty(), "callee lift should have failed");
        assert!(
            program.decoded_windows.iter().all(|&(pc, _)| pc < 0x401010),
            "failed optional callee leaked decoded windows: {:?}",
            program.decoded_windows
        );
    }
}
