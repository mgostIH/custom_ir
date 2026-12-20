use ir_image::n64 as image;

use arch_common::registers::mips::{MIPS, MIPS_FR1};
use image::{ByteOrder, Image};
use ir_core::provenance::Address;

const HEADER_PC: u32 = 0x8000_4200;
const ENTRY: u64 = 0xffff_ffff_8000_4200;
const BOOT: usize = 0x1000;
const BOOT_LIMIT: usize = 0x101000;
const JAL: u32 = 0x0c00_1084; // jal 0x80004210
const ADDIU: u32 = 0x2402_1234; // addiu $v0, $zero, 0x1234

fn addr(pc: u64) -> Address {
    Address { pc, context: MIPS }
}

fn word(bytes: &mut [u8], offset: usize, value: u32) {
    bytes[offset..offset + 4].copy_from_slice(&value.to_be_bytes());
}

fn rom(entry: u32, length: usize) -> Vec<u8> {
    let mut bytes = vec![0; length];
    word(&mut bytes, 0, 0x8037_1240);
    word(&mut bytes, 8, entry);
    word(&mut bytes, 0x10, 0x8765_abcd);
    word(&mut bytes, 0x14, 0xfedc_1234);
    bytes[0x20..0x34].copy_from_slice(b"SYNTHETIC ROM    \0 \0");
    bytes[0x3b..0x3f].copy_from_slice(b"NXYP");
    bytes
}

fn reorder(mut bytes: Vec<u8>, order: ByteOrder) -> Vec<u8> {
    match order {
        ByteOrder::Z64 => {}
        ByteOrder::V64 => {
            for [a, b, c, d] in bytes.as_chunks_mut::<4>().0 {
                (*a, *b, *c, *d) = (*b, *a, *d, *c);
            }
        }
        ByteOrder::N64 => {
            for [a, b, c, d] in bytes.as_chunks_mut::<4>().0 {
                (*a, *b, *c, *d) = (*d, *c, *b, *a);
            }
        }
    }
    bytes
}

#[test]
fn all_orders_agree_on_hash_header_mapping_and_decode() -> Result<(), String> {
    let mut bytes = rom(HEADER_PC, BOOT + 12);
    word(&mut bytes, BOOT, JAL);
    word(&mut bytes, BOOT + 4, ADDIU);
    word(&mut bytes, BOOT + 8, ADDIU);
    let orders = [
        (ByteOrder::Z64, "z64"),
        (ByteOrder::V64, "v64"),
        (ByteOrder::N64, "n64"),
    ];
    let mut hashes = [[0; 20]; 3];
    for ((order, label), hash) in orders.into_iter().zip(&mut hashes) {
        let image = Image::parse(reorder(bytes.clone(), order))?;
        assert_eq!(image.order, order);
        assert_eq!(image.order.to_string(), label);
        assert_eq!(image.title, "SYNTHETIC ROM");
        assert_eq!(image.code, "XY");
        assert_eq!(image.media, b'N');
        assert_eq!(image.region, b'P');
        assert_eq!(image.crc1, 0x8765_abcd);
        assert_eq!(image.crc2, 0xfedc_1234);
        assert_eq!(image.entry, addr(ENTRY));
        assert_eq!(image.kernel_range(), ENTRY..ENTRY + 12);
        *hash = image.sha1;

        let bundle = image.decode(image.entry, None)?.ok_or("missing entry bundle")?;
        assert_eq!(bundle.len, 8);
        let call = bundle.exits.direct_call().ok_or("missing direct call")?;
        assert_eq!(call.target, addr(ENTRY + 0x10));
        assert_eq!(call.resume, addr(ENTRY + 8));
        let clipped = image.decode(image.entry, Some(ENTRY + 4)).expect_err("project excludes delay slot");
        assert!(clipped.contains("delay slot"), "{clipped}");
        for (pc, raw) in [(ENTRY, JAL), (ENTRY + 4, ADDIU)] {
            assert!(
                bundle
                    .provenance
                    .values()
                    .flat_map(|bundle| bundle.iter())
                    .any(|source| source.address == addr(pc) && *source.bytes == raw.to_be_bytes())
            );
        }

        // Selecting a different entry decodes at its existing address; the map stays put.
        let selected = image.decode(addr(ENTRY + 8), None)?.ok_or("missing final word")?;
        assert_eq!(selected.len, 4);
        assert!(selected.exits.call_site().is_none());
        assert_eq!(image.kernel_range(), ENTRY..ENTRY + 12);
        for pc in [
            ENTRY - 4,
            ENTRY + 12,
            u64::from(HEADER_PC),
            ENTRY + 0x2000_0000,
        ] {
            assert!(
                image.decode(addr(pc), None)?.is_none(),
                "aliased or unmapped {pc:#x}"
            );
        }
        assert!(
            image
                .decode(Address {
                    pc: ENTRY,
                    context: MIPS_FR1
                }, None)?
                .is_none()
        );
        assert!(image.decode(addr(ENTRY + 1), None).is_err());
    }
    assert_eq!(hashes, [hashes[0]; 3]);
    Ok(())
}

#[test]
fn boot_limit_cannot_supply_a_delay_slot_from_the_unmapped_tail() -> Result<(), String> {
    let mut bytes = rom(HEADER_PC, BOOT_LIMIT + 4);
    word(&mut bytes, BOOT_LIMIT - 8, ADDIU);
    word(&mut bytes, BOOT_LIMIT - 4, JAL);
    word(&mut bytes, BOOT_LIMIT, ADDIU);
    let prefix = Image::parse(bytes[..BOOT_LIMIT].to_vec())?;
    let image = Image::parse(bytes)?;
    let end = ENTRY + (BOOT_LIMIT - BOOT) as u64;
    assert_eq!(image.kernel_range(), ENTRY..end);
    assert_eq!(image.kernel_range(), prefix.kernel_range());
    assert_ne!(image.sha1, prefix.sha1, "hash must cover the entire image");
    assert!(image.decode(addr(end), None)?.is_none());
    assert_eq!(image.decode(addr(end - 8), None)?.ok_or("missing scalar")?.len, 4);
    let error = image
        .decode(addr(end - 4), None)
        .expect_err("unmapped delay slot");
    assert!(error.contains("delay slot"), "{error}");
    Ok(())
}

fn rejects(bytes: Vec<u8>, message: &str) {
    let error = Image::parse(bytes).err();
    assert!(
        error.as_deref().is_some_and(|e| e.contains(message)),
        "{error:?}"
    );
}

#[test]
fn rejects_malformed_headers_lengths_and_entry_addresses() {
    rejects(Vec::new(), "truncated");
    rejects(rom(HEADER_PC, 0x3f), "truncated");
    rejects(vec![0; BOOT + 4], "magic");
    rejects(rom(HEADER_PC, BOOT), "no complete instruction");
    for order in [ByteOrder::Z64, ByteOrder::V64, ByteOrder::N64] {
        let bytes = reorder(rom(HEADER_PC, BOOT + 8), order);
        for tail in 1..4 {
            rejects(bytes[..bytes.len() - tail].to_vec(), "multiple of four");
        }
    }
    rejects(rom(HEADER_PC + 2, BOOT + 4), "misaligned");
    rejects(rom(0xffff_fffc, BOOT + 4), "overflows");
    rejects(rom(0x7fff_fffc, BOOT + 8), "leaves sign-extended");
}

#[test]
fn ranges_near_address_limits_stay_exact() -> Result<(), String> {
    for (header, pc) in [(0x7fff_fffc, 0x7fff_fffc), (0xffff_fff8, u64::MAX - 7)] {
        let image = Image::parse(rom(header, BOOT + 4))?;
        assert_eq!(image.kernel_range(), pc..pc + 4);
        assert_eq!(image.decode(addr(pc), None)?.ok_or("missing final word")?.len, 4);
        assert!(image.decode(addr(pc + 4), None)?.is_none());
    }
    Ok(())
}

#[test]
fn check_cannot_project_away_the_alignment_precondition() -> Result<(), Box<dyn std::error::Error>> {
    let mut image = rom(HEADER_PC, BOOT + 16);
    word(&mut image, BOOT, 0x8c03_0001); // lw $v1,1($zero), result unused
    word(&mut image, BOOT+4, ADDIU);
    word(&mut image, BOOT+8, 0x03e0_0008); // jr $ra; nop
    let path = std::env::temp_dir().join(format!("n64-unused-load-{}.z64",std::process::id()));
    std::fs::write(&path,&image)?;
    let result = std::process::Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(["check","--n64",path.to_str().ok_or("non-UTF8 ROM path")?,
        "--entry","80004200","--assume-aligned-loads","--bounds","bb0:$v0","--format","json"]).output()?;
    std::fs::remove_file(path)?;
    assert_eq!(result.status.code(),Some(2));
    let report: serde_json::Value = serde_json::from_slice(&result.stdout)?;
    assert!(report["error"].as_str().is_some_and(|s| s.contains("load alignment")), "{report}");
    assert_eq!(report["verdict"],"error"); assert_eq!(report["format"],"custom-ir-check-v3");
    Ok(())
}

#[test]
fn inspect_n64_backward_return_includes_delay_slot_result_write() -> Result<(), Box<dyn std::error::Error>> {
    let mut image = rom(HEADER_PC, BOOT + 8);
    word(&mut image, BOOT, 0x03e0_0008); // jr $ra
    word(&mut image, BOOT + 4, ADDIU); // delay slot writes $v0
    let path = std::env::temp_dir().join(format!("n64-slice-{}.z64", std::process::id()));
    std::fs::write(&path, &image)?;
    let result = std::process::Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(["inspect", "--n64",
        path.to_str().ok_or("non-UTF8 ROM path")?, "--slice-to", "return", "--format", "json"]).output()?;
    let specialized = std::process::Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(["inspect", "--n64",
        path.to_str().ok_or("non-UTF8 ROM path")?, "--specialize", "$a0=1", "--format", "ir-json"]).output()?;
    std::fs::remove_file(path)?;
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let report: serde_json::Value = serde_json::from_slice(&result.stdout)?;
    let sites = report["retained_sites"].as_array().ok_or("missing sites")?;
    assert!(sites.iter().any(|row| row["text"] == "write_reg[$v0, bv64] 0x0000000000001234:bv64"), "{report}");
    assert_eq!(report["entry"]["pc"], format!("{ENTRY:#x}"));
    assert!(specialized.status.success(), "{}", String::from_utf8_lossy(&specialized.stderr));
    let result: serde_json::Value = serde_json::from_slice(&specialized.stdout)?;
    assert_eq!(result["contracts"]["memory"], "PreciseFaults");
    assert_eq!((&result["module"], &result["isa"], &result["abi"]),
        (&serde_json::json!("n64"), &serde_json::json!("mips"), &serde_json::json!("o32")));
    Ok(())
}

#[test]
fn closed_boot_payload_specializes_big_endian_load_and_replays() -> Result<(), Box<dyn std::error::Error>> {
    let mut image = rom(HEADER_PC, BOOT + 36);
    // Save ra in t0, load the word in the call delay slot, then return
    // via t0. The leaf increments v0 before resuming at the caller's jr.
    for (i, code) in [0x03e0_4021, JAL + 1, 0x8c82_0000, 0x0100_0008, 0,
        0x2442_0001, 0x03e0_0008, 0, 0x1234_5678].into_iter().enumerate()
    {
        word(&mut image, BOOT + i * 4, code);
    }
    let path = std::env::temp_dir().join(format!("n64-closed-{}.z64", std::process::id()));
    let ir = path.with_extension("ir");
    std::fs::write(&path, image)?;
    let file = path.to_str().ok_or("ROM path")?;
    let run = |args: &[&str]| std::process::Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(args).output();
    let result = run(&["n64","--n64",file,"--immutable-boot-payload","--closed-image",
        "--specialize","$a0=0xffffffff80004220","--format","ir"])?;
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    assert!(String::from_utf8_lossy(&result.stdout).contains("pruned_reads=1"));
    std::fs::write(&ir, result.stdout)?;
    let args = ["eval","--n64",file,"--entry","0x80004200","--reg","a0=0xffffffff80004220","--include-initial-data","--format","json"];
    let native = run(&args)?;
    let replay = run(&[&args[..], &["--ir",ir.to_str().ok_or("IR path")?]].concat())?;
    std::fs::remove_file(ir)?;
    std::fs::remove_file(path)?;
    assert!(replay.status.success(), "{}", String::from_utf8_lossy(&replay.stderr));
    let native: serde_json::Value = serde_json::from_slice(&native.stdout)?;
    let replay: serde_json::Value = serde_json::from_slice(&replay.stdout)?;
    assert_eq!(native["verdict"]["kind"], "Returned", "{native}");
    assert_eq!(native["final_regs"]["$v0"], "0x12345679");
    assert_eq!(replay["verdict"], native["verdict"]);
    assert_eq!(replay["final_regs"], native["final_regs"]);
    Ok(())
}

#[test]
fn word_abi_opaque_identity_and_delayed_tail_replay() -> Result<(), Box<dyn std::error::Error>> {
    let path = std::env::temp_dir().join(format!("n64-tail-{}.z64", std::process::id()));
    let ir = path.with_extension("ir");
    let mut image = rom(HEADER_PC, BOOT + 28);
    // daddu t0,s0,zero; jr ra; nop
    word(&mut image, BOOT, 0x0200_402d);
    word(&mut image, BOOT + 4, 0x03e0_0008);
    std::fs::write(&path, &image)?;
    let file = path.to_str().ok_or("ROM path")?;
    let run = |args: &[&str]| std::process::Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(args).output();
    let residual = run(&["n64","--n64",file,"--specialize","--closed-image","--format","ir"])?;
    assert!(residual.status.success(), "{}", String::from_utf8_lossy(&residual.stderr));
    std::fs::write(&ir, residual.stdout)?;
    let args = ["eval","--n64",file,"--entry","0x80004200","--format","json"];
    let replay = [&args[..],&["--ir",ir.to_str().ok_or("IR path")?]].concat();
    let native: serde_json::Value = serde_json::from_slice(&run(&args)?.stdout)?;
    let output: serde_json::Value = serde_json::from_slice(&run(&replay)?.stdout)?;
    assert_eq!(native["verdict"]["kind"], "UnmodeledEvent");
    assert_eq!(output["verdict"], native["verdict"]);
    assert_eq!(output["final_regs"], native["final_regs"]);
    // j 0x80004210; addiu v0,zero,0x1234; ...; jr ra; nop
    word(&mut image, BOOT, 0x0800_1084);
    word(&mut image, BOOT + 4, ADDIU);
    word(&mut image, BOOT + 16, 0x03e0_0008);
    std::fs::write(&path, &image)?;
    let body = "// call-site bb0 0xffffffff80004200/ctx0
        fn @tail() -> () { entry:
        write_reg[2, bv64] 0x1234:bv64
        call 0:bv32, 0xffffffff80004210:bv64, next
        next: ret }";
    std::fs::write(&ir, body)?;
    let output: serde_json::Value = serde_json::from_slice(&run(&replay)?.stdout)?;
    assert_eq!(output["verdict"]["kind"], "Returned", "{output}");
    assert_eq!(output["final_regs"]["$v0"], "0x1234");
    std::fs::write(&ir, body.replace("80004210","80004214"))?;
    assert!(!run(&replay)?.status.success());
    // The slot's alignment check owns block zero, not the transfer.
    word(&mut image, BOOT + 4, 0x8c82_0000); // lw v0,0(a0)
    std::fs::write(&path, &image)?;
    let load = body.replace("write_reg[2, bv64] 0x1234:bv64", "%addr: bv64 = read_reg[4, bv64]
        %word: bv32 = read_mem[bv32, be, align=4] %addr
        %v: bv64 = sext[bv64] %word
        write_reg[2, bv64] %v");
    std::fs::write(&ir, load)?;
    let data = ["--buf-hex", "a0=00005678"];
    let native: serde_json::Value = serde_json::from_slice(&run(&[&args[..], &data].concat())?.stdout)?;
    let output: serde_json::Value = serde_json::from_slice(&run(&[&replay[..], &data].concat())?.stdout)?;
    assert_eq!(native["verdict"]["kind"], "Returned");
    assert_eq!(native["final_regs"]["$v0"], "0x5678");
    assert_eq!(output["verdict"], native["verdict"]);
    assert_eq!(output["final_regs"]["$v0"], native["final_regs"]["$v0"]);
    word(&mut image, BOOT, 0x0000_0008); // jr $zero cannot target 0x80004210
    word(&mut image, BOOT + 4, 0);
    std::fs::write(&path, image)?;
    let invalid = run(&replay)?;
    assert!(!invalid.status.success() && String::from_utf8_lossy(&invalid.stderr).contains("matching tail jump"));
    std::fs::remove_file(ir)?;
    std::fs::remove_file(path)?;
    Ok(())
}

#[test]
fn replay_accepts_only_the_live_exit_of_a_constant_delayed_branch() -> Result<(), Box<dyn std::error::Error>> {
    let path = std::env::temp_dir().join(format!("n64-branch-{}.z64", std::process::id()));
    let ir = path.with_extension("ir");
    let mut image = rom(HEADER_PC, BOOT + 24);
    // Both destinations are valid functions. Only the predicate rules one out.
    for offset in [8, 16] {
        word(&mut image, BOOT + offset, 0x03e0_0008); // jr ra
        word(&mut image, BOOT + offset + 4, 0x2402_0000 | offset as u32); // addiu v0,zero,offset
    }
    let args = ["eval","--n64",path.to_str().ok_or("ROM path")?,"--entry","0x80004200",
        "--ir",ir.to_str().ok_or("IR path")?,"--format","json"];
    // bne / beq zero,zero,+3; nop
    for (branch, live, dead) in [(0x1400_0003, 8, 16), (0x1000_0003, 16, 8)] {
        word(&mut image, BOOT, branch);
        std::fs::write(&path, &image)?;
        let run = |offset: u64| {
            std::fs::write(&ir, format!("// call-site bb0 {ENTRY:#x}/ctx0
                fn @tail() -> () {{ entry: call 0:bv32, {:#x}:bv64, next
                next: ret }}", ENTRY + offset))?;
            std::process::Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(args).output()
        };
        let invalid = run(dead)?;
        assert!(!invalid.status.success() && String::from_utf8_lossy(&invalid.stderr).contains("matching tail jump"));
        let valid = run(live)?;
        assert!(valid.status.success(), "{}", String::from_utf8_lossy(&valid.stderr));
        let result: serde_json::Value = serde_json::from_slice(&valid.stdout)?;
        assert_eq!(result["verdict"]["kind"], "Returned", "{result}");
        assert_eq!(result["final_regs"]["$v0"], format!("{live:#x}"));
    }
    word(&mut image,BOOT,0x0410_0003); // bltzal zero,+3: taken exit infeasible
    word(&mut image,BOOT+4,0x2402_0001);
    std::fs::write(&path,&image)?;
    std::fs::write(&ir,format!("// call-site bb0 {ENTRY:#x}/ctx0\nfn @dead() -> () {{ entry: call 0:bv32, {:#x}:bv64, next\n next: ret }}", ENTRY+16))?;
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(args).output()?;
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("infeasible machine call"),"{out:?}");
    std::fs::remove_file(ir)?;
    std::fs::remove_file(path)?;
    Ok(())
}
