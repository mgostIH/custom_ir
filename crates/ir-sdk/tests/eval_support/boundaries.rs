use super::*;
use ir_sdk::index::{IndexBuildRequest, IndexOutput, Replay};
#[test]
fn elf_index_cannot_read_a_pointer_across_adjacent_sections()
-> Result<(), Box<dyn std::error::Error>> {
    let fixture = Fixture::new(false);
    let warm = fixture.dir.join("replayed.index");
    let mut image = fixture::image();
    // call [rip + 0xffa]; ret, with a pointer to a catalog function.
    image[0x1000..0x1007].copy_from_slice(&[0xff, 0x15, 0xfa, 0x0f, 0, 0, 0xc3]);
    let target = 0x401140u64;
    image[0x2000..0x2008].copy_from_slice(&target.to_le_bytes());
    for split in [false, true] {
        if split {
            // The very same PT_LOAD now consists of two adjacent SHF_ALLOC
            // sections, neither containing the full eight-byte pointer.
            image[60] = 8;
            image[0x34a0..0x34a8].copy_from_slice(&4u64.to_le_bytes());
            image.copy_within(0x3480..0x34c0, 0x35c0);
            for (field, n) in [(16, fixture::RODATA + 4), (24, 0x2004), (32, 0x7c), (48, 4)] {
                image[0x35c0 + field..0x35c8 + field].copy_from_slice(&n.to_le_bytes());
            }
        }
        fs::write(&fixture.elf, &image)?;
        for sat in [false, true] {
            let build = |path: &Path, reuse: bool| -> Result<Vec<u8>, Box<dyn std::error::Error>> {
                let p = Program::<Elf64>::open_elf(&fixture.elf)?;
                let mut request = IndexBuildRequest::new(&p);
                request.options.sat_indirect = sat;
                request.options.replay = if reuse {
                    Replay::From(fixture.index.clone())
                } else {
                    Replay::Record
                };
                request.options.jobs = if reuse { 12 } else { 1 };
                request.output = Some(IndexOutput::new(path));
                request.build()?;
                Ok(fs::read(path)?)
            };
            let bytes = build(&fixture.index, false)?;
            assert_eq!(build(&warm, true)?, bytes);
            let index = ir_index::Index::read(bytes.as_slice())?;
            let f = index
                .functions
                .iter()
                .find(|f| f.entry.1 == 0x401000)
                .expect("caller");
            let sites = f
                .joined()
                .indirect_sites
                .as_deref()
                .expect("transfer inventory");
            assert_eq!(
                f.joined().calls.iter().any(|e| e.target.1 == target),
                !split,
                "sat={sat}: {sites:?}"
            );
            if split {
                assert!(
                    sites
                        .iter()
                        .any(|s| s.kind == ir_index::SiteKind::ComputedCall
                            && s.completeness == ir_index::Completeness::Open
                            && s.targets.is_empty()),
                    "sat={sat}: {sites:?}"
                );
            }
        }
    }
    Ok(())
}
#[test]
fn trace_snapshot_uses_pie_runtime_base_and_rejects_conflicting_bases() {
    let fixture = Fixture::new(false);
    let trace = fixture.dir.join("snapshot.json");
    let mut image = fixture::image();
    image[16] = 3; // ET_DYN
    let runtime_base = 0x7f00_1234_0000u64;
    let write = |image: &[u8]| {
        let sha: String = arch_common::image_sha1(image)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        fs::write(&fixture.elf, image).expect("ELF");
        fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":runtime_base,"records":[{
            "kind":"snapshot","id":"entry","entry_rva":"0x401180","regs":{"rsp":"0x800008","rdi":"0x2a"},
            "memory":[{"addr":"0x800008","bytes_hex":"1000400000000000","writable":true}]
        }]}).to_string()).expect("write trace");
    };
    write(&image);
    let run = |p: &Program<Elf64>| case(p.image(), &[Trace(text(&trace)), Snapshot("entry")]);
    let placed = Program::<Elf64>::from_elf_bytes_at(
        image.clone(),
        ir_image::PlacementRequest::at(runtime_base),
    )
    .expect("placed");
    let result = run(&placed).expect("placed").into_record();
    assert_eq!(result["verdict"]["kind"], "Returned");
    assert_eq!(result["entry"], json!([0, runtime_base + 0x401180]));
    assert_eq!(result["final_regs"]["rax"], "0x2a");
    let wrong = Program::<Elf64>::from_elf_bytes_at(
        image.clone(),
        ir_image::PlacementRequest::at(0x700000000000),
    )
    .expect("conflicting base");
    assert!(run(&wrong).is_err());
    image[16] = 2;
    write(&image);
    let fixed = Program::<Elf64>::from_elf_bytes(image).expect("fixed");
    assert!(run(&fixed).is_err());
}
#[test]
fn trace_snapshot_rejects_wrong_digests_before_records_or_placement() {
    let fixture = Fixture::new(true);
    let trace = fixture.dir.join("snapshot.jsonl");
    let mut image = fixture::image();
    image[16] = 3; // ET_DYN
    let sha: String = arch_common::image_sha1(&image)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(&fixture.elf, image).expect("PIE fixture");
    let write = |digest: &str, record: &str| {
        let header = json!({"trace_version":1,"image_sha1":digest,"module_base":1});
        fs::write(&trace, format!("{header}\n{record}\n")).expect("write trace");
    };
    for record in [
        r#"{"kind":"snapshot","id":"entry","entry_rva":0,"regs":{},"memory":[]}"#,
        "not a record",
    ] {
        write(&"f".repeat(40), record);

        let program = Program::<Elf64>::open_elf(&fixture.elf).expect("ELF");
        let e = case(program.image(), &[Trace(text(&trace)), Snapshot("entry")])
            .err()
            .expect("mismatched digest");
        assert!(e.contains("image_sha1 mismatch"), "{e}");
    }
    write(&sha, "not a record");
    assert!(
        fixture
            .eval(&[Trace(text(&trace)), Snapshot("entry")])
            .is_err()
    );
}
#[test]
fn trace_snapshot_relocates_pe_image_data() {
    use pe_fixture::{CODE, ENTRY_RVA, IMAGE_BASE, PeBuilder, READ_ONLY};

    let fixture = Fixture::new(false);
    let exe = fixture.dir.join("snapshot.exe");
    let trace = fixture.dir.join("snapshot.json");
    let base = IMAGE_BASE + 0x10000;
    let mut pe = PeBuilder::new(false);
    pe.entry = ENTRY_RVA;
    pe.section(
        ".text",
        ENTRY_RVA,
        0x200,
        CODE,
        vec![0x48, 0x8b, 0x05, 0xf9, 0x1f, 0, 0, 0xc3],
    ); // mov rax,[rip+0x1ff9]; ret
    pe.section(
        ".const",
        0x3000,
        0x200,
        READ_ONLY,
        (IMAGE_BASE + 0x1234).to_le_bytes().to_vec(),
    );
    pe.dir64.push(0x3000);
    let bytes = pe.build();
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(&exe, bytes).expect("PE fixture");
    fs::write(
        &trace,
        json!({"trace_version":1,"image_sha1":sha,"module_base":base,"records":[{
            "kind":"snapshot","id":"entry","entry_rva":ENTRY_RVA,"regs":{"rsp":"0x800008"},
            "memory":[{"addr":"0x800008","bytes_hex":"1000400000000000","writable":true}]
        }]})
        .to_string(),
    )
    .expect("write trace");
    let p = Program::<ir_sdk::Pe64>::from_pe_bytes_at(
        fs::read(&exe).expect("PE"),
        ir_image::PlacementRequest::at(base),
    )
    .expect("placed");
    let result = case(p.image(), &[Trace(text(&trace)), Snapshot("entry")])
        .expect("snapshot")
        .into_record();
    assert_eq!(result["verdict"]["kind"], "Returned", "{result}");
    assert_eq!(result["entry"], json!([0, base + u64::from(ENTRY_RVA)]));
    assert_eq!(result["final_regs"]["rax"], format!("{:#x}", base + 0x1234));
}
#[test]
fn analyst_memory_rejects_n64_callee_windows_before_and_during_execution() {
    // A direct callee is admitted even when execution stops before the
    // call; a computed target first becomes known at runtime.
    for (call, stop) in [(0x0c00_1084u32, true), (0x0080_f809, false)] {
        let mut bytes = vec![0; 0x1018];
        for (offset, word) in [
            (0, 0x8037_1240u32),
            (8, 0x8000_4200),
            (0x1000, call),
            (0x1008, 0x03e0_0008),
            (0x1010, 0x03e0_0008),
        ] {
            bytes[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
        }
        let p = Program::<ir_sdk::N64>::from_n64_bytes(bytes).expect("N64");
        let mut inputs = vec![
            Entry("0x80004200"),
            Reg("a0=0xffffffff80004210"),
            Memory("0xffffffff80004216=aa"),
        ];
        if stop {
            inputs.push(Stop("0x80004200"));
        }
        let err = case(p.image(), &inputs).err().expect("overwrite of callee");
        assert!(
            err.contains("N64 executable code at 0xffffffff80004216"),
            "{err}"
        );
    }
}
#[test]
fn analyst_memory_separates_indexed_boot_code_from_adjacent_data() {
    let fixture = Fixture::new(false);

    let mut bytes = vec![0; 0x1018];
    for (offset, word) in [
        (0, 0x8037_1240u32),
        (8, 0x8000_4200),
        (0x1000, 0x03e0_0008),
        (0x1010, 0x03e0_0008),
    ] {
        bytes[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
    }
    let p = Program::<ir_sdk::N64>::from_n64_bytes(bytes).expect("N64");
    let mut index = IndexBuildRequest::new(&p);
    index.options.roots.push(
        p.fr0_function(0xffff_ffff_8000_4210)
            .expect("target")
            .address(),
    );
    index.output = Some(IndexOutput::new(&fixture.index));
    index.build().expect("index");
    for (region, data) in [
        ("0xffffffff8000420f=aa", true),
        ("0xffffffff80004210=aa", false),
    ] {
        let run = case(
            p.image(),
            &[
                Entry("0x80004200"),
                Index(text(&fixture.index)),
                Memory(region),
            ],
        );
        if data {
            assert_eq!(run.expect("data").record()["verdict"]["kind"], "Returned");
        } else {
            assert!(run.err().expect("code").contains("N64 executable code"));
        }
    }
}
#[test]
fn trace_snapshot_n64_uses_only_captured_mutable_boot_ram() {
    let fixture = Fixture::new(false);

    let trace = fixture.dir.join("snapshot.json");
    let mut bytes = vec![0; 0x1010];
    for (offset, word) in [
        (0, 0x8037_1240u32),
        (8, 0x8000_4200),
        (0x1000, 0x8c82_000c), // lw v0,12(a0)
        (0x1004, 0x03e0_0008),
        (0x100c, 17),
    ] {
        bytes[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
    }
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    let p = Program::<ir_sdk::N64>::from_n64_bytes(bytes).expect("N64");
    let run = || {
        case(p.image(), &[Trace(text(&trace)), Snapshot("entry")])
            .map(EvaluationRecord::into_record)
    };
    for (region, valid) in [
        ("0xffffffff8000420c=0000002a", true),
        ("0xffffffff80004207=00", false),
    ] {
        let r = case(
            p.image(),
            &[
                Entry("0x80004200"),
                Reg("a0=0xffffffff80004200"),
                Memory(region),
            ],
        );
        if valid {
            assert_eq!(r.expect("data").record()["final_regs"]["$v0"], "0x2a");
        } else {
            assert!(r.err().expect("code").contains("N64 executable code"));
        }
    }
    for (memory, kind) in [
        (json!([]), "UnmappedRead"),
        (
            json!([{
                "addr":"0xffffffff8000420c","bytes_hex":"0000002a","writable":true
            }]),
            "Returned",
        ),
    ] {
        fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
            "kind":"snapshot","id":"entry","entry_rva":"0xffffffff80004200","memory":memory,
            "regs":{"a0":"0xffffffff80004200","sp":"0xffffffff80006000","ra":"0xffffffff80005000"}
        }]}).to_string()).expect("trace");
        let result = run().expect("captured data");
        assert_eq!(result["verdict"]["kind"], kind, "{result}");
        if kind == "Returned" {
            assert_eq!(result["final_regs"]["$v0"], "0x2a", "{result}");
        } else {
            assert_eq!(
                result["verdict"]["address"],
                json!(0xffff_ffff_8000_420cu64)
            );
        }
    }
    // The placed entry and return link are captured machine bits too.
    for (entry, link) in [
        ("0x80004200", "0xffffffff80005000"),
        ("0xffffffff80004200", "0x80005000"),
    ] {
        fs::write(
            &trace,
            json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
                "kind":"snapshot","id":"entry","entry_rva":entry,"memory":[],
                "regs":{"a0":"0xffffffff80004200","sp":"0xffffffff80006000","ra":link}
            }]})
            .to_string(),
        )
        .expect("trace");
        assert!(
            run()
                .expect_err("noncanonical")
                .contains("non-canonical captured instruction")
        );
    }
    // Snapshot registers are machine state, not analyst coordinate literals.
    fs::write(
        &trace,
        json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
            "kind":"snapshot","id":"entry","entry_rva":"0xffffffff80004200","memory":[],
            "regs":{"a0":"0x80004200","sp":"0xffffffff80006000","ra":"0xffffffff80005000"}
        }]})
        .to_string(),
    )
    .expect("trace");
    let result = run().expect("register");
    assert_eq!(result["final_regs"]["$a0"], "0x80004200");
    assert_eq!(result["verdict"]["address"], 0x8000_420cu64, "{result}");
    for (insn, writable, valid) in [
        ("8c82000c", false, true),
        ("24020063", false, false),
        ("8c82000c", true, false),
    ] {
        fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
            "kind":"snapshot","id":"entry","entry_rva":"0xffffffff80004200",
            "memory":[{"addr":"0xffffffff80004200","bytes_hex":insn,"writable":writable},
                {"addr":"0xffffffff8000420c","bytes_hex":"0000002a","writable":true}],
            "regs":{"a0":"0xffffffff80004200","sp":"0xffffffff80006000","ra":"0xffffffff80005000"}
        }]}).to_string()).expect("trace");
        if valid {
            assert_eq!(run().expect("readonly code")["final_regs"]["$v0"], "0x2a");
        } else {
            assert!(
                run()
                    .expect_err("modified code")
                    .contains("overlaps N64 executable code")
            );
        }
    }
}
#[test]
fn analyst_memory_rejects_conflicts_and_reserved_domains() {
    let f = Fixture::new(false);
    for (mem, extra) in [
        ("0xfffffffffffffffe=aabb", None),
        ("0x400fff=0001", None),
        ("0x402000=ff", None),
        ("0x403000=ff", Some(Initial)),
        ("0x7fff00000000=ff", None),
        ("0x7ffefffffff0=ff", None),
        ("0x700000000003=ff", Some(Buf("rdi=4"))),
        ("0x9001=ab", Some(Memory("9000=0123"))),
        ("9000=ab", Some(Memory("0x9000=ab"))),
    ] {
        let mut inputs = vec![Entry("consume"), Memory(mem)];
        inputs.extend(extra);
        assert!(f.eval(&inputs).is_err(), "{mem}");
    }
    let mut too_many = vec![Entry("consume")];
    too_many.extend([Memory("1000=ff"); 257]);
    assert!(f.eval(&too_many).is_err());
}
#[test]
fn analyst_memory_respects_cartridge_pointer_width() {
    let f = Fixture::new(false);
    let path = f.dir.join("fixture.gba");
    let mut rom = vec![0; 0xc0];
    rom.extend([0x70, 0x47]); // bx lr
    fs::write(&path, rom).expect("fixture ROM");
    for (mapping, expected) in [
        ("0xffffffff=aabb", "pointer domain"),
        ("0x080000c0=70", "executable code"),
    ] {
        let p = cartridge(&path);
        let e = case(p.image(), &[Entry("0x080000c1"), Memory(mapping)])
            .err()
            .expect("mapped invalid memory");
        assert!(e.contains(expected), "{e}");
    }
}
#[test]
fn inspecting_thumb_sp_reports_opaque_spill_omissions_in_json_and_text() {
    let fixture = Fixture::new(false);
    let rom = fixture.dir.join("inspect-spill.gba");
    let mut image = vec![0; 0xc0];
    image.extend([0xb510u16, 0xbd10].into_iter().flat_map(u16::to_le_bytes)); // push {r4,lr}; pop {r4,pc}
    fs::write(&rom, image).expect("opaque ROM fixture");
    let run = case(
        cartridge(&rom).image(),
        &[Entry("0x080000c1"), Stop("0x080000c2"), Inspect("sp:8")],
    )
    .expect("spill")
    .into_record();
    assert_eq!(run["verdict"]["kind"], "StoppedAtPc", "{run}");
    let memory = &run["inspected_memory"][0];
    let address = memory["address"]
        .as_u64()
        .expect("concrete inspection address");
    assert_eq!(run["final_regs"]["sp"], format!("{address:#x}"));
    assert_eq!(
        *memory,
        json!({"register":"sp", "address":address, "requested_length":8,
        "length":0, "truncated":true, "stopped_at_uninitialized_byte":true,
        "preview":{"hex":"", "utf8":null, "utf16le":null}})
    );
}
#[test]
fn thumb_rom_load_and_paired_call_replay_from_the_first_halfword() {
    let fixture = Fixture::new(false);
    let rom = fixture.dir.join("paired.gba");
    let mut image = vec![0; 0x100];
    // push {r4,lr}; ldr r0,[r0]; bl +8; pop {r4,pc}; ...; adds r0,#1; bx lr
    image.extend(
        [
            0xb510u16, 0x6800, 0xf000, 0xf804, 0xbd10, 0, 0, 0, 0x3001, 0x4770, 0x5678, 0x1234,
        ]
        .into_iter()
        .flat_map(u16::to_le_bytes),
    );
    fs::write(&rom, image).expect("cartridge");
    let result = case(
        cartridge(&rom).image(),
        &[Entry("0x08000101"), Reg("r0=0x08000114")],
    )
    .expect("call")
    .into_record();
    assert_eq!(result["verdict"]["kind"], "Returned");
    assert_eq!(result["final_regs"]["r0"], "0x12345679");
}
#[test]
fn interworking_preserves_thumb_call_and_fault_addresses() -> Result<(), Box<dyn std::error::Error>>
{
    // ARM add r3,pc,#1; bx r3. Thumb bl +4; ldr r0,[r0]; bx lr; bx lr
    let mut image = vec![0; 0x100];
    image.extend(
        [0xe28f_3001u32, 0xe12f_ff13]
            .into_iter()
            .flat_map(u32::to_le_bytes),
    );
    image.extend(
        [0xf000u16, 0xf802, 0x6800, 0x4770, 0x4770]
            .into_iter()
            .flat_map(u16::to_le_bytes),
    );
    let p = Program::<ir_sdk::Gba>::from_gba_bytes(
        image,
        None,
        ir_image::AdmissionPolicy::AllowRawCartridge,
    )?;
    let native = case(p.image(), &[Entry("0x08000100"), Reg("r0=0x900000")])?.into_record();
    assert_eq!(native["verdict"]["pc"], json!([1, 0x0800010c]), "{native}");
    Ok(())
}
#[test]
fn partial_relro_is_available_statically_but_not_to_default_eval() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::eager_relro(30, 0, true); // DT_FLAGS without DF_BIND_NOW.
    for (displacement, immutable) in [(0xdc9u32, true), (0xdd1, false), (0xe21, false)] {
        // movzx eax, byte [rip+disp32]; ret: read RELATIVE, IRELATIVE or PT_DYNAMIC.
        bytes[0x12a0..0x12a8].copy_from_slice(&[0x0f, 0xb6, 0x05, 0, 0, 0, 0, 0xc3]);
        bytes[0x12a3..0x12a7].copy_from_slice(&displacement.to_le_bytes());
        fs::write(&fixture.elf, &bytes).expect("partial RELRO fixture");
        let image = ir_image::elf::Executable::load(&bytes, Some(0)).expect("ELF");
        let at = 0x4012a7 + u64::from(displacement);
        let spans = ir_image::LoadedExecutable::Elf(&image)
            .static_dispatch()
            .into_spans();
        let byte = spans
            .iter()
            .find_map(|&(base, bytes)| bytes.get(usize::try_from(at.checked_sub(base)?).ok()?));
        assert_eq!(byte.copied(), immutable.then_some(18));
    }
    let run = fixture.checked(&[
        Base("0"),
        Entry("decrypt"),
        Reg("rdi=0x402000"),
        Reg("rsi=6"),
        Reg("rdx=0x5a"),
        Buf("rcx=6"),
    ]);
    assert_eq!(run["verdict"]["kind"], "UnmappedRead", "{run}");
    assert!(
        run["verdict"]["detail"]
            .as_str()
            .is_some_and(|detail| detail.contains("include_initial_data")),
        "{run}"
    );
}

#[test]
fn interpreterless_eager_elf_does_not_promote_relro() {
    let fixture = Fixture::new(false);
    for (kind, soname) in [(2, false), (3, false), (3, true)] {
        let mut bytes = if soname {
            fixture::relro_with_external_function()
        } else {
            fixture::eager_relro(0x6fff_fffb, 1, false)
        };
        if soname {
            bytes[0x20c0..0x20c8].copy_from_slice(&14u64.to_le_bytes()); // DT_SONAME
            bytes[0x20c8..0x20d0].copy_from_slice(&1u64.to_le_bytes()); // points to the printable dynamic string
        }
        bytes[16] = kind;
        bytes[56] = 5;
        bytes[24..32].copy_from_slice(&0x401000u64.to_le_bytes());

        fs::write(&fixture.elf, &bytes).expect("noneager");
        let mut args = vec![Entry("read_frame"), Reg("rdi=0x402000")];
        if kind == 3 {
            args.push(Base("0"));
        }
        assert_eq!(fixture.checked(&args)["verdict"]["kind"], "UnmappedRead");
    }
}
