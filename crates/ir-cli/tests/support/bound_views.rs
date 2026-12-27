use super::*;
use ir_index::{Header, PublishedSummary, WorkspaceSession};
use ir_sdk::{ByteLen, Elf64, LiftDiscipline, Pe64, Program, X86Reg};
use std::{io::BufReader, process::Command};
fn binary() -> Command {
    Command::new(env!("CARGO_BIN_EXE_custom-ir"))
}

#[test]
fn comparison_matrix_covers_exact_different_and_inductive_results() {
    let dir = TempDir::new();
    let left = dir.join("a.ir");
    let right = dir.join("b.ir");
    let a = "fn @f(%x:bv8) -> bv8 { entry:\n %y:bv8 = and %x, 7:bv8\n ret %y\n}";
    let b = a.replace("7:bv8", "15:bv8");
    fs::write(&left, a).expect("left");
    for (rhs, flag, value, status, verdict) in [
        (a, "--observe", "events", 0, "Equivalent"),
        (&b, "--observe", "return", 1, "Divergent"),
        (&b, "--assert", "return:%y<=7", 1, "RightFailed"),
        (a, "--assert", "return:%y<=7", 0, "Agreement"),
        (a, "--bounds", "return:%y", 0, "Agreement"),
        (&b, "--bounds", "return:%y", 1, "DifferentBounds"),
        (a, "--assert", "return:%missing", 2, "Unknown"),
    ] {
        fs::write(&right, rhs).expect("right");
        for format in ["json", "text"] {
            let cli = binary()
                .args([
                    "compare",
                    "--left-ir",
                    path_text(&left),
                    "--right-ir",
                    path_text(&right),
                    flag,
                    value,
                    "--format",
                    format,
                ])
                .output()
                .expect("CLI");
            assert_eq!(cli.status.code(), Some(status), "{cli:?}");
            if format == "json" {
                let report: Value = serde_json::from_slice(&cli.stdout).expect("comparison");
                assert_eq!(report["verdict"], verdict, "{report}");
            }
        }
    }
    let rolled = "fn @rolled() -> bv32 {
entry:
  %x:bv32 = read_reg[1, bv32]
  jump header(0:bv32, %x)
header(%i:bv32, %v:bv32):
  %more:bv1 = ult %i, 8:bv32
  br_if %more, next, done
next:
  %new:bv32 = add %v, 3:bv32
  %j:bv32 = add %i, 1:bv32
  jump header(%j, %new)
done:
  ret %v
}";
    let flat = "fn @flat() -> bv32 {
entry:
  %x:bv32 = read_reg[1, bv32]
  %byte:bv32 = and %x, 255:bv32
  %y:bv32 = add %byte, 24:bv32
  ret %y
}";
    let compare = |a: &str, b: &str, opts: &[&str]| {
        fs::write(&left, a).expect("bound views fixture");
        fs::write(&right, b).expect("bound views fixture");
        let result = eval_elf::invoke(
            &[
                &[
                    "compare",
                    "--left-ir",
                    path_text(&left),
                    "--right-ir",
                    path_text(&right),
                    "--format",
                    "json",
                ],
                opts,
            ]
            .concat(),
        );
        serde_json::from_slice::<Value>(&result.stdout)
            .unwrap_or_else(|e| panic!("{e}: {result:?}"))
    };
    assert_eq!(
        compare(rolled, flat, &["--zero-extend", "reg1:8"])["verdict"],
        "Equivalent"
    );
    let vector = |width, lane| {
        format!(
            "fn @map(%x:bv{width}) -> bv{width} {{\nentry:\n  %v:bv{width} = lane_map[bv{lane}, xor] %x, 0:bv{width}\n  ret %v\n}}"
        )
    };
    assert_eq!(
        compare(
            &vector(1024, 4),
            "fn @id(%x:bv1024) -> bv1024 { entry: ret %x }",
            &[]
        )["verdict"],
        "Equivalent"
    );
    let scan = "fn @scan(%skip:bv1) -> bv8 {
entry:
  br_if %skip, exit(2:bv8), header(0:bv8)
header(%i:bv8):
  %more:bv1 = ult %i, 8:bv8
  br_if %more, next, exit(%i)
next:
  %new:bv8 = add %i, 1:bv8
  jump header(%new)
exit(%ret:bv8):
  ret %ret
}";
    let enc = compare(
        scan,
        &scan.replace("8:bv8", "9:bv8"),
        &["--bounds", "exit:%ret"],
    );
    assert_eq!(enc["verdict"], "DifferentOuterBounds");
    assert!(enc.to_string().contains("inductive_projection"));
}

#[test]
fn same_image_proof_comparison_is_equivalent() {
    let dir = TempDir::new();
    let elf_path = dir.join("cmp.elf");
    fs::write(&elf_path, eval_elf::image()).expect("ELF fixture");
    let elf = path_text(&elf_path);
    let cli_cmp = cli_output(&[
        "proof",
        "compare",
        "--left-elf",
        elf,
        "--left-symbol",
        "masked_result",
        "--right-elf",
        elf,
        "--right-symbol",
        "masked_result",
        "--format",
        "json",
    ]);
    assert_eq!(
        serde_json::from_str::<Value>(&cli_cmp).expect("bound views fixture")["verdict"],
        "Equivalent"
    );
}

#[test]
fn eval_memory_validation_and_pinned_input() {
    let dir = TempDir::new();
    let rom = dir.join("seed.gba");
    let rom_s = path_text(&rom);
    let mut gba = vec![0; 0x100];
    gba.extend([0x08, 0x68, 0x01, 0x30, 0x08, 0x60, 0x70, 0x47]);
    fs::write(rom_s, gba).expect("seeded cartridge");
    let entry = "0x08000101";
    let cli = cli_output(&[
        "eval",
        "--real",
        rom_s,
        "--entry",
        entry,
        "--format",
        "json",
        "--reg",
        "r1=0x02000000",
        "--inspect-mem",
        "r1:4",
        "--mem",
        "02000000=29000000",
    ]);
    let parsed: Value = serde_json::from_str(&cli).expect("bound views fixture");
    assert_eq!(parsed["final_regs"]["r0"], "0x2a");
    assert_eq!(parsed["inspected_memory"][0]["preview"]["hex"], "2a000000");
    for (regions, reason) in [
        (&["08000100=aa"][..], "executable code"),
        (&["1000=aa", "1000=aa"], "overlapping"),
        (&["1000=aabb", "0x1001=ff"], "overlapping"),
        (&["file.bin"], "ADDR=HEX"),
        (&["1000="], "nonempty"),
        (&["0x+10=ff"], "hexadecimal guest address"),
        (&["1000=aa1"], "byte pairs"),
        (&["1000=zz"], "byte pairs"),
    ] {
        let mut args = vec!["eval", "--real", rom_s, "--entry", entry];
        for region in regions {
            args.extend(["--mem", region]);
        }
        let result = eval_elf::invoke(&args);
        assert!(
            !result.status.success() && String::from_utf8_lossy(&result.stderr).contains(reason),
            "{args:?}: {result:?}"
        );
    }
    let elf = dir.join("evaluate.elf");
    let index = dir.join("evaluate.index");
    let (elf_s, idx_s) = (path_text(&elf), path_text(&index));
    let mut image = eval_elf::image();
    fs::write(&elf, &image).expect("ELF fixture");
    eval_elf::build_index(elf_s, idx_s);
    let program = Program::<Elf64>::open_elf(elf_s).expect("bound views fixture");
    let mut bound = WorkspaceSession::open(idx_s).expect("bound views fixture");
    let digest = bound.header().semantic_contract.sha1.clone();
    *image.last_mut().expect("bound views fixture") ^= 1;
    fs::write(elf_s, image).expect("bound views fixture");
    assert!(bound.select_entry("decrypt", None).is_ok());
    let result = program
        .function_by_name("decrypt")
        .expect("bound views fixture")
        .eval()
        .reg_u64(X86Reg::RDI, eval_elf::RODATA)
        .expect("bound views fixture")
        .reg_u64(X86Reg::RSI, 6)
        .expect("bound views fixture")
        .reg_u64(X86Reg::RDX, 0x5a)
        .expect("bound views fixture")
        .buffer(X86Reg::RCX, ByteLen(6))
        .expect("bound views fixture")
        .run()
        .expect("bound views fixture");
    assert!(result.stop.is_returned());
    assert_eq!(result.image_sha1.as_deref(), Some(digest.as_str()));
    assert_eq!(result.buffers["rcx"].bytes, b"Alpha\0");
}

#[test]
fn inspect_pseudo_ir_and_cfg_match_cli_on_elf_and_pe() {
    let dir = TempDir::new();
    for (kind, image, target) in [
        ("--elf", eval_elf::image(), "decrypt"),
        ("--pe", pe_fixture::fixture(false), "entry_probe"),
    ] {
        let image_path = dir.join(&format!("{target}.bin"));
        let index_path = dir.join(&format!("{target}.index"));
        let (image_path, index) = (path_text(&image_path), path_text(&index_path));
        fs::write(image_path, image).expect("write fixture");
        let build = eval_elf::invoke(&[
            "inspect",
            kind,
            image_path,
            "--index-all",
            "--index-out",
            index,
        ]);
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        for strict in [false, true] {
            let mut args = vec![
                "inspect",
                kind,
                image_path,
                "--symbol",
                target,
                "--root-only",
                "--index",
                index,
                "--format",
                "pseudo",
            ];
            if strict {
                args.push("--pseudo-strict");
            }
            let cli = cli_output(&args);
            assert!(cli.contains(target), "{cli}");
        }
        let ir_cli = cli_output(&[
            "inspect",
            kind,
            image_path,
            "--symbol",
            target,
            "--root-only",
            "--index",
            index,
            "--format",
            "ir-json",
        ]);
        let doc: Value = serde_json::from_str(&ir_cli).expect("bound views fixture");
        assert!(doc.is_object());
        let lifted = if kind == "--elf" {
            Program::<Elf64>::open_elf(image_path)
                .expect("bound views fixture")
                .function_by_name(target)
                .expect("bound views fixture")
                .lift(LiftDiscipline::Numeric)
                .expect("bound views fixture")
        } else {
            Program::<Pe64>::open_pe(image_path)
                .expect("bound views fixture")
                .function_by_name(target)
                .expect("bound views fixture")
                .lift(LiftDiscipline::Numeric)
                .expect("bound views fixture")
        };
        let cfg = serde_json::to_value(lifted.cfg_summary().expect("bound views fixture"))
            .expect("bound views fixture");
        assert!(cfg["block_count"].as_u64().is_some_and(|n| n >= 1), "{cfg}");
        assert!(cfg["edge_count"].is_u64(), "{cfg}");
        assert_eq!(cfg["entry_block"], 0, "{cfg}");
        let blocks = cfg["blocks"].as_array().expect("cfg blocks");
        assert_eq!(
            blocks.len() as u64,
            cfg["block_count"].as_u64().expect("block_count")
        );
        for bb in blocks {
            assert!(
                bb["id"].is_u64()
                    && bb["inst_count"].is_u64()
                    && bb["terminator"].is_string()
                    && bb["successors"].is_array(),
                "{bb}"
            );
        }
    }
}

#[test]
fn inspect_views_windowing_and_slice_preserve_memory_contracts() {
    let dir = TempDir::new();
    let path = dir.join("caller.elf");
    let image = path_text(&path);
    fs::write(image, eval_elf::image()).expect("write fixture");
    for view in ["canonical", "guided", "clean"] {
        for root_only in [true, false] {
            let mut args = vec![
                "inspect",
                "--elf",
                image,
                "--symbol",
                "first_caller",
                "--format",
                "pseudo",
                "--view",
                view,
            ];
            if root_only {
                args.push("--root-only");
            }
            let cli = cli_output(&args);
            assert!(cli.contains("first_caller"));
        }
    }
    let mem2reg = cli_output(&[
        "inspect",
        "--elf",
        image,
        "--symbol",
        "first_caller",
        "--format",
        "pseudo",
        "--root-only",
        "--mem2reg",
    ]);
    assert!(mem2reg.contains("first_caller"));
    let ir_mem2reg = cli_output(&[
        "inspect",
        "--elf",
        image,
        "--symbol",
        "first_caller",
        "--format",
        "ir-json",
        "--mem2reg",
        "--max-functions",
        "1",
    ]);
    assert!(ir_mem2reg.contains("first_caller"));
    for (flag, seed) in [("--slice-to", "return"), ("--slice-from", "reg:rdi")] {
        for format in ["text", "json"] {
            let cli = cli_output(&[
                "inspect",
                "--elf",
                image,
                "--function",
                "masked_result",
                flag,
                seed,
                "--format",
                format,
                "--mem2reg",
                "--assume-default-mxcsr",
            ]);
            assert!(!cli.is_empty());
        }
    }
    for (flag, reason) in [
        ("--strict-flat-memory", "strict flat memory"),
        ("--full-memory", "non-normal memory contract"),
    ] {
        let text = cli_output(&[
            "inspect",
            "--elf",
            image,
            "--function",
            "masked_result",
            "--slice-to",
            "return",
            flag,
            "--format",
            "json",
        ]);
        assert!(text.contains(reason), "{text}");
        for extra in [&[][..], &["--slice-to", "return", "--mem2reg"][..]] {
            let run = eval_elf::invoke(
                &[
                    &["inspect", "--elf", image, "--symbol", "masked_result", flag][..],
                    extra,
                ]
                .concat(),
            );
            assert!(
                !run.status.success()
                    && String::from_utf8_lossy(&run.stderr).contains(if extra.is_empty() {
                        "require --slice-to"
                    } else {
                        "--mem2reg requires"
                    })
            );
        }
    }
}

#[test]
fn ir_json_locates_indexed_sites_and_disasm_supports_address_and_symbol() {
    use ir_index::{
        CodePtrConditions, Completeness, DispatchSlot, IndirectEvidence, IndirectRecord, SiteKind,
        SiteOrigin,
    };
    let dir = TempDir::new();
    let elf = dir.join("fixture.elf");
    let index = dir.join("fixture.index");
    let (elf, index) = (path_text(&elf), path_text(&index));
    let mut bytes = eval_elf::image();
    bytes[0x1180..0x1184].copy_from_slice(&[0xff, 0xd7, 0xc3, 0x90]);
    fs::write(elf, bytes).expect("ELF fixture");
    eval_elf::build_index(elf, index);
    let mut archive =
        Index::read(BufReader::new(File::open(index).expect("index"))).expect("read index");
    let root = Pc(0, 0x401180);
    let site = IndirectRecord {
        block: Some(93),
        source: Some(root),
        kind: SiteKind::ComputedCall,
        origin: SiteOrigin::TableRun,
        completeness: Completeness::Corroborated,
        location: Some(0x402008),
        reason: None,
        targets: vec![Pc(0, 0x401140)],
        evidence: IndirectEvidence {
            conditions: CodePtrConditions {
                open_call_preservation: true,
                ..Default::default()
            },
            slot: Some(DispatchSlot {
                offset: 48,
                vptr: Some(8),
            }),
            ..Default::default()
        },
    };
    let function = archive
        .functions
        .iter_mut()
        .find(|f| f.entry == root)
        .expect("indexed body");
    function.edit_joined().indirect_sites = Some(vec![site]);
    function.edit_joined().flow_losses.clear();
    archive
        .write(File::create(index).expect("index"))
        .expect("write corroboration");

    let cli = cli_output(&[
        "inspect",
        "--elf",
        elf,
        "--entry",
        "0x401180",
        "--root-only",
        "--index",
        index,
        "--format",
        "ir-json",
    ]);
    assert!(cli.contains("401180") || cli.contains("4198784"), "{cli}");
    let disasm = cli_output(&[
        "disasm",
        "--elf",
        elf,
        "--symbol",
        "masked_result",
        "--include-l0",
        "--format",
        "json",
    ]);
    let d_doc: Value = serde_json::from_str(&disasm).expect("bound views fixture");
    assert!(
        d_doc["instructions"]
            .as_array()
            .is_some_and(|a| !a.is_empty()),
        "{d_doc}"
    );
    let address = cli_output(&[
        "disasm",
        "--elf",
        elf,
        "--address",
        "0x401350",
        "--format",
        "json",
    ]);
    assert!(address.contains("0x401350"));
    assert!(
        !eval_elf::invoke(&[
            "disasm",
            "--elf",
            elf,
            "--address",
            "0x401350",
            "--symbol",
            "masked_result"
        ])
        .status
        .success()
    );
}

#[test]
fn console_images_match_native_inspect_and_slice() {
    let dir = TempDir::new();
    let gba = dir.join("raw.gba");
    let n64 = dir.join("boot.z64");
    let mut arm = vec![0; 0x108];
    arm[0x100..0x104].copy_from_slice(&0xe280_0001u32.to_le_bytes());
    arm[0x104..].copy_from_slice(&0xe12f_ff1eu32.to_le_bytes());
    fs::write(&gba, arm).expect("raw cartridge fixture");
    let mut mips = vec![0; 0x100c];
    for (offset, word) in [
        (0, 0x8037_1240u32),
        (8, 0x8000_4200),
        (0x1000, 0x2482_0001),
        (0x1004, 0x03e0_0008),
    ] {
        mips[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
    }
    fs::write(&n64, mips).expect("boot payload fixture");
    for (entry, reg, cli) in [
        (
            "0x08000100",
            "r0",
            vec!["inspect", "--rom", path_text(&gba), "--arm"],
        ),
        ("0x80004200", "$a0", vec!["n64", "--n64", path_text(&n64)]),
    ] {
        let exported = cli_output(
            &[
                &cli[..],
                &[
                    "--entry",
                    entry,
                    "--root-only",
                    "--format",
                    "ir-json",
                    "--mem2reg",
                    "--assume-aligned-loads",
                ],
            ]
            .concat(),
        );
        let pseudo = cli_output(
            &[
                &cli[..],
                &[
                    "--entry",
                    entry,
                    "--root-only",
                    "--format",
                    "pseudo",
                    "--mem2reg",
                    "--assume-aligned-loads",
                ],
            ]
            .concat(),
        );
        let seed = format!("reg:{reg}");
        let slice = cli_output(
            &[
                &cli[..],
                &[
                    "--entry",
                    entry,
                    "--slice-from",
                    &seed,
                    "--format",
                    "json",
                    "--assume-aligned-loads",
                ],
            ]
            .concat(),
        );
        assert!(
            serde_json::from_str::<Value>(&exported)
                .expect("bound views fixture")
                .is_object()
        );
        assert!(
            pseudo.contains("fn ")
                && serde_json::from_str::<Value>(&slice)
                    .expect("bound views fixture")
                    .is_object()
        );
    }
}

#[test]
fn elf_project_identity_precedes_every_address_fact_and_cannot_be_waived_by_an_overlay() {
    let dir = TempDir::new();
    let (elf, project, overlay) = (
        dir.join("image.elf"),
        dir.join("project"),
        dir.join("other.json"),
    );
    let bytes = eval_elf::image();
    let sha = ir_image::hex_digest(arch_common::image_sha1(&bytes));
    fs::write(&elf, bytes).expect("ELF");
    fs::create_dir_all(project.join("facts")).expect("project");
    fs::write(project.join("facts/entries.jsonl"), "invalid address fact").expect("facts");
    ir_index::overlay::Overlay::new(&"0".repeat(40))
        .expect("foreign overlay")
        .write_atomic(&overlay)
        .expect("write overlay");
    let (elf, overlay) = (path_text(&elf), path_text(&overlay));
    let common = ["--elf", elf, "--project", path_text(&project)];
    let presentation = [
        "--overlay",
        overlay,
        "--allow-sha1-mismatch",
        "--format",
        "pseudo",
    ];
    let archive = dir.join("never.index");
    for (digest, isa, abi, base, expected) in [
        ("0".repeat(40), "x86", "sysv", 0, "project SHA-1 mismatch"),
        (sha.clone(), "gba", "aapcs", 0, "project ISA/ABI mismatch"),
        (sha.clone(), "x86", "win64", 0, "project ISA/ABI mismatch"),
        (
            sha.clone(),
            "x86",
            "sysv",
            4096,
            "project loader placement mismatch",
        ),
    ] {
        fs::write(
            project.join("manifest.json"),
            json!({"version":1,"sha1":digest,"isa":isa,"abi":abi,"load_base":base}).to_string(),
        )
        .expect("manifest");
        let args = [
            &["inspect", "--symbol", "decrypt"][..],
            &common,
            &presentation,
        ]
        .concat();
        let result = eval_elf::invoke(&args);
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(
            !result.status.success() && error.contains(expected),
            "{args:?}: {error}"
        );
        assert!(result.stdout.is_empty());
        let indexing = eval_elf::invoke(
            &[
                &["inspect", "--index-all", "--index-out", path_text(&archive)][..],
                &common,
            ]
            .concat(),
        );
        assert!(
            !indexing.status.success() && !archive.exists(),
            "{indexing:?}"
        );
    }
    let display = eval_elf::invoke(
        &[
            &["inspect", "--elf", elf, "--symbol", "decrypt"][..],
            &presentation,
        ]
        .concat(),
    );
    assert!(display.status.success(), "{display:?}");
    let rejected = eval_elf::invoke(&[
        "inspect",
        "--symbol",
        "decrypt",
        "--elf",
        elf,
        "--overlay",
        overlay,
        "--format",
        "pseudo",
    ]);
    assert!(
        !rejected.status.success()
            && String::from_utf8_lossy(&rejected.stderr).contains("image_sha1 mismatch")
    );
}

#[test]
fn query_only_startup_pins_one_generation_without_a_receipt_store() {
    let dir = TempDir::new();
    let (elf, index, project) = (
        dir.join("image.elf"),
        dir.join("image.index"),
        dir.join("project"),
    );
    let bytes = eval_elf::image();
    let sha = ir_image::hex_digest(arch_common::image_sha1(&bytes));
    fs::write(&elf, bytes).expect("ELF");
    let (elf, index) = (path_text(&elf), path_text(&index));
    eval_elf::build_index(elf, index);
    fs::create_dir(&project).expect("project");
    fs::write(
        project.join("manifest.json"),
        json!({"version":1,"sha1":sha,"isa":"x86","abi":"sysv",
        "receipt_package":{"format":"custom-ir-receipts-v5","path":"absent"}})
        .to_string(),
    )
    .expect("manifest");
    let project = path_text(&project);
    let query = cli_output(&[
        "query",
        index,
        "--project",
        project,
        "--function",
        "decrypt",
    ]);
    use ir_workbench::workspace::{
        Capabilities, Capability, OpenOptions, Package, WorkspaceGeneration,
    };
    let options = OpenOptions {
        capabilities: Capabilities::default().with(Capability::QueryOnly),
        input: Some(Package::Project(project.as_ref())),
        mxcsr: false,
        index: Some(WorkspaceSession::open(index).expect("bound views fixture")),
        overlay: None,
    };
    WorkspaceGeneration::<ir_image::AdmittedImage>::open(
        None,
        None,
        options,
        |generation, sessions| {
            let id = generation.id();
            assert!(id.get() > 0 && sessions.receipts.is_none());
            fs::remove_dir_all(project).expect("bound views fixture");
            let mut out = Vec::new();
            let mut bound = sessions.index.expect("bound views fixture");
            let request = ir_index::QueryRequest::Function {
                selector: "decrypt".into(),
                verbose: false,
            }
            .validate()
            .expect("bound views fixture");
            bound
                .execute_bound(
                    &request,
                    ir_index::QueryPresentation {
                        project: generation.project(),
                        ..Default::default()
                    },
                    &mut out,
                )
                .expect("bound views fixture");
            assert_eq!(query.as_bytes(), out);
            assert_eq!(generation.id(), id);
        },
    )
    .expect("bound views fixture");
}

#[test]
fn errors_do_not_discard_the_session_and_explicit_cache_never_falls_back() {
    let dir = TempDir::new();
    let first = dir.join("first.index");
    let second = dir.join("second.index");
    let cache = dir.join("first.qidx");
    let header = symbol_index(
        &first,
        'a',
        &["ambiguous", "ambiguous", "_ZN2ns6Widget5buildEv"],
    );
    symbol_index(&second, 'b', &["replacement"]);
    ir_index::WorkspaceSession::write_query_cache(&first, &cache)
        .expect("valid cache for first index");
    let mut session =
        WorkspaceSession::open_with_cache(&first, &cache).expect("bound views fixture");
    for selector in ["missing", "ambiguous"] {
        assert!(
            session
                .select_entry(selector, None)
                .is_err_and(|e| e.contains(selector))
        );
        assert_eq!(
            session.header().semantic_contract.sha1,
            header.semantic_contract.sha1
        );
    }
    let mut out = Vec::new();
    let query = ir_index::QueryRequest::Find {
        pattern: "ns::Widget::build".into(),
    }
    .validate()
    .expect("bound views fixture");
    session
        .execute_bound(
            &query,
            ir_index::QueryPresentation {
                json: true,
                ..Default::default()
            },
            &mut out,
        )
        .expect("bound views fixture");
    let matches: Value = serde_json::from_slice(&out).expect("bound views fixture");
    assert_eq!(matches["functions"][0]["demangled"], "ns::Widget::build");
    assert!(WorkspaceSession::open_with_cache(second, &cache).is_err());
}

#[test]
fn startup_image_is_bound_and_read_image_unifies_bytes_and_search() {
    let dir = TempDir::new();
    let path = dir.join("initial.gba");
    let mut bytes = vec![0; 0x200];
    bytes[0x100..0x106].copy_from_slice(b"Bound\0");
    fs::write(&path, bytes).expect("guest image");
    let archive = dir.join("calls.index");
    let caller = Pc(0, 0x1000);
    let callee = Pc(0, 0x2000);
    let args = vec![ir_index::CallSiteArg {
        register: 1,
        value: ir_index::CallArgValue::Const { v: 17 },
    }];
    let index = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(
                &"a".repeat(40),
                "gba",
                "aapcs",
                ir_index::ImagePlacement::Cartridge {
                    load_base: gba_image::ROM,
                },
            ),
            contracts: vec![],
        },
        functions: vec![
            {
                let mut f = PublishedSummary::fixture();
                f.edit_identity().entry = caller;
                f.edit_identity().name = "caller".into();
                f.edit_joined().calls = vec![ir_index::CallEdge {
                    source: Pc(0, 0x1020),
                    target: callee,
                    kind: ir_index::EdgeKind::Direct,
                    args,
                    reads: None,
                    location: None,
                }];
                f
            },
            {
                let mut f = PublishedSummary::fixture();
                f.edit_identity().entry = callee;
                f.edit_identity().name = "callee".into();
                f
            },
        ],
        ..Default::default()
    };
    index
        .write(File::create(&archive).expect("archive"))
        .expect("write fixture");
    use ir_sdk::inspect::{SearchMode, SearchRequest, search_image_report};
    let program = Program::<ir_sdk::Gba>::open_gba(&path, None).expect("bound views fixture");
    fs::write(&path, vec![0x41; 0x200]).expect("replace backing file after image load");
    let response = program
        .read_bytes_at(0x0800_0100, ByteLen(6))
        .expect("bound views fixture");
    assert_eq!(response.utf8, "Bound");
    assert_eq!(response.hex, "426f756e6400");
    assert!(response.immutable);
    let text = program
        .search_text("Bound")
        .run()
        .expect("bound views fixture");
    assert_eq!(text.literals[0].match_address, 0x0800_0100);
    assert!(program.search_text("A\0B").run().is_err());
    let count = |mode| {
        search_image_report(
            program.image(),
            None,
            SearchRequest {
                mode,
                scope: Default::default(),
                referenced_only: false,
                limit: None,
                result_offset: 0,
            },
            ir_sdk::ReportFormat::Json,
        )
        .expect("bound views fixture")
        .total_matches
    };
    assert_eq!(count(SearchMode::Bytes { hex: "426f".into() }), 1);
    assert_eq!(
        count(SearchMode::Pointer {
            address: 0x0800_0100
        }),
        0
    );
    let rows: Value = serde_json::from_str(&cli_output(&[
        "query",
        path_text(&archive),
        "--call-sites",
        "callee",
        "--format",
        "json",
    ]))
    .expect("bound views fixture");
    assert_eq!(rows["call_sites"][0]["call_pc"], json!([0, 0x1020]));
    assert_eq!(
        rows["call_sites"][0]["args"],
        json!([{"register":1,"value":{"k":"const","v":17}}])
    );
}

#[test]
fn immutable_n64_project_is_explicitly_bound() {
    let dir = TempDir::new();
    let rom = dir.join("boot.z64");
    let project = dir.join("project");
    let bytes = boot_payload(&[0x03e0_0008, 0]);
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(&rom, bytes).expect("boot ROM");
    fs::create_dir(&project).expect("project directory");
    fs::write(project.join("manifest.json"), json!({
        "version":1,"sha1":sha,"isa":"mips","abi":"o32","contracts":["immutable-boot-ranges"],
        "memory":[{"start":0xffffffff80004200u64,"end":0xffffffff80004208u64,"kind":"immutable"}],
    }).to_string()).expect("immutable project");
    let (rom, project) = (path_text(&rom), path_text(&project));
    cli_output(&[
        "n64",
        "--n64",
        rom,
        "--project",
        project,
        "--root-only",
        "--format",
        "brief",
    ]);
}

#[test]
fn readonly_presentation_skips_hypotheses_file() {
    let dir = TempDir::new();
    let elf = dir.join("fixture.elf");
    let overlay = dir.join("overlay.json");
    let hyps = ir_index::overlay::stores::hypotheses_path(&overlay);
    let bytes = eval_elf::image();
    let sha = ir_image::hex_digest(arch_common::image_sha1(&bytes));
    fs::write(&elf, bytes).expect("ELF");
    ir_index::overlay::Overlay::new(&sha)
        .expect("overlay")
        .write_atomic(&overlay)
        .expect("write overlay");
    fs::write(&hyps, "{not valid jsonl\n").expect("corrupt hypotheses");
    let (elf_s, ov_s) = (path_text(&elf), path_text(&overlay));
    let display = cli_output(&[
        "inspect",
        "--elf",
        elf_s,
        "--symbol",
        "decrypt",
        "--overlay",
        ov_s,
        "--format",
        "pseudo",
    ]);
    assert!(display.contains("decrypt"));
    assert!(ir_workbench::workspace::tx::read_consistent_shared(&overlay, None, None).is_err());
}
