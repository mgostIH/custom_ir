#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! End-to-end live Stage A<->B test: real `qemu-x86_64 -g` paired with
//! `ir_sdk::live::Session<Elf64, Gdb>` exercising `Program::apply_patch`,
//! `Session::apply_revision`, memory readback, patched execution, revert to
//! `base`, permanent `CodeGenerationMutated` lineage, and data-only mutation
//! isolation.
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

use ir_image::{PatchEdit, PatchSet, RevisionId};
use ir_protocol::{
    AddrSpan, CodeGeneration, Coord, EvidenceLevel, MemSpanQuery, RunUntil, StateQuery, StopReason,
};
use ir_sdk::{
    live::{
        EvidenceError, Gdb, GdbAttachConfig, GdbClosePolicy, GdbTargetSpec, MutationOutcome,
        MutationScopeKind, SelectionRequest, Session,
    },
    program::Program,
    target::Elf64,
};
use object::{Object, ObjectSymbol};

#[path = "support/live_gdb.rs"]
mod live_gdb;
use live_gdb::{ChildGuard, ensure_gdb_adapter, free_port, hex, wait_child_owns_port};

fn gdb_adapter_path() -> PathBuf {
    if let Some(path) = std::env::var_os("CUSTOM_IR_GDB_ADAPTER") {
        return PathBuf::from(path);
    }
    Path::new(env!("CARGO_BIN_EXE_custom-ir"))
        .parent()
        .expect("bin dir")
        .join("ir-gdb-adapter")
}

struct TempDir(live_gdb::TempDir);
impl TempDir {
    fn new(tag: &str) -> Self {
        Self(live_gdb::TempDir::new("ir-cli-qemu-patch", tag))
    }
    fn join(&self, name: &str) -> std::path::PathBuf {
        self.0.join(name)
    }
}

fn spawn_qemu_listening(bin: &Path) -> (ChildGuard, u16) {
    let mut last_err = String::new();
    for _ in 0..5 {
        let port = free_port();
        let mut guard = ChildGuard(
            Command::new("/usr/bin/qemu-x86_64")
                .args(["-g", &port.to_string()])
                .arg(bin)
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn()
                .expect("spawn qemu-x86_64"),
        );
        match wait_child_owns_port(&mut guard, port, "qemu-x86_64") {
            Ok(()) => return (guard, port),
            Err(e) => last_err = e,
        }
        drop(guard);
    }
    panic!("failed starting qemu-x86_64 with owned GDB listener: {last_err}");
}

#[test]
fn live_qemu_x86_64_apply_revision_readback_exec_and_revert() {
    if !Path::new("/usr/bin/qemu-x86_64").is_file() || !Path::new("/usr/bin/cc").is_file() {
        assert!(
            !std::env::var_os("CUSTOM_IR_REQUIRE_LIVE").is_some_and(|v| v == "1"),
            "CUSTOM_IR_REQUIRE_LIVE=1 requires qemu-x86_64 and cc"
        );
        eprintln!("skipping live_qemu_x86_64_apply_revision_readback_exec_and_revert: tools missing");
        return;
    }
    assert!(ensure_gdb_adapter(), "failed building ir-gdb-adapter");

    let dir = TempDir::new("x86");
    let src = dir.join("prog.c");
    let bin = dir.join("prog");
    let idx = dir.join("prog.index");
    fs::write(
        &src,
        "__attribute__((noinline)) int answer(void) { return 41; }\nint main(void) { return answer() - 41; }\n",
    )
    .expect("write src");
    let status = Command::new("/usr/bin/cc")
        .args(["-no-pie", "-O0", "-g0"])
        .arg(&src)
        .arg("-o")
        .arg(&bin)
        .status()
        .expect("cc");
    assert!(status.success(), "cc failed");

    let orig_elf = fs::read(&bin).expect("read elf");
    let orig_sha1 = arch_common::image_sha1(&orig_elf);
    let parsed = object::File::parse(&*orig_elf).expect("parse elf");
    let entry = parsed.entry();
    let answer_sym = parsed
        .symbols()
        .find(|s| s.name() == Ok("answer"))
        .expect("answer sym");
    let answer_va = answer_sym.address();
    let answer_sz = answer_sym.size().max(16) as usize;
    let parsed_elf = ir_image::elf::Executable::load(&orig_elf, None).expect("load elf");
    let answer_off = parsed_elf
        .mappings()
        .iter()
        .find_map(|m| {
            let start = m.guest.pc;
            let end = start + m.len;
            (answer_va >= start && answer_va + answer_sz as u64 <= end)
                .then(|| (m.file_offset + (answer_va - start)) as usize)
        })
        .expect("answer file offset");
    let answer_bytes = &orig_elf[answer_off..answer_off + answer_sz];
    // Locate `mov $0x29, %eax` (`b8 29 00 00 00`) inside `answer`.
    let imm_rel = answer_bytes
        .windows(5)
        .position(|w| w == [0xb8, 0x29, 0x00, 0x00, 0x00])
        .expect("expected mov $0x29, %eax in answer");
    let patch_va = answer_va + imm_rel as u64;

    // Build a matching base index so we can prove metadata is suppressed once diverged.
    let idx_out = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["inspect", "--elf"])
        .arg(&bin)
        .args(["--index-all", "--index-out"])
        .arg(&idx)
        .output()
        .expect("build index");
    assert!(idx_out.status.success(), "{}", String::from_utf8_lossy(&idx_out.stderr));

    let prog = Program::<Elf64>::open_elf(&bin).expect("open elf");
    let spec = GdbTargetSpec::from_elf(&prog, bin.clone()).expect("gdb spec");
    let patch_set = PatchSet::sorted(vec![
        PatchEdit::new(
            patch_va,
            vec![0xb8, 0x29, 0x00, 0x00, 0x00],
            vec![0xb8, 0x2a, 0x00, 0x00, 0x00],
            Some("answer_42".to_owned()),
        )
        .expect("patch edit"),
    ])
    .expect("patch set");
    let rev = prog.apply_patch(patch_set).expect("apply_patch");
    let adapter = gdb_adapter_path();
    let _ = &idx;

    // Session 1: attach to live qemu-x86_64, apply revision, read back, revert to base,
    // verify permanent CodeGenerationMutated observation refusal.
    let (_guard1, port1) = spawn_qemu_listening(&bin);
    let mut cfg1 = GdbAttachConfig::new(format!("127.0.0.1:{port1}"));
    cfg1.adapter = Some(adapter.clone());
    cfg1.on_close = GdbClosePolicy::Kill;
    let mut session1 = Session::<Elf64, Gdb>::attach_gdb(&prog, &spec, &cfg1).expect("attach session1");
    assert_eq!(session1.code_generation(), CodeGeneration::INITIAL);

    session1
        .continue_to_pc(Coord { context: 0, addr: entry })
        .expect("continue to entry");
    let applied = session1.apply_revision(&rev).expect("apply_revision");
    assert!(
        matches!(
            applied,
            MutationOutcome::Applied {
                changed_bytes: 1,
                code_generation: CodeGeneration(1),
                evidence_level: EvidenceLevel::Diverged,
                ..
            }
        ),
        "{applied:?}"
    );

    let insp1 = session1
        .inspect(
            StateQuery {
                regs: Vec::new(),
                mem_spans: vec![MemSpanQuery::Absolute(
                    AddrSpan::new(patch_va, 5).expect("patch span"),
                )],
            },
            false,
        )
        .expect("inspect patched bytes");
    let mem_patched = insp1.snapshot.mem.read_exact(patch_va, 5).expect("patched bytes");
    assert_eq!(hex(&mem_patched), hex(&[0xb8, 0x2a, 0x00, 0x00, 0x00]), "{insp1:?}");

    let reverted = session1.revert_to_base().expect("revert_to_base");
    assert!(
        matches!(
            reverted,
            MutationOutcome::Applied {
                revision_id,
                changed_bytes: 1,
                code_generation: CodeGeneration(2),
                evidence_level: EvidenceLevel::Diverged,
                ..
            } if revision_id == RevisionId::BASE
        ),
        "{reverted:?}"
    );

    let insp2 = session1
        .inspect(
            StateQuery {
                regs: Vec::new(),
                mem_spans: vec![MemSpanQuery::Absolute(
                    AddrSpan::new(patch_va, 5).expect("patch span"),
                )],
            },
            false,
        )
        .expect("inspect reverted bytes");
    assert_eq!(
        hex(&insp2.snapshot.mem.read_exact(patch_va, 5).expect("reverted bytes")),
        "b829000000",
        "{insp2:?}"
    );

    let refused = session1
        .observations(SelectionRequest::default())
        .err()
        .expect("reverted mutated session must permanently refuse observations");
    assert_eq!(
        refused,
        EvidenceError::CodeGenerationMutated(CodeGeneration(2)),
        "{refused:?}"
    );
    let closed1 = session1.close();
    assert!(closed1.reaped && closed1.detach_ok, "{closed1:?}");

    // Session 2: apply revision and run to exit — live patched guest must return exit code 1 (42 - 41).
    let (_guard2, port2) = spawn_qemu_listening(&bin);
    let mut cfg2 = GdbAttachConfig::new(format!("127.0.0.1:{port2}"));
    cfg2.adapter = Some(adapter.clone());
    cfg2.on_close = GdbClosePolicy::Kill;
    let mut session2 = Session::<Elf64, Gdb>::attach_gdb(&prog, &spec, &cfg2).expect("attach session2");
    session2
        .continue_to_pc(Coord { context: 0, addr: entry })
        .expect("continue to entry");
    session2.apply_revision(&rev).expect("apply_revision session2");
    let exited = session2.run(RunUntil::Exit).expect("run patched guest to exit");
    assert_eq!(
        exited.reason,
        StopReason::Exited(1),
        "expected exit code 1 from patched answer(): {exited:?}"
    );
    assert_eq!(exited.evidence_level, EvidenceLevel::Diverged, "{exited:?}");
    let closed2 = session2.close();
    assert!(closed2.reaped && closed2.detach_ok, "{closed2:?}");

    // Session 3: data-only GDB RAM write keeps code_generation == 0 but isolates mutation lineage
    // so observation extraction is refused.
    let (_guard3, port3) = spawn_qemu_listening(&bin);
    let mut cfg3 = GdbAttachConfig::new(format!("127.0.0.1:{port3}"));
    cfg3.adapter = Some(adapter);
    cfg3.on_close = GdbClosePolicy::Kill;
    let mut session3 = Session::<Elf64, Gdb>::attach_gdb(&prog, &spec, &cfg3).expect("attach session3");
    session3
        .continue_to_pc(Coord { context: 0, addr: entry })
        .expect("continue to entry");
    let rsp_id = arch_common::registers::x86::RSP;
    let insp3 = session3
        .inspect(StateQuery { regs: vec![rsp_id], mem_spans: Vec::new() }, false)
        .expect("inspect rsp");
    let rsp_val = insp3.snapshot.regs.get(&rsp_id).expect("rsp").low_u64();
    let dm = session3
        .write_memory(rsp_val - 64, vec![0xde, 0xad, 0xbe, 0xef])
        .expect("data-only stack write");
    assert_eq!(dm.mutation_scope, MutationScopeKind::DataOnly, "{dm:?}");
    assert_eq!(dm.code_generation, CodeGeneration::INITIAL, "{dm:?}");
    let refused_data = session3
        .observations(SelectionRequest::default())
        .err()
        .expect("data-only GDB write must block observation extraction");
    assert!(
        matches!(
            refused_data,
            EvidenceError::MutatedLineage
                | EvidenceError::UnverifiedEvidence(EvidenceLevel::Diverged)
        ),
        "data-only GDB write must block observation extraction: {refused_data:?}"
    );
    let closed3 = session3.close();
    assert!(closed3.reaped && closed3.detach_ok, "{closed3:?}");

    assert_eq!(arch_common::image_sha1(&fs::read(&bin).expect("re-read elf")), orig_sha1, "input ELF must stay byte-identical");
}
