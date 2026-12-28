//! Real v8/v9 children. No guest symbol catalog is needed for the Emerald diff.
#![cfg(all(feature = "live", target_os = "linux", target_arch = "x86_64"))]
#![forbid(unsafe_code)]

#[path = "runtime_support/adapters.rs"]
mod adapters;
#[path = "runtime_support/live_gdb.rs"]
mod live_gdb;

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

use ir_protocol::{
    EvidenceLevel, ImageContract, MachineTarget, ObservableMachine, ProbeMode, ProbeSpec, RegId,
    RunUntil, StateQuery, TargetAddr, Trigger, transport::TransportMachine,
};
use ir_sdk::{
    live::{
        AddrSpan, CodeRange, CodeSnapshotRequest, CodeSpanKind, Coord, CoverageKind,
        CoverageWindow, GDB_ADAPTER, GDB_ADAPTER_ENV, Gdb, GdbAttachConfig, GdbClosePolicy,
        GdbTargetSpec, GdbVerificationPolicy, IrpbVersion, KeysSource, LINUX_ADAPTER,
        LINUX_ADAPTER_ENV, Linux, LinuxLaunchConfig, MGBA_ADAPTER, MGBA_ADAPTER_ENV, MappingChange,
        MappingPermissions as Perm, Mgba, MgbaLaunchConfig, RtcEpoch, Session, SharingEvidence,
        StopReason, build_elf_contract, diff_coverage, mgba::build_gba_contract,
        parse_elf64_load_spans, parse_write_regs,
    },
    prelude::{Elf64, Gba, Program, Result},
};
use live_gdb::{ChildGuard, TempDir, free_port, wait_child_owns_port};
use object::{Object, ObjectSymbol};

const AFFINE: &str = include_str!("../examples/13_live_dynamic_unpacker/affine.S");
const PAGE: u64 = 4096;

fn available(ok: bool, label: &str) -> bool {
    if !ok {
        assert!(
            env::var_os("CUSTOM_IR_REQUIRE_LIVE").is_none_or(|v| v != "1"),
            "required: {label}"
        );
        eprintln!("skipping live capture: missing {label}");
    }
    ok
}

fn adapter(name: &str, var: &str) -> Option<PathBuf> {
    let path = env::var_os(var)
        .map(PathBuf::from)
        .unwrap_or_else(|| adapters::sibling(name));
    available(path.is_file(), name).then_some(path)
}

fn compile(dir: &TempDir, source: &str) -> Option<PathBuf> {
    let input = dir.join("fixture.S");
    let bin = dir.join("fixture");
    fs::write(&input, source).expect("write assembly fixture");
    let status = Command::new(env::var_os("CC").unwrap_or_else(|| "cc".into()))
        .args([
            "-nostdlib",
            "-static",
            "-no-pie",
            "-Wl,--build-id=none,-z,separate-code",
        ])
        .arg(input)
        .arg("-o")
        .arg(&bin)
        .status();
    if !available(
        !matches!(&status, Err(e) if e.kind() == std::io::ErrorKind::NotFound),
        "cc",
    ) {
        return None;
    }
    assert!(status.expect("spawn compiler").success());
    Some(bin)
}

fn v8(command: &mut Command, expected: &ImageContract) {
    let mut child = ChildGuard(
        command
            .env("IRPB_MAX_VERSION", "8")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("spawn v8 adapter"),
    );
    let mut machine = TransportMachine::connect(
        child.0.stdout.take().expect("reader"),
        child.0.stdin.take().expect("writer"),
        expected,
    )
    .expect("legacy Hello");
    assert_eq!(machine.version(), IrpbVersion::V8);
    assert!(machine.drain_mappings().is_err());
    assert_eq!(
        machine.run(RunUntil::Steps(1)).expect("legacy step").reason,
        StopReason::StepLimit
    );
    drop(machine);
    assert!(child.0.wait().expect("v8 adapter exit").success());
}

fn text(start: u64, len: u64) -> CodeRange {
    CodeRange {
        span: AddrSpan { start, len },
        kind: CodeSpanKind::Executable { context: 0 },
    }
}

fn data(start: u64) -> CodeRange {
    CodeRange {
        span: AddrSpan { start, len: 4 },
        kind: CodeSpanKind::ReadOnly,
    }
}

fn linux(
    path: &Path,
    adapter: PathBuf,
    args: Vec<String>,
) -> Result<(Program<Elf64>, Session<Elf64, Linux>)> {
    let program = Program::<Elf64>::open_elf(path)?;
    let cfg = LinuxLaunchConfig {
        adapter: Some(adapter),
        args,
        ..LinuxLaunchConfig::default()
    };
    let session = Session::launch_linux(&program, path, &cfg)?;
    Ok((program, session))
}

fn registers(session: &mut Session<Elf64, Linux>) -> Result<[u64; 4]> {
    let regs = (12..=15).map(RegId).collect();
    let stop = session.inspect(StateQuery {
        regs,
        mem_spans: vec![],
    })?;
    Ok([12, 13, 14, 15].map(|r| stop.snapshot.regs[&RegId(r)].low_u64()))
}

#[test]
fn linux_live_entry_detach_static_text_and_restore() -> Result<()> {
    let Some(adapter) = adapter(LINUX_ADAPTER, LINUX_ADAPTER_ENV) else {
        return Ok(());
    };
    let dir = TempDir::new("ir-d4", "affine");
    let Some(bin) = compile(&dir, AFFINE) else {
        return Ok(());
    };
    let (program, mut session) = linux(&bin, adapter.clone(), vec![])?;
    v8(
        Command::new(adapter).arg(&bin),
        &build_elf_contract(&program)?,
    );
    assert_eq!(session.irpb_version()?, IrpbVersion::V9);
    let reference = program.function_by_name("reference")?.pc();
    let static_req = CodeSnapshotRequest {
        spans: vec![text(reference, 6)],
    };
    let initial = session.capture_code(&static_req)?.spans()[0].clone();
    assert_eq!(initial.bytes, [0x89, 0xf8, 0x83, 0xc0, 7, 0xc3]);
    let initial_topology = session.mapping_journal()?;
    assert_eq!(
        initial_topology.next_sequence(),
        1 + initial_topology.events().len() as u64
    );
    let invoke = Coord {
        context: 0,
        addr: program.function_by_name("invoke")?.pc(),
    };
    assert!(matches!(
        session.continue_to_pc(invoke)?.reason,
        StopReason::ProbeHit(_)
    ));
    let [entry, ..] = registers(&mut session)?;
    let journal = session.mapping_journal()?;
    assert_eq!(journal.coverage(), CoverageKind::JournalObserved);
    let arena = *journal.mapping_at(entry).expect("dynamic mapping");
    let ro = journal.mapping_at(entry + PAGE).expect("rodata mapping");
    assert_eq!(arena.sharing_evidence, SharingEvidence::Anonymous);
    assert_eq!(
        (arena.permissions, ro.permissions, ro.backing_offset),
        (Perm::RX, Perm::R, PAGE)
    );
    assert_eq!(arena.backing_incarnation_id, ro.backing_incarnation_id);
    let changes: Vec<_> = journal
        .events_overlapping(arena.span)
        .map(|event| &event.change)
        .collect();
    assert!(
        matches!(changes.as_slice(), [MappingChange::MappingAdded(m),
        MappingChange::ProtectionChanged { old: Perm::RW, new: Perm::RX, .. }]
        if m.permissions == Perm::RW && m.span.len == 2 * PAGE)
    );
    let before = journal.next_sequence();
    assert_eq!(session.capture_code(&static_req)?.spans()[0], initial);
    assert_eq!(session.evidence_level(), EvidenceLevel::VerifiedAtStop);
    let diff = session.diff_live(4096)?;
    assert!(diff.diffs.is_empty() && diff.scanned_bytes >= 6);
    let cp = session.checkpoint()?;
    let expected = TargetAddr::External {
        context: 0,
        addr: entry,
    };
    assert_eq!(session.step()?.location, expected);
    let request = CodeSnapshotRequest {
        spans: vec![text(entry, 4), data(entry + PAGE)],
    };
    let captured = session.capture_code(&request)?;
    assert_eq!(captured.coverage(), CoverageKind::JournalObserved);
    let frozen = captured.into_frozen()?;
    assert_eq!(frozen.spans().len(), 2);
    assert_eq!(frozen.bytes(), [0x8d, 0x47, 7, 0xc3]);
    assert_eq!(&*frozen.spans()[1].bytes, &7u32.to_le_bytes());
    assert_eq!(frozen.entry_function()?.disasm()?.instructions.len(), 2);
    session.step_n(2)?;
    session.restore(&cp)?;
    let restored = session.mapping_journal()?;
    assert_eq!(restored.coverage(), CoverageKind::JournalObserved);
    assert_eq!(
        restored.next_sequence(),
        before + restored.events().len() as u64
    );
    assert!(restored.next_sequence() > before);
    assert_eq!(restored.mapping_at(entry), Some(&arena));
    assert_eq!(session.step()?.location, expected);
    session.release_checkpoint(&cp)?;
    assert_eq!(session.step_n(16)?.reason, StopReason::Exited(0));
    Ok(())
}

#[test]
fn linux_breakpoint_survives_an_unrelated_stack_growth_reseed() -> Result<()> {
    let Some(adapter) = adapter(LINUX_ADAPTER, LINUX_ADAPTER_ENV) else {
        return Ok(());
    };
    let dir = TempDir::new("ir-d4", "breakpoint-reseed");
    let Some(bin) = compile(
        &dir,
        r#"
.text
.globl _start
.type _start,@function
_start:
    mov $10, %eax
    lea slot(%rip), %rdi
    mov $4096, %esi
    mov $7, %edx                /* RWX: only the probe prevents a write */
    syscall
    sub $0x40000, %rsp
.size _start,.-_start
.globl grow
.type grow,@function
grow:
    movb $0, (%rsp)             /* automatic stack growth, no mmap syscall */
    jmp slot
.size grow,.-grow
.balign 4096
.globl slot
.type slot,@function
slot: nop
    ret
.size slot,.-slot
"#,
    ) else {
        return Ok(());
    };
    let (program, mut session) = linux(&bin, adapter, vec![])?;
    session.continue_to_pc(Coord {
        context: 0,
        addr: program.function_by_name("grow")?.pc(),
    })?;
    let pc = program.function_by_name("slot")?.pc();
    let probe = session.install_probe(ProbeSpec {
        trigger: Trigger::Exec(Coord {
            context: 0,
            addr: pc,
        }),
        projections: vec![],
        mode: ProbeMode::Break,
    })?;
    let req = CodeSnapshotRequest {
        spans: vec![text(pc, 2)],
    };
    let before = session.capture_code(&req)?.spans()[0].clone();
    assert_eq!(before.bytes, [0x90, 0xc3]);
    assert!(before.mapping.permissions.writable());
    assert!(!session.mapping_journal()?.has_gap());
    session.step()?;
    assert!(session.mapping_journal()?.has_gap());
    let after = session.capture_code(&req)?;
    assert_eq!(after.coverage(), CoverageKind::StopBoundaryOnly);
    assert_eq!(
        after.spans()[0],
        before,
        "probe must still overlay the trap"
    );
    assert!(session.write_memory(pc, vec![0xc3]).is_err());
    session.remove_probe(probe)?;
    assert_eq!(
        session.capture_code(&req)?.spans()[0],
        before,
        "restore the NOP"
    );
    session.write_memory(pc, vec![0xc3])?;
    assert_eq!(session.capture_code(&req)?.spans()[0].bytes, [0xc3, 0xc3]);
    Ok(())
}

#[test]
fn linux_breakpoint_does_not_overlay_or_restore_a_replacement_int3() -> Result<()> {
    let Some(adapter) = adapter(LINUX_ADAPTER, LINUX_ADAPTER_ENV) else {
        return Ok(());
    };
    let dir = TempDir::new("ir-d4", "breakpoint-lifetime");
    let Some(bin) = compile(
        &dir,
        r#"
.section .rodata
path: .asciz "/proc/self/exe"
.text
.globl _start
.type _start,@function
_start:
    mov $2, %eax
    lea path(%rip), %rdi
    xor %esi, %esi
    syscall
    mov %rax, %r8
    mov $9, %eax
    lea slot(%rip), %rdi
    mov $4096, %esi
    mov $3, %edx
    mov $0x12, %r10d             /* same private file page, offset supplied in r9 */
    syscall
    movb $0xcc, (%rax)           /* guest's own INT3 */
    mov $10, %eax
    mov $5, %edx
    syscall
.size _start,.-_start
.globl done
.type done,@function
done: nop
    mov $60, %eax
    xor %edi, %edi
    syscall
.size done,.-done
.balign 4096
.globl slot
.type slot,@function
slot: nop
    ret
.size slot,.-slot
"#,
    ) else {
        return Ok(());
    };
    let (program, mut session) = linux(&bin, adapter, vec![])?;
    let pc = program.function_by_name("slot")?.pc();
    let load = parse_elf64_load_spans(program.source_bytes())?
        .exec_spans
        .into_iter()
        .find(|s| (s.static_va..s.static_va + s.len).contains(&pc))
        .expect("executable load");
    let offset = load.file_offset + (pc - load.static_va);
    session.write_regs(parse_write_regs(
        MachineTarget::X86_SYSV,
        &[("r9".into(), format!("{offset:#x}"))].into(),
    )?)?;
    let probe = session.install_probe(ProbeSpec {
        trigger: Trigger::Exec(Coord {
            context: 0,
            addr: pc,
        }),
        projections: vec![],
        mode: ProbeMode::Break,
    })?;
    let req = CodeSnapshotRequest {
        spans: vec![text(pc, 2)],
    };
    let original = session.capture_code(&req)?.spans()[0].clone();
    assert_eq!(original.bytes, [0x90, 0xc3], "overlay the live breakpoint");
    session.continue_to_pc(Coord {
        context: 0,
        addr: program.function_by_name("done")?.pc(),
    })?;
    let replacement = session.capture_code(&req)?.spans()[0].clone();
    assert_ne!(
        original.mapping.backing_incarnation_id,
        replacement.mapping.backing_incarnation_id
    );
    assert_eq!(
        original.mapping.sharing_evidence,
        replacement.mapping.sharing_evidence
    );
    assert_eq!(
        original.mapping.backing_offset,
        replacement.mapping.backing_offset
    );
    assert_eq!(replacement.bytes, [0xcc, 0xc3], "do not freeze the old NOP");
    assert_eq!(session.evidence_level(), EvidenceLevel::Diverged);
    session.remove_probe(probe)?;
    assert_eq!(
        session.capture_code(&req)?.spans()[0],
        replacement,
        "removal must not patch the new page"
    );
    Ok(())
}

#[test]
fn linux_first_brk_growth_and_shadow_stack_lifetime() -> Result<()> {
    let Some(adapter) = adapter(LINUX_ADAPTER, LINUX_ADAPTER_ENV) else {
        return Ok(());
    };
    let dir = TempDir::new("ir-d4", "first-brk");
    let Some(bin) = compile(
        &dir,
        r#"
.text
.globl _start
.type _start,@function
_start:
    mov $39, %eax
    syscall
    mov %rax, %r12
    mov $12, %eax
    syscall
    mov %rax, %r13
    mov $453, %eax               /* map_shadow_stack */
    xor %edi, %edi
    mov $4096, %esi
    xor %edx, %edx
    syscall
    mov %rax, %r14
    test %rax, %rax
    js done
    mov %rax, %rdi
    mov $11, %eax
    syscall
.size _start,.-_start
.globl done
.type done,@function
done: nop
    mov $60, %eax
    xor %edi, %edi
    syscall
.size done,.-done
"#,
    ) else {
        return Ok(());
    };
    let (program, mut session) = linux(&bin, adapter, vec![])?;
    session.step_n(3)?;
    let [pid, ..] = registers(&mut session)?;
    // Field 47 is start_brk. Read the randomized base without a brk(0)
    // query in the guest, and allocate only one page.
    let stat = fs::read_to_string(format!("/proc/{pid}/stat")).expect("fixture stat");
    let base = stat
        .rsplit_once(')')
        .expect("comm")
        .1
        .split_ascii_whitespace()
        .nth(44)
        .expect("start_brk")
        .parse::<u64>()
        .expect("address")
        .next_multiple_of(PAGE);
    assert_ne!(base, 0);
    let next = base + PAGE;
    session.write_regs(parse_write_regs(
        MachineTarget::X86_SYSV,
        &[("rdi".into(), format!("{next:#x}"))].into(),
    )?)?;
    session.step_n(3)?;
    assert_eq!(registers(&mut session)?[1], next);
    let journal = session.mapping_journal()?;
    assert!(!journal.has_gap());
    assert_eq!(
        journal.mapping_at(base).expect("heap").span,
        AddrSpan {
            start: base,
            len: PAGE
        }
    );
    session.continue_to_pc(Coord {
        context: 0,
        addr: program.function_by_name("done")?.pc(),
    })?;
    let shadow = registers(&mut session)?[2] as i64;
    if shadow < 0 {
        println!("map_shadow_stack unavailable: errno {}", -shadow);
    } else {
        println!("map_shadow_stack followed by munmap: gap required");
    }
    assert_eq!(
        session.mapping_journal()?.has_gap(),
        shadow > 0,
        "map_shadow_stack: {shadow}"
    );
    Ok(())
}

const REMAP: &str = r#"
.text
.globl _start
.type _start,@function
_start:
    mov $9, %eax
    xor %edi, %edi
    mov $12288, %esi
    mov $3, %edx
    mov $0x22, %r10d
    mov $-1, %r8d
    xor %r9d, %r9d
    syscall
    mov %rax, %r12
    movl $0x11223344, 4096(%r12)
    mov $10, %eax
    lea 4096(%r12), %rdi
    mov $4096, %esi
    mov $1, %edx
    syscall
    mov $11, %eax
    inc %rdi                       /* unaligned munmap: fails without changing topology */
    syscall
    mov %rax, %r15
    mov $11, %eax
    lea 8192(%r12), %rdi
    syscall
    mov $9, %eax
    xor %edi, %edi
    xor %edx, %edx
    mov $0x22, %r10d
    syscall
    mov %rax, %r13
    mov $25, %eax                  /* move the middle page over a reservation */
    lea 4096(%r12), %rdi
    mov %esi, %edx
    mov $3, %r10d
    mov %r13, %r8
    syscall
    cmp %r13, %rax
    je done
    mov %rax, %r13
.size _start,.-_start
.globl done
.type done,@function
done:
    mov $329, %eax                 /* pkey_mprotect with no explicit key */
    mov %r12, %rdi
    mov $1, %edx
    mov $-1, %r10d
    syscall
    mov %rax, %r14
.size done,.-done
.globl protected
.type protected,@function
protected: nop
    mov $60, %eax
    xor %edi, %edi
    syscall
.size protected,.-protected
"#;

#[test]
fn linux_partial_protect_failure_unmap_remap_and_pkey() -> Result<()> {
    let Some(adapter) = adapter(LINUX_ADAPTER, LINUX_ADAPTER_ENV) else {
        return Ok(());
    };
    let dir = TempDir::new("ir-d4", "remap");
    let Some(bin) = compile(&dir, REMAP) else {
        return Ok(());
    };
    let (program, mut session) = linux(&bin, adapter, vec![])?;
    let done = program.function_by_name("done")?.pc();
    assert!(matches!(
        session
            .continue_to_pc(Coord {
                context: 0,
                addr: done
            })?
            .reason,
        StopReason::ProbeHit(_)
    ));
    let [start, dest, _, failure] = registers(&mut session)?;
    assert_eq!(failure as i64, -22);
    assert!((dest as i64) > 0, "mremap returned {}", dest as i64);
    let journal = session.mapping_journal()?;
    assert!(!journal.has_gap());
    let first = *journal.mapping_at(start).expect("first page");
    assert_eq!(first.span.len, PAGE);
    assert_eq!(first.permissions, Perm::RW);
    assert!(journal.mapping_at(start + PAGE).is_none());
    let moved = journal.mapping_at(dest).expect("moved page");
    assert_eq!(moved.backing_incarnation_id, first.backing_incarnation_id);
    assert_eq!((moved.permissions, moved.backing_offset), (Perm::R, PAGE));
    let mut protections = Vec::new();
    let mut removals = Vec::new();
    for event in journal.events() {
        if let MappingChange::ProtectionChanged { span, old, new, .. } = event.change {
            protections.push((span.start, old, new));
        }
        if let MappingChange::MappingRemoved {
            span,
            backing_incarnation_id: Some(id),
        } = event.change
            && id == first.backing_incarnation_id
        {
            removals.push(span.start);
        }
    }
    assert_eq!(removals, [start + 2 * PAGE, start + PAGE]);
    assert_eq!(protections, [(start + PAGE, Perm::RW, Perm::R)]);
    assert!(journal.events().iter().any(|e| matches!(&e.change,
        MappingChange::MappingReplaced { prior, mapping } if mapping.span.start == dest
            && prior.len() == 1 && prior[0].backing_incarnation_id != first.backing_incarnation_id)));
    let request = CodeSnapshotRequest {
        spans: vec![text(done, 1), data(dest)],
    };
    assert_eq!(
        session.capture_code(&request)?.spans()[1].bytes,
        0x11223344u32.to_le_bytes()
    );
    session.continue_to_pc(Coord {
        context: 0,
        addr: program.function_by_name("protected")?.pc(),
    })?;
    let result = registers(&mut session)?[2] as i64;
    let journal = session.mapping_journal()?;
    match result {
        0 => {
            assert_eq!(
                journal.mapping_at(start).expect("protected").permissions,
                Perm::R
            );
            assert!(
                matches!(journal.events().last().expect("pkey change").change,
                MappingChange::ProtectionChanged { old: Perm::RW, new: Perm::R, span, .. } if span.start == start)
            );
        }
        -38 => assert!(journal.has_gap()), // ENOSYS
        _ => panic!("pkey_mprotect returned {result}"),
    }
    Ok(())
}

#[test]
fn linux_failed_protection_at_a_hole_cannot_be_hidden_by_reversal() -> Result<()> {
    let Some(adapter) = adapter(LINUX_ADAPTER, LINUX_ADAPTER_ENV) else {
        return Ok(());
    };
    let dir = TempDir::new("ir-d4", "partial-protect");
    let Some(bin) = compile(
        &dir,
        r#"
.text
.globl _start
.type _start,@function
_start:
    mov $9, %eax
    xor %edi, %edi
    mov $8192, %esi
    mov $3, %edx
    mov $0x22, %r10d
    mov $-1, %r8d
    xor %r9d, %r9d
    syscall
    mov %rax, %r12
    lea 4096(%rax), %rdi
    mov $4096, %esi
    mov $11, %eax
    syscall
    mov %r12, %rdi
    mov $8192, %esi
    mov $1, %edx
    mov $-1, %r10d
    mov %r15, %rax
.size _start,.-_start
.globl protect
.type protect,@function
protect:
    syscall
    mov %rax, %r13
    mov $4096, %esi
    mov $3, %edx
    mov $10, %eax
    syscall
    mov %rax, %r14
.size protect,.-protect
.globl done
.type done,@function
done: nop
    mov $60, %eax
    xor %edi, %edi
    syscall
.size done,.-done
"#,
    ) else {
        return Ok(());
    };
    for (number, step) in [(10, false), (329, true)] {
        let (program, mut session) = linux(&bin, adapter.clone(), vec![])?;
        session.write_regs(parse_write_regs(
            MachineTarget::X86_SYSV,
            &[("r15".into(), number.to_string())].into(),
        )?)?;
        let coord = |name| -> Result<_> {
            Ok(Coord {
                context: 0,
                addr: program.function_by_name(name)?.pc(),
            })
        };
        if step {
            session.continue_to_pc(coord("protect")?)?;
            assert!(!session.mapping_journal()?.has_gap());
            session.step()?;
        }
        session.continue_to_pc(coord("done")?)?;
        let [_, result, undo, _] = registers(&mut session)?;
        assert!(result as i64 == -12 || (number == 329 && result as i64 == -38));
        assert_eq!(undo, 0);
        assert!(session.mapping_journal()?.has_gap());
    }
    Ok(())
}

#[test]
fn linux_syscall_steps_replace_identical_pages_and_downgrade_on_alias_remap() -> Result<()> {
    let Some(adapter) = adapter(LINUX_ADAPTER, LINUX_ADAPTER_ENV) else {
        return Ok(());
    };
    let dir = TempDir::new("ir-d4", "syscall-steps");
    let Some(bin) = compile(
        &dir,
        r#"
.text
.globl _start
.type _start,@function
_start:
    mov $9, %eax
    xor %edi, %edi
    mov $4096, %esi
    mov $3, %edx
    mov $0x21, %r10d               /* anonymous shared page */
    mov $-1, %r8d
    xor %r9d, %r9d
    syscall
    mov %rax, %r12
    mov %r12, %rdi
    mov $9, %eax
    mov $0x31, %r10d               /* MAP_FIXED at exactly the same VA */
    syscall
    mov $25, %eax
    mov %esi, %edx
    xor %esi, %esi                 /* old_size=0 duplicates the shared page */
    mov $1, %r10d
    syscall
    mov %rax, %r13
.size _start,.-_start
.globl done
.type done,@function
done: nop
    mov $60, %eax
    xor %edi, %edi
    syscall
.size done,.-done
"#,
    ) else {
        return Ok(());
    };
    let (program, mut session) = linux(&bin, adapter, vec![])?;
    let checkpoint = session.checkpoint()?;
    session.step_n(9)?;
    let [base, ..] = registers(&mut session)?;
    let first = *session
        .mapping_journal()?
        .mapping_at(base)
        .expect("first mapping");
    assert!(
        session.restore(&checkpoint).is_err(),
        "kernel effects cannot be undone"
    );
    session.release_checkpoint(&checkpoint)?;
    session.step_n(4)?;
    let journal = session.mapping_journal()?;
    let replacement = journal.mapping_at(base).expect("replacement");
    assert_eq!(journal.coverage(), CoverageKind::JournalObserved);
    assert_eq!(first.permissions, replacement.permissions);
    assert_eq!(first.span, replacement.span);
    assert!(replacement.backing_incarnation_id > first.backing_incarnation_id);
    assert!(
        matches!(&journal.events().last().expect("replacement event").change,
        MappingChange::MappingReplaced { prior, mapping }
            if mapping == replacement && prior[0].backing_incarnation_id == first.backing_incarnation_id)
    );
    let before = journal.next_sequence();
    let done = program.function_by_name("done")?.pc();
    session.continue_to_pc(Coord {
        context: 0,
        addr: done,
    })?;
    let [_, duplicate, ..] = registers(&mut session)?;
    assert!((duplicate as i64) > 0 && duplicate != base);
    let journal = session.mapping_journal()?;
    assert!(journal.has_gap() && journal.next_sequence() > before);
    assert_eq!(
        session
            .capture_code(&CodeSnapshotRequest {
                spans: vec![text(done, 1)]
            })?
            .coverage(),
        CoverageKind::StopBoundaryOnly
    );
    Ok(())
}

const FILE_MAPS: &str = r#"
.section .rodata
name: .asciz "coefficients"
.text
.macro map flags, dest
    mov $9, %eax
    xor %edi, %edi
    mov $4096, %esi
    mov $1, %edx
    mov $\flags, %r10d
    mov $4096, %r9d
    syscall
    mov %rax, \dest
.endm
.globl _start
.type _start,@function
_start:
    mov $319, %eax
    lea name(%rip), %rdi
    xor %esi, %esi
    syscall
    mov %rax, %r8
    mov %eax, %edi
    mov $8192, %esi
    mov $77, %eax
    syscall
    map 1, %r12
    map 1, %r13
    map 2, %r14
    mov $2, %eax
    mov 16(%rsp), %rdi
    xor %esi, %esi
    syscall
    mov %rax, %r8
    mov $87, %eax
    syscall
    map 1, %r15
.size _start,.-_start
.globl done
.type done,@function
done: nop
    mov $60, %eax
    xor %edi, %edi
    syscall
.size done,.-done
"#;

#[test]
fn linux_memfd_private_shared_and_unlinked_file_offsets() -> Result<()> {
    let Some(adapter) = adapter(LINUX_ADAPTER, LINUX_ADAPTER_ENV) else {
        return Ok(());
    };
    let dir = TempDir::new("ir-d4", "files");
    let Some(bin) = compile(&dir, FILE_MAPS) else {
        return Ok(());
    };
    let file = dir.join("coefficients");
    fs::write(&file, [0x55; 8192]).expect("backing file");
    let (program, mut session) = linux(&bin, adapter, vec![file.display().to_string()])?;
    let done = program.function_by_name("done")?.pc();
    assert!(matches!(
        session
            .continue_to_pc(Coord {
                context: 0,
                addr: done
            })?
            .reason,
        StopReason::ProbeHit(_)
    ));
    assert!(!file.exists());
    let addresses = registers(&mut session)?;
    let journal = session.mapping_journal()?;
    assert!(!journal.has_gap());
    let maps = addresses.map(|a| *journal.mapping_at(a).expect("file mapping"));
    assert!(
        maps.iter()
            .all(|m| m.backing_offset == PAGE && m.permissions == Perm::R)
    );
    let SharingEvidence::SharedBacking { backing_id } = maps[0].sharing_evidence else {
        panic!("missing memfd evidence")
    };
    assert_eq!(maps[1].sharing_evidence, maps[0].sharing_evidence);
    assert_eq!(
        maps[1].backing_incarnation_id,
        maps[0].backing_incarnation_id
    );
    assert_eq!(
        maps[2].sharing_evidence,
        SharingEvidence::PrivateFile { backing_id }
    );
    assert_ne!(
        maps[2].backing_incarnation_id,
        maps[0].backing_incarnation_id
    );
    assert!(
        matches!(maps[3].sharing_evidence, SharingEvidence::SharedBacking { backing_id: other } if other != backing_id)
    );
    let mut spans = vec![
        text(done, 1),
        data(addresses[0]),
        data(addresses[1]),
        data(addresses[3]),
    ];
    spans.sort_by_key(|r| r.span.start);
    let capture = session.capture_code(&CodeSnapshotRequest { spans })?;
    assert_eq!(capture.coverage(), CoverageKind::JournalObserved);
    assert!(
        capture
            .spans()
            .iter()
            .any(|s| s.mapping.span.start == addresses[3] && s.bytes == [0x55; 4])
    );
    assert!(
        capture.into_frozen().is_err(),
        "shared aliases must not detach"
    );
    Ok(())
}

fn gdbserver(bin: &Path) -> (ChildGuard, String) {
    let port = free_port();
    let endpoint = format!("127.0.0.1:{port}");
    let mut guard = ChildGuard(
        Command::new("/usr/bin/gdbserver")
            .arg("--once")
            .arg(&endpoint)
            .arg(bin)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .expect("gdbserver"),
    );
    wait_child_owns_port(&mut guard, port, "gdbserver").expect("listening");
    (guard, endpoint)
}

#[test]
fn gdb_v9_stop_only_and_legacy_handshake() -> Result<()> {
    let Some(adapter) = adapter(GDB_ADAPTER, GDB_ADAPTER_ENV) else {
        return Ok(());
    };
    if !available(Path::new("/usr/bin/gdbserver").is_file(), "gdbserver") {
        return Ok(());
    }
    let dir = TempDir::new("ir-d4", "gdb");
    let Some(bin) = compile(&dir, AFFINE) else {
        return Ok(());
    };
    let program = Program::<Elf64>::open_elf(&bin)?;
    let spec = GdbTargetSpec::from_elf(&program, bin.clone())?;
    let code = program.function_by_name("reference")?.pc();
    let ro = object::File::parse(spec.raw_bytes.as_slice())
        .expect("fixture ELF")
        .symbols()
        .find(|s| s.name() == Ok("packed_bias"))
        .expect("packed_bias")
        .address();
    let code_index = usize::from(ro < code);
    {
        let (_guard, endpoint) = gdbserver(&bin);
        v8(
            &mut spec.command(
                &adapter,
                &endpoint,
                None,
                5000,
                256,
                GdbClosePolicy::Kill,
                GdbVerificationPolicy::VerifiedOnly,
            ),
            &spec.expected_contract()?,
        );
    }
    let (_guard, endpoint) = gdbserver(&bin);
    let mut cfg = GdbAttachConfig::new(endpoint);
    cfg.adapter = Some(adapter);
    cfg.on_close = GdbClosePolicy::Kill;
    let mut session = Session::<Elf64, Gdb>::attach_gdb(&program, &spec, &cfg)?;
    assert_eq!(session.irpb_version()?, IrpbVersion::V9);
    let mut spans = vec![text(code, 6), data(ro)];
    spans.sort_by_key(|r| r.span.start);
    let request = CodeSnapshotRequest { spans };
    let observed = session.capture_code(&request)?;
    assert_eq!(observed.coverage(), CoverageKind::StopBoundaryOnly);
    let executable = &observed.spans()[code_index];
    let id = executable.mapping.backing_incarnation_id;
    assert_eq!(executable.mapping.permissions, Perm::RX);
    assert_eq!(
        executable.mapping.sharing_evidence,
        SharingEvidence::Unknown
    );
    assert_eq!(executable.bytes, [0x89, 0xf8, 0x83, 0xc0, 7, 0xc3]);
    assert_eq!(
        observed.spans()[1 - code_index].bytes,
        (7u32 ^ 0x55555555).to_le_bytes()
    );
    assert_eq!(observed.into_frozen()?.spans().len(), 2);
    assert!(
        session
            .capture_code(&CodeSnapshotRequest {
                spans: vec![text(ro, 4)]
            })
            .is_err()
    );
    session.step()?;
    assert!(
        session.capture_code(&request)?.spans()[code_index]
            .mapping
            .backing_incarnation_id
            > id
    );
    assert_eq!(
        session.mapping_journal()?.coverage(),
        CoverageKind::StopBoundaryOnly
    );
    Ok(())
}

fn mgba() -> Option<PathBuf> {
    if !available(
        env::var_os("MGBA_BUILD_DIR")
            .is_some_and(|p| !p.is_empty() && Path::new(&p).join("libmgba.so").is_file()),
        "MGBA_BUILD_DIR with libmgba.so",
    ) {
        return None;
    }
    adapter(MGBA_ADAPTER, MGBA_ADAPTER_ENV)
}

// Only DMA3 writes to either destination. The ARM loop never touches WRAM.
fn dma_rom() -> Vec<u8> {
    let words = [
        0xe59f_0038u32,
        0xe59f_1038,
        0xe59f_2038,
        0xe59f_3038, // ldr r0..r3, literals @ 0x100
        0xe580_1000,
        0xe580_2004,
        0xe580_3008, // DMA3 source, destination, count
        0xe59f_202c, // ldr r2, literal @ 0x110
        0xe580_1000,
        0xe580_2004,
        0xe580_3008,
        0xeaff_fffe, // second transfer; b .
    ];
    let literals = [
        0x0400_00d4u32,
        0x0800_0000,
        0x0200_2000,
        0x8400_0001,
        0x0300_4000,
    ];
    arm_rom(&words, &literals)
}

fn arm_rom(words: &[u32], literals: &[u32]) -> Vec<u8> {
    let mut rom = vec![0; 0x200];
    rom[..4].copy_from_slice(&0xea00_002eu32.to_le_bytes()); // b 0x080000c0
    rom[0xb2] = 0x96;
    for (offset, words) in [(0xc0, words), (0x100, literals)] {
        for (out, word) in rom[offset..].as_chunks_mut::<4>().0.iter_mut().zip(words) {
            out.copy_from_slice(&word.to_le_bytes());
        }
    }
    rom[0xbd] = rom[0xa0..0xbd]
        .iter()
        .fold(0u8.wrapping_sub(0x19), |n, b| n.wrapping_sub(*b));
    rom
}

#[test]
fn mgba_halt_without_interrupts_advances_frames_without_phantom_pcs() -> Result<()> {
    let Some(adapter) = mgba() else { return Ok(()) };
    let dir = TempDir::new("ir-d4", "halt");
    let rom = dir.join("halt.gba");
    let mut cfg = MgbaLaunchConfig {
        adapter: Some(adapter),
        boot_frames: 2,
        timeout_ms: 3000,
        ..Default::default()
    };
    let window = |first_frame| CoverageWindow {
        first_frame,
        frame_count: 1,
    };
    // Leave IME clear, leave IE clear, then leave both clear. A halted
    // frame has no PC entries; the instruction after the SWI cannot retire.
    for (reg, value) in [(0x0400_0200, 1), (0x0400_0208, 1), (0x0400_0200, 0)] {
        let words = [
            0xe59f_0038,
            0xe3a0_1000 | value,
            0xe1c0_10b0, // strh value, [reg]
            0xef02_0000,
            0xeaff_fffe, // BIOS Halt; b .
        ];
        fs::write(&rom, arm_rom(&words, &[reg])).expect("HALT ROM");
        let program = Program::<Gba>::open_gba(&rom, None)?;
        let mut bulk = Session::<Gba, Mgba>::launch_mgba(&program, &rom, &cfg)?;
        let first = bulk.coverage_bitmap(window(0))?;
        assert!(
            first
                .hits
                .iter()
                .any(|h| h.pc.addr == 0x0800_00cc && h.count == 1)
        );
        assert!(!first.hits.iter().any(|h| h.pc.addr == 0x0800_00d0));
        assert!(bulk.coverage_bitmap(window(1))?.hits.is_empty());
    }
    let program = Program::<Gba>::open_gba(&rom, None)?;
    cfg.boot_frames = 0;
    let mut stepped = Session::<Gba, Mgba>::launch_mgba(&program, &rom, &cfg)?;
    stepped.step()?;
    stepped.set_keys(1)?;
    stepped.step_n(8192)?;
    assert!(
        stepped.coverage_bitmap(window(0)).is_err(),
        "prefix predates the fork"
    );
    assert!(stepped.coverage_bitmap(window(1))?.hits.is_empty());
    Ok(())
}

#[test]
fn mgba_stm_wraps_within_the_initial_ewram_bank() -> Result<()> {
    let Some(adapter) = mgba() else { return Ok(()) };
    let dir = TempDir::new("ir-d4", "stm");
    let rom = dir.join("stm.gba");
    let words = [
        0xe59f_0038, // ldr r0, [pc, #0x38]
        0xe3a0_1011, // mov r1, #0x11
        0xe3a0_2022, // mov r2, #0x22
        0xe8a0_0006, // stmia r0!, {r1, r2}
        0xeaff_fffe,
    ];
    fs::write(&rom, arm_rom(&words, &[0x02ff_fffc])).expect("STM ROM");
    let program = Program::<Gba>::open_gba(&rom, None)?;
    let cfg = MgbaLaunchConfig {
        adapter: Some(adapter),
        boot_frames: 1,
        ..Default::default()
    };
    let mut session = Session::<Gba, Mgba>::launch_mgba(&program, &rom, &cfg)?;
    let pages: Vec<_> = session
        .mapping_journal()?
        .dirty_regions()
        .map(|(_, d)| d.span.start)
        .collect();
    assert_eq!(pages, [0x0200_0000, 0x0203_f000]);
    let req = CodeSnapshotRequest {
        spans: vec![
            text(0x0200_0000, 4),
            text(0x0203_fffc, 4),
            text(0x0300_0000, 4),
        ],
    };
    let bytes = session.capture_code(&req)?;
    assert_eq!(bytes.spans()[0].bytes, 0x22u32.to_le_bytes());
    assert_eq!(bytes.spans()[1].bytes, 0x11u32.to_le_bytes());
    assert_eq!(bytes.spans()[2].bytes, [0; 4]);
    Ok(())
}

#[test]
fn mgba_dma_frame_masks_capture_mirrors_and_restore() -> Result<()> {
    let Some(adapter) = mgba() else { return Ok(()) };
    let dir = TempDir::new("ir-d4", "dma");
    let rom = dir.join("dma.gba");
    fs::write(&rom, dma_rom()).expect("DMA ROM");
    let program = Program::<Gba>::open_gba(&rom, None)?;
    v8(
        Command::new(&adapter).arg("--rom").arg(&rom),
        &build_gba_contract(&program)?,
    );
    let cfg = MgbaLaunchConfig {
        adapter: Some(adapter),
        boot_frames: 1,
        ..Default::default()
    };
    let mut session = Session::<Gba, Mgba>::launch_mgba(&program, &rom, &cfg)?;
    assert_eq!(session.irpb_version()?, IrpbVersion::V9);
    let expected = [0x0200_2000, 0x0300_4000];
    let journal = session.mapping_journal()?;
    assert_eq!(journal.coverage(), CoverageKind::JournalObserved);
    let dirty: Vec<_> = journal.dirty_regions().map(|(_, d)| d.span).collect();
    assert_eq!(dirty, expected.map(|start| AddrSpan { start, len: PAGE }));
    let seq = journal.next_sequence();
    assert_eq!(seq, 1 + journal.events().len() as u64);
    assert_eq!(session.mapping_journal()?.next_sequence(), seq);
    let req = CodeSnapshotRequest {
        spans: expected.map(|start| text(start, 4)).to_vec(),
    };
    let captured = session.capture_code(&req)?;
    assert_eq!(captured.coverage(), CoverageKind::JournalObserved);
    assert!(
        captured
            .spans()
            .iter()
            .all(|s| s.bytes == 0xea00_002eu32.to_le_bytes())
    );
    assert_eq!(captured.into_frozen()?.spans().len(), 2);
    let aliases = CodeSnapshotRequest {
        spans: vec![text(0x0800_0000, 4), text(0x0a00_0000, 4)],
    };
    let raw = session.capture_code(&aliases)?;
    assert_eq!(raw.spans()[0].bytes, raw.spans()[1].bytes);
    assert!(raw.into_frozen().is_err());
    let window = CoverageWindow {
        first_frame: 0,
        frame_count: 1,
    };
    let frame = session.coverage_bitmap(window)?;
    assert!(
        frame
            .hits
            .iter()
            .any(|h| h.pc.addr == 0x0800_00ec && h.count > 1)
    );
    assert!(
        session
            .coverage_bitmap(CoverageWindow {
                first_frame: 1,
                frame_count: 1
            })
            .is_err()
    );
    let cp = session.checkpoint()?;
    session.write_memory(0x0200_2000, vec![0x11; 4])?;
    let branch = session.mapping_journal()?;
    assert_eq!(
        branch
            .dirty_regions()
            .map(|(_, d)| d.span.start)
            .collect::<Vec<_>>(),
        [expected[0]]
    );
    let next = branch.next_sequence();
    assert!(next > seq);
    session.restore(&cp)?;
    let restored = session.mapping_journal()?;
    assert_eq!(
        restored.next_sequence(),
        next + restored.events().len() as u64
    );
    assert!(!restored.has_gap());
    assert!(session.coverage_bitmap(window).is_err());
    assert_eq!(
        session.capture_code(&req)?.spans()[0].bytes,
        0xea00_002eu32.to_le_bytes()
    );
    session.release_checkpoint(&cp)?;

    // Leave the write's mapping drain pending when set_keys forks again.
    // The dirty page must stay in the write branch, without a sequence gap.
    let before = session.mapping_journal()?.next_sequence();
    session.write_memory(0x0200_2000, vec![0x22; 4])?;
    session.set_keys(1)?;
    let keyed = session.mapping_journal()?;
    assert!(!keyed.has_gap());
    assert_eq!(keyed.dirty_regions().count(), 0);
    assert!(keyed.next_sequence() > before + keyed.events().len() as u64);
    Ok(())
}

#[test]
fn emerald_idle_vs_start_same_frames() -> Result<()> {
    let Some(adapter) = mgba() else { return Ok(()) };
    let rom = env::var_os("POKEEMERALD_DIR")
        .filter(|p| !p.is_empty())
        .map(|p| PathBuf::from(p).join("pokeemerald.gba"));
    if !available(
        rom.as_ref().is_some_and(|p| p.is_file()),
        "POKEEMERALD_DIR/pokeemerald.gba",
    ) {
        return Ok(());
    }
    let rom = rom.expect("checked ROM");
    let program = Program::<Gba>::open_gba(&rom, None)?;
    let record = |keys| -> Result<_> {
        let cfg = MgbaLaunchConfig {
            adapter: Some(adapter.clone()),
            boot_frames: 212,
            timeout_ms: 30_000,
            rtc_epoch: Some(RtcEpoch::new(1_710_053_999)?),
            keys,
            ..Default::default()
        };
        let mut session = Session::<Gba, Mgba>::launch_mgba(&program, &rom, &cfg)?;
        let journal = session.mapping_journal()?;
        assert_eq!(journal.coverage(), CoverageKind::JournalObserved);
        for base in [0x0200_0000, 0x0300_0000] {
            assert!(
                journal
                    .dirty_regions()
                    .any(|(_, d)| d.span.start >> 24 == base >> 24
                        && d.span.len == PAGE
                        && d.span.start.is_multiple_of(PAGE))
            );
        }
        let prefix = session.coverage_bitmap(CoverageWindow {
            first_frame: 198,
            frame_count: 2,
        })?;
        let window = session.coverage_bitmap(CoverageWindow {
            first_frame: 200,
            frame_count: 12,
        })?;
        assert!(!prefix.hits.is_empty() && !window.hits.is_empty());
        assert!(window.hits.len() <= ir_protocol::MAX_COVERAGE_HITS);
        Ok((prefix, window))
    };
    let (before_idle, idle) = record(None)?;
    let (before_start, start) = record(Some(KeysSource::Inline("200-211:Start".into())))?;
    assert_eq!(
        before_idle, before_start,
        "identical pre-input windows must replay exactly"
    );
    let delta = diff_coverage(MachineTarget::GBA, &idle, &start).expect("equal windows");
    let new = delta.iter().filter(|d| d.newly_hit()).count();
    let rom_hits = delta
        .iter()
        .filter(|d| {
            d.newly_hit() && d.pc.context == 1 && (0x0800_0000..0x0a00_0000).contains(&d.pc.addr)
        })
        .count();
    assert!(
        rom_hits > 0 && delta[0].newly_hit(),
        "Start must select new Thumb code in ROM"
    );
    assert!(delta.iter().all(|d| d.active > d.baseline));
    println!(
        "Emerald frames 200..212: idle={} Start={} positive_delta={} newly_hit={} new_Thumb_ROM={} top={:#x} (+{})",
        idle.hits.len(),
        start.hits.len(),
        delta.len(),
        new,
        rom_hits,
        delta[0].pc.addr,
        delta[0].increase()
    );
    Ok(())
}
