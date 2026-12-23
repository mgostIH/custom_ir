//! Live end-to-end conformance tests against local `qemu-x86_64 -g` and `qemu-mips -g`.
use std::{
    net::TcpListener,
    path::Path,
    process::{Child, Command, Stdio},
    thread,
    time::{Duration, Instant},
};

use ir_gdb_adapter::{
    AttestSpan, CloseMode, GdbConfig, GdbMachine, RegLayout, RspClient, attest::file_sha1,
    attest_remote, xml::fetch_target_xml,
};
use ir_protocol::{
    ImageContract, MachineTarget, ObservableMachine, ProbeMode, ProbeSpec, RunUntil, StateQuery,
    StopReason, Trigger,
};

fn free_port() -> u16 {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind ephemeral port");
    listener.local_addr().expect("local_addr").port()
}

fn connect_with_retry(endpoint: &str, deadline: Instant) -> RspClient {
    let mut last_err = String::new();
    while Instant::now() < deadline {
        match RspClient::connect(endpoint, Duration::from_secs(3)) {
            Ok(c) => return c,
            Err(e) => {
                last_err = e;
                thread::sleep(Duration::from_millis(25));
            }
        }
    }
    panic!("failed connecting to QEMU GDB stub at {endpoint}: {last_err}");
}

struct ChildGuard(Child);
impl Drop for ChildGuard {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn mips_be_exit_elf(code: u32) -> Vec<u8> {
    // Minimal 32-bit MSB MIPS-I static Linux ELF loaded at 0x0040_0000.
    // Code at offset 0x100 (VA 0x0040_0100):
    //   addiu $v0, $zero, 4001  (SYS_exit)
    //   addiu $a0, $zero, code
    //   syscall
    let mut buf = vec![0u8; 0x140];
    // ELF header (52 bytes)
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 1; // ELFCLASS32
    buf[5] = 2; // ELFDATA2MSB
    buf[6] = 1; // EV_CURRENT
    buf[16..18].copy_from_slice(&2u16.to_be_bytes()); // ET_EXEC
    buf[18..20].copy_from_slice(&8u16.to_be_bytes()); // EM_MIPS
    buf[20..24].copy_from_slice(&1u32.to_be_bytes()); // EV_CURRENT
    buf[24..28].copy_from_slice(&0x0040_0100u32.to_be_bytes()); // e_entry
    buf[28..32].copy_from_slice(&52u32.to_be_bytes()); // e_phoff
    buf[36..40].copy_from_slice(&0x5000_1000u32.to_be_bytes()); // e_flags (MIPS32, o32)
    buf[40..42].copy_from_slice(&52u16.to_be_bytes()); // e_ehsize
    buf[42..44].copy_from_slice(&32u16.to_be_bytes()); // e_phentsize
    buf[44..46].copy_from_slice(&1u16.to_be_bytes()); // e_phnum

    // Program header (PT_LOAD, PF_R | PF_X)
    let ph = 52;
    buf[ph..ph + 4].copy_from_slice(&1u32.to_be_bytes()); // PT_LOAD
    buf[ph + 4..ph + 8].copy_from_slice(&0u32.to_be_bytes()); // p_offset
    buf[ph + 8..ph + 12].copy_from_slice(&0x0040_0000u32.to_be_bytes()); // p_vaddr
    buf[ph + 12..ph + 16].copy_from_slice(&0x0040_0000u32.to_be_bytes()); // p_paddr
    let total_len = buf.len() as u32;
    buf[ph + 16..ph + 20].copy_from_slice(&total_len.to_be_bytes()); // p_filesz
    buf[ph + 20..ph + 24].copy_from_slice(&total_len.to_be_bytes()); // p_memsz
    buf[ph + 24..ph + 28].copy_from_slice(&5u32.to_be_bytes()); // PF_R | PF_X
    buf[ph + 28..ph + 32].copy_from_slice(&0x1000u32.to_be_bytes()); // p_align

    // Code at 0x100
    let c = 0x100;
    let insns = [
        0x2402_0fa1u32,           // addiu $v0, $zero, 4001
        0x2404_0000u32 | (code & 0xffff), // addiu $a0, $zero, code
        0x0000_000cu32,           // syscall
        0x03e0_0008u32,           // jr $ra
        0x0000_0000u32,           // nop
    ];
    for (i, w) in insns.iter().enumerate() {
        buf[c + i * 4..c + i * 4 + 4].copy_from_slice(&w.to_be_bytes());
    }
    buf
}

#[test]
fn live_qemu_x86_64_attest_snapshot_probe_and_exit() {
    if !Path::new("/usr/bin/qemu-x86_64").is_file() || !Path::new("/usr/bin/cc").is_file() {
        eprintln!("skipping live qemu-x86_64 test: tools missing");
        return;
    }
    let dir = std::env::temp_dir().join(format!("ir-gdb-qemu-x86-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let src = dir.join("prog.c");
    let bin = dir.join("prog");
    std::fs::write(
        &src,
        "int add1(int x) { return x + 1; }\nint main(void) { int (*fp)(int) = add1; return fp(41) - 42; }\n",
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

    let raw = std::fs::read(&bin).expect("read elf");
    // Locate executable segment via minimal ELF64 parser (zero extra crate dep).
    let phoff = u64::from_le_bytes(raw[32..40].try_into().expect("phoff")) as usize;
    let phentsize = u16::from_le_bytes(raw[54..56].try_into().expect("phentsize")) as usize;
    let phnum = u16::from_le_bytes(raw[56..58].try_into().expect("phnum")) as usize;
    let entry = u64::from_le_bytes(raw[24..32].try_into().expect("entry"));
    let mut exec_span = None;
    for i in 0..phnum {
        let p = phoff + i * phentsize;
        let p_type = u32::from_le_bytes(raw[p..p + 4].try_into().expect("p_type"));
        let p_flags = u32::from_le_bytes(raw[p + 4..p + 8].try_into().expect("p_flags"));
        let p_offset = u64::from_le_bytes(raw[p + 8..p + 16].try_into().expect("p_offset"));
        let p_vaddr = u64::from_le_bytes(raw[p + 16..p + 24].try_into().expect("p_vaddr"));
        let p_filesz = u64::from_le_bytes(raw[p + 32..p + 40].try_into().expect("p_filesz"));
        if p_type == 1 && (p_flags & 1) != 0 && p_filesz > 0 {
            exec_span = Some(AttestSpan {
                file_offset: p_offset,
                static_va: p_vaddr,
                len: p_filesz,
            });
            break;
        }
    }
    let exec_span = exec_span.expect("exec segment");
    let (sha1, _) = file_sha1(&bin).expect("sha1");

    let port = free_port();
    let child = Command::new("/usr/bin/qemu-x86_64")
        .args(["-g", &port.to_string()])
        .arg(&bin)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn qemu-x86_64");
    let _guard = ChildGuard(child);

    let endpoint = format!("127.0.0.1:{port}");
    let mut client = connect_with_retry(&endpoint, Instant::now() + Duration::from_secs(5));
    let xml = fetch_target_xml(&mut client).expect("fetch target XML");
    let layout = RegLayout::from_target_and_xml(MachineTarget::X86_SYSV, xml.as_deref()).expect("layout");
    let remote = attest_remote(&mut client, &bin, sha1, 0, Some(0), &[exec_span]).expect("attest");
    let mut machine = GdbMachine::new(
        client,
        GdbConfig {
            contract: ImageContract {
                target: MachineTarget::X86_SYSV,
                sha1,
                placement: remote.placement,
            },
            objects: remote.objects,
            exec_spans: remote.exec_spans_runtime,
            probe_spans: vec![],
            reverify_spans: remote.reverify_spans,
            attestation: remote.attestation,
            layout,
            max_events: 128,
            close_mode: CloseMode::Kill,
        },
    );
    // Dynamic ELF starts inside ld-linux; set a breakpoint at the program's
    // entry point, continue there, verify RIP == entry, then run to Exit(0).
    let entry_bp = machine
        .install(ProbeSpec {
            trigger: Trigger::Exec(ir_protocol::Coord { context: 0, addr: entry }),
            projections: vec![],
            mode: ProbeMode::Break,
        })
        .expect("install bp");
    let hit = machine.run(RunUntil::Trigger(entry_bp)).expect("hit entry");
    assert_eq!(hit.reason, StopReason::ProbeHit(entry_bp), "{hit:?}");
    let snap = machine
        .snapshot(&StateQuery {
            regs: vec![ir_protocol::registers::x86::RIP, ir_protocol::registers::x86::RSP],
            mem_spans: vec![],
        })
        .expect("snapshot");
    assert_eq!(snap.regs[&ir_protocol::registers::x86::RIP].low_u64(), entry);
    let _ = machine.remove(entry_bp);
    let stop = machine.run(RunUntil::Exit).expect("run exit");
    assert_eq!(stop.reason, StopReason::Exited(0), "{stop:?}");

    // Negative check: wrong local bytes must be refused by attestation.
    let bad_bin = dir.join("bad.elf");
    let mut bad = raw;
    let flip = exec_span.file_offset as usize;
    bad[flip] ^= 0xff;
    std::fs::write(&bad_bin, &bad).expect("write bad");
    let (bad_sha1, _) = file_sha1(&bad_bin).expect("bad sha1");
    let port2 = free_port();
    let child2 = Command::new("/usr/bin/qemu-x86_64")
        .args(["-g", &port2.to_string()])
        .arg(&bin)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn qemu-x86_64 2");
    let _guard2 = ChildGuard(child2);
    let mut c2 = connect_with_retry(&format!("127.0.0.1:{port2}"), Instant::now() + Duration::from_secs(5));
    let err = attest_remote(&mut c2, &bad_bin, bad_sha1, 0, Some(0), &[exec_span])
        .expect_err("must reject wrong image");
    assert!(err.contains("do not match"), "{err}");
    let _ = c2.kill();
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn live_qemu_mips_be_attest_snapshot_and_exit() {
    if !Path::new("/usr/bin/qemu-mips").is_file() {
        eprintln!("skipping live qemu-mips test: qemu-mips missing");
        return;
    }
    let dir = std::env::temp_dir().join(format!("ir-gdb-qemu-mips-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let bin = dir.join("mips_exit.elf");
    let raw = mips_be_exit_elf(7);
    std::fs::write(&bin, &raw).expect("write mips elf");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&bin, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    }
    let (sha1, _) = file_sha1(&bin).expect("sha1");
    let exec_span = AttestSpan {
        file_offset: 0x100,
        static_va: 0x0040_0100,
        len: 20,
    };

    let port = free_port();
    let child = Command::new("/usr/bin/qemu-mips")
        .args(["-g", &port.to_string()])
        .arg(&bin)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn qemu-mips");
    let _guard = ChildGuard(child);

    let endpoint = format!("127.0.0.1:{port}");
    let mut client = connect_with_retry(&endpoint, Instant::now() + Duration::from_secs(5));
    let xml = fetch_target_xml(&mut client).expect("fetch mips target XML");
    let layout = RegLayout::from_target_and_xml(MachineTarget::MIPS_O32, xml.as_deref()).expect("layout");
    let remote = attest_remote(&mut client, &bin, sha1, 0x0040_0100, Some(0x0040_0100), &[exec_span])
        .expect("mips attest");
    let mut machine = GdbMachine::new(
        client,
        GdbConfig {
            contract: ImageContract {
                target: MachineTarget::MIPS_O32,
                sha1,
                placement: remote.placement,
            },
            objects: remote.objects,
            exec_spans: remote.exec_spans_runtime,
            probe_spans: vec![],
            reverify_spans: remote.reverify_spans,
            attestation: remote.attestation,
            layout,
            max_events: 64,
            close_mode: CloseMode::Kill,
        },
    );
    let snap = machine
        .snapshot(&StateQuery {
            regs: vec![ir_protocol::RegId(34)], // $pc
            mem_spans: vec![],
        })
        .expect("mips snapshot");
    assert_eq!(snap.regs[&ir_protocol::RegId(34)].low_u64(), 0x0040_0100);
    let stop = machine.run(RunUntil::Exit).expect("mips exit");
    assert_eq!(stop.reason, StopReason::Exited(7), "{stop:?}");
    let _ = std::fs::remove_dir_all(&dir);
}
