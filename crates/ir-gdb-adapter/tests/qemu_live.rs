//! Live end-to-end conformance tests against local `qemu-x86_64 -g`, `qemu-mips -g`, and `qemu-arm -g`.
use std::{
    collections::BTreeMap,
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
    AddrSpan, Bits, EvidenceLevel, ImageContract, MachineTarget, MemSpanQuery, MutableMachine,
    ObservableMachine, ProbeMode, ProbeSpec, RegId, RunUntil, StateDelta, StateQuery, StopReason,
    Trigger, Width,
};

fn free_port() -> u16 {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind ephemeral port");
    listener.local_addr().expect("local_addr").port()
}

fn child_socket_inodes(pid: u32) -> std::collections::BTreeSet<String> {
    let mut inodes = std::collections::BTreeSet::new();
    let Ok(entries) = std::fs::read_dir(format!("/proc/{pid}/fd")) else {
        return inodes;
    };
    for entry in entries.flatten() {
        if let Ok(target) = std::fs::read_link(entry.path())
            && let Some(s) = target.to_str()
            && let Some(rest) = s.strip_prefix("socket:[")
            && let Some(inode) = rest.strip_suffix(']')
        {
            inodes.insert(inode.to_owned());
        }
    }
    inodes
}

fn proc_tcp_owns_port(path: &str, port: u16, inodes: &std::collections::BTreeSet<String>) -> bool {
    let Ok(text) = std::fs::read_to_string(path) else {
        return false;
    };
    let port_suffix = format!(":{port:04X}");
    for line in text.lines().skip(1) {
        let cols: Vec<&str> = line.split_whitespace().collect();
        if cols.len() >= 10
            && cols[1].ends_with(&port_suffix)
            && cols[3] == "0A"
            && inodes.contains(cols[9])
        {
            return true;
        }
    }
    false
}

fn spawn_qemu_and_connect(qemu_bin: &str, target_bin: &Path) -> (ChildGuard, RspClient) {
    let mut last_err = String::new();
    for _ in 0..5 {
        let port = free_port();
        let child = Command::new(qemu_bin)
            .args(["-g", &port.to_string()])
            .arg(target_bin)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap_or_else(|e| panic!("spawn {qemu_bin}: {e}"));
        let mut guard = ChildGuard(child);
        let pid = guard.0.id();
        let deadline = Instant::now() + Duration::from_secs(5);
        let ready = loop {
            if let Ok(Some(status)) = guard.0.try_wait() {
                last_err = format!("{qemu_bin} exited early ({status}) on port {port}");
                break false;
            }
            let inodes = child_socket_inodes(pid);
            if !inodes.is_empty()
                && (proc_tcp_owns_port("/proc/net/tcp", port, &inodes)
                    || proc_tcp_owns_port("/proc/net/tcp6", port, &inodes))
            {
                break true;
            }
            if Instant::now() >= deadline {
                last_err = format!("{qemu_bin} pid {pid} did not own LISTEN port {port} within 5s");
                break false;
            }
            thread::sleep(Duration::from_millis(10));
        };
        if ready {
            let client = connect_with_retry(&format!("127.0.0.1:{port}"), Instant::now() + Duration::from_secs(5));
            return (guard, client);
        }
        drop(guard);
    }
    panic!("failed starting {qemu_bin} with owned GDB listener: {last_err}");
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

struct TempDirGuard(std::path::PathBuf);
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn mips_be_exit_elf(code: u32) -> Vec<u8> {
    // Minimal 32-bit MSB MIPS-I static Linux ELF loaded at 0x0040_0000 (RX)
    // plus a writable data page at 0x0041_0000 (RW) for live mutation/readback.
    // Code at offset 0x100 (VA 0x0040_0100):
    //   addiu $v0, $zero, 4001  (SYS_exit)
    //   addiu $a0, $zero, code
    //   syscall
    let mut buf = vec![0u8; 0x1010];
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
    buf[44..46].copy_from_slice(&2u16.to_be_bytes()); // e_phnum

    // Program header 0 (PT_LOAD, PF_R | PF_X)
    let ph = 52;
    buf[ph..ph + 4].copy_from_slice(&1u32.to_be_bytes()); // PT_LOAD
    buf[ph + 4..ph + 8].copy_from_slice(&0u32.to_be_bytes()); // p_offset
    buf[ph + 8..ph + 12].copy_from_slice(&0x0040_0000u32.to_be_bytes()); // p_vaddr
    buf[ph + 12..ph + 16].copy_from_slice(&0x0040_0000u32.to_be_bytes()); // p_paddr
    buf[ph + 16..ph + 20].copy_from_slice(&0x140u32.to_be_bytes()); // p_filesz
    buf[ph + 20..ph + 24].copy_from_slice(&0x140u32.to_be_bytes()); // p_memsz
    buf[ph + 24..ph + 28].copy_from_slice(&5u32.to_be_bytes()); // PF_R | PF_X
    buf[ph + 28..ph + 32].copy_from_slice(&0x1000u32.to_be_bytes()); // p_align

    // Program header 1 (PT_LOAD, PF_R | PF_W)
    let ph1 = 52 + 32;
    buf[ph1..ph1 + 4].copy_from_slice(&1u32.to_be_bytes()); // PT_LOAD
    buf[ph1 + 4..ph1 + 8].copy_from_slice(&0x1000u32.to_be_bytes()); // p_offset
    buf[ph1 + 8..ph1 + 12].copy_from_slice(&0x0041_0000u32.to_be_bytes()); // p_vaddr
    buf[ph1 + 12..ph1 + 16].copy_from_slice(&0x0041_0000u32.to_be_bytes()); // p_paddr
    buf[ph1 + 16..ph1 + 20].copy_from_slice(&0x10u32.to_be_bytes()); // p_filesz
    buf[ph1 + 20..ph1 + 24].copy_from_slice(&0x10u32.to_be_bytes()); // p_memsz
    buf[ph1 + 24..ph1 + 28].copy_from_slice(&6u32.to_be_bytes()); // PF_R | PF_W
    buf[ph1 + 28..ph1 + 32].copy_from_slice(&0x1000u32.to_be_bytes()); // p_align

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
    buf[0x1000..0x1004].copy_from_slice(&0x1122_3344u32.to_be_bytes());
    buf
}

fn arm_le_thumb_exit_elf(code: u8) -> Vec<u8> {
    // Minimal 32-bit LSB ARM EABI5 static Linux ELF loaded at 0x0001_0000 (RX)
    // plus a writable data page at 0x0002_0000 (RW).
    // ARM entry @ 0x0001_0100:
    //   add r1, pc, #1    (0x0001_0108 | 1, since ARM pc = cur + 8)
    //   bx  r1            (enter Thumb)
    // Thumb @ 0x0001_0108:
    //   movs r7, #1       (SYS_exit)
    //   movs r0, #code
    //   svc  #0
    let mut buf = vec![0u8; 0x1010];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 1; // ELFCLASS32
    buf[5] = 1; // ELFDATA2LSB
    buf[6] = 1; // EV_CURRENT
    buf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    buf[18..20].copy_from_slice(&40u16.to_le_bytes()); // EM_ARM
    buf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    buf[24..28].copy_from_slice(&0x0001_0100u32.to_le_bytes()); // e_entry
    buf[28..32].copy_from_slice(&52u32.to_le_bytes()); // e_phoff
    buf[36..40].copy_from_slice(&0x0500_0200u32.to_le_bytes()); // e_flags (EABI5 soft-float)
    buf[40..42].copy_from_slice(&52u16.to_le_bytes()); // e_ehsize
    buf[42..44].copy_from_slice(&32u16.to_le_bytes()); // e_phentsize
    buf[44..46].copy_from_slice(&2u16.to_le_bytes()); // e_phnum

    // Program header 0 (PT_LOAD, PF_R | PF_X)
    let ph = 52;
    buf[ph..ph + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[ph + 4..ph + 8].copy_from_slice(&0u32.to_le_bytes());
    buf[ph + 8..ph + 12].copy_from_slice(&0x0001_0000u32.to_le_bytes());
    buf[ph + 12..ph + 16].copy_from_slice(&0x0001_0000u32.to_le_bytes());
    buf[ph + 16..ph + 20].copy_from_slice(&0x120u32.to_le_bytes());
    buf[ph + 20..ph + 24].copy_from_slice(&0x120u32.to_le_bytes());
    buf[ph + 24..ph + 28].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    buf[ph + 28..ph + 32].copy_from_slice(&0x1000u32.to_le_bytes());

    // Program header 1 (PT_LOAD, PF_R | PF_W)
    let ph1 = 52 + 32;
    buf[ph1..ph1 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[ph1 + 4..ph1 + 8].copy_from_slice(&0x1000u32.to_le_bytes());
    buf[ph1 + 8..ph1 + 12].copy_from_slice(&0x0002_0000u32.to_le_bytes());
    buf[ph1 + 12..ph1 + 16].copy_from_slice(&0x0002_0000u32.to_le_bytes());
    buf[ph1 + 16..ph1 + 20].copy_from_slice(&0x10u32.to_le_bytes());
    buf[ph1 + 20..ph1 + 24].copy_from_slice(&0x10u32.to_le_bytes());
    buf[ph1 + 24..ph1 + 28].copy_from_slice(&6u32.to_le_bytes()); // PF_R | PF_W
    buf[ph1 + 28..ph1 + 32].copy_from_slice(&0x1000u32.to_le_bytes());

    // ARM @ 0x100: add r1, pc, #1; bx r1
    buf[0x100..0x104].copy_from_slice(&0xe28f_1001u32.to_le_bytes());
    buf[0x104..0x108].copy_from_slice(&0xe12f_ff11u32.to_le_bytes());
    // Thumb @ 0x108: movs r7, #1; movs r0, #code; svc #0; b .
    buf[0x108..0x10a].copy_from_slice(&0x2701u16.to_le_bytes());
    buf[0x10a..0x10c].copy_from_slice(&(0x2000u16 | u16::from(code)).to_le_bytes());
    buf[0x10c..0x10e].copy_from_slice(&0xdf00u16.to_le_bytes());
    buf[0x10e..0x110].copy_from_slice(&0xe7feu16.to_le_bytes());
    buf[0x1000..0x1004].copy_from_slice(&0x1122_3344u32.to_le_bytes());
    buf
}

fn require_live() -> bool {
    std::env::var_os("CUSTOM_IR_REQUIRE_LIVE").is_some_and(|v| v == "1")
}

#[test]
fn live_qemu_x86_64_attest_snapshot_probe_and_exit() {
    if !Path::new("/usr/bin/qemu-x86_64").is_file() || !Path::new("/usr/bin/cc").is_file() {
        assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires qemu-x86_64 and cc");
        eprintln!("skipping live qemu-x86_64 test: tools missing");
        return;
    }
    let dir = std::env::temp_dir().join(format!("ir-gdb-qemu-x86-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let _dir_guard = TempDirGuard(dir.clone());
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

    // 1. Bounded repeated attach/inspect/close sessions (verifying clean reaping).
    for _ in 0..3 {
        let (_guard, mut c) = spawn_qemu_and_connect("/usr/bin/qemu-x86_64", &bin);
        let xml = fetch_target_xml(&mut c).expect("fetch target XML");
        let layout = RegLayout::from_target_and_xml(MachineTarget::X86_SYSV, xml.as_deref()).expect("layout");
        let remote = attest_remote(&mut c, &bin, sha1, 0, Some(0), &[exec_span]).expect("attest");
        let mut m = GdbMachine::new(
            c,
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
                max_events: 64,
                close_mode: CloseMode::Kill,
            },
        );
        let snap = m
            .snapshot(&StateQuery {
                regs: vec![ir_protocol::registers::x86::RIP],
                mem_spans: vec![],
            })
            .expect("repeat snapshot");
        assert_ne!(snap.regs[&ir_protocol::registers::x86::RIP].low_u64(), 0);
        drop(m);
    }

    // 2. Full breakpoint lifecycle, data-only mutation/readback, and honest exit downgrade.
    let (_guard, mut client) = spawn_qemu_and_connect("/usr/bin/qemu-x86_64", &bin);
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
    let entry_bp = machine
        .install(ProbeSpec {
            trigger: Trigger::Exec(ir_protocol::Coord { context: 0, addr: entry }),
            projections: vec![],
            mode: ProbeMode::Break,
        })
        .expect("install bp");
    let hit = machine.run(RunUntil::Trigger(entry_bp)).expect("hit entry");
    assert_eq!(hit.reason, StopReason::ProbeHit(entry_bp), "{hit:?}");
    assert_eq!(machine.attestation().evidence_level, EvidenceLevel::VerifiedAtStop);
    assert_eq!(machine.attestation().code_generation.0, 0);
    let snap = machine
        .snapshot(&StateQuery {
            regs: vec![ir_protocol::registers::x86::RIP, ir_protocol::registers::x86::RSP, RegId(0)],
            mem_spans: vec![],
        })
        .expect("snapshot");
    let rsp = snap.regs[&ir_protocol::registers::x86::RSP].low_u64();
    assert_eq!(snap.regs[&ir_protocol::registers::x86::RIP].low_u64(), entry);

    // Data-only register + stack RAM mutation keeps code_generation == 0 and reads back cleanly.
    let stack_slot = rsp - 64;
    let payload = 0x0102_0304_0506_0708u64.to_le_bytes().to_vec();
    machine
        .apply(&StateDelta {
            regs: BTreeMap::from([(RegId(0), Bits::from_u64(Width::B64, 0xdead_beef_cafe_babe))]),
            mem: vec![(stack_slot, payload.clone())],
            inputs: BTreeMap::new(),
        })
        .expect("data-only mutate");
    assert_eq!(machine.attestation().code_generation.0, 0);
    let after_data = machine
        .snapshot(&StateQuery {
            regs: vec![RegId(0)],
            mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(stack_slot, 8).expect("span"))],
        })
        .expect("readback after data mutate");
    assert_eq!(after_data.regs[&RegId(0)].low_u64(), 0xdead_beef_cafe_babe);
    assert_eq!(after_data.mem.read_exact(stack_slot, 8).expect("stack bytes"), payload);

    machine.remove(entry_bp).expect("remove bp");
    let stop = machine.run(RunUntil::Exit).expect("run exit");
    assert_eq!(stop.reason, StopReason::Exited(0), "{stop:?}");
    assert_eq!(
        machine.attestation().evidence_level,
        EvidenceLevel::Unverified,
        "exit must honestly downgrade VerifiedAtStop to Unverified"
    );

    // 3. Code mutation + readback + revert bumps code_generation and sets Diverged.
    let (_guard_code, mut c_code) = spawn_qemu_and_connect("/usr/bin/qemu-x86_64", &bin);
    let xml_code = fetch_target_xml(&mut c_code).expect("xml");
    let layout_code = RegLayout::from_target_and_xml(MachineTarget::X86_SYSV, xml_code.as_deref()).expect("layout");
    let rem_code = attest_remote(&mut c_code, &bin, sha1, 0, Some(0), &[exec_span]).expect("attest");
    let mut m_code = GdbMachine::new(
        c_code,
        GdbConfig {
            contract: ImageContract {
                target: MachineTarget::X86_SYSV,
                sha1,
                placement: rem_code.placement,
            },
            objects: rem_code.objects,
            exec_spans: rem_code.exec_spans_runtime,
            probe_spans: vec![],
            reverify_spans: rem_code.reverify_spans,
            attestation: rem_code.attestation,
            layout: layout_code,
            max_events: 64,
            close_mode: CloseMode::Kill,
        },
    );
    let bp_code = m_code
        .install(ProbeSpec {
            trigger: Trigger::Exec(ir_protocol::Coord { context: 0, addr: entry }),
            projections: vec![],
            mode: ProbeMode::Break,
        })
        .expect("bp");
    assert_eq!(m_code.run(RunUntil::Trigger(bp_code)).expect("hit").reason, StopReason::ProbeHit(bp_code));
    m_code.remove(bp_code).expect("rm bp");
    let orig_byte = m_code
        .snapshot(&StateQuery {
            regs: vec![],
            mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(entry, 1).expect("entry byte"))],
        })
        .expect("orig byte")
        .mem
        .read_exact(entry, 1)
        .expect("read orig");
    let patched_byte = vec![orig_byte[0] ^ 0xff];
    m_code
        .apply(&StateDelta {
            regs: BTreeMap::new(),
            mem: vec![(entry, patched_byte.clone())],
            inputs: BTreeMap::new(),
        })
        .expect("patch code byte");
    assert_eq!(m_code.attestation().evidence_level, EvidenceLevel::Diverged);
    assert_eq!(m_code.attestation().code_generation.0, 1);
    let read_patched = m_code
        .snapshot(&StateQuery {
            regs: vec![],
            mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(entry, 1).expect("entry byte"))],
        })
        .expect("read patched")
        .mem
        .read_exact(entry, 1)
        .expect("bytes");
    assert_eq!(read_patched, patched_byte);
    m_code
        .apply(&StateDelta {
            regs: BTreeMap::new(),
            mem: vec![(entry, orig_byte.clone())],
            inputs: BTreeMap::new(),
        })
        .expect("revert code byte");
    assert_eq!(m_code.attestation().code_generation.0, 2);
    let read_reverted = m_code
        .snapshot(&StateQuery {
            regs: vec![],
            mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(entry, 1).expect("entry byte"))],
        })
        .expect("read reverted")
        .mem
        .read_exact(entry, 1)
        .expect("bytes");
    assert_eq!(read_reverted, orig_byte);
    drop(m_code);

    // 4. Negative check: wrong local bytes must be refused by attestation.
    let bad_bin = dir.join("bad.elf");
    let mut bad = raw;
    let flip = exec_span.file_offset as usize;
    bad[flip] ^= 0xff;
    std::fs::write(&bad_bin, &bad).expect("write bad");
    let (bad_sha1, _) = file_sha1(&bad_bin).expect("bad sha1");
    let (_guard2, mut c2) = spawn_qemu_and_connect("/usr/bin/qemu-x86_64", &bin);
    let err = attest_remote(&mut c2, &bad_bin, bad_sha1, 0, Some(0), &[exec_span])
        .expect_err("must reject wrong image");
    assert!(err.contains("do not match"), "{err}");
    let _ = c2.kill();
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn live_qemu_mips_be_attest_snapshot_and_exit() {
    if !Path::new("/usr/bin/qemu-mips").is_file() {
        assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires qemu-mips");
        eprintln!("skipping live qemu-mips test: qemu-mips missing");
        return;
    }
    let dir = std::env::temp_dir().join(format!("ir-gdb-qemu-mips-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let _dir_guard = TempDirGuard(dir.clone());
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

    // 1. Bounded repeated attach/inspect/close sessions on MIPS BE.
    for _ in 0..3 {
        let (_guard, mut c) = spawn_qemu_and_connect("/usr/bin/qemu-mips", &bin);
        let xml = fetch_target_xml(&mut c).expect("fetch mips target XML");
        let layout = RegLayout::from_target_and_xml(MachineTarget::MIPS_O32, xml.as_deref()).expect("layout");
        let remote = attest_remote(&mut c, &bin, sha1, 0x0040_0100, Some(0x0040_0100), &[exec_span])
            .expect("mips repeat attest");
        let mut m = GdbMachine::new(
            c,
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
        let s = m
            .snapshot(&StateQuery {
                regs: vec![RegId(34)],
                mem_spans: vec![],
            })
            .expect("mips repeat snapshot");
        assert_eq!(s.regs[&RegId(34)].low_u64(), 0x0040_0100);
        drop(m);
    }

    let (_guard, mut client) = spawn_qemu_and_connect("/usr/bin/qemu-mips", &bin);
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
            regs: vec![RegId(34)], // $pc
            mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(0x0041_0000, 4).expect("data span"))],
        })
        .expect("mips snapshot");
    let mips_ctx = match snap.location {
        ir_protocol::TargetAddr::Module(c) => c.context,
        other => panic!("expected module location on mips entry, got {other:?}"),
    };
    // qemu-mips user-mode boots with CP0.Status = 0x24000010 (FR=1 -> MIPS_FR1 context 1).
    assert_eq!(mips_ctx, 1, "expected qemu-mips FR=1 context 1");
    assert_eq!(snap.regs[&RegId(34)].low_u64(), 0x0040_0100);
    assert_eq!(snap.mem.read_exact(0x0041_0000, 4).expect("data word"), 0x1122_3344u32.to_be_bytes());

    // Breakpoint on `syscall`, verify VerifiedAtStop, mutate $a0 (7 -> 9) + data word, verify readback & exit(9).
    let sys_bp = machine
        .install(ProbeSpec {
            trigger: Trigger::Exec(ir_protocol::Coord { context: mips_ctx, addr: 0x0040_0108 }),
            projections: vec![],
            mode: ProbeMode::Break,
        })
        .expect("install mips bp");
    let hit = machine.run(RunUntil::Trigger(sys_bp)).expect("hit mips syscall");
    assert_eq!(hit.reason, StopReason::ProbeHit(sys_bp), "{hit:?}");
    assert_eq!(machine.attestation().evidence_level, EvidenceLevel::VerifiedAtStop);
    machine
        .apply(&StateDelta {
            regs: BTreeMap::from([(RegId(4), Bits::from_u64(Width::B64, 9))]), // $a0
            mem: vec![(0x0041_0000, 0x5566_7788u32.to_be_bytes().to_vec())],
            inputs: BTreeMap::new(),
        })
        .expect("mips data mutate");
    assert_eq!(machine.attestation().code_generation.0, 0);
    let after = machine
        .snapshot(&StateQuery {
            regs: vec![RegId(4), RegId(34)],
            mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(0x0041_0000, 4).expect("data span"))],
        })
        .expect("mips readback");
    assert_eq!(after.regs[&RegId(4)].low_u64(), 9);
    assert_eq!(after.regs[&RegId(34)].low_u64(), 0x0040_0108);
    assert_eq!(after.mem.read_exact(0x0041_0000, 4).expect("mutated data"), 0x5566_7788u32.to_be_bytes());
    machine.remove(sys_bp).expect("remove mips bp");
    let stop = machine.run(RunUntil::Exit).expect("mips exit");
    assert_eq!(stop.reason, StopReason::Exited(9), "{stop:?}");
    assert_eq!(machine.attestation().evidence_level, EvidenceLevel::Unverified);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn live_qemu_arm_thumb_attest_bp_mutate_and_exit() {
    if !Path::new("/usr/bin/qemu-arm").is_file() {
        assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires qemu-arm");
        eprintln!("skipping live qemu-arm test: qemu-arm missing");
        return;
    }
    let dir = std::env::temp_dir().join(format!("ir-gdb-qemu-arm-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let _dir_guard = TempDirGuard(dir.clone());
    let bin = dir.join("arm_thumb_exit.elf");
    let raw = arm_le_thumb_exit_elf(5);
    std::fs::write(&bin, &raw).expect("write arm elf");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&bin, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    }
    let (sha1, _) = file_sha1(&bin).expect("sha1");
    let exec_span = AttestSpan {
        file_offset: 0x100,
        static_va: 0x0001_0100,
        len: 16,
    };

    let (_guard, mut client) = spawn_qemu_and_connect("/usr/bin/qemu-arm", &bin);
    let xml = fetch_target_xml(&mut client).expect("fetch arm target XML");
    let layout = RegLayout::from_target_and_xml(MachineTarget::GBA, xml.as_deref()).expect("arm layout");
    let remote = attest_remote(&mut client, &bin, sha1, 0x0001_0100, Some(0x0001_0100), &[exec_span])
        .expect("arm attest");
    let mut machine = GdbMachine::new(
        client,
        GdbConfig {
            contract: ImageContract {
                target: MachineTarget::GBA,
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
            regs: vec![RegId(0), RegId(15)],
            mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(0x0002_0000, 4).expect("data span"))],
        })
        .expect("arm snapshot");
    assert_eq!(snap.regs[&RegId(15)].low_u64(), 0x0001_0100);
    assert_eq!(snap.mem.read_exact(0x0002_0000, 4).expect("arm data"), 0x1122_3344u32.to_le_bytes());

    // Break at Thumb `svc #0` @ 0x0001_010c (context 1), mutate r0 (5 -> 11) + RAM word, run to Exited(11).
    let svc_bp = machine
        .install(ProbeSpec {
            trigger: Trigger::Exec(ir_protocol::Coord { context: 1, addr: 0x0001_010c }),
            projections: vec![],
            mode: ProbeMode::Break,
        })
        .expect("install thumb bp");
    let hit = machine.run(RunUntil::Trigger(svc_bp)).expect("hit thumb svc");
    assert_eq!(hit.reason, StopReason::ProbeHit(svc_bp), "{hit:?}");
    assert_eq!(machine.attestation().evidence_level, EvidenceLevel::VerifiedAtStop);
    machine
        .apply(&StateDelta {
            regs: BTreeMap::from([(RegId(0), Bits::from_u64(Width::B32, 11))]),
            mem: vec![(0x0002_0000, 0xaabb_ccdd_u32.to_le_bytes().to_vec())],
            inputs: BTreeMap::new(),
        })
        .expect("arm data mutate");
    assert_eq!(machine.attestation().code_generation.0, 0);
    let after = machine
        .snapshot(&StateQuery {
            regs: vec![RegId(0), RegId(7), RegId(15), ir_protocol::registers::gba::T],
            mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(0x0002_0000, 4).expect("data span"))],
        })
        .expect("arm readback");
    assert_eq!(after.regs[&RegId(0)].low_u64(), 11);
    assert_eq!(after.regs[&RegId(7)].low_u64(), 1);
    assert_eq!(after.regs[&RegId(15)].low_u64(), 0x0001_010c);
    assert_eq!(after.regs[&ir_protocol::registers::gba::T].low_u64(), 1);
    assert_eq!(after.mem.read_exact(0x0002_0000, 4).expect("mutated arm data"), 0xaabb_ccdd_u32.to_le_bytes());
    machine.remove(svc_bp).expect("remove thumb bp");
    let stop = machine.run(RunUntil::Exit).expect("arm exit");
    assert_eq!(stop.reason, StopReason::Exited(11), "{stop:?}");
    assert_eq!(machine.attestation().evidence_level, EvidenceLevel::Unverified);
    let _ = std::fs::remove_dir_all(&dir);
}
