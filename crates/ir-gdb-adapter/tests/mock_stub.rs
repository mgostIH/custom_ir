//! Pure-Rust mock GDB RSP stub integration tests for `ir-gdb-adapter`.
use std::{
    collections::BTreeMap,
    io::{Read, Write},
    net::{TcpListener, TcpStream},
    sync::{Arc, Mutex},
    thread,
    time::Duration,
};

use ir_gdb_adapter::{
    AttestSpan, CloseMode, GdbConfig, GdbMachine, RegLayout, RspClient, attest_remote,
    rsp::{checksum, frame_packet, hex_encode},
    xml::fetch_target_xml,
};
use ir_protocol::{
    Bits, Coord, EventPayload, ImageContract, ImageDigest, MachineTarget, MutableMachine,
    ObservableMachine, ProbeMode, ProbeSpec, Projection, RunUntil, RuntimeError, StateDelta,
    StateQuery, StopReason, TransferKind, Trigger, Width, image_sha1, registers,
};

struct MockState {
    mem: BTreeMap<u64, u8>,
    regs: Vec<u8>,
    no_ack: bool,
    step_count: usize,
    breakpoints: Vec<(u64, u32)>,
    detached: bool,
    qoffsets: Option<String>,
    use_vcont: bool,
    xml_root: Option<String>,
    xml_inc: Option<String>,
    libraries_xml: Option<String>,
    multi_thread_stop: bool,
    corrupt_first_reply: bool,
    after_step_pc: Option<u64>,
    after_cont_pc: Option<u64>,
    exit_on_cont: Option<i32>,
}

fn spawn_mock(state: Arc<Mutex<MockState>>) -> (String, thread::JoinHandle<()>) {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind ephemeral");
    let addr = listener.local_addr().expect("local_addr").to_string();
    let handle = thread::spawn(move || {
        let Ok((mut stream, _)) = listener.accept() else { return };
        let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
        let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
        while let Some(pkt) = read_pkt(&mut stream, &state) {
            let cmd = String::from_utf8_lossy(&pkt).into_owned();
            let reply = handle_cmd(&cmd, &state);
            let mut st = state.lock().expect("lock");
            let no_ack = st.no_ack;
            let send_bad = st.corrupt_first_reply;
            if send_bad {
                st.corrupt_first_reply = false;
            }
            drop(st);
            if cmd == "D" || cmd == "k" {
                break;
            }
            if send_bad && !no_ack {
                let _ = stream.write_all(b"$OK#00");
                let _ = stream.flush();
                let mut nak = [0u8; 1];
                let _ = stream.read_exact(&mut nak);
            }
            let frame = frame_packet(reply.as_bytes());
            if stream.write_all(&frame).is_err() || stream.flush().is_err() {
                break;
            }
        }
    });
    (addr, handle)
}

fn read_pkt(stream: &mut TcpStream, state: &Arc<Mutex<MockState>>) -> Option<Vec<u8>> {
    let mut b = [0u8; 1];
    loop {
        stream.read_exact(&mut b).ok()?;
        if b[0] == b'$' {
            break;
        }
    }
    let mut payload = Vec::new();
    loop {
        stream.read_exact(&mut b).ok()?;
        if b[0] == b'#' {
            break;
        }
        payload.push(b[0]);
    }
    let mut csum = [0u8; 2];
    stream.read_exact(&mut csum).ok()?;
    let no_ack = state.lock().expect("lock").no_ack;
    if !no_ack {
        let got = u8::from_str_radix(std::str::from_utf8(&csum).ok()?, 16).ok()?;
        let ack = if got == checksum(&payload) { b"+" } else { b"-" };
        let _ = stream.write_all(ack);
        let _ = stream.flush();
    }
    Some(payload)
}

fn handle_cmd(cmd: &str, state: &Arc<Mutex<MockState>>) -> String {
    let mut st = state.lock().expect("lock");
    if cmd.starts_with("qSupported") {
        let mut s = String::from("PacketSize=400;swbreak+");
        if st.xml_root.is_some() {
            s.push_str(";qXfer:features:read+");
        }
        if st.libraries_xml.is_some() {
            s.push_str(";qXfer:libraries:read+");
        }
        if !st.corrupt_first_reply {
            s.push_str(";QStartNoAckMode+");
        }
        return s;
    }
    if cmd == "QStartNoAckMode" {
        st.no_ack = true;
        return "OK".into();
    }
    if cmd == "vCont?" {
        return if st.use_vcont { "vCont;c;C;s;S".into() } else { String::new() };
    }
    if cmd == "qOffsets" {
        return st.qoffsets.clone().unwrap_or_default();
    }
    if let Some(rest) = cmd.strip_prefix("qXfer:features:read:") {
        let (annex, _) = rest.split_once(':').unwrap_or((rest, ""));
        let data = match annex {
            "target.xml" => st.xml_root.clone(),
            "core.xml" => st.xml_inc.clone(),
            _ => None,
        };
        return data.map_or_else(String::new, |d| format!("l{d}"));
    }
    if cmd.starts_with("qXfer:libraries:read:") {
        return st.libraries_xml.clone().map_or_else(String::new, |d| format!("l{d}"));
    }
    if cmd == "g" {
        return hex_encode(&st.regs);
    }
    if let Some(hex) = cmd.strip_prefix('G') {
        if let Ok(bytes) = ir_gdb_adapter::rsp::hex_decode(hex) {
            st.regs = bytes;
            return "OK".into();
        }
        return "E01".into();
    }
    if let Some(rest) = cmd.strip_prefix('P') {
        if let Some((num_s, val_s)) = rest.split_once('=')
            && let Ok(num) = usize::from_str_radix(num_s, 16)
            && let Ok(bytes) = ir_gdb_adapter::rsp::hex_decode(val_s)
        {
            let layout = RegLayout::canonical(MachineTarget::X86_SYSV);
            if let Some(slot) = layout.slots.iter().find(|s| s.gdb_regnum == num)
                && bytes.len() == slot.byte_len
            {
                st.regs[slot.offset..slot.offset + slot.byte_len].copy_from_slice(&bytes);
                return "OK".into();
            }
        }
        return "E01".into();
    }
    if let Some(rest) = cmd.strip_prefix('m') {
        let (addr_s, len_s) = rest.split_once(',').unwrap_or(("0", "0"));
        let addr = u64::from_str_radix(addr_s, 16).unwrap_or(0);
        let len = usize::from_str_radix(len_s, 16).unwrap_or(0);
        let mut out = Vec::with_capacity(len);
        for i in 0..len {
            let Some(&b) = st.mem.get(&(addr + i as u64)) else {
                return "E0e".into();
            };
            out.push(b);
        }
        return hex_encode(&out);
    }
    if let Some(rest) = cmd.strip_prefix('M') {
        let (hdr, data_hex) = rest.split_once(':').unwrap_or(("", ""));
        let (addr_s, _) = hdr.split_once(',').unwrap_or(("0", "0"));
        let addr = u64::from_str_radix(addr_s, 16).unwrap_or(0);
        let bytes = ir_gdb_adapter::rsp::hex_decode(data_hex).unwrap_or_default();
        for (i, b) in bytes.into_iter().enumerate() {
            st.mem.insert(addr + i as u64, b);
        }
        return "OK".into();
    }
    if let Some(rest) = cmd.strip_prefix("Z0,") {
        let (addr_s, kind_s) = rest.split_once(',').unwrap_or(("0", "1"));
        let addr = u64::from_str_radix(addr_s, 16).unwrap_or(0);
        let kind = u32::from_str_radix(kind_s, 16).unwrap_or(1);
        st.breakpoints.push((addr, kind));
        return "OK".into();
    }
    if let Some(rest) = cmd.strip_prefix("z0,") {
        let (addr_s, kind_s) = rest.split_once(',').unwrap_or(("0", "1"));
        let addr = u64::from_str_radix(addr_s, 16).unwrap_or(0);
        let kind = u32::from_str_radix(kind_s, 16).unwrap_or(1);
        st.breakpoints.retain(|&bp| bp != (addr, kind));
        return "OK".into();
    }
    if cmd.starts_with("Hg") {
        return "OK".into();
    }
    if cmd == "s" || cmd == "vCont;s" {
        st.step_count += 1;
        if let Some(pc) = st.after_step_pc {
            let layout = RegLayout::canonical(MachineTarget::X86_SYSV);
            let _ = layout.encode_single(&mut st.regs, registers::x86::RIP, &Bits::from_u64(Width::B64, pc));
        }
        return if st.multi_thread_stop {
            "T05thread:p1.2;swbreak:;".into()
        } else {
            "S05".into()
        };
    }
    if cmd == "c" || cmd == "vCont;c" {
        if let Some(pc) = st.after_cont_pc {
            let layout = RegLayout::canonical(MachineTarget::X86_SYSV);
            let _ = layout.encode_single(&mut st.regs, registers::x86::RIP, &Bits::from_u64(Width::B64, pc));
            st.after_cont_pc = None;
            return "T05swbreak:;".into();
        }
        if let Some(code) = st.exit_on_cont {
            return format!("W{code:02x}");
        }
        return "S05".into();
    }
    if cmd == "D" {
        st.detached = true;
        return "OK".into();
    }
    String::new()
}

fn temp_image(bytes: &[u8]) -> std::path::PathBuf {
    use std::sync::atomic::{AtomicU64, Ordering};
    static N: AtomicU64 = AtomicU64::new(1);
    let p = std::env::temp_dir().join(format!("ir-gdb-mock-{}-{}.bin", std::process::id(), N.fetch_add(1, Ordering::Relaxed)));
    std::fs::write(&p, bytes).expect("write image");
    p
}

#[test]
fn attestation_rejects_mismatched_remote_bytes_and_accepts_relocated_qoffsets() {
    let local_bytes = b"\x55\x48\x89\xe5\xff\xd0\x5d\xc3";
    let img_path = temp_image(local_bytes);
    let sha1 = ImageDigest(image_sha1(local_bytes));

    // Wrong byte at relocated base must fail closed.
    let mut mem = BTreeMap::new();
    for (i, &b) in local_bytes.iter().enumerate() {
        mem.insert(0x5555_0000 + i as u64, if i == 3 { b ^ 0xff } else { b });
    }
    let st_bad = Arc::new(Mutex::new(MockState {
        mem,
        regs: vec![0u8; RegLayout::canonical(MachineTarget::X86_SYSV).packet_bytes],
        no_ack: false,
        step_count: 0,
        breakpoints: vec![],
        detached: false,
        qoffsets: Some("Text=55550000;Data=55550000".into()),
        use_vcont: true,
        xml_root: None,
        xml_inc: None,
        libraries_xml: None,
        multi_thread_stop: false,
        corrupt_first_reply: false,
        after_step_pc: None,
        after_cont_pc: None,
        exit_on_cont: None,
    }));
    let (addr_bad, h_bad) = spawn_mock(Arc::clone(&st_bad));
    let mut c_bad = RspClient::connect(&addr_bad, Duration::from_secs(2)).expect("connect");
    let err = attest_remote(&mut c_bad, &img_path, sha1, 0, None, &[AttestSpan {
        file_offset: 0,
        static_va: 0,
        len: local_bytes.len() as u64,
    }])
    .expect_err("must reject mismatched bytes");
    assert!(err.contains("do not match"), "{err}");
    drop(c_bad);
    let _ = h_bad.join();

    // Matching bytes at relocated base succeed and record runtime_base.
    let mut mem_ok = BTreeMap::new();
    for (i, &b) in local_bytes.iter().enumerate() {
        mem_ok.insert(0x5555_0000 + i as u64, b);
    }
    let st_ok = Arc::new(Mutex::new(MockState {
        mem: mem_ok,
        regs: vec![0u8; RegLayout::canonical(MachineTarget::X86_SYSV).packet_bytes],
        no_ack: false,
        step_count: 0,
        breakpoints: vec![],
        detached: false,
        qoffsets: Some("Text=55550000;Data=55550000".into()),
        use_vcont: false,
        xml_root: Some(r#"<target><xi:include href="core.xml"/></target>"#.into()),
        xml_inc: Some(r#"<feature><reg name="rax" bitsize="64" regnum="0"/><reg name="rip" bitsize="64" regnum="16"/><reg name="eflags" bitsize="32" regnum="17"/></feature>"#.into()),
        libraries_xml: Some(r#"<library-list><library name="/lib/fake.so"><segment address="0x7ffff7000000"/></library></library-list>"#.into()),
        multi_thread_stop: true,
        corrupt_first_reply: true,
        after_step_pc: Some(0x5555_0006),
        after_cont_pc: Some(0x5555_0004),
        exit_on_cont: Some(0),
    }));
    let (addr_ok, h_ok) = spawn_mock(Arc::clone(&st_ok));
    let mut c_ok = RspClient::connect(&addr_ok, Duration::from_secs(2)).expect("connect");
    let xml = fetch_target_xml(&mut c_ok).expect("xml").expect("some xml");
    assert_eq!(xml.len(), 3);
    let remote = attest_remote(&mut c_ok, &img_path, sha1, 0, None, &[AttestSpan {
        file_offset: 0,
        static_va: 0,
        len: local_bytes.len() as u64,
    }])
    .expect("attest ok");
    assert_eq!(remote.placement.runtime_base, 0x5555_0000);
    assert!(remote.objects.iter().any(|o| o.name.as_deref() == Some("/lib/fake.so")));

    // Exercise machine: hw watch rejection, transfer probe hit + re-arm + exit, apply.
    let layout = RegLayout::canonical(MachineTarget::X86_SYSV);
    let mut machine = GdbMachine::new(c_ok, GdbConfig {
        contract: ImageContract {
            target: MachineTarget::X86_SYSV,
            sha1,
            placement: remote.placement,
        },
        objects: remote.objects,
        layout,
        max_events: 64,
        close_mode: CloseMode::Detach,
    });
    let watch_err = machine
        .install(ProbeSpec {
            trigger: Trigger::MemAccess {
                span: ir_protocol::AddrSpan::new(0x5555_0000, 4).expect("span"),
                access: ir_protocol::AccessKind::Write,
            },
            projections: vec![Projection::WriteDelta],
            mode: ProbeMode::Stream,
        })
        .expect_err("must reject hw watch");
    assert!(matches!(watch_err, RuntimeError::UnsupportedCapability(_)), "{watch_err:?}");

    let _pid = machine
        .install(ProbeSpec {
            trigger: Trigger::Transfer {
                at: Coord { context: 0, addr: 4 },
                kind: TransferKind::IndirectCall,
            },
            projections: vec![Projection::TransferTarget],
            mode: ProbeMode::Stream,
        })
        .expect("install transfer");

    // Apply register write + memory write.
    let mut regs = BTreeMap::new();
    regs.insert(ir_protocol::RegId(0), Bits::from_u64(Width::B64, 0x1234));
    machine
        .apply(&StateDelta {
            regs,
            mem: vec![(0x5555_0000, vec![0x90])],
            inputs: BTreeMap::new(),
        })
        .expect("apply");
    let snap = machine.snapshot(&StateQuery { regs: vec![ir_protocol::RegId(0)], mem_spans: vec![] }).expect("snap");
    assert_eq!(snap.regs[&ir_protocol::RegId(0)].low_u64(), 0x1234);

    let stop = machine.run(RunUntil::Exit).expect("run exit");
    assert_eq!(stop.reason, StopReason::Exited(0));
    let events = machine.drain_events().expect("drain");
    assert!(events.iter().any(|e| matches!(e.payload, EventPayload::Transfer { .. })), "{events:?}");
    drop(machine);
    let _ = h_ok.join();
    assert!(st_ok.lock().expect("lock").detached);
    let _ = std::fs::remove_file(&img_path);
}
