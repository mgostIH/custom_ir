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
    send_async_before_g: bool,
    step_sequence: Vec<u64>,
    cont_sequence: Vec<u64>,
    cont_rsp_override: Option<u64>,
    last_step_removed: bool,
    send_console_before_exit: bool,
    qoffsets_reply: Option<String>,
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
            let send_async = cmd == "g" && st.send_async_before_g;
            if send_async {
                st.send_async_before_g = false;
            }
            let send_console = (cmd == "c" || cmd == "vCont;c") && st.send_console_before_exit && reply.starts_with('W');
            if send_console {
                st.send_console_before_exit = false;
            }
            drop(st);
            if cmd == "D" || cmd == "k" {
                if cmd == "D" {
                    let frame = frame_packet(b"OK");
                    let _ = stream.write_all(&frame);
                    let _ = stream.flush();
                }
                break;
            }
            if send_async {
                let mut notif = frame_packet(b"Stop:T05");
                notif[0] = b'%';
                let _ = stream.write_all(&notif);
                let _ = stream.flush();
            }
            if send_console {
                let frame = frame_packet(b"O48690a");
                let _ = stream.write_all(&frame);
                let _ = stream.flush();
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
        return st.qoffsets_reply.clone().or_else(|| st.qoffsets.clone()).unwrap_or_default();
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
        let next_pc = if !st.step_sequence.is_empty() {
            Some(st.step_sequence.remove(0))
        } else {
            st.after_step_pc
        };
        if let Some(pc) = next_pc {
            let layout = RegLayout::canonical(MachineTarget::X86_SYSV);
            let _ = layout.encode_single(&mut st.regs, registers::x86::RIP, &Bits::from_u64(Width::B64, pc));
        }
        st.last_step_removed = true;
        return if st.multi_thread_stop {
            "T05thread:p1.2;swbreak:;".into()
        } else {
            "S05".into()
        };
    }
    if cmd == "c" || cmd == "vCont;c" {
        let next_cont = if !st.cont_sequence.is_empty() {
            Some(st.cont_sequence.remove(0))
        } else {
            st.after_cont_pc.take()
        };
        if let Some(pc) = next_cont {
            let layout = RegLayout::canonical(MachineTarget::X86_SYSV);
            let _ = layout.encode_single(&mut st.regs, registers::x86::RIP, &Bits::from_u64(Width::B64, pc));
            if let Some(rsp) = st.cont_rsp_override.take() {
                let _ = layout.encode_single(&mut st.regs, registers::x86::RSP, &Bits::from_u64(Width::B64, rsp));
            }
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
        send_async_before_g: false,
        step_sequence: vec![],
        cont_sequence: vec![],
        cont_rsp_override: None,
        last_step_removed: false,
        send_console_before_exit: false,
        qoffsets_reply: None,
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
        send_async_before_g: false,
        step_sequence: vec![],
        cont_sequence: vec![],
        cont_rsp_override: None,
        last_step_removed: false,
        send_console_before_exit: false,
        qoffsets_reply: None,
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
    assert!(remote.libraries.iter().any(|o| o.name == "/lib/fake.so"));
    assert_eq!(remote.objects.len(), 1, "only verified main object belongs in identity-normalized objects");

    // Exercise machine: hw watch rejection, transfer probe hit + re-arm + exit, apply.
    let layout = RegLayout::canonical(MachineTarget::X86_SYSV);
    let mut machine = GdbMachine::new(c_ok, GdbConfig {
        contract: ImageContract {
            target: MachineTarget::X86_SYSV,
            sha1,
            placement: remote.placement,
        },
        attestation: remote.attestation,
        objects: remote.objects,
        exec_spans: remote.exec_spans_runtime,
        probe_spans: vec![],
        reverify_spans: remote.reverify_spans,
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

#[test]
fn edge_cases_async_notify_stream_step_transfer_onto_probe_return_bp_and_limits() {
    let layout = RegLayout::canonical(MachineTarget::X86_SYSV);
    let base = 0x4000_0000u64;
    let code = b"\x55\x48\x89\xe5\xff\xd0\x5d\xc3\x90\x90";
    let mut mem = BTreeMap::new();
    for (i, &b) in code.iter().enumerate() {
        mem.insert(base + i as u64, b);
    }
    // Return address slot at rsp = 0x7000_0000 pointing to base + 0x06.
    let rsp_val = 0x7000_0000u64;
    for (i, &b) in (base + 6).to_le_bytes().iter().enumerate() {
        mem.insert(rsp_val + i as u64, b);
    }
    let mut init_regs = vec![0u8; layout.packet_bytes];
    // Start just off probe A so the first continue hits A cleanly.
    layout.encode_single(&mut init_regs, registers::x86::RIP, &Bits::from_u64(Width::B64, base + 9)).expect("rip");
    layout.encode_single(&mut init_regs, registers::x86::RSP, &Bits::from_u64(Width::B64, rsp_val)).expect("rsp");

    let st = Arc::new(Mutex::new(MockState {
        mem,
        regs: init_regs,
        no_ack: false,
        step_count: 0,
        breakpoints: vec![],
        detached: false,
        qoffsets: None,
        use_vcont: true,
        xml_root: None,
        xml_inc: None,
        libraries_xml: None,
        multi_thread_stop: false,
        corrupt_first_reply: false,
        after_step_pc: None,
        after_cont_pc: None,
        exit_on_cont: Some(0),
        send_async_before_g: true,
        // 1) step past Exec probe A (base+0x00) -> lands at base+0x01
        // 2) Transfer probe B at base+0x04 single-steps directly onto Exec probe C at base+0x06
        // 3) step past Exec probe C -> lands at base+0x07
        // 4) RunUntil::Steps(1) -> lands at base+0x08
        step_sequence: vec![base + 1, base + 6, base + 7, base + 8],
        // 1) continue hits Exec probe A (base+0x00)
        // 2) continue hits Transfer probe B (base+0x04)
        // 3) after stepping past C, continue hits Exit(0)
        cont_sequence: vec![base, base + 4],
        cont_rsp_override: None,
        last_step_removed: false,
        send_console_before_exit: true,
        qoffsets_reply: None,
    }));
    let (addr, handle) = spawn_mock(Arc::clone(&st));
    let client = RspClient::connect(&addr, Duration::from_secs(2)).expect("connect");
    let contract = ImageContract {
        target: MachineTarget::X86_SYSV,
        sha1: ImageDigest(image_sha1(code)),
        placement: ir_protocol::Placement {
            static_base: base,
            runtime_base: base,
            mapping_spans: vec![ir_protocol::AddrSpan::new(base, code.len() as u64).expect("span")],
        },
    };
    let mut machine = GdbMachine::new(client, GdbConfig {
        contract,
        attestation: ir_protocol::AttestationReport::default(),
        objects: vec![],
        exec_spans: vec![],
        probe_spans: vec![],
        reverify_spans: vec![],
        layout,
        max_events: 32,
        close_mode: CloseMode::Detach,
    });

    // delta.inputs must fail closed.
    let mut inputs = BTreeMap::new();
    inputs.insert(ir_protocol::PRIMARY_INPUT_PORT, 1u64);
    let inp_err = machine.apply(&StateDelta { regs: BTreeMap::new(), mem: vec![], inputs }).expect_err("inputs rejected");
    assert!(matches!(inp_err, RuntimeError::UnsupportedCapability(_)), "{inp_err:?}");

    // Unknown register in snapshot must fail closed rather than silently dropping.
    let bad_reg_err = machine.snapshot(&StateQuery { regs: vec![ir_protocol::RegId(999)], mem_spans: vec![] }).expect_err("bad reg");
    assert!(matches!(bad_reg_err, RuntimeError::MissingRegister(_)), "{bad_reg_err:?}");

    // Install Exec probe A (Stream), Transfer probe B (Stream), Exec probe C (Stream).
    let pa = machine.install(ProbeSpec {
        trigger: Trigger::Exec(Coord { context: 0, addr: base }),
        projections: vec![],
        mode: ProbeMode::Stream,
    }).expect("probe A");
    let pb = machine.install(ProbeSpec {
        trigger: Trigger::Transfer { at: Coord { context: 0, addr: base + 4 }, kind: TransferKind::IndirectCall },
        projections: vec![Projection::TransferTarget],
        mode: ProbeMode::Stream,
    }).expect("probe B");
    let pc = machine.install(ProbeSpec {
        trigger: Trigger::Exec(Coord { context: 0, addr: base + 6 }),
        projections: vec![],
        mode: ProbeMode::Stream,
    }).expect("probe C");

    // 1) RunUntil::Exit exercises async %...#xx notification skip on first `g`,
    //    Exec A continuing past step_past_current_probe (SIGTRAP),
    //    Transfer B stepping directly onto Exec C and emitting C's event, then Exit(0).
    let stop = machine.run(RunUntil::Exit).expect("run exit");
    assert_eq!(stop.reason, StopReason::Exited(0));
    let events = machine.drain_events().expect("drain");
    let ids: Vec<_> = events.iter().map(|e| e.probe_id).collect();
    assert_eq!(ids, vec![pa, pb, pc, ir_protocol::ProbeId(0)], "expected A -> B -> C -> Stop events, got {events:?}");

    // 2) ReturnGoal::Abi on a separate machine must preserve user probe C at ret_pc (base+6).
    drop(machine);
    let _ = handle.join();

    let mut ret_regs = vec![0u8; RegLayout::canonical(MachineTarget::X86_SYSV).packet_bytes];
    let layout2 = RegLayout::canonical(MachineTarget::X86_SYSV);
    layout2.encode_single(&mut ret_regs, registers::x86::RIP, &Bits::from_u64(Width::B64, base)).expect("rip");
    layout2.encode_single(&mut ret_regs, registers::x86::RSP, &Bits::from_u64(Width::B64, rsp_val)).expect("rsp");
    let mut mem2 = BTreeMap::new();
    for (i, &b) in code.iter().enumerate() {
        mem2.insert(base + i as u64, b);
    }
    for (i, &b) in (base + 6).to_le_bytes().iter().enumerate() {
        mem2.insert(rsp_val + i as u64, b);
    }
    let st2 = Arc::new(Mutex::new(MockState {
        mem: mem2,
        regs: ret_regs,
        no_ack: false,
        step_count: 0,
        breakpoints: vec![],
        detached: false,
        qoffsets: None,
        use_vcont: true,
        xml_root: None,
        xml_inc: None,
        libraries_xml: None,
        multi_thread_stop: false,
        corrupt_first_reply: false,
        after_step_pc: None,
        after_cont_pc: None,
        exit_on_cont: Some(0),
        send_async_before_g: false,
        step_sequence: vec![base + 7],
        cont_sequence: vec![base + 6],
        cont_rsp_override: Some(rsp_val + 8),
        last_step_removed: false,
        send_console_before_exit: false,
        qoffsets_reply: None,
    }));
    let (addr2, h2) = spawn_mock(Arc::clone(&st2));
    let client2 = RspClient::connect(&addr2, Duration::from_secs(2)).expect("connect2");
    let mut m2 = GdbMachine::new(client2, GdbConfig {
        contract: ImageContract {
            target: MachineTarget::X86_SYSV,
            sha1: ImageDigest(image_sha1(code)),
            placement: ir_protocol::Placement {
                static_base: base,
                runtime_base: base,
                mapping_spans: vec![ir_protocol::AddrSpan::new(base, code.len() as u64).expect("span")],
            },
        },
        objects: vec![],
        exec_spans: vec![],
        probe_spans: vec![],
        reverify_spans: vec![],
        attestation: ir_protocol::AttestationReport::default(),
        layout: layout2,
        max_events: 16,
        close_mode: CloseMode::Detach,
    });
    let _user_ret = m2.install(ProbeSpec {
        trigger: Trigger::Exec(Coord { context: 0, addr: base + 6 }),
        projections: vec![],
        mode: ProbeMode::Stream,
    }).expect("user probe at ret");
    let rstop = m2.run(RunUntil::Return(ir_protocol::ReturnGoal::Abi)).expect("return");
    assert!(matches!(rstop.reason, StopReason::Returned(_)), "{rstop:?}");
    assert!(st2.lock().expect("lock").breakpoints.iter().any(|&(a, _)| a == base + 6), "user probe at ret_pc must be preserved");
    let bad_trig = m2.run(RunUntil::Trigger(ir_protocol::ProbeId(999))).expect_err("unknown trigger");
    assert!(matches!(bad_trig, RuntimeError::UnknownProbe(_)), "{bad_trig:?}");
    // Atomic apply: {rax, xmm0} must fail before modifying rax.
    let mut bad_regs = BTreeMap::new();
    bad_regs.insert(ir_protocol::RegId(0), Bits::from_u64(Width::B64, 0xdead));
    bad_regs.insert(ir_protocol::RegId(32), Bits::from_u64(Width::new(128).expect("128"), 0xbeef));
    let app_err = m2.apply(&StateDelta { regs: bad_regs, mem: vec![], inputs: BTreeMap::new() }).expect_err("preflight reject");
    assert!(matches!(app_err, RuntimeError::MissingRegister(_)), "{app_err:?}");
    let after_snap = m2.snapshot(&StateQuery { regs: vec![ir_protocol::RegId(0)], mem_spans: vec![] }).expect("snap");
    assert_eq!(after_snap.regs[&ir_protocol::RegId(0)].low_u64(), 0, "rax must not be mutated when xmm0 fails preflight");
    let sstop = m2.run(RunUntil::Steps(1)).expect("steps 1");
    assert_eq!(sstop.reason, StopReason::StepLimit);
    assert_eq!(sstop.steps, 1);
    drop(m2);
    let _ = h2.join();
}
