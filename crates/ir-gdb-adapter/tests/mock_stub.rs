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
    if cmd.starts_with("Hg") || cmd.starts_with("Hc") {
        return "OK".into();
    }
    if cmd == "s" || cmd == "vCont;s" || cmd.starts_with("vCont;s:") {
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
    if cmd == "qC" {
        return "QC1".into();
    }
    if cmd == "c" || cmd == "vCont;c" || cmd.starts_with("vCont;c:") {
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
            return "T05thread:1;swbreak:;".into();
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
    // Inferior already confirmed Exited(0) (`W00`); adapter must not require `D` on a dead target.
    assert!(!st_ok.lock().expect("lock").detached);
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

struct AdvState {
    mem: BTreeMap<u64, u8>,
    memory_map: Option<&'static str>,
    regs: Vec<u8>,
    no_ack: bool,
    refuse_z0: bool,
    refuse_z3_empty: bool,
    fail_second_m: bool,
    m_count: usize,
    delay_cont: bool,
    saw_ctrl_c: bool,
    threads: Option<Vec<String>>,
    thread_query_count: usize,
    selected_thread: Option<String>,
    events: Vec<String>,
    watch_stop_addr: Option<u64>,
    breakpoints: Vec<(u8, u64, u32)>,
}

impl AdvState {
    fn new(regs_len: usize) -> Self {
        Self {
            mem: BTreeMap::new(),
            memory_map: None,
            regs: vec![0u8; regs_len],
            no_ack: false,
            refuse_z0: false,
            refuse_z3_empty: false,
            fail_second_m: false,
            m_count: 0,
            delay_cont: false,
            saw_ctrl_c: false,
            threads: None,
            thread_query_count: 0,
            selected_thread: None,
            events: Vec::new(),
            watch_stop_addr: None,
            breakpoints: Vec::new(),
        }
    }
}

fn spawn_adv_mock(state: Arc<Mutex<AdvState>>) -> (String, thread::JoinHandle<()>) {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind adv mock");
    let addr = listener.local_addr().expect("local_addr").to_string();
    let handle = thread::spawn(move || {
        let Ok((mut stream, _)) = listener.accept() else { return };
        let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
        let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
        loop {
            let mut b = [0u8; 1];
            loop {
                match stream.read_exact(&mut b) {
                    Ok(()) => {
                        if b[0] == b'\x03' {
                            state.lock().expect("lock").saw_ctrl_c = true;
                            let frame = frame_packet(b"T02thread:1;");
                            let _ = stream.write_all(&frame);
                            let _ = stream.flush();
                            continue;
                        }
                        if b[0] == b'$' {
                            break;
                        }
                    }
                    Err(_) => return,
                }
            }
            let mut payload = Vec::new();
            loop {
                if stream.read_exact(&mut b).is_err() {
                    return;
                }
                if b[0] == b'#' {
                    break;
                }
                payload.push(b[0]);
            }
            let mut csum = [0u8; 2];
            if stream.read_exact(&mut csum).is_err() {
                return;
            }
            let no_ack = state.lock().expect("lock").no_ack;
            if !no_ack {
                let got = u8::from_str_radix(std::str::from_utf8(&csum).unwrap_or("00"), 16).unwrap_or(0);
                let ack = if got == checksum(&payload) { b"+" } else { b"-" };
                if stream.write_all(ack).is_err() || stream.flush().is_err() {
                    return;
                }
            }
            let cmd = String::from_utf8_lossy(&payload).into_owned();
            let mut st = state.lock().expect("lock");
            st.events.push(cmd.clone());
            if cmd == "D" || cmd == "k" {
                if cmd == "D" {
                    let _ = stream.write_all(&frame_packet(b"OK"));
                    let _ = stream.flush();
                }
                break;
            }
            if (cmd == "c" || cmd == "vCont;c") && st.delay_cont {
                st.delay_cont = false;
                // Wait for raw Ctrl-C in the outer loop without replying yet.
                continue;
            }
            let reply = if cmd.starts_with("qSupported") {
                let map = if st.memory_map.is_some() { ";qXfer:memory-map:read+" } else { "" };
                format!("PacketSize=50;swbreak+;hwbreak+;QStartNoAckMode+{map}")
            } else if let Some(args) = cmd.strip_prefix("qXfer:memory-map:read::") {
                let (off, len) = args.split_once(',').expect("memory-map range");
                let off = usize::from_str_radix(off, 16).expect("offset");
                let len = usize::from_str_radix(len, 16).expect("length");
                let tail = &st.memory_map.expect("advertised map")[off..];
                if tail.len() > len { format!("m{}", &tail[..len]) } else { format!("l{tail}") }
            } else if cmd == "QStartNoAckMode" {
                st.no_ack = true;
                "OK".into()
            } else if cmd == "vCont?" {
                "vCont;c;C;s;S".into()
            } else if cmd == "qC" {
                "QC1".into()
            } else if cmd == "qfThreadInfo" {
                st.thread_query_count = 0;
                match st.threads.clone() {
                    Some(tids) if tids.len() >= 2 => {
                        st.thread_query_count = 2;
                        format!("m{},{}", tids[0], tids[1])
                    }
                    Some(tids) if !tids.is_empty() => {
                        st.thread_query_count = tids.len();
                        format!("m{}", tids.join(","))
                    }
                    _ => String::new(),
                }
            } else if cmd == "qsThreadInfo" {
                match st.threads.clone() {
                    Some(tids) if st.thread_query_count < tids.len() => {
                        let start = st.thread_query_count;
                        st.thread_query_count = tids.len();
                        format!("m{}", tids[start..].join(","))
                    }
                    _ => "l".into(),
                }
            } else if let Some(tid) = cmd.strip_prefix("Hg") {
                st.selected_thread = Some(tid.to_string());
                "OK".into()
            } else if cmd == "g" {
                hex_encode(&st.regs)
            } else if let Some(rest) = cmd.strip_prefix('m') {
                let (addr_s, len_s) = rest.split_once(',').unwrap_or(("0", "0"));
                let addr = u64::from_str_radix(addr_s, 16).unwrap_or(0);
                let len = usize::from_str_radix(len_s, 16).unwrap_or(0);
                let mut out = Vec::with_capacity(len);
                let mut ok = true;
                for i in 0..len {
                    match st.mem.get(&(addr + i as u64)) {
                        Some(&byte) => out.push(byte),
                        None => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok { hex_encode(&out) } else { "E0e".into() }
            } else if let Some(rest) = cmd.strip_prefix('M') {
                st.m_count += 1;
                if st.fail_second_m && st.m_count == 2 {
                    "E01".into()
                } else {
                    let (hdr, data_hex) = rest.split_once(':').unwrap_or(("", ""));
                    let (addr_s, _) = hdr.split_once(',').unwrap_or(("0", "0"));
                    let addr = u64::from_str_radix(addr_s, 16).unwrap_or(0);
                    let bytes = ir_gdb_adapter::rsp::hex_decode(data_hex).unwrap_or_default();
                    for (i, byte) in bytes.into_iter().enumerate() {
                        st.mem.insert(addr + i as u64, byte);
                    }
                    "OK".into()
                }
            } else if let Some(rest) = cmd.strip_prefix('Z') {
                let mut parts = rest.split(',');
                let bp_type: u8 = parts.next().and_then(|s| s.parse().ok()).unwrap_or(0);
                let addr = parts.next().and_then(|s| u64::from_str_radix(s, 16).ok()).unwrap_or(0);
                let kind = parts.next().and_then(|s| u32::from_str_radix(s, 16).ok()).unwrap_or(1);
                if bp_type == 0 && st.refuse_z0 {
                    "E01".into()
                } else if bp_type == 3 && st.refuse_z3_empty {
                    String::new()
                } else {
                    st.breakpoints.push((bp_type, addr, kind));
                    "OK".into()
                }
            } else if let Some(rest) = cmd.strip_prefix('z') {
                let mut parts = rest.split(',');
                let bp_type: u8 = parts.next().and_then(|s| s.parse().ok()).unwrap_or(0);
                let addr = parts.next().and_then(|s| u64::from_str_radix(s, 16).ok()).unwrap_or(0);
                let kind = parts.next().and_then(|s| u32::from_str_radix(s, 16).ok()).unwrap_or(1);
                st.breakpoints.retain(|&bp| bp != (bp_type, addr, kind));
                "OK".into()
            } else if cmd == "c" || cmd == "vCont;c" {
                if let Some(wa) = st.watch_stop_addr.take() {
                    format!("T05thread:1;watch:{wa:x};")
                } else {
                    "W00".into()
                }
            } else {
                String::new()
            };
            drop(st);
            if stream.write_all(&frame_packet(reply.as_bytes())).is_err() || stream.flush().is_err() {
                return;
            }
        }
    });
    (addr, handle)
}

#[test]
fn capture_uses_chunked_remote_memory_map_outside_the_static_image() {
    use ir_protocol::{AddrSpan, CodeRange, CodeSnapshotRequest, CodeSpanKind, CoverageKind, MappingPermissions};
    let layout = RegLayout::canonical(MachineTarget::X86_SYSV);
    let mut state = AdvState::new(layout.packet_bytes);
    state.memory_map = Some(r#"<memory-map>
        <memory type="ram" start="0X8000" length="0X1000" permissions="r-x"/>
        <memory type="rom" start="0x9000" length="4096"/>
    </memory-map>"#);
    state.mem.extend([(0x8010, 0xc3), (0x9000, 0x42)]);
    let state = Arc::new(Mutex::new(state));
    let (addr, thread) = spawn_adv_mock(Arc::clone(&state));
    let client = RspClient::connect(&addr, Duration::from_secs(2)).expect("connect");
    let mut machine = GdbMachine::new(client, GdbConfig {
        contract: ImageContract {
            target: MachineTarget::X86_SYSV,
            sha1: ImageDigest(image_sha1(&[])),
            placement: ir_protocol::Placement { static_base: 0, runtime_base: 0, mapping_spans: vec![] },
        },
        attestation: ir_protocol::AttestationReport::verified_at_stop(0),
        objects: vec![], exec_spans: vec![], probe_spans: vec![], reverify_spans: vec![],
        layout, max_events: 16, close_mode: CloseMode::Detach,
    });
    let request = CodeSnapshotRequest { spans: vec![
        CodeRange { span: AddrSpan { start: 0x8010, len: 1 }, kind: CodeSpanKind::Executable { context: 0 } },
        CodeRange { span: AddrSpan { start: 0x9000, len: 1 }, kind: CodeSpanKind::ReadOnly },
    ] };
    let capture = machine.capture_code(&request).expect("remote RX and R");
    assert_eq!(capture.coverage, CoverageKind::StopBoundaryOnly);
    assert_eq!(capture.spans[0].mapping.permissions, MappingPermissions::RX);
    assert_eq!(capture.spans[0].mapping.backing_offset, 0x10);
    assert_eq!(capture.spans[0].bytes, [0xc3]);
    assert_eq!(capture.spans[1].bytes, [0x42]);
    state.lock().expect("lock").memory_map = Some(
        r#"<memory-map><memory type="ram" start="0x8000" length="0x2000"/></memory-map>"#);
    assert!(matches!(machine.capture_code(&request), Err(RuntimeError::MissingMemorySpan(span))
        if span == request.spans[0].span));
    drop(machine);
    thread.join().expect("mock stub");
}

#[test]
fn sampled_vs_verified_at_stop_pe_reloc_straddling_and_gba_gpio_hole() {
    use ir_gdb_adapter::attest::{RelocSpec, attest_remote_bytes_with_relocs};
    use ir_protocol::EvidenceLevel;

    // 1. 16 KiB span: head+tail match reports Sampled (8192/16384), never VerifiedInterval.
    let big = vec![0x90u8; 16 * 1024];
    let big_path = temp_image(&big);
    let big_sha = ImageDigest(image_sha1(&big));
    let mut st = AdvState::new(RegLayout::canonical(MachineTarget::X86_SYSV).packet_bytes);
    for (i, &b) in big.iter().enumerate() {
        st.mem.insert(0x40_0000 + i as u64, b);
    }
    let st = Arc::new(Mutex::new(st));
    let (addr, h) = spawn_adv_mock(Arc::clone(&st));
    let mut client = RspClient::connect(&addr, Duration::from_secs(2)).expect("connect");
    let rep = attest_remote_bytes_with_relocs(
        &mut client,
        &big,
        &big_path,
        big_sha,
        0x40_0000,
        None,
        &[AttestSpan { file_offset: 0, static_va: 0x40_0000, len: big.len() as u64 }],
        &[],
        &[],
        false,
    )
    .expect("sampled attest");
    assert_eq!(rep.attestation.evidence_level, EvidenceLevel::Sampled);
    assert_eq!(rep.attestation.verified_bytes, 8192);
    assert_eq!(rep.attestation.total_exec_bytes, 16 * 1024);
    assert!(rep.reverify_spans.is_empty());

    // 2. PE ASLR DIR64 relocation incl. straddling 4-byte tail slot does not corrupt next section bytes.
    let mut pe_bytes = vec![0x11u8; 16];
    // Full DIR64 at offset 0 (orig 0x1_4000_0000), straddling DIR64 at offset 12 (orig 0x0000_0000_1234_5678, backed_len=4),
    // followed by next section sentinel byte at offset 16.
    let full_orig = 0x1_4000_0000u64;
    let straddle_orig = 0x0000_0000_1234_5678u64;
    pe_bytes[0..8].copy_from_slice(&full_orig.to_le_bytes());
    pe_bytes[12..16].copy_from_slice(&straddle_orig.to_le_bytes()[..4]);
    pe_bytes.push(0xaa);
    pe_bytes.push(0xbb);
    pe_bytes.push(0xcc);
    pe_bytes.push(0xdd);
    let slide = 0x2000_0000u64;
    let mut st2 = AdvState::new(RegLayout::canonical(MachineTarget::X86_SYSV).packet_bytes);
    let mut remote_sec0 = pe_bytes[..16].to_vec();
    remote_sec0[0..8].copy_from_slice(&full_orig.wrapping_add(slide).to_le_bytes());
    remote_sec0[12..16].copy_from_slice(&straddle_orig.wrapping_add(slide).to_le_bytes()[..4]);
    for (i, &b) in remote_sec0.iter().enumerate() {
        st2.mem.insert(0x1_4000_0000 + slide + i as u64, b);
    }
    for (i, &b) in pe_bytes[16..20].iter().enumerate() {
        st2.mem.insert(0x1_4000_1000 + slide + i as u64, b);
    }
    let st2 = Arc::new(Mutex::new(st2));
    let (addr2, h2) = spawn_adv_mock(Arc::clone(&st2));
    let mut c2 = RspClient::connect(&addr2, Duration::from_secs(2)).expect("connect2");
    let specs = vec![
        RelocSpec { file_offset: 0, orig_word: Some((full_orig, 8)) },
        RelocSpec { file_offset: 12, orig_word: Some((straddle_orig, 4)) },
    ];
    let pe_sha = ImageDigest(image_sha1(&pe_bytes));
    let pe_rep = attest_remote_bytes_with_relocs(
        &mut c2,
        &pe_bytes,
        &big_path,
        pe_sha,
        0x1_4000_0000,
        Some(0x1_4000_0000 + slide),
        &[
            AttestSpan { file_offset: 0, static_va: 0x1_4000_0000, len: 16 },
            AttestSpan { file_offset: 16, static_va: 0x1_4000_1000, len: 4 },
        ],
        &[],
        &specs,
        false,
    )
    .expect("relocated pe attest");
    assert_eq!(pe_rep.attestation.evidence_level, EvidenceLevel::VerifiedAtStop);
    // Flip a non-relocated byte in section 1 -> fails closed without allow_unverified, Unverified with it.
    st2.lock().expect("lock").mem.insert(0x1_4000_1000 + slide + 1, 0x99);
    let err = attest_remote_bytes_with_relocs(
        &mut c2,
        &pe_bytes,
        &big_path,
        pe_sha,
        0x1_4000_0000,
        Some(0x1_4000_0000 + slide),
        &[
            AttestSpan { file_offset: 0, static_va: 0x1_4000_0000, len: 16 },
            AttestSpan { file_offset: 16, static_va: 0x1_4000_1000, len: 4 },
        ],
        &[],
        &specs,
        false,
    )
    .expect_err("must fail on unexpected diff");
    assert!(err.contains("do not match"), "{err}");
    let unv = attest_remote_bytes_with_relocs(
        &mut c2,
        &pe_bytes,
        &big_path,
        pe_sha,
        0x1_4000_0000,
        Some(0x1_4000_0000 + slide),
        &[
            AttestSpan { file_offset: 0, static_va: 0x1_4000_0000, len: 16 },
            AttestSpan { file_offset: 16, static_va: 0x1_4000_1000, len: 4 },
        ],
        &[],
        &specs,
        true,
    )
    .expect("allow_unverified");
    assert_eq!(unv.attestation.evidence_level, EvidenceLevel::Unverified);

    // 3. GUI mGBA GBA RTC/GPIO hole (0x080000c4/c6/c8 = 0x03/0x05/0x01) passes cleanly.
    let rom = vec![0x00u8; 0x200];
    let mut st3 = AdvState::new(RegLayout::canonical(MachineTarget::GBA).packet_bytes);
    for (i, &b) in rom.iter().enumerate() {
        st3.mem.insert(0x0800_0000 + i as u64, b);
    }
    st3.mem.insert(0x0800_00c4, 0x03);
    st3.mem.insert(0x0800_00c6, 0x05);
    st3.mem.insert(0x0800_00c8, 0x01);
    let st3 = Arc::new(Mutex::new(st3));
    let (addr3, h3) = spawn_adv_mock(Arc::clone(&st3));
    let mut c3 = RspClient::connect(&addr3, Duration::from_secs(2)).expect("connect3");
    let gba_sha = ImageDigest(image_sha1(&rom));
    let gba_rep = attest_remote_bytes_with_relocs(
        &mut c3,
        &rom,
        &big_path,
        gba_sha,
        0x0800_0000,
        None,
        &[
            AttestSpan { file_offset: 0, static_va: 0x0800_0000, len: 0xc0 },
            AttestSpan { file_offset: 0x100, static_va: 0x0800_0100, len: 0x100 },
        ],
        &[ir_protocol::AddrSpan::new(0x0800_0000, 0x200).expect("map")],
        &[],
        false,
    )
    .expect("gba gpio hole attest");
    assert_eq!(gba_rep.attestation.evidence_level, EvidenceLevel::VerifiedAtStop);
    st3.lock().expect("lock").mem.insert(0x0800_0004, 0xff);
    assert!(attest_remote_bytes_with_relocs(
        &mut c3,
        &rom,
        &big_path,
        gba_sha,
        0x0800_0000,
        None,
        &[
            AttestSpan { file_offset: 0, static_va: 0x0800_0000, len: 0xc0 },
            AttestSpan { file_offset: 0x100, static_va: 0x0800_0100, len: 0x100 },
        ],
        &[ir_protocol::AddrSpan::new(0x0800_0000, 0x200).expect("map")],
        &[],
        false,
    )
    .is_err());

    let _ = std::fs::remove_file(&big_path);
    drop((client, c2, c3));
    let _ = (h.join(), h2.join(), h3.join());
}

#[test]
fn breakpoint_safe_apply_mid_chunk_failure_and_code_gen() {
    use ir_protocol::{CodeGeneration, EvidenceLevel};

    let base = 0x5555_0000u64;
    let code = [0x90u8; 16];
    let layout = RegLayout::canonical(MachineTarget::X86_SYSV);
    let st = Arc::new(Mutex::new(AdvState::new(layout.packet_bytes)));
    {
        let mut s = st.lock().expect("lock");
        for (i, &b) in code.iter().enumerate() {
            s.mem.insert(base + i as u64, b);
        }
    }
    let (addr, h) = spawn_adv_mock(Arc::clone(&st));
    let client = RspClient::connect(&addr, Duration::from_secs(2)).expect("connect");
    let mut m = GdbMachine::new(client, GdbConfig {
        contract: ImageContract {
            target: MachineTarget::X86_SYSV,
            sha1: ImageDigest(image_sha1(&code)),
            placement: ir_protocol::Placement {
                static_base: base,
                runtime_base: base,
                mapping_spans: vec![ir_protocol::AddrSpan::new(base, code.len() as u64).expect("span")],
            },
        },
        attestation: ir_protocol::AttestationReport {
            evidence_level: EvidenceLevel::VerifiedAtStop,
            code_generation: CodeGeneration::INITIAL,
            verified_bytes: code.len() as u64,
            total_exec_bytes: code.len() as u64,
            detail: None,
        },
        objects: vec![],
        exec_spans: vec![ir_protocol::AddrSpan::new(base, code.len() as u64).expect("exec")],
        probe_spans: vec![],
        reverify_spans: vec![(ir_protocol::AddrSpan::new(base, code.len() as u64).expect("rev"), code.to_vec())],
        layout,
        max_events: 16,
        close_mode: CloseMode::Detach,
    });

    // Data-only RAM write preserves CodeGeneration(0).
    m.apply(&StateDelta {
        regs: BTreeMap::new(),
        mem: vec![(0x7000_0000, vec![1, 2, 3, 4])],
        inputs: BTreeMap::new(),
    })
    .expect("data write");
    assert_eq!(m.attestation().code_generation, CodeGeneration(0));

    // Exec-span write overlapping installed Z0 removes z0 -> M -> re-arms Z0, marks Diverged, bumps gen.
    let _bp = m.install(ProbeSpec {
        trigger: Trigger::Exec(Coord { context: 0, addr: base }),
        projections: vec![],
        mode: ProbeMode::Break,
    })
    .expect("install bp");
    st.lock().expect("lock").events.clear();
    m.apply(&StateDelta {
        regs: BTreeMap::new(),
        mem: vec![(base, vec![0xc3, 0x90])],
        inputs: BTreeMap::new(),
    })
    .expect("code write");
    let att = m.attestation();
    assert_eq!(att.evidence_level, EvidenceLevel::Diverged);
    assert_eq!(att.code_generation, CodeGeneration(1));
    let evs = st.lock().expect("lock").events.clone();
    let idx_z = evs.iter().position(|e| e.starts_with("z0,")).expect("z0 before M");
    let idx_m = evs.iter().position(|e| e.starts_with("M")).expect("M write");
    let idx_re = evs.iter().rposition(|e| e.starts_with("Z0,")).expect("Z0 re-armed after M");
    assert!(idx_z < idx_m && idx_m < idx_re, "expected z0 < M < Z0: {evs:?}");

    // Mid-chunk M failure marks Diverged and records byte progress.
    st.lock().expect("lock").m_count = 0;
    st.lock().expect("lock").fail_second_m = true;
    let err = m.apply(&StateDelta {
        regs: BTreeMap::new(),
        mem: vec![(0x7000_0100, vec![0xab; 32])],
        inputs: BTreeMap::new(),
    })
    .expect_err("mid-chunk failure");
    assert!(matches!(err, RuntimeError::RemoteIo), "{err:?}");
    let detail = m.attestation().detail.unwrap_or_default();
    assert!(detail.contains("after 8 byte(s)"), "{detail}");
    {
        let s = st.lock().expect("lock");
        for off in 0..8u64 {
            assert_eq!(s.mem.get(&(0x7000_0100 + off)).copied(), Some(0xab), "missing byte at +{off}");
        }
        assert_eq!(s.mem.get(&0x7000_0108), None, "chunk 2 should not have written");
    }
    drop(m);
    let _ = h.join();
}

#[test]
fn watchpoints_z1_fallback_async_interrupt_and_threads() {
    use ir_protocol::{AccessKind, Capability};

    let base = 0x5555_0000u64;
    let code = [0x90u8; 8];
    let layout = RegLayout::canonical(MachineTarget::X86_SYSV);
    let st = Arc::new(Mutex::new(AdvState::new(layout.packet_bytes)));
    {
        let mut s = st.lock().expect("lock");
        for (i, &b) in code.iter().enumerate() {
            s.mem.insert(base + i as u64, b);
        }
        s.refuse_z0 = true;
        s.refuse_z3_empty = true;
        s.watch_stop_addr = Some(0x7000_0020);
        s.threads = Some(vec!["1".into(), "2".into(), "3".into()]);
    }
    let (addr, h) = spawn_adv_mock(Arc::clone(&st));
    let client = RspClient::connect(&addr, Duration::from_millis(250)).expect("connect");
    let mut m = GdbMachine::new(client, GdbConfig {
        contract: ImageContract {
            target: MachineTarget::X86_SYSV,
            sha1: ImageDigest(image_sha1(&code)),
            placement: ir_protocol::Placement {
                static_base: base,
                runtime_base: base,
                mapping_spans: vec![ir_protocol::AddrSpan::new(base, code.len() as u64).expect("span")],
            },
        },
        attestation: ir_protocol::AttestationReport::default(),
        objects: vec![],
        exec_spans: vec![],
        probe_spans: vec![],
        reverify_spans: vec![],
        layout,
        max_events: 16,
        close_mode: CloseMode::Detach,
    });

    // Z0 refused -> Z1 fallback -> remove sends z1 (not z0).
    let bp = m.install(ProbeSpec {
        trigger: Trigger::Exec(Coord { context: 0, addr: base }),
        projections: vec![],
        mode: ProbeMode::Break,
    })
    .expect("Z1 fallback install");
    assert!(st.lock().expect("lock").breakpoints.contains(&(1, base, 1)));
    m.remove(bp).expect("remove z1");
    assert!(st.lock().expect("lock").breakpoints.is_empty());

    // Empty Z3 reply -> non-fatal UnsupportedCapability(HardwareWatchpoint).
    let wp_unsup = m.install(ProbeSpec {
        trigger: Trigger::MemAccess {
            span: ir_protocol::AddrSpan::new(0x7000_0000, 4).expect("span"),
            access: AccessKind::Read,
        },
        projections: vec![],
        mode: ProbeMode::Break,
    })
    .expect_err("Z3 unsupported");
    assert!(matches!(wp_unsup, RuntimeError::UnsupportedCapability(Capability::HardwareWatchpoint)), "{wp_unsup:?}");

    // Z2 write watchpoint installs; unrelated watch_addr must not misattribute to it.
    let wp = m.install(ProbeSpec {
        trigger: Trigger::MemAccess {
            span: ir_protocol::AddrSpan::new(0x7000_0020, 4).expect("span"),
            access: AccessKind::Write,
        },
        projections: vec![],
        mode: ProbeMode::Break,
    })
    .expect("Z2 install");
    // Duplicate watchpoint rejected cleanly without sharing a target slot.
    let dup = m.install(ProbeSpec {
        trigger: Trigger::MemAccess {
            span: ir_protocol::AddrSpan::new(0x7000_0020, 4).expect("span"),
            access: AccessKind::Write,
        },
        projections: vec![],
        mode: ProbeMode::Break,
    });
    assert!(matches!(dup, Err(RuntimeError::InvalidProbe)), "{dup:?}");
    st.lock().expect("lock").watch_stop_addr = Some(0xdead_beef);
    let miss = m.run(RunUntil::Exit).expect("unrelated watch_addr");
    assert!(!matches!(miss.reason, StopReason::ProbeHit(_)), "{miss:?}");

    // Matching watch_addr emits WatchHit.
    st.lock().expect("lock").watch_stop_addr = Some(0x7000_0020);
    let stop = m.run(RunUntil::Exit).expect("watch hit");
    assert_eq!(stop.reason, StopReason::ProbeHit(wp));
    let evs = m.drain_events().expect("events");
    assert!(evs.iter().any(|e| matches!(
        &e.payload,
        EventPayload::WatchHit { watched, trigger: AccessKind::Write, delta: None, .. }
            if watched.start == 0x7000_0020 && watched.len == 4
    )), "{evs:?}");
    m.remove(wp).expect("remove watch");

    // Multi-packet qfThreadInfo/qsThreadInfo + Hg select + unknown thread rejection.
    let threads = m.list_threads().expect("threads");
    assert_eq!(threads.len(), 3, "{threads:?}");
    assert!(threads.iter().any(|t| t.id == "1" && t.current));
    m.select_thread("2").expect("select 2");
    assert_eq!(st.lock().expect("lock").selected_thread.as_deref(), Some("2"));
    assert!(m.select_thread("99").is_err(), "unknown thread rejected non-fatally");

    // Async Ctrl-C on timed-out continue returns StopReason::Interrupted non-fatally.
    st.lock().expect("lock").delay_cont = true;
    let istop = m.run(RunUntil::Exit).expect("interrupted");
    assert_eq!(istop.reason, StopReason::Interrupted);
    assert!(st.lock().expect("lock").saw_ctrl_c, "stub must receive raw 0x03");
    let snap = m.snapshot(&StateQuery { regs: vec![ir_protocol::RegId(0)], mem_spans: vec![] }).expect("still alive");
    assert_eq!(snap.regs[&ir_protocol::RegId(0)].low_u64(), 0);
    let intr = m.interrupt().expect("interrupt when stopped");
    assert_eq!(intr.reason, StopReason::Interrupted);

    // Fallback to single implicit thread when stub does not implement qfThreadInfo.
    st.lock().expect("lock").threads = None;
    let fb = m.list_threads().expect("fallback threads");
    assert_eq!(fb.len(), 1);
    drop(m);
    let _ = h.join();
}

#[test]
fn overlapping_watchpoints_unknown_threads_and_partial_reg_write_abort() {
    use std::io::{Read, Write};
    use std::net::TcpListener;

    struct State {
        regs: Vec<u8>,
        no_ack: bool,
        cont_idx: usize,
        threads: Option<Vec<&'static str>>,
        qc: Option<&'static str>,
        fail_g: bool,
        fail_second_p: bool,
        p_calls: usize,
    }
    let layout = RegLayout::canonical(MachineTarget::X86_SYSV);
    let mut regs = vec![0u8; layout.packet_bytes];
    let base = 0x7000_0000u64;
    let code = [0x90u8, 0x90, 0xc3];
    layout.encode_single(&mut regs, registers::x86::RIP, &Bits::from_u64(Width::B64, base)).expect("rip");
    let st = Arc::new(Mutex::new(State {
        regs,
        no_ack: false,
        cont_idx: 0,
        threads: None,
        qc: None,
        fail_g: false,
        fail_second_p: false,
        p_calls: 0,
    }));
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
    let addr = listener.local_addr().expect("addr").to_string();
    let st_srv = Arc::clone(&st);
    let layout_srv = layout.clone();
    let h = std::thread::spawn(move || {
        let (mut stream, _) = listener.accept().expect("accept");
        let mut buf = [0u8; 4096];
        loop {
            let mut b = [0u8; 1];
            match stream.read(&mut b) {
                Ok(0) | Err(_) => break,
                Ok(_) if b[0] == b'$' => {}
                Ok(_) => continue,
            }
            let mut len = 0;
            loop {
                let mut ch = [0u8; 1];
                if stream.read_exact(&mut ch).is_err() { return; }
                if ch[0] == b'#' { break; }
                buf[len] = ch[0];
                len += 1;
            }
            let mut csum = [0u8; 2];
            if stream.read_exact(&mut csum).is_err() { return; }
            let cmd = String::from_utf8_lossy(&buf[..len]).to_string();
            let mut s = st_srv.lock().expect("lock");
            if !s.no_ack {
                let _ = stream.write_all(b"+");
            }
            let reply = if cmd.starts_with("qSupported") {
                "PacketSize=4000;QStartNoAckMode+".to_string()
            } else if cmd == "QStartNoAckMode" {
                s.no_ack = true;
                "OK".to_string()
            } else if cmd == "vCont?" || cmd == "qOffsets" || cmd.starts_with("qXfer:") {
                String::new()
            } else if cmd == "qC" {
                s.qc.map_or_else(String::new, |t| format!("QC{t}"))
            } else if cmd == "qfThreadInfo" {
                s.threads.as_ref().map_or_else(String::new, |ts| format!("m{}", ts.join(",")))
            } else if cmd == "qsThreadInfo" {
                "l".to_string()
            } else if cmd == "g" {
                hex_encode(&s.regs)
            } else if cmd.starts_with('G') {
                if s.fail_g { "E01".into() } else { "OK".into() }
            } else if let Some(rest) = cmd.strip_prefix('P') {
                s.p_calls += 1;
                if s.fail_second_p && s.p_calls >= 2 {
                    "E01".into()
                } else if let Some((num_s, val_s)) = rest.split_once('=')
                    && let Ok(num) = usize::from_str_radix(num_s, 16)
                    && let Ok(bytes) = ir_gdb_adapter::rsp::hex_decode(val_s)
                    && let Some(slot) = layout_srv.slots.iter().find(|sl| sl.gdb_regnum == num)
                {
                    s.regs[slot.offset..slot.offset + slot.byte_len].copy_from_slice(&bytes);
                    "OK".into()
                } else {
                    "E01".into()
                }
            } else if let Some(rest) = cmd.strip_prefix('m') {
                let (a_s, l_s) = rest.split_once(',').unwrap_or(("0", "0"));
                let a = u64::from_str_radix(a_s, 16).unwrap_or(0);
                let l = usize::from_str_radix(l_s, 16).unwrap_or(0);
                if a >= base && a + l as u64 <= base + code.len() as u64 {
                    hex_encode(&code[(a - base) as usize..(a - base) as usize + l])
                } else {
                    "E0e".into()
                }
            } else if cmd.starts_with("Z2,") || cmd.starts_with("Z4,") || cmd.starts_with("z2,") || cmd.starts_with("z4,") {
                "OK".into()
            } else if cmd == "c" {
                s.cont_idx += 1;
                match s.cont_idx {
                    1 => "T05watch:70000100;".into(),
                    2 => "T05awatch:70000100;".into(),
                    _ => "W00".into(),
                }
            } else if cmd == "D" {
                "OK".into()
            } else {
                String::new()
            };
            let sum = reply.bytes().fold(0u8, u8::wrapping_add);
            let _ = stream.write_all(format!("${reply}#{sum:02x}").as_bytes());
        }
    });

    let img = temp_image(&code);
    let client = RspClient::connect(&addr, Duration::from_secs(2)).expect("connect");
    let mut m = GdbMachine::new(client, GdbConfig {
        contract: ImageContract {
            target: MachineTarget::X86_SYSV,
            sha1: ImageDigest(image_sha1(&code)),
            placement: ir_protocol::Placement {
                static_base: base,
                runtime_base: base,
                mapping_spans: vec![ir_protocol::AddrSpan::new(base, code.len() as u64).expect("span")],
            },
        },
        objects: vec![],
        exec_spans: vec![ir_protocol::AddrSpan::new(base, code.len() as u64).expect("span")],
        probe_spans: vec![],
        reverify_spans: vec![(ir_protocol::AddrSpan::new(base, code.len() as u64).expect("span"), code.to_vec())],
        attestation: ir_protocol::AttestationReport::verified_at_stop(code.len() as u64),
        layout,
        max_events: 16,
        close_mode: CloseMode::Detach,
    });
    let _ = std::fs::remove_file(&img);

    // 1. Unknown thread identity yields [] when qC/qfThreadInfo absent, and current:false when unmatched.
    assert!(m.list_threads().expect("empty unknown").is_empty());
    st.lock().expect("lock").threads = Some(vec!["2", "3"]);
    let unmatched = m.list_threads().expect("unmatched");
    assert_eq!(unmatched.len(), 2);
    assert!(unmatched.iter().all(|t| !t.current), "unmatched current_thread must not lie: {unmatched:?}");

    // 2. Overlapping Z2 + Z4 is rejected so GNU gdbserver `watch:` reads cannot fabricate writes;
    //    separate Z2 and Z4 installs dispatch `watch` and `awatch` cleanly.
    let wp_w = m.install(ProbeSpec {
        trigger: Trigger::MemAccess {
            span: ir_protocol::AddrSpan::new(0x7000_0100, 4).expect("span"),
            access: ir_protocol::AccessKind::Write,
        },
        projections: vec![],
        mode: ProbeMode::Break,
    }).expect("Z2");
    let overlap_err = m.install(ProbeSpec {
        trigger: Trigger::MemAccess {
            span: ir_protocol::AddrSpan::new(0x7000_0100, 4).expect("span"),
            access: ir_protocol::AccessKind::ReadWrite,
        },
        projections: vec![],
        mode: ProbeMode::Break,
    }).expect_err("overlapping Z2+Z4 must be refused");
    assert!(matches!(overlap_err, RuntimeError::Trace(_)), "{overlap_err:?}");

    let s1 = m.run(RunUntil::Exit).expect("watch hit");
    assert_eq!(s1.reason, StopReason::ProbeHit(wp_w));
    let e1 = m.drain_events().expect("e1");
    let ids1: Vec<_> = e1.iter().map(|e| e.probe_id).collect();
    assert_eq!(ids1, vec![wp_w, ir_protocol::ProbeId(0)], "{e1:?}");

    m.remove(wp_w).expect("remove Z2");
    let wp_rw = m.install(ProbeSpec {
        trigger: Trigger::MemAccess {
            span: ir_protocol::AddrSpan::new(0x7000_0100, 4).expect("span"),
            access: ir_protocol::AccessKind::ReadWrite,
        },
        projections: vec![],
        mode: ProbeMode::Break,
    }).expect("Z4 after removing Z2");
    let s2 = m.run(RunUntil::Exit).expect("awatch hit");
    assert_eq!(s2.reason, StopReason::ProbeHit(wp_rw));
    let e2 = m.drain_events().expect("e2");
    let ids2: Vec<_> = e2.iter().map(|e| e.probe_id).collect();
    assert_eq!(ids2, vec![wp_rw, ir_protocol::ProbeId(0)], "{e2:?}");

    // 3. Partial P write followed by refused G fallback (no desync) marks Diverged and closes transport.
    {
        let mut s = st.lock().expect("lock");
        s.fail_second_p = true;
        s.fail_g = true;
    }
    let mut regs = BTreeMap::new();
    regs.insert(ir_protocol::RegId(0), Bits::from_u64(Width::B64, 1));
    regs.insert(ir_protocol::RegId(1), Bits::from_u64(Width::B64, 2));
    assert!(matches!(
        m.apply(&StateDelta { regs, mem: vec![], inputs: BTreeMap::new() }),
        Err(RuntimeError::RemoteIo)
    ));
    assert_eq!(m.attestation().evidence_level, ir_protocol::EvidenceLevel::Diverged);
    assert!(matches!(
        m.snapshot(&StateQuery { regs: vec![ir_protocol::RegId(0)], mem_spans: vec![] }),
        Err(RuntimeError::RemoteIo)
    ), "transport must be closed after partial register write failure");
    assert!(
        m.shutdown_report().is_err(),
        "shutdown_report must report Err after abort_transport()"
    );

    drop(m);
    let _ = h.join();
}

#[test]
fn write_regs_xx_prefix_fallback_and_max_threads_page_termination() {
    use std::io::{Read, Write};
    use std::net::TcpListener;

    struct State {
        g_reply: String,
        last_g_write: Option<String>,
        thread_page: usize,
    }
    let layout = RegLayout::canonical(MachineTarget::X86_SYSV);
    let mut regs = vec![0u8; layout.packet_bytes];
    let base = 0x7000_0000u64;
    let code = [0x90u8, 0x90, 0xc3];
    layout
        .encode_single(&mut regs, registers::x86::RIP, &Bits::from_u64(Width::B64, base))
        .expect("rip");
    // Pick `r15` (strictly before `rip` so snapshot/read_state keeps concrete `rip`).
    let max_slot = layout
        .slots
        .iter()
        .find(|s| s.name == "r15")
        .expect("r15 slot");
    let mut g_reply = hex_encode(&regs);
    // Replace the last slot's bytes with `xx` while keeping earlier registers concrete.
    let xx_start = max_slot.offset * 2;
    let xx_end = (max_slot.offset + max_slot.byte_len) * 2;
    g_reply.replace_range(xx_start..xx_end, &"x".repeat(xx_end - xx_start));
    let expected_prefix_hex_len = layout
        .slots
        .iter()
        .filter(|s| s.offset + s.byte_len <= max_slot.offset)
        .map(|s| (s.offset + s.byte_len) * 2)
        .max()
        .expect("prefix len");
    let xx_reg = max_slot.ir_reg.expect("ir_reg");

    let st = Arc::new(Mutex::new(State {
        g_reply,
        last_g_write: None,
        thread_page: 0,
    }));
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
    let addr = listener.local_addr().expect("addr").to_string();
    let st_srv = Arc::clone(&st);
    let h = std::thread::spawn(move || {
        let (mut stream, _) = listener.accept().expect("accept");
        let mut buf = [0u8; 4096];
        loop {
            let mut b = [0u8; 1];
            match stream.read(&mut b) {
                Ok(0) | Err(_) => break,
                Ok(_) if b[0] == b'$' => {}
                Ok(_) => continue,
            }
            let mut len = 0;
            loop {
                let mut ch = [0u8; 1];
                if stream.read_exact(&mut ch).is_err() {
                    return;
                }
                if ch[0] == b'#' {
                    break;
                }
                buf[len] = ch[0];
                len += 1;
            }
            let mut csum = [0u8; 2];
            if stream.read_exact(&mut csum).is_err() {
                return;
            }
            let cmd = String::from_utf8_lossy(&buf[..len]).to_string();
            let _ = stream.write_all(b"+");
            let mut s = st_srv.lock().expect("lock");
            let reply = if cmd.starts_with("qSupported") {
                "PacketSize=4000".to_string()
            } else if cmd == "vCont?" || cmd == "qOffsets" || cmd.starts_with("qXfer:") {
                String::new()
            } else if cmd == "qC" {
                "QC1".to_string()
            } else if cmd == "qfThreadInfo" {
                s.thread_page = 1;
                "m1".to_string()
            } else if cmd == "qsThreadInfo" {
                if s.thread_page < ir_protocol::MAX_THREADS {
                    s.thread_page += 1;
                    format!("m{:x}", s.thread_page)
                } else {
                    "l".to_string()
                }
            } else if cmd == "g" {
                s.g_reply.clone()
            } else if cmd.starts_with('P') {
                // Refuse P so G fallback is exercised.
                String::new()
            } else if let Some(rest) = cmd.strip_prefix('G') {
                s.last_g_write = Some(rest.to_string());
                "OK".to_string()
            } else if let Some(rest) = cmd.strip_prefix('m') {
                let (a_s, l_s) = rest.split_once(',').unwrap_or(("0", "0"));
                let a = u64::from_str_radix(a_s, 16).unwrap_or(0);
                let l = usize::from_str_radix(l_s, 16).unwrap_or(0);
                if a >= base && a + l as u64 <= base + code.len() as u64 {
                    hex_encode(&code[(a - base) as usize..(a - base) as usize + l])
                } else {
                    "E0e".into()
                }
            } else if cmd == "D" {
                "OK".into()
            } else {
                String::new()
            };
            let sum = reply.bytes().fold(0u8, u8::wrapping_add);
            let _ = stream.write_all(format!("${reply}#{sum:02x}").as_bytes());
        }
    });

    let img = temp_image(&code);
    let client = RspClient::connect(&addr, Duration::from_secs(2)).expect("connect");
    let mut m = GdbMachine::new(client, GdbConfig {
        contract: ImageContract {
            target: MachineTarget::X86_SYSV,
            sha1: ImageDigest(image_sha1(&code)),
            placement: ir_protocol::Placement {
                static_base: base,
                runtime_base: base,
                mapping_spans: vec![ir_protocol::AddrSpan::new(base, code.len() as u64).expect("span")],
            },
        },
        objects: vec![],
        exec_spans: vec![ir_protocol::AddrSpan::new(base, code.len() as u64).expect("span")],
        probe_spans: vec![],
        reverify_spans: vec![(ir_protocol::AddrSpan::new(base, code.len() as u64).expect("span"), code.to_vec())],
        attestation: ir_protocol::AttestationReport::verified_at_stop(code.len() as u64),
        layout,
        max_events: 16,
        close_mode: CloseMode::Detach,
    });
    let _ = std::fs::remove_file(&img);

    // 1. Refuse write overlapping unavailable `xx` slot cleanly without poisoning.
    let mut bad_regs = BTreeMap::new();
    bad_regs.insert(xx_reg, Bits::from_u64(Width::B64, 0x42));
    let err = m
        .apply(&StateDelta { regs: bad_regs, mem: vec![], inputs: BTreeMap::new() })
        .expect_err("write to xx slot must be refused");
    assert!(matches!(err, RuntimeError::Trace(_)), "{err:?}");
    assert_eq!(m.attestation().evidence_level, ir_protocol::EvidenceLevel::VerifiedAtStop);
    assert!(
        m.snapshot(&StateQuery { regs: vec![ir_protocol::RegId(0)], mem_spans: vec![] }).is_ok(),
        "recoverable Trace refusal must not close or poison transport"
    );

    // 2. Writing RAX before `xx` slot uses truncated slot-aligned G prefix with zero `x` chars.
    let mut ok_regs = BTreeMap::new();
    ok_regs.insert(ir_protocol::RegId(0), Bits::from_u64(Width::B64, 0x1234));
    m.apply(&StateDelta { regs: ok_regs, mem: vec![], inputs: BTreeMap::new() })
        .expect("truncated G prefix fallback should succeed");
    let g_written = st.lock().expect("lock").last_g_write.clone().expect("G sent");
    assert_eq!(g_written.len(), expected_prefix_hex_len, "{g_written}");
    assert!(!g_written.contains('x') && !g_written.contains('X'), "must never send literal xx");

    // 3. Exactly MAX_THREADS threads delivered one per page + terminating `l` succeeds.
    let threads = m.list_threads().expect("256 threads accepted");
    assert_eq!(threads.len(), ir_protocol::MAX_THREADS);
    assert_eq!(m.shutdown_report(), Ok(()));

    drop(m);
    let _ = h.join();
}
