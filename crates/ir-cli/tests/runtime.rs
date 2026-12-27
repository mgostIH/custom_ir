#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{fs, io::{BufReader, BufWriter, Write}, path::{Path, PathBuf}, process::{Child, ChildStdin, ChildStdout, Command, Output, Stdio}, sync::{OnceLock, atomic::{AtomicU64, Ordering}}, thread, time::{Duration, Instant}};

use ir_core::ast::{Bits, Endian, RegId, Width};
use arch_common::MachineTarget;
use arch_common::registers::x86::RFLAGS;
use ir_protocol::{AccessKind, AddrSpan, Capability, Coord, EventPayload, ImageContract, MemSpanQuery, MutableMachine, ObservableMachine, Placement, ProbeMode, ProbeSpec, Projection, ReturnGoal, ReversibleMachine, RunUntil, RuntimeError, StateDelta, StateQuery, StopReason, TargetAddr, Trigger, transport::TransportMachine};
use object::{Object, ObjectSymbol};
use serde_json::Value;

#[path = "support/runtime_elf.rs"]
mod runtime_elf;

const CLI: &str = env!("CARGO_BIN_EXE_custom-ir");
static NEXT: AtomicU64 = AtomicU64::new(0);

fn test_adapter() -> &'static Path {
    static ADAPTER: OnceLock<PathBuf> = OnceLock::new();
    ADAPTER.get_or_init(|| {
        if let Some(path) = std::env::var_os("CUSTOM_IR_PTRACE_ADAPTER") {
            return fs::canonicalize(path).expect("CUSTOM_IR_PTRACE_ADAPTER");
        }
        let sibling = Path::new(CLI).with_file_name("ir-linux-adapter");
        if !sibling.is_file() {
            let profile = sibling.parent().expect("CLI profile");
            let mut build = Command::new(env!("CARGO"));
            build.args(["build", "--locked", "--offline", "-p", "ir-linux-adapter"]);
            if profile.ends_with("release") { build.arg("--release"); }
            check(build.output().expect("build test adapter"));
            assert!(sibling.is_file(), "missing built adapter: {}", sibling.display());
        }
        sibling
    })
}

struct Fixture { dir: PathBuf, image: PathBuf, adapter: PathBuf }
impl Fixture {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!("ir-runtime-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
        fs::create_dir(&dir).expect("isolated fixture directory");
        let image = dir.join("fixture.elf");
        runtime_elf::build(&image, false);
        let adapter = test_adapter().to_owned();
        Self { dir, image, adapter }
    }

    fn cli(&self, subcommand: &str) -> Command {
        let mut command = Command::new(CLI);
        command.args(["runtime", subcommand, "--format", "json", "--elf"]).arg(&self.image).arg("--adapter").arg(&self.adapter);
        command
    }

    fn connect(&self, args: &[&str]) -> (Child, Wire) {
        self.connect_with_limit(args, 8192)
    }

    fn connect_with_limit(&self, args: &[&str], limit: usize) -> (Child, Wire) {
        let data = fs::read(&self.image).expect("guest image");
        let expected = ImageContract { target: MachineTarget::X86_SYSV, sha1: ir_protocol::ImageDigest(arch_common::image_sha1(&data)),
            placement: Placement { static_base: 0, runtime_base: 0, mapping_spans: vec![] } };
        let mut adapter = Command::new(&self.adapter).arg(&self.image).args(args)
            .env("IRPB_EVENT_LIMIT", limit.to_string()).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("adapter");
        let reader = BufReader::new(adapter.stdout.take().expect("adapter stdout"));
        let writer = BufWriter::new(adapter.stdin.take().expect("adapter stdin"));
        match TransportMachine::connect(reader, writer, &expected) {
            Ok(machine) => (adapter, machine),
            Err(error) => { let _ = adapter.wait(); panic!("adapter handshake: {error}"); }
        }
    }

    fn build_index(&self) -> PathBuf {
        let path = self.dir.join("fixture.index");
        check(Command::new(CLI).args(["inspect", "--elf"]).arg(&self.image)
            .args(["--index-all", "--index-out"]).arg(&path).output().expect("index fixture"));
        path
    }

    fn symbol(&self, name: &str) -> u64 {
        let bytes = fs::read(&self.image).expect("ELF bytes");
        object::File::parse(&*bytes).expect("ELF symbols").symbols().find(|s| s.name() == Ok(name)).expect("fixture symbol").address()
    }
}
impl Drop for Fixture {
    fn drop(&mut self) { fs::remove_dir_all(&self.dir).expect("fixture cleanup"); }
}

type Wire = TransportMachine<BufReader<ChildStdout>, BufWriter<ChildStdin>>;
fn coord(addr: u64) -> Coord { Coord { context: 0, addr } }
fn check(output: Output) -> String {
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8(output.stdout).expect("CLI output")
}
fn report(command: &mut Command) -> Value {
    serde_json::from_str(&check(command.output().expect("runtime CLI"))).expect("JSON report")
}
fn guest_pid(adapter: &Child) -> u32 {
    let id = adapter.id();
    fs::read_to_string(format!("/proc/{id}/task/{id}/children")).expect("adapter's child list").trim().parse().expect("one traced child")
}
fn reaps(mut adapter: Child, pid: u32) {
    let deadline = Instant::now()+Duration::from_secs(2);
    let status = loop {
        if let Some(status) = adapter.try_wait().expect("adapter wait") { break status; }
        if Instant::now() >= deadline {
            let _ = adapter.kill();
            let _ = adapter.wait();
            panic!("adapter did not exit after closing its protocol stream");
        }
        thread::sleep(Duration::from_millis(5));
    };
    assert!(status.success(), "adapter exited with {status}");
    assert!(!Path::new(&format!("/proc/{pid}")).exists(), "guest process {pid} survived adapter EOF");
}

#[test]
fn runtime_adapter_mutates_selected_state_and_reaps_the_stopped_guest() {
    let fixture = Fixture::new();
    let (adapter, mut wire) = fixture.connect(&["a"]);
    let pid = guest_pid(&adapter);
    assert!(wire.capabilities().supports(Capability::HardwareWatchpoint));
    let at = coord(fixture.symbol("sample"));
    let trigger = Trigger::Exec(at);
    let first = wire.install(ProbeSpec { trigger, mode: ProbeMode::Stream, projections: vec![] }).expect("stream probe");
    let second = wire.install(ProbeSpec { trigger, mode: ProbeMode::Break, projections: vec![] }).expect("second reference");
    wire.remove(first).expect("retain second reference to INT3");
    assert_eq!(wire.run(RunUntil::Trigger(second)).expect("native entry").reason, StopReason::ProbeHit(second));
    wire.remove(second).expect("restore instruction");
    let state = fixture.symbol("state");
    let query = StateQuery { regs: vec![RegId(6), arch_common::registers::x86::RIP, arch_common::registers::x86::ZF, RFLAGS],
        mem_spans: vec![MemSpanQuery::RegRelative { reg: RegId(7), offset: 0, len: 8 }, MemSpanQuery::Absolute(AddrSpan { start: state+4, len: 12 })] };
    let initial = wire.snapshot(&query).expect("entry state with overlapping memory projections");
    assert_eq!(initial.location, at.into());
    assert_eq!(initial.regs[&RegId(6)].low_u64(), u64::from(b'a'));
    assert_eq!(initial.regs[&arch_common::registers::x86::ZF].low_u64(), initial.regs[&RFLAGS].low_u64() >> 6 & 1);
    assert_eq!(initial.mem.read_exact(state, 16).expect("coalesced state"), [5u64.to_le_bytes(), [0;8]].concat());
    for bad in [1, at.addr] {
        let error = wire.apply(&StateDelta { regs: [(RegId(6), Bits::from_u64(Width::B64, 1))].into(),
            mem: vec![(state, vec![88]), (bad, vec![0])], ..StateDelta::default() }).expect_err("rejected second row");
        if bad == 1 { assert!(matches!(error, RuntimeError::MissingMemorySpan(_))); }
        else { assert!(matches!(error, RuntimeError::ReadOnlyMemory(_))); }
        assert_eq!(wire.snapshot(&query).expect("state after rejection"), initial);
    }
    wire.apply(&StateDelta { regs: [(RegId(6), Bits::from_u64(Width::B64, 3))].into(), mem: vec![(state, 8u64.to_le_bytes().to_vec())], ..StateDelta::default() }).expect("mutate entry inputs");
    assert_eq!(wire.run(RunUntil::Steps(1)).expect("one native instruction").steps, 1);
    let stop = wire.run(RunUntil::Return(ReturnGoal::StackSlot { sp: arch_common::registers::x86::RSP, offset: 0, width: Width::B64, endian: Endian::Little, encoding: ir_protocol::TokenEncoding::ReturnToken })).expect("native return");
    assert!(matches!(stop.reason, StopReason::Returned(TargetAddr::Module(_))));
    let final_state = wire.snapshot(&StateQuery { regs: vec![RegId(0)], mem_spans: query.mem_spans }).expect("return state");
    assert_eq!(final_state.regs[&RegId(0)].low_u64(), 17);
    assert_eq!(final_state.mem.read_exact(state+8, 8), Ok(17u64.to_le_bytes().to_vec()));
    let unmapped = AddrSpan { start: 1, len: 8 };
    assert!(matches!(wire.snapshot(&StateQuery { regs: vec![], mem_spans: vec![MemSpanQuery::Absolute(unmapped)] }),
        Err(RuntimeError::MissingMemorySpan(span)) if span==unmapped));
    assert!(matches!(wire.checkpoint(), Err(RuntimeError::UnsupportedCapability(Capability::Reversible))));
    drop(wire);
    reaps(adapter, pid);
}

#[test]
fn runtime_drains_repeated_hits_in_causal_order() {
    let fixture = Fixture::new();
    let (adapter, mut wire) = fixture.connect(&[]);
    wire.install(ProbeSpec { trigger: Trigger::Exec(coord(fixture.symbol("marker"))), mode: ProbeMode::Stream,
        projections: vec![Projection::Regs(vec![RegId(1)])] }).expect("stream marker");
    assert_eq!(wire.run(RunUntil::Exit).expect("completed native execution").reason, StopReason::Exited(0));
    let rows = wire.drain_events().expect("valid pages");
    for (offset, row) in rows.iter().enumerate() {
        assert!(matches!(&row.payload, EventPayload::Hit { regs, .. } if regs[&RegId(1)].low_u64()==300-offset as u64));
    }
    assert_eq!(rows.len(), 300);
    assert!(rows.windows(2).all(|pair| pair[0].epoch < pair[1].epoch));
    drop(wire);
    assert!(adapter.wait_with_output().expect("adapter completion").status.success());
}

#[test]
fn runtime_probe_exports_auditable_edges_and_exact_write_deltas() {
    let fixture = Fixture::new();
    let trace = fixture.dir.join("trace.json");
    let index = fixture.build_index();
    let result = report(fixture.cli("probe").args(["--probe", "transfer:dispatch", "--watch", "state+8:8", "--trace-out"]).arg(&trace).args(["--", "b"]));
    assert_eq!(result["stop"]["reason"]["kind"], "Exited");
    let events = result["events"].as_array().expect("runtime events");
    assert_eq!(events[0]["payload"]["kind"], "WatchHit");
    assert_eq!(events[0]["payload"]["stop_function"], "sample");
    assert_eq!(events[0]["payload"]["delta"]["old_bytes"], serde_json::json!([0,0,0,0,0,0,0,0]));
    assert_eq!(events[0]["payload"]["delta"]["new_bytes"], serde_json::json!([43,1,0,0,0,0,0,0]));
    assert_eq!(events[1]["payload"]["dst"]["coord"]["addr"], fixture.symbol("xor_value"));
    let audit = check(Command::new(CLI).arg("trace-audit").arg(index).arg(trace).args(["--format", "json"]).output().expect("audit runtime trace"));
    let _parsed: Value = serde_json::from_str(&audit).expect("audit JSON");
    let capped_trace = fixture.dir.join("bounded.json");
    let capped = report(fixture.cli("probe").args(["--probe", "exec:marker", "--max-events", "1", "--trace-out"]).arg(&capped_trace));
    let document: Value = serde_json::from_slice(&fs::read(capped_trace).expect("export")).expect("bounded trace");
    assert_eq!(document["truncated"], true);
    assert_eq!(capped["complete"], false);
    assert_eq!(capped["event_count"], 1);
}

#[test]
fn dynamic_plan_binds_plt_and_got_tail_calls_as_machine_jumps() {
    let fixture = Fixture::new();
    let source = fixture.dir.join("dynamic.S");
    fs::write(&source, r#"
        .text
        .globl main
        .type main,@function
    main:
        sub $8, %rsp
        call getpid@PLT
        call tail
        xor %eax, %eax
        add $8, %rsp
        ret
        .size main,.-main
        .globl tail
        .type tail,@function
    tail:
        jmp *getuid@GOTPCREL(%rip)
        .size tail,.-tail
        .section .note.GNU-stack,"",@progbits
    "#).expect("write dynamic fixture");
    check(Command::new("gcc").args(["-no-pie", "-Wl,-z,lazy"]).arg(source)
        .arg("-o").arg(&fixture.image).output().expect("link against libc"));
    let index = fixture.build_index();
    let plan = report(Command::new(CLI).args(["runtime", "plan", "--format", "json", "--index"]).arg(&index));
    let tail = fixture.symbol("tail");
    let bytes = fs::read(&fixture.image).expect("linked instructions");
    let file = object::File::parse(&*bytes).expect("ELF");
    use object::ObjectSection;
    let plt = file.section_by_name(".plt").expect("PLT");
    let in_plt = plt.address()..plt.address() + plt.size();
    let planned = plan["probes"].as_array().expect("semantic probes");
    assert!(planned.iter().any(|spec| {
        let trigger = &spec["trigger"];
        trigger["transfer_kind"] == "IndirectCall"
            && trigger["coord"]["addr"].as_u64().is_some_and(|at| in_plt.contains(&at) || at == tail)
    }), "{plan}");
    let result = report(fixture.cli("probe").arg("--index").arg(&index).args(["--plan-all", "--"]));
    assert_eq!(result["stop"]["reason"], serde_json::json!({"kind":"Exited","code":0}));
    let jumps: Vec<_> = result["events"].as_array().expect("live events").iter()
        .map(|event| &event["payload"])
        .filter(|payload| payload["transfer_kind"] == "IndirectJump")
        .filter_map(|payload| payload["src"]["addr"].as_u64()).collect();
    assert!(!jumps.iter().any(|at| in_plt.contains(at)), "{result}");
    assert!(jumps.contains(&tail), "{result}");
    let manual = report(fixture.cli("probe").args(["--probe", "transfer:tail:jump"]));
    let transfer = manual["events"].as_array().expect("events").iter()
        .find(|event| event["payload"]["kind"] == "Transfer").expect("transfer event");
    assert_eq!(transfer["payload"]["transfer_kind"], "IndirectJump");
}

#[test]
fn manual_transfer_and_plan_all_capture_a_single_occurrence() {
    let fixture = Fixture::new();
    let index = fixture.build_index();
    let dispatch = fixture.symbol("dispatch");
    let result = report(fixture.cli("probe").arg("--index").arg(index)
        .args(["--probe", "transfer:dispatch", "--probe", "exec:sample", "--plan-all", "--"]));
    let transfers: Vec<_> = result["events"].as_array().expect("events").iter()
        .filter(|event| event["payload"]["src"]["addr"] == dispatch).collect();
    assert_eq!(transfers.len(), 1, "{result}");
    assert_eq!(transfers[0]["payload"]["dst"]["coord"]["addr"], fixture.symbol("add_value"));
}

#[test]
fn live_plan_budget_counts_bound_unique_transfers_not_semantic_exits() {
    let fixture = Fixture::new();
    let source = fixture.dir.join("returns.S");
    // A pushed register replaces the return token: the semantic exits are
    // unresolved jumps but the actual RET instructions cannot be probed.
    fs::write(&source, r#"
        .text
        .macro exit_site
        .type return_\@,@function
    return_\@:
        push %rax
        ret
        .size return_\@,.-return_\@
        .endm
        .rept 255
        exit_site
        .endr
        .globl _start
        .type _start,@function
    _start:
        lea marker(%rip),%rax
        call first
        call second
        xor %edi,%edi
        mov $60,%eax
        syscall
        .size _start,.-_start
        .type first,@function
    first:
        call *%rax
        ret
        .size first,.-first
        .type second,@function
    second:
        call *%rax
        ret
        .size second,.-second
        .type marker,@function
    marker:
        ret
        .size marker,.-marker
        .section .note.GNU-stack,"",@progbits
    "#).expect("write fixture");
    check(Command::new("gcc").args(["-nostdlib", "-no-pie"]).arg(source)
        .arg("-o").arg(&fixture.image).output().expect("link fixture"));
    let index = fixture.build_index();
    let first = fixture.symbol("first");
    let second = fixture.symbol("second");
    let plan = report(Command::new(CLI).args(["runtime", "plan", "--format", "json", "--index"]).arg(&index));
    let candidates = plan["probes"].as_array().expect("semantic candidates");
    assert_eq!(candidates.len(), 256);
    assert_eq!(candidates[255]["trigger"]["coord"]["addr"], first);
    for mode in ["--plan-all", "--plan-open"] {
        let result = report(fixture.cli("probe").arg("--index").arg(&index)
            .args(["--probe", "transfer:first", mode, "--"]));
        let sources: Vec<_> = result["events"].as_array().expect("events").iter()
            .map(|event| event["payload"]["src"]["addr"].as_u64().expect("transfer")).collect();
        assert_eq!(sources, [first, second], "{mode}");
    }
}

#[test]
fn invalid_probe_selectors_explain_site_requirements() {
    let fixture = Fixture::new();
    for (flag, value, expected) in [
        ("--watch", "MISSING_SYM:4", "ELF symbol"),
        ("--probe", "call:sample", "call instruction site"),
        ("--probe", "transfer:marker", "call or indirect jump"),
    ] {
        let output = fixture.cli("probe").args([flag, value]).output().expect("runtime CLI");
        assert!(!output.status.success());
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(diagnostic.contains(expected), "{diagnostic}");
        if flag == "--watch" {
            assert!(!diagnostic.contains("function symbol"), "{diagnostic}");
        } else if value.starts_with("call:") {
            assert!(diagnostic.contains("exec:"), "{diagnostic}");
        }
    }
}

#[test]
fn runtime_diff_and_divergence_report_their_first_observable_outcome() {
    let fixture = Fixture::new();
    let diff = report(fixture.cli("diff-exec").args(["--symbol", "sample", "--mem-span", "rdi+0:16", "--", "a"]));
    assert_eq!(diff["status"], "ExactMatch", "{diff}");
    let boundary = report(fixture.cli("diff-exec").args(["--symbol", "sample", "--", "a"]));
    assert_eq!(boundary["boundary"]["kind"], "MissingMemorySpan", "{boundary}");
    let divergence = report(fixture.cli("diverge").args(["--watch", "state+8:8", "--probe", "transfer:dispatch", "--run-a", "a", "--run-b", "b"]));
    assert_eq!(divergence["divergence"]["index"], 0);
    assert_eq!(divergence["divergence"]["kind"], "WriteDelta");
    let same = report(fixture.cli("diverge").args(["--probe", "transfer:dispatch", "--run-a", "a", "--run-b", "a"]));
    assert_eq!(same["status"], "NoDivergence");
    let terminated = report(fixture.cli("diverge").args(["--probe", "exec:sample", "--run-a", "a", "--run-b", "x"]));
    assert_eq!(terminated["divergence"]["kind"], "TerminalOutcome");
    assert_eq!(terminated["stop_a"]["code"], 0);
    assert_eq!(terminated["stop_b"]["code"], 1);
    let failure = fixture.cli("probe").args(["--timeout-ms", "500", "--", "z"]).output().expect("deadline-bounded run");
    assert!(!failure.status.success());
    let (pid, diagnostic) = failure.stderr.split_first_chunk::<8>().expect("guest announced its PID on stderr");
    let pid = u64::from_le_bytes(*pid);
    assert!(String::from_utf8_lossy(diagnostic).contains("deadline elapsed"));
    assert!(pid > 1 && !Path::new(&format!("/proc/{pid}")).exists(), "guest process {pid} survived CLI timeout");
}

#[test]
fn native_call_boundaries_require_calls_and_capture_before_transfer() {
    let fixture = Fixture::new();
    let result = report(fixture.cli("probe").args(["--probe", "call:dispatch:regs=rax,rip", "--", "b"]));
    let sample = &result["events"][0]["payload"];
    assert_eq!(sample["kind"], "CallSample");
    assert_eq!(sample["regs"]["rip"], fixture.symbol("dispatch"));
    assert_eq!(sample["regs"]["rax"], fixture.symbol("xor_value"));
    assert_eq!(sample["callee"]["coord"]["addr"], fixture.symbol("xor_value"));
    let (adapter, mut wire) = fixture.connect(&[]);
    let pid = guest_pid(&adapter);
    for trigger in [Trigger::Exec(coord(fixture.symbol("state"))), Trigger::CallBoundary(coord(fixture.symbol("marker")))] {
        assert!(matches!(wire.install(ProbeSpec { trigger, mode: ProbeMode::Stream, projections: vec![] }), Err(RuntimeError::InvalidProbe)));
    }
    drop(wire);
    reaps(adapter, pid);
}

#[test]
fn hardware_filters_do_not_assert_exact_operations_and_slices_are_unique() {
    let fixture = Fixture::new();
    let (mut adapter, mut wire) = fixture.connect(&[]);
    let span = AddrSpan { start: fixture.symbol("state"), len: 8 };
    wire.install(ProbeSpec { trigger: Trigger::MemAccess { span, access: AccessKind::ReadWrite }, mode: ProbeMode::Stream, projections: vec![] }).expect("watch without delta");
    wire.install(ProbeSpec { trigger: Trigger::Exec(coord(fixture.symbol("sample"))), mode: ProbeMode::Stream,
        projections: [0, 8].map(|offset| Projection::MemSlice { base: RegId(7), offset, len: 8 }).into() }).expect("two slices");
    let stop = wire.run(RunUntil::Exit).expect("observe");
    let events = wire.drain_events().expect("drain");
    assert!(events.iter().any(|e| matches!(e.payload, EventPayload::WatchHit { watched, trigger: AccessKind::ReadWrite, delta: None, .. } if watched == span)));
    let recording = ir_protocol::Recording::with_attestation(wire.contract().clone(), wire.attestation(), vec![], events, stop, ir_protocol::TruncationReason::EventLimit);
    let trace = ir_workbench::to_ir_trace_v2(&recording).expect("multiple distinct captures");
    assert_eq!(trace.snapshots.len(), 2);
    assert!(trace.mem_ranges.is_empty());
    drop(wire);
    assert!(adapter.wait().expect("adapter exit").success());
}

#[test]
fn short_chain_and_adjusting_return_survive_observer_breaks() {
    let fixture = Fixture::new();
    let result = report(fixture.cli("diff-exec").args(["--symbol", "visit_node", "--chase-depth", "8", "--", "s"]));
    assert_eq!(result["status"], "ExactMatch", "{result}");
    assert_eq!(result["chase_ends"][0]["kind"], "Null");
    let payload = report(fixture.cli("diff-exec").args(["--symbol", "sample", "--chase-depth", "8", "--", "a"]));
    assert_eq!(payload["status"], "ExactMatch", "{payload}");
    assert_eq!(payload["chase_ends"][0], serde_json::json!({"kind":"Unavailable", "addr":5}));
    let (adapter, mut wire) = fixture.connect(&["s"]);
    let pid = guest_pid(&adapter);
    let at = |name| ProbeSpec { trigger: Trigger::Exec(coord(fixture.symbol(name))), mode: ProbeMode::Break, projections: vec![] };
    let entry = wire.install(at("visit_node")).expect("entry");
    let inside = wire.install(at("inside_node")).expect("after push");
    assert_eq!(wire.run(RunUntil::Trigger(entry)).expect("entry").reason, StopReason::ProbeHit(entry));
    let goal = RunUntil::Return(ReturnGoal::StackSlot { sp: arch_common::registers::x86::RSP, offset: 0, width: Width::B64, endian: Endian::Little, encoding: ir_protocol::TokenEncoding::ReturnToken });
    assert_eq!(wire.run(goal).expect("inside").reason, StopReason::ProbeHit(inside));
    assert!(matches!(wire.run(goal).expect("ret imm").reason, StopReason::Returned(TargetAddr::Module(_))));
    drop(wire);
    reaps(adapter, pid);
}

#[test]
fn redirected_frame_does_not_inherit_the_paused_return_goal() {
    let fixture = Fixture::new();
    let (adapter, mut wire) = fixture.connect(&["s"]);
    let pid = guest_pid(&adapter);
    let at = |name| ProbeSpec { trigger: Trigger::Exec(coord(fixture.symbol(name))), mode: ProbeMode::Break, projections: vec![] };
    let entry = wire.install(at("visit_node")).expect("entry");
    let inside = wire.install(at("inside_node")).expect("after push");
    wire.run(RunUntil::Trigger(entry)).expect("entry");
    let goal = RunUntil::Return(ReturnGoal::StackSlot { sp: arch_common::registers::x86::RSP, offset: 0, width: Width::B64, endian: Endian::Little, encoding: ir_protocol::TokenEncoding::ReturnToken });
    assert_eq!(wire.run(goal).expect("pause").reason, StopReason::ProbeHit(inside));
    let sp = fixture.symbol("state");
    let destination = fixture.symbol("exit_guest");
    wire.apply(&StateDelta {
        regs: [(arch_common::registers::x86::RIP, Bits::from_u64(Width::B64, fixture.symbol("marker"))), (arch_common::registers::x86::RSP, Bits::from_u64(Width::B64, sp))].into(),
        mem: vec![(sp, destination.to_le_bytes().to_vec())],
        ..StateDelta::default()
    }).expect("redirect");
    assert_eq!(wire.run(goal).expect("new frame").reason, StopReason::Returned(coord(destination).into()));
    drop(wire);
    reaps(adapter, pid);
}

#[test]
fn apply_retargets_a_paused_return_after_the_callee_moves_sp() {
    let fixture = Fixture::new();
    for link in [false, true] {
        let (adapter, mut wire) = fixture.connect(&["s"]);
        let pid = guest_pid(&adapter);
        let at = |name| ProbeSpec { trigger: Trigger::Exec(coord(fixture.symbol(name))), mode: ProbeMode::Break, projections: vec![] };
        let entry = wire.install(at("visit_node")).expect("entry");
        let inside = wire.install(at("inside_node")).expect("after push");
        wire.run(RunUntil::Trigger(entry)).expect("entry");
        let query = StateQuery { regs: vec![arch_common::registers::x86::RSP], mem_spans: vec![] };
        let slot = wire.snapshot(&query).expect("saved return slot").regs[&arch_common::registers::x86::RSP].low_u64();
        let reg = RegId(12);
        let goal = if link {
            wire.apply(&StateDelta {
                regs: [(reg, Bits::from_u64(Width::B64, fixture.symbol("sample")))].into(),
                ..StateDelta::default()
            }).expect("original link");
            RunUntil::Return(ReturnGoal::Register { reg, encoding: ir_protocol::TokenEncoding::ReturnToken })
        } else {
            RunUntil::Return(ReturnGoal::StackSlot { sp: arch_common::registers::x86::RSP, offset: 0, width: Width::B64, endian: Endian::Little, encoding: ir_protocol::TokenEncoding::ReturnToken })
        };
        assert_eq!(wire.run(goal).expect("pause").reason, StopReason::ProbeHit(inside));
        let destination = fixture.symbol("exit_guest");
        let mut delta = StateDelta { mem: vec![(slot, destination.to_le_bytes().to_vec())], ..StateDelta::default() };
        if link { delta.regs.insert(reg, Bits::from_u64(Width::B64, destination)); }
        wire.apply(&delta).expect("redirect return");
        assert_eq!(wire.run(goal).expect("resume").reason, StopReason::Returned(coord(destination).into()));
        drop(wire);
        reaps(adapter, pid);
    }
}

#[test]
fn immutable_flags_and_reserved_mxcsr_bits_fail_before_any_write() {
    let fixture = Fixture::new();
    let (adapter, mut wire) = fixture.connect(&[]);
    let pid = guest_pid(&adapter);
    let addr = fixture.symbol("state");
    let query = StateQuery {
        regs: vec![RFLAGS, arch_common::registers::x86::MXCSR],
        mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: addr, len: 8 })],
    };
    let before = wire.snapshot(&query).expect("flags and writable memory");
    for (reg, mask) in [(RFLAGS, 1 << 9), (RFLAGS, 1 << 21), (RFLAGS, 2), (arch_common::registers::x86::MXCSR, 1 << 16)] {
        let original = &before.regs[&reg];
        let value = Bits::from_u64(original.width(), original.low_u64() ^ mask);
        let error = wire.apply(&StateDelta { regs: [(reg, value)].into(), mem: vec![(addr, vec![88])], ..StateDelta::default() })
            .expect_err("kernel-masked flags");
        assert!(matches!(error, RuntimeError::Protocol(ir_protocol::ProtocolError::InvalidValue)), "{error}");
        assert_eq!(wire.snapshot(&query).expect("state after rejection"), before);
    }
    drop(wire);
    reaps(adapter, pid);
}

#[test]
fn oversized_occurrences_do_not_leak_a_prefix() {
    let fixture = Fixture::new();
    let (adapter, mut wire) = fixture.connect(&[]);
    let pid = guest_pid(&adapter);
    // Repeated visits eventually exhaust the queue in a multi-row occurrence.
    wire.install(ProbeSpec { trigger: Trigger::Exec(coord(fixture.symbol("marker"))), mode: ProbeMode::Stream,
        projections: vec![Projection::MemSlice { base: RegId(7), offset: 0, len: 8 }; 32] }).expect("large occurrence");
    assert!(matches!(wire.run(RunUntil::Exit), Err(RuntimeError::EventQueueFull)));
    let events = wire.drain_events().expect("committed groups");
    assert!(!events.is_empty());
    for group in events.chunk_by(|a, b| a.epoch == b.epoch) { assert_eq!(group.len(), 33); }
    drop(wire);
    reaps(adapter, pid);
}

#[test]
fn ordinary_guest_signal_reaches_its_handler() {
    let fixture = Fixture::new();
    let source = fixture.dir.join("handled.c");
    fs::write(&source, r#"
#include <signal.h>
#include <pthread.h>
#include <unistd.h>
static volatile sig_atomic_t caught;
static void record(int sig) { caught=sig; }
static void *worker(void *arg) { return arg; }
int main(int argc, char **argv) {
    if (argc>1) {
        pthread_t thread;
        switch (*argv[1]) {
            case 'f': fork(); break;
            case 'v': if (!vfork()) _exit(0); break;
            case 'c': pthread_create(&thread,0,worker,0); break;
            case 'e': execl("/bin/true","true",(char *)0); break;
            case 'i': signal(SIGINT,SIG_DFL); raise(SIGINT); break;
        }
        return 0;
    }
    signal(SIGUSR1,record); raise(SIGUSR1);
    if (caught!=SIGUSR1) return 1;
    signal(SIGTRAP,record); raise(SIGTRAP);
    return caught==SIGTRAP ? 7 : 2;
}
"#).expect("guest source");
    check(Command::new("gcc").arg("-pthread").arg(source).arg("-o").arg(&fixture.image).output().expect("signal fixture"));
    let report = report(&mut fixture.cli("probe"));
    assert_eq!(report["stop"]["reason"]["code"], 7, "{report}");
    let (adapter, mut wire) = fixture.connect(&["interrupt"]);
    let pid = guest_pid(&adapter);
    let killed = wire.run(RunUntil::Exit).expect("SIGINT").reason;
    assert_eq!(killed, StopReason::Fault(ir_protocol::FaultKind::Signal(2)));
    assert_ne!(killed, StopReason::Fault(ir_protocol::FaultKind::Trap(arch_x86::GP)));
    drop(wire);
    reaps(adapter, pid);
    for kind in ["fork", "vfork", "clone", "exec"] {
        let trace = fixture.dir.join(format!("{kind}.json"));
        let stopped = fixture.cli("probe").arg("--trace-out").arg(&trace).args(["--", kind]).output().expect("process-tree stop");
        assert!(!stopped.status.success() && !trace.exists(), "{kind}");
        assert!(String::from_utf8_lossy(&stopped.stderr).contains("observation incomplete"), "{kind}");
    }
}

#[test]
fn readable_prefix_ends_before_an_unbacked_file_page() {
    let fixture = Fixture::new();
    let source = fixture.dir.join("partial.c");
    fs::write(&source, r#"
#include <stdio.h>
#include <unistd.h>
#include <sys/mman.h>
__attribute__((noinline)) long visit(long **node) { return (long)node[1]; }
int main(int argc, char **argv) {
    FILE *f=tmpfile();
    long page=sysconf(_SC_PAGESIZE);
    if (!f || ftruncate(fileno(f),page)) return 1;
    char *data=mmap(NULL,2*page,PROT_READ|PROT_WRITE,MAP_PRIVATE,fileno(f),0);
    if (data==MAP_FAILED) return 2;
    long **node=(long **)data;
    node[0]=(long *)(data+page);
    return visit(argc>1 ? (long **)(data+page-sizeof(long *)) : node);
}
"#).expect("guest source");
    check(Command::new("gcc").arg(source).arg("-o").arg(&fixture.image).output().expect("file mapping fixture"));
    for depth in ["1", "3"] {
        let result = report(fixture.cli("diff-exec").args(["--symbol", "visit", "--chase-depth", depth]));
        assert_eq!(result["status"], "ExactMatch", "{result}");
        assert_eq!(result["chase_ends"][0]["kind"], "Unavailable");
    }
    let (adapter, mut wire) = fixture.connect(&["straddle"]);
    let pid = guest_pid(&adapter);
    let entry = wire.install(ProbeSpec {
        trigger: Trigger::Exec(coord(fixture.symbol("visit"))), mode: ProbeMode::Break, projections: vec![],
    }).expect("visit entry");
    assert_eq!(wire.run(RunUntil::Trigger(entry)).expect("entry").reason, StopReason::ProbeHit(entry));
    let reg = RegId(7);
    let state = wire.snapshot(&StateQuery {
        regs: vec![reg], mem_spans: vec![MemSpanQuery::PointerChase {
            reg, offsets: vec![0], node_len: 64, width: Width::B64, endian: Endian::Little,
            mode: ir_protocol::ChaseMode::ReadablePrefix, offset: 0, len: 64,
        }],
    }).expect("node crosses EOF");
    assert_eq!(state.chase_ends, [ir_protocol::ChaseEnd::Unavailable(state.regs[&reg].low_u64())]);
    assert_eq!(state.mem.segments().len(), 0, "partial node leaked");
    drop(wire);
    reaps(adapter, pid);
}

#[test]
fn adapter_diagnostic_and_sibling_discovery_cover_both_cargo_layouts() {
    let fixture = Fixture::new();
    let deps = fixture.dir.join("deps");
    fs::create_dir(&deps).expect("isolated CLI");
    let binary = deps.join("custom-ir");
    if let Err(error) = fs::hard_link(CLI, &binary) {
        assert_eq!(error.kind(), std::io::ErrorKind::CrossesDevices);
        fs::copy(CLI, &binary).expect("copy across filesystems");
    }
    let mut command = Command::new(binary);
    command.args(["runtime", "probe", "--format", "json", "--elf"]).arg(&fixture.image)
        .env_remove("CUSTOM_IR_PTRACE_ADAPTER");
    let output = command.output().expect("missing adapter");
    let diagnostic = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(diagnostic.contains("cargo build --locked -p ir-linux-adapter") && diagnostic.contains("--adapter"), "{diagnostic}");
    let sibling = fixture.dir.join("ir-linux-adapter");
    std::os::unix::fs::symlink(&fixture.adapter, &sibling).expect("profile sibling");
    assert_eq!(report(&mut command)["stop"]["reason"]["code"], 0);
    fs::rename(sibling, deps.join("ir-linux-adapter")).expect("direct sibling");
    assert_eq!(report(&mut command)["stop"]["reason"]["code"], 0);
}

#[test]
fn guest_trap_flag_reaches_the_sigtrap_handler_during_continue() {
    let fixture = Fixture::new();
    let source = fixture.dir.join("trace.c");
    fs::write(&source, r#"
#define _GNU_SOURCE
#include <signal.h>
#include <ucontext.h>
static volatile sig_atomic_t caught;
volatile long watched;
static void record(int sig, siginfo_t *info, void *raw) {
    ucontext_t *ctx = raw;
    ctx->uc_mcontext.gregs[REG_EFL] &= ~0x100;
    if (sig == SIGTRAP && info->si_code == TRAP_TRACE) caught++;
}
int main(void) {
    struct sigaction action = {.sa_sigaction=record, .sa_flags=SA_SIGINFO};
    sigaction(SIGTRAP,&action,0);
    __asm__ volatile ("pushfq; orq $0x100, (%%rsp); popfq; .globl tf_store; tf_store: movq $1, watched(%%rip)" ::: "cc", "memory");
    return caught == 1 ? 17 : 1;
}
"#).expect("guest source");
    check(Command::new("gcc").arg("-no-pie").arg(source).arg("-o").arg(&fixture.image).output().expect("trap fixture"));
    assert_eq!(report(&mut fixture.cli("probe"))["stop"]["reason"]["code"], 17);
    for step in [false, true] {
        let (adapter, mut wire) = fixture.connect(&[]);
        let pid = guest_pid(&adapter);
        if step {
            let entry = wire.install(ProbeSpec {
                trigger: Trigger::Exec(coord(fixture.symbol("tf_store"))), mode: ProbeMode::Break, projections: vec![],
            }).expect("step site");
            assert_eq!(wire.run(RunUntil::Trigger(entry)).expect("store").reason, StopReason::ProbeHit(entry));
            wire.drain_events().expect("entry event");
        }
        let span = AddrSpan { start: fixture.symbol("watched"), len: 8 };
        let watch = wire.install(ProbeSpec {
            trigger: Trigger::MemAccess { span, access: AccessKind::Write },
            mode: ProbeMode::Break, projections: vec![Projection::WriteDelta],
        }).expect("watch");
        assert_eq!(wire.run(RunUntil::Exit).expect("store").reason, StopReason::ProbeHit(watch));
        let events = wire.drain_events().expect("simultaneous watch hit");
        let EventPayload::WatchHit { delta: Some(delta), .. } = &events[0].payload else { panic!("no watch delta"); };
        assert_eq!(delta.new_bytes, 1u64.to_le_bytes());
        assert_eq!(wire.run(RunUntil::Exit).expect("handler").reason, StopReason::Exited(17));
        drop(wire);
        reaps(adapter, pid);
    }
}

#[test]
fn dual_watch_overflow_advances_even_the_unpublished_slot() {
    let fixture = Fixture::new();
    let source = fixture.dir.join("stores.S");
    fs::write(&source, r#"
        .text
        .globl _start
    _start:
        lea data(%rip),%rdi
        movq $1,(%rdi)
        movq $2,(%rdi)
        movq $3,(%rdi)
        xor %edi,%edi
        mov $60,%eax
        syscall
        .bss
        .balign 8
    data: .zero 65536
        .section .note.GNU-stack,"",@progbits
    "#).expect("guest source");
    check(Command::new("gcc").args(["-nostdlib", "-no-pie"]).arg(source)
        .arg("-o").arg(&fixture.image).output().expect("store fixture"));
    let span = AddrSpan { start: fixture.symbol("data"), len: 8 };
    let trigger = Trigger::MemAccess { span, access: AccessKind::Write };
    for (limit, previous) in [(1, 1u64), (8192, 2)] {
        let (adapter, mut wire) = fixture.connect_with_limit(&[], limit);
        let pid = guest_pid(&adapter);
        let first = wire.install(ProbeSpec { trigger, mode: ProbeMode::Stream,
            projections: vec![Projection::MemSlice { base: RegId(7), offset: 0, len: 65536 }; 32] }).expect("large watch");
        let second = wire.install(ProbeSpec { trigger, mode: ProbeMode::Break,
            projections: vec![Projection::WriteDelta] }).expect("second slot");
        if limit == 1 {
            assert_eq!(wire.run(RunUntil::Exit).expect("event cap").reason, StopReason::StepLimit);
            assert!(wire.drain_events().expect("no prefix").is_empty());
        } else {
            assert_eq!(wire.run(RunUntil::Exit).expect("first store").reason, StopReason::ProbeHit(second));
            assert!(matches!(wire.run(RunUntil::Exit), Err(RuntimeError::EventQueueFull)));
            let events = wire.drain_events().expect("one committed store");
            assert_eq!(events.len(), 34);
            assert!(events.iter().all(|e| e.epoch == events[0].epoch));
        }
        wire.remove(first).expect("disable large watch");
        assert_eq!(wire.run(RunUntil::Exit).expect("next store").reason, StopReason::ProbeHit(second));
        let events = wire.drain_events().expect("next delta");
        let EventPayload::WatchHit { delta: Some(delta), .. } = &events[0].payload else { panic!("missing delta") };
        assert_eq!(delta.old_bytes, previous.to_le_bytes());
        assert_eq!(delta.new_bytes, (previous + 1).to_le_bytes());
        drop(wire);
        reaps(adapter, pid);
    }
}

#[test]
fn breakpoint_writes_require_private_code_and_the_expected_live_byte() {
    let fixture = Fixture::new();
    let source = fixture.dir.join("mapping.c");
    fs::write(&source, r#"
#include <sys/mman.h>
__asm__(".pushsection .text; .balign 4096; .globl site; site: call *%rax; .skip 4094; .popsection");
extern unsigned char site[];
int main(int argc, char **argv) {
    int prot = PROT_READ | PROT_WRITE | PROT_EXEC;
    if (*argv[1] == 's') {
        if (mmap(site,4096,prot,MAP_SHARED|MAP_FIXED|MAP_ANONYMOUS,-1,0) != site) return 1;
    } else {
        if (mprotect(site,4096,prot)) return 2;
        if (*argv[1] == 'c') site[0] = 0x90;
    }
    __asm__ volatile (".globl paused; paused: nop" ::: "memory");
    return 0;
}
"#).expect("mapping source");
    check(Command::new("gcc").arg("-no-pie").arg(source).arg("-o").arg(&fixture.image).output().expect("mapping fixture"));
    let site = coord(fixture.symbol("site"));
    let probe = |trigger| ProbeSpec { trigger, mode: ProbeMode::Break, projections: vec![] };
    for arg in ["shared", "changed", "private"] {
        let (adapter, mut wire) = fixture.connect(&[arg]);
        let pid = guest_pid(&adapter);
        let original = wire.install(probe(Trigger::Exec(site))).expect("original site");
        let pause = wire.install(probe(Trigger::Exec(coord(fixture.symbol("paused"))))).expect("pause");
        assert_eq!(wire.run(RunUntil::Trigger(pause)).expect("after remap").reason, StopReason::ProbeHit(pause));
        if arg == "private" {
            let call = wire.install(probe(Trigger::CallBoundary(site))).expect("call boundary");
            let transfer = wire.install(probe(Trigger::Transfer {
                at: site, kind: ir_protocol::TransferKind::IndirectCall,
            })).expect("indirect transfer");
            let rewrite = StateDelta { mem: vec![(site.addr + 1, vec![0xe0])], ..StateDelta::default() };
            for id in [call, transfer] {
                assert!(matches!(wire.apply(&rewrite), Err(RuntimeError::ReadOnlyMemory(_))));
                wire.remove(id).expect("drop transfer reference");
            }
            // Full instruction remains protected while the exec probe is still installed.
            assert!(matches!(wire.apply(&rewrite), Err(RuntimeError::ReadOnlyMemory(_))));
            wire.remove(original).expect("restore byte");
            wire.apply(&rewrite).expect("writable once last breakpoint is removed");
        } else {
            if arg == "shared" {
                assert!(matches!(wire.install(probe(Trigger::Exec(coord(site.addr + 1)))), Err(RuntimeError::InvalidProbe)));
            }
            assert!(matches!(wire.remove(original), Err(RuntimeError::RemoteIo)));
            assert!(matches!(wire.snapshot(&StateQuery::default()), Err(RuntimeError::RemoteIo)));
        }
        drop(wire);
        reaps(adapter, pid);
    }
}

#[test]
fn failed_return_breakpoint_restoration_poisons_one_framed_session() {
    let fixture = Fixture::new();
    let source = fixture.dir.join("unmap.S");
    fs::write(&source, r#"
        .text
        .globl _start
    _start:
        lea continuation(%rip),%rdi
        mov $4096,%esi
        mov $11,%eax
        syscall
    pause_here:
        nop
        ud2
        .balign 4096
    continuation:
        ret
        .section .note.GNU-stack,"",@progbits
    "#).expect("guest source");
    check(Command::new("gcc").args(["-nostdlib", "-no-pie"]).arg(source)
        .arg("-o").arg(&fixture.image).output().expect("unmap fixture"));
    let (adapter, mut wire) = fixture.connect(&[]);
    let pid = guest_pid(&adapter);
    wire.install(ProbeSpec { trigger: Trigger::Exec(coord(fixture.symbol("pause_here"))),
        mode: ProbeMode::Break, projections: vec![] }).expect("interrupt the return");
    let goal = ReturnGoal::Address(coord(fixture.symbol("continuation")));
    assert!(matches!(wire.run(RunUntil::Return(goal)), Err(RuntimeError::RemoteIo)));
    // A second error left on the stream would mask this server-side diagnostic.
    assert!(matches!(wire.run(RunUntil::Steps(u64::MAX)), Err(RuntimeError::StepBudgetExceeded { .. })));
    assert!(matches!(wire.snapshot(&StateQuery::default()), Err(RuntimeError::RemoteIo)));
    drop(wire);
    reaps(adapter, pid);
}

#[test]
fn syscall_single_step_and_truncated_header_have_distinct_outcomes() {
    let fixture = Fixture::new();
    let (adapter, mut wire) = fixture.connect(&["z"]);
    let pid = guest_pid(&adapter);
    let pc = fixture.symbol("get_pid_syscall");
    let id = wire.install(ProbeSpec { trigger: Trigger::Exec(coord(pc)), mode: ProbeMode::Break, projections: vec![] }).expect("syscall probe");
    assert_eq!(wire.run(RunUntil::Trigger(id)).expect("reach syscall").reason, StopReason::ProbeHit(id));
    let stop = wire.run(RunUntil::Steps(1)).expect("single step syscall");
    assert_eq!(stop.reason, StopReason::StepLimit);
    assert_eq!(stop.location, coord(pc + 2).into());
    drop(wire);
    reaps(adapter, pid);
    let mut adapter = Command::new(&fixture.adapter).arg(&fixture.image).stdin(Stdio::piped()).spawn().expect("adapter");
    adapter.stdin.take().expect("stdin").write_all(b"IRPB").expect("partial header");
    assert!(!adapter.wait().expect("protocol error").success());
}

#[test]
fn stepping_a_syscall_that_unmaps_its_own_page_uses_the_pre_step_decode() {
    let fixture = Fixture::new();
    let source = fixture.dir.join("self-unmap.S");
    fs::write(&source, r#"
        .text
        .balign 4096
        .globl _start
    _start:
        lea _start(%rip),%rdi
        mov $4096,%esi
        mov $11,%eax
        jmp unmap
        .org 4094
    unmap:
        syscall
    next_page:
        mov $60,%eax
        xor %edi,%edi
        syscall
        .section .note.GNU-stack,"",@progbits
    "#).expect("self-unmap source");
    check(Command::new("gcc").args(["-nostdlib", "-no-pie"]).arg(source)
        .arg("-o").arg(&fixture.image).output().expect("self-unmap fixture"));
    let (adapter, mut wire) = fixture.connect(&[]);
    let pid = guest_pid(&adapter);
    assert_eq!(wire.run(RunUntil::Steps(5)).expect("step munmap").location, coord(fixture.symbol("next_page")).into());
    assert_eq!(wire.run(RunUntil::Exit).expect("no spurious trap").reason, StopReason::Exited(0));
    drop(wire);
    reaps(adapter, pid);
}

#[test]
fn runtime_pie_uses_link_coordinates_and_relocates_named_watches() {
    let fixture = Fixture::new();
    runtime_elf::build(&fixture.image, true);
    let (adapter, mut wire) = fixture.connect(&[]);
    let pid = guest_pid(&adapter);
    let state = wire.snapshot(&StateQuery { regs: vec![arch_common::registers::x86::RIP], mem_spans: vec![] }).expect("initial loader stop");
    assert_eq!(state.location, TargetAddr::External { context: 0, addr: state.regs[&arch_common::registers::x86::RIP].low_u64() });
    drop(wire);
    reaps(adapter, pid);
    let at = fixture.symbol("xor_value");
    let data = fixture.symbol("state");
    let result = report(fixture.cli("probe").args(["--probe", "transfer:dispatch", "--watch", "state+8:8", "--", "b"]));
    let base = result["placement"]["runtime_base"].as_u64().expect("runtime base");
    assert_ne!(base, 0);
    assert_eq!(result["events"][0]["payload"]["watched"]["start"], base+data+8);
    assert_eq!(result["events"][1]["payload"]["dst"]["coord"]["addr"], at);
    let same = report(fixture.cli("diverge").args(["--probe", "transfer:dispatch", "--watch", "state+8:8", "--run-a", "b", "--run-b", "b"]));
    assert_eq!(same["status"], "NoDivergence", "{same}");
}

#[test]
fn session_step_rollback_at_event_cap_is_loss_not_seedable_execution() {
    use ir_protocol::{Completeness, TransferKind, TruncationReason};
    use ir_sdk::{
        live::{EvidenceError, Linux, LinuxLaunchConfig, SelectionRequest, Session},
        program::Program,
        target::Elf64,
    };

    let fixture = Fixture::new();
    let site = fixture.symbol("dispatch");
    let prog = Program::<Elf64>::open_elf(&fixture.image).expect("open elf");
    let cfg = LinuxLaunchConfig {
        max_events: 1,
        adapter: Some(fixture.adapter.clone()),
        ..LinuxLaunchConfig::default()
    };
    let mut session = Session::<Elf64, Linux>::launch_linux(&prog, &fixture.image, &cfg)
        .expect("launch linux session");
    session.continue_to_pc(coord(site)).expect("continue to dispatch");
    let snapshot = session.inspect(StateQuery::default(), false).expect("entry snapshot");
    for _ in 0..2 {
        session
            .install_probe(ProbeSpec {
                trigger: Trigger::Transfer { at: coord(site), kind: TransferKind::IndirectCall },
                mode: ProbeMode::Stream,
                projections: vec![],
            })
            .expect("install transfer probe");
    }
    let stop = session.step().expect("single step at event cap");
    assert_eq!(stop.steps, 1);
    assert!(stop.events.is_empty(), "{stop:?}");
    let proposal = session
        .observations(SelectionRequest { after: Some(snapshot.sequence), ..SelectionRequest::default() })
        .expect("unseeded proposal preserves loss");
    assert!(
        proposal
            .lineage()
            .segments
            .iter()
            .any(|seg| seg.completeness == Completeness::Truncated(TruncationReason::EventLimit)),
        "expected EventLimit truncation in {:?}",
        proposal.lineage().segments
    );
    drop(proposal);
    let refused = session
        .observations(SelectionRequest {
            after: Some(snapshot.sequence),
            seed: Some((snapshot.snapshot_id, coord(site))),
            ..SelectionRequest::default()
        })
        .err();
    assert_eq!(refused, Some(EvidenceError::IneligibleSeed), "expected IneligibleSeed, got {refused:?}");
    let close = session.close();
    assert!(close.reaped && close.detach_ok, "{close:?}");
}
