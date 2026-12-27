//! Independent query budgets, return admission and replayed dependence witnesses.
use ir_sat::path::Limits;
use ir_sdk::check::{
    CheckKind::{self, *},
    CheckReport, IrOptions,
    Outcome::{self, *},
    check_ir,
};
use serde_json::json;
struct Fixture(String);
impl Fixture {
    fn new(_name: &str, text: &str) -> Self {
        Self(text.to_owned())
    }
    fn run(
        &self,
        queries: &[(CheckKind, &str)],
        options: IrOptions,
    ) -> Result<CheckReport, String> {
        let queries = queries
            .iter()
            .map(|(kind, q)| kind.parse(None, q))
            .collect::<Result<Vec<_>, _>>()?;
        check_ir(&self.0, &queries, options).map_err(|e| e.to_string())
    }
    fn detail(
        &self,
        queries: &[(CheckKind, &str)],
        options: IrOptions,
        expected: Outcome,
    ) -> String {
        let r = self.run(queries, options).expect("checked");
        let details = r
            .results()
            .iter()
            .map(|v| v.detail())
            .collect::<Vec<_>>()
            .join("\n");
        assert_eq!(r.outcome(), expected, "{details}");
        details
    }
    fn record(
        &self,
        queries: &[(CheckKind, &str)],
        options: IrOptions,
        expected: Outcome,
    ) -> String {
        let r = self.run(queries, options).expect("checked");
        let actual = r.outcome();
        let calls = r.solver_calls();
        let ticks = r.solver_ticks();
        let rows: Vec<_> = r
            .into_results()
            .into_iter()
            .map(|q| q.into_record())
            .collect();
        assert_eq!(actual, expected, "{rows:?}");
        json!({"observations":rows,"verdict":format!("{actual:?}").to_ascii_lowercase(),"solver_work":{"calls":calls,"ticks":ticks}}).to_string()
    }
    fn refused(&self, kind: CheckKind, query: &str, expected: &str) {
        let error = self
            .run(&[(kind, query)], Default::default())
            .err()
            .expect("refused");
        assert!(error.contains(expected), "{error}");
    }
}

const DISPATCH: &str = "fn @syscall(%number: bv8) -> () {
entry:
    %is_write: bv1 = eq %number, 1:bv8
    br_if %is_write, write, next
write:
    trap[1]
    ret
next:
    %is_stat: bv1 = eq %number, 4:bv8
    br_if %is_stat, stat, other
stat:
    trap_exit[4]
other:
    %is_exit: bv1 = eq %number, 60:bv8
    br_if %is_exit, exit, miss
exit:
    trap_exit[60]
miss:
    ret
}";

#[test]
fn repeated_queries_get_independent_solver_budgets() {
    let fixture = Fixture::new("repeated-reach", "fn @f() -> () { entry: ret }");
    let output = fixture.record(
        &[(Reach, "bb0"), (Reach, "bb0")],
        IrOptions {
            limits: Limits {
                max_calls: 1,
                ..Default::default()
            },
            ..Default::default()
        },
        Holds,
    );
    let verdict: serde_json::Value = serde_json::from_str(&output).expect("JSON verdict");
    let queries = verdict["observations"].as_array().expect("queries");
    assert_eq!(queries.len(), 2);
    assert!(
        queries.iter().all(|q| q["verdict"] == "reachable"),
        "{verdict}"
    );
    assert_eq!(verdict["solver_work"]["calls"], 2);
}

#[test]
fn assertion_and_reachability_are_independent_verdicts() {
    let fixture = Fixture::new(
        "two-dimensional",
        "fn @f(%x: bv8) -> bv8 {
        entry:
            %yes: bv1 = eq %x, 7:bv8
            br_if %yes, selected, missed
        selected:
            br_if 1:bv1, done, dead
        done: ret %x
        dead: ret %x
        missed: ret %x
    }",
    );
    let check = |query, required, exit| {
        serde_json::from_str::<serde_json::Value>(&fixture.record(
            &[(Assert, query)],
            IrOptions {
                require_reachable: required,
                ..Default::default()
            },
            [Holds, Refuted, Unknown][exit],
        ))
        .expect("observations")
    };
    let default = check("dead:%x == 0", false, 0);
    let required = check("dead:%x == 0", true, 1);
    assert_eq!(default["observations"][0]["verdict"], "proved");
    assert_eq!(
        default["observations"][0]["site_reachability"],
        "unreachable"
    );
    assert_eq!(required["observations"][0]["verdict"], "proved");
    assert_eq!(
        required["observations"][0]["reachability_requirement"],
        "not_met"
    );
    assert_eq!(default["solver_work"], required["solver_work"]);

    for required in [false, true] {
        let report = check("missed:%x != 7", required, 0);
        assert_eq!(
            report["observations"][0]["site_reachability"], "witnessed",
            "{report}"
        );
    }
    let undecided = check("done:%x == 7", false, 0);
    let witnessed = check("done:%x == 7", true, 0);
    assert_eq!(
        undecided["observations"][0]["site_reachability"],
        "undetermined"
    );
    assert_eq!(
        witnessed["observations"][0]["site_reachability"],
        "witnessed"
    );
    assert_eq!(
        witnessed["observations"][0]["reachability_requirement"],
        "met"
    );
    assert_eq!(
        witnessed["observations"][0]["reachability_witness"]["parameters"][0],
        "0x7"
    );
}

#[test]
fn required_reachability_fails_closed_after_an_unresolved_call() {
    let fixture = Fixture::new(
        "required-unknown",
        "fn @f(%x: bv8) -> bv8 {
        entry: call 0:bv32, 0x1000:bv64, after
        after: ret %x
    }",
    );
    let default = fixture.detail(&[(Assert, "after:%x == %x")], Default::default(), Holds);
    assert!(
        default.contains("PROVED; site reachability: undetermined"),
        "{default}"
    );
    let output = fixture.record(
        &[(Assert, "after:%x == %x")],
        IrOptions {
            require_reachable: true,
            ..Default::default()
        },
        Unknown,
    );
    let report: serde_json::Value = serde_json::from_str(&output).expect("JSON verdict");
    let row = &report["observations"][0];
    assert_eq!(row["verdict"], "proved", "{report}");
    assert_eq!(row["site_reachability"], "undetermined", "{report}");
    assert_eq!(row["status"], "proved");
    assert_eq!(row["scope"], "lifted_cfg");
    assert_eq!(row["reachability"]["status"], "undetermined");
    assert_eq!(row["reachability"]["requirement"], "undetermined");
    assert_eq!(row["reachability_requirement"], "undetermined", "{report}");
    assert!(
        row["reachability_reason"]
            .as_str()
            .is_some_and(|s| s.contains("call")),
        "{report}"
    );
}

#[test]
fn return_selector_uses_the_unique_current_exit() {
    let fixture = Fixture::new(
        "one-return",
        "fn @f() -> () { entry: jump done\n done: write_reg[0,bv8] 7:bv8\n ret }",
    );
    let r = fixture.record(&[(Assert, "return:reg0 == 7")], Default::default(), Holds);
    let v: serde_json::Value = serde_json::from_str(&r).expect("JSON verdict");
    assert_eq!(v["verdict"], "holds");
    let labeled = Fixture::new(
        "return-label",
        "fn @f() -> () { entry: jump return\n return: indirect_jump 1:bv32, 0x104:bv32 }",
    );
    assert!(
        labeled
            .detail(&[(Reach, "return")], Default::default(), Holds)
            .contains("REACHABLE")
    );
    let tail = Fixture::new(
        "return-or-tail",
        "fn @f(%p: bv1) -> () {
        entry: br_if %p, return, tail
        return: ret
        tail: indirect_jump 1:bv32, 0x104:bv32 }",
    );
    assert!(
        tail.detail(&[(Reach, "return")], Default::default(), Holds)
            .contains("REACHABLE")
    );
    let two = Fixture::new("two-returns", DISPATCH);
    let reached = two.record(&[(Reach, "return")], Default::default(), Holds);
    let rv: serde_json::Value = serde_json::from_str(&reached).expect("JSON reach verdict");
    assert_eq!(rv["verdict"], "holds", "{rv}");
    two.refused(Assert, "return:reg0 == 0", "ambiguous return");
}

#[test]
fn return_bounds_never_treat_a_label_as_a_semantic_exit() {
    for (name, term) in [
        ("loop", "jump return"),
        ("jump", "indirect_jump 1:bv32, 0x104:bv32"),
    ] {
        let fixture = Fixture::new(
            name,
            &format!(
                "fn @f() -> () {{
            entry: jump return
            return: write_reg[0,bv8] 7:bv8
                    {term}
        }}"
            ),
        );
        fixture.refused(Bounds, "return:reg0", "no explicit or frame-proved");
    }
}

#[test]
fn trap_dispatcher_and_block_selector() {
    let fixture = Fixture::new("dispatcher", DISPATCH);
    let text = fixture.detail(&[(Sink, "trap")], Default::default(), Holds);
    assert!(text.contains("sink trap: 3 sites"), "{text}");
    assert!(
        text.contains("floating-point exception traps are not enumerated"),
        "{text}"
    );
    assert_eq!(text.matches("REACHABLE; witness").count(), 3, "{text}");
    assert!(text.contains("bb1[0]"), "{text}");
    for code in [1, 4, 60] {
        assert!(text.contains(&format!("code: {{{code:#x}}}")), "{text}");
    }
    let text = fixture.detail(&[(Sink, "block:stat")], Default::default(), Holds);
    assert!(
        text.contains("1 sites") && text.contains("bb3 terminator") && text.contains("code: {0x4}"),
        "{text}"
    );
}

/// A reported edge argument's computation counts toward the sink's slice, although
/// the slice graph routes it to the destination's parameter.
#[test]
fn slice_size_counts_reported_edge_arguments() {
    let fixture = Fixture::new(
        "edge-argument",
        "fn @f(%p: bv8) -> bv8 {
entry:
    %x: bv8 = add %p, 1:bv8
    jump next(%x)
next(%y: bv8):
    ret %y
}",
    );
    let text = fixture.detail(&[(Sink, "block:bb0")], Default::default(), Holds);
    assert!(text.contains("(1 / 1 ops)"), "{text}");
}

#[test]
fn sink_budget_is_unknown() {
    let text = Fixture::new("budget", DISPATCH).detail(
        &[(Sink, "trap")],
        IrOptions {
            limits: Limits {
                max_blocks: 1,
                ..Default::default()
            },
            ..Default::default()
        },
        Unknown,
    );
    assert!(
        text.contains("UNKNOWN") && text.contains("block") && !text.contains("UNREACHABLE"),
        "{text}"
    );
}

#[test]
fn infeasible_guard_proves_trap_unreachable() {
    let fixture = Fixture::new(
        "infeasible",
        "fn @infeasible(%x: bv8) -> () {
entry:
    %first: bv1 = eq %x, 17:bv8
    br_if %first, check, done
check:
    %second: bv1 = eq %x, 18:bv8
    br_if %second, bad, done
bad:
    trap_exit[7]
done:
    ret
}",
    );
    let text = fixture.detail(&[(Sink, "trap")], Default::default(), Refuted);
    assert!(
        text.contains("bb2 terminator") && text.contains("UNREACHABLE (proved)"),
        "{text}"
    );
}

#[test]
fn unread_input_independence_requires_reaching_the_observation() {
    let fixture = Fixture::new(
        "unread-input",
        "fn @empty(%x: bv4) -> bv4 {
        entry:
            %square: bv4 = mul %x, %x
            %low: bv4 = and %square, 3:bv4
            %impossible: bv1 = eq %low, 2:bv4
            br_if %impossible, dead, live
        dead:
            ret %x
        live:
            ret %x
    }",
    );
    for (site, expected, verdict) in [
        ("bb1", Refuted, "unreachable"),
        ("bb2", Holds, "independent"),
    ] {
        let out = fixture.record(
            &[(DependsOn, &format!("{site}:%x:reg42"))],
            Default::default(),
            expected,
        );
        let result: serde_json::Value = serde_json::from_str(&out).expect("JSON verdict");
        assert_eq!(result["observations"][0]["verdict"], verdict, "{out}");
    }
}

#[test]
fn device_write_gets_exact_unsigned_bounds() {
    let fixture = Fixture::new(
        "mmio",
        "fn @mmio(%x: bv8) -> () {
entry:
    %masked: bv8 = and %x, 15:bv8
    %byte: bv8 = add %masked, 32:bv8
    device_write[3, bv8] %byte
    ret
}",
    );
    let text = fixture.detail(&[(Sink, "device")], Default::default(), Holds);
    assert!(
        text.contains("bb0[2]") && text.contains("REACHABLE; witness"),
        "{text}"
    );
    assert!(
        text.contains("device: {0x3}") && text.contains("value: unsigned [0x20 .. 0x2f]"),
        "{text}"
    );
}

#[test]
fn indirect_target_gets_a_complete_small_set() {
    let fixture = Fixture::new(
        "indirect",
        "fn @dispatch(%pick: bv1) -> () {
entry:
    %target: bv32 = select %pick, 0x104:bv32, 0x108:bv32
    indirect_jump 1:bv32, %target
}",
    );
    let text = fixture.detail(&[(Sink, "indirect")], Default::default(), Holds);
    assert!(text.contains("context: {0x1}"), "{text}");
    assert!(
        text.contains("target: {0x104, 0x108}") || text.contains("target: {0x108, 0x104}"),
        "{text}"
    );
}

#[test]
fn computed_call_is_an_indirect_sink_but_a_direct_call_and_return_are_not() {
    let fixture = Fixture::new(
        "computed-call",
        "fn @dispatch(%pick: bv1, %mode: bv1) -> () {
entry:
    br_if %pick, computed, other
computed:
    %target: bv32 = add 0x100:bv32, 4:bv32
    call 1:bv32, %target, done
other:
    br_if %mode, context, direct
context:
    %ctx: bv32 = zext[bv32] %mode
    call %ctx, 0x10c:bv32, done
direct:
    call 1:bv32, 0x108:bv32, done
done:
    ret
}",
    );
    let text = fixture.detail(&[(Sink, "indirect")], Default::default(), Holds);
    assert!(
        text.contains("2 sites")
            && text.contains("bb1 terminator call")
            && text.contains("target: {0x104}"),
        "{text}"
    );
    assert!(
        text.contains("bb3 terminator call") && text.contains("target: {0x10c}"),
        "{text}"
    );
}

#[test]
fn empty_local_sink_reports_uninlined_direct_calls_once() {
    let fixture = Fixture::new(
        "sink-call",
        "fn @dispatch() -> () {
entry:
    call 1:bv32, 0x100:bv32, next
next:
    call 1:bv32, 0x200:bv32, done
done:
    ret
}",
    );
    let note = "0 local sites; 2 un-inlined calls — inspect callees for transitive effects (or pass --inline-depth N on --real)";
    for selector in ["trap", "device", "indirect"] {
        let text = fixture.detail(&[(Sink, selector)], Default::default(), Holds);
        assert_eq!(text.matches(note).count(), 1, "{text}");
    }
    let text = fixture.detail(&[(Sink, "block:bb0")], Default::default(), Holds);
    assert!(!text.contains("un-inlined calls"), "{text}");
    let empty = Fixture::new("sink-empty", "fn @leaf() -> () { entry: ret }");
    let text = empty.detail(&[(Sink, "trap")], Default::default(), Holds);
    assert!(
        text.contains("sink trap: 0 sites") && !text.contains("un-inlined calls"),
        "{text}"
    );
}

#[test]
fn exhaustion_during_enumeration_is_not_a_complete_set_or_bound() {
    let fixture = Fixture::new(
        "short-enumeration",
        "fn @dispatch(%pick: bv1) -> () {
entry:
    %target: bv32 = select %pick, 0x104:bv32, 0x108:bv32
    indirect_jump 1:bv32, %target
}",
    );
    let text = fixture.detail(
        &[(Sink, "indirect")],
        IrOptions {
            limits: Limits {
                max_calls: 1,
                ..Default::default()
            },
            ..Default::default()
        },
        Unknown,
    );
    assert!(
        text.contains("REACHABLE; witness") && text.contains("target: UNKNOWN (call limit)"),
        "{text}"
    );
}

#[test]
fn cancelled_taint_and_masked_out_bits_are_independent() {
    let fixture = Fixture::new(
        "cancelled",
        "fn @cancelled(%x: bv16, %c: bv1) -> bv16 {
entry:
    %cancel: bv16 = xor %x, %x
    %low: bv16 = and %x, 0xff:bv16
    %shift: bv16 = lshr %low, 8:bv16
    %same: bv16 = select %c, %x, %x
    ret %same
}",
    );
    let text = fixture.detail(
        &[
            (DependsOn, "bb0:%cancel:%x"),
            (DependsOn, "bb0:%shift:%x"),
            (DependsOn, "bb0:%same:%c"),
            (DependsOn, "bb0:%low:%x[8+8]"),
        ],
        Default::default(),
        Holds,
    );
    assert_eq!(
        text.matches("INDEPENDENT (proved: neither value nor execution dependence)")
            .count(),
        4,
        "{text}"
    );
}

fn witnesses(text: &str) -> [(&str, &str); 2] {
    assert!(text.contains(": VALUE DEPENDENT\n"), "{text}");
    let witness = |prefix: &str| {
        text.lines()
            .find_map(|line| line.strip_prefix(prefix))
            .and_then(|line| line.split_once("; "))
            .expect("witness output and entry state")
    };
    let [first, second] = [witness("  witness 1: "), witness("  witness 2: ")];
    assert_ne!(first.0, second.0, "{text}");
    [first, second]
}

#[test]
fn parameter_and_register_dependence_have_differing_witnesses() {
    let fixture = Fixture::new(
        "param-reg",
        "fn @vary(%p: bv8) -> bv8 {
entry:
    %r: bv8 = read_reg[0, bv8]
    %out: bv8 = xor %p, %r
    ret %out
}",
    );
    let text = fixture.detail(&[(DependsOn, "bb0:%out:%p")], Default::default(), Refuted);
    let [(_, first), (_, second)] = witnesses(&text);
    let split = |state: &str| {
        state
            .split_once(", entry registers ")
            .map(|(p, r)| (p.to_owned(), r.to_owned()))
            .expect("parameters and registers")
    };
    let ((p1, r1), (p2, r2)) = (split(first), split(second));
    assert_ne!(p1, p2, "{text}");
    assert_eq!(r1, r2, "{text}");
    let output = fixture.record(&[(DependsOn, "bb0:%out:%p")], Default::default(), Refuted);
    let report: serde_json::Value = serde_json::from_str(&output).expect("JSON verdict");
    let row = &report["observations"][0];
    assert_eq!(row["dependence_kind"], "value", "{report}");
    assert_ne!(
        row["witnesses"][0]["values"], row["witnesses"][1]["values"],
        "{report}"
    );

    let text = fixture.detail(
        &[(DependsOn, "bb0:%out:reg0[2+1]")],
        Default::default(),
        Refuted,
    );
    let [(_, first), (_, second)] = witnesses(&text);
    let ((p1, r1), (p2, r2)) = (split(first), split(second));
    let reg = |state: &str| {
        u8::from_str_radix(state.strip_prefix("reg0=0x").expect("reg0"), 16).expect("register byte")
    };
    assert_eq!(p1, p2, "{text}");
    assert_eq!(reg(&r1) ^ reg(&r2), 4, "{text}");
}

#[test]
fn standalone_memory_addresses_are_not_guest_pointers() {
    let fixture = Fixture::new(
        "raw-address",
        "fn @byte() -> bv8 {
entry:
    %byte: bv8 = read_mem[bv8, le, align=1] 0x80004220:bv64
    ret %byte
}",
    );
    let raw = fixture.detail(
        &[(DependsOn, "bb0:%byte:mem:0x80004220:1")],
        IrOptions {
            ordinary_ram: true,
            ..Default::default()
        },
        Refuted,
    );
    assert!(
        raw.contains("VALUE DEPENDENT") && raw.contains("entry memory 0x80004220="),
        "{raw}"
    );
    let extended = fixture.detail(
        &[(DependsOn, "bb0:%byte:mem:0xffffffff80004220:1")],
        IrOptions {
            ordinary_ram: true,
            ..Default::default()
        },
        Holds,
    );
    assert!(extended.contains("INDEPENDENT"), "{extended}");
}

#[test]
fn memory_dependence_has_differing_entry_bytes() {
    let fixture = Fixture::new(
        "memory",
        "fn @byte() -> bv8 {
entry:
    %byte: bv8 = read_mem[bv8, le, align=1] 0x02000000:bv32
    ret %byte
}",
    );
    // Without an ordinary-RAM contract a read may be a device reply: both runs'
    // bytes stay unconstrained, and no concrete pair is claimed.
    let text = fixture.detail(
        &[(DependsOn, "bb0:%byte:mem:0x02000000:1")],
        Default::default(),
        Unknown,
    );
    assert!(
        text.contains("UNKNOWN")
            && text.contains("load of bytes that are not immutable image bytes"),
        "{text}"
    );
    let text = fixture.detail(
        &[(Assert, "bb0:%byte == 0")],
        IrOptions {
            ordinary_ram: true,
            ..Default::default()
        },
        Refuted,
    );
    assert!(
        text.contains("COUNTEREXAMPLE") && text.contains("entry memory 0x2000000=0x"),
        "{text}"
    );
    let text = fixture.detail(
        &[(DependsOn, "bb0:%byte:mem:0x02000000:1")],
        IrOptions {
            ordinary_ram: true,
            ..Default::default()
        },
        Refuted,
    );
    let [(_, first), (_, second)] = witnesses(&text);
    for state in [first, second] {
        assert!(state.contains("entry memory 0x2000000=0x"), "{text}");
    }
    assert_ne!(first, second, "{text}");
}

#[test]
fn overlapping_memory_reads_share_entry_bytes() {
    let fixture = Fixture::new(
        "memory-word",
        "fn @word() -> bv8 {
entry:
    %word: bv16 = read_mem[bv16, be, align=2] 0x02000000:bv32
    %top: bv8 = extract[8, bv8] %word
    %topbyte: bv8 = read_mem[bv8, le, align=1] 0x02000000:bv32
    %cancel: bv8 = xor %top, %topbyte
    ret %cancel
}",
    );
    let text = fixture.detail(
        &[(DependsOn, "bb0:%cancel:mem:0x02000000:2")],
        IrOptions {
            ordinary_ram: true,
            ..Default::default()
        },
        Holds,
    );
    assert!(
        text.contains("INDEPENDENT (proved: neither value nor execution dependence)"),
        "{text}"
    );
    let text = fixture.detail(
        &[(DependsOn, "bb0:%cancel:mem:0x02000000:2")],
        IrOptions {
            ordinary_ram: true,
            limits: Limits {
                max_ops: 1,
                ..Default::default()
            },
            ..Default::default()
        },
        Unknown,
    );
    assert!(
        text.contains("UNKNOWN") && !text.contains("INDEPENDENT"),
        "{text}"
    );
}

/// An input callback may write RAM, so `--ram` does not equate a later load's bytes
/// across runs that differ in whether the callback ran.
#[test]
fn input_callbacks_keep_later_loads_uncoupled() {
    let fixture = Fixture::new(
        "callback",
        "fn @f(%p: bv1) -> bv8 {
entry:
    br_if %p, input, join
input:
    %r: bv8 = read_input[1, bv8]
    jump join
join:
    %v: bv8 = read_mem[bv8, le, align=1] 0x02000000:bv32
    ret %v
}",
    );
    let text = fixture.detail(
        &[(DependsOn, "bb2:%v:%p")],
        IrOptions {
            ordinary_ram: true,
            ..Default::default()
        },
        Unknown,
    );
    assert!(
        text.contains("UNKNOWN") && !text.contains("INDEPENDENT"),
        "{text}"
    );
}

/// Under `--ram`, fixed-address stores update the bytes later fixed-address loads see
/// (a load after a store sees the stored value, not the entry byte); a store to a
/// computed address, or a call, may overwrite any byte, and the answer names it.
#[test]
fn fixed_address_stores_are_tracked_and_aliasing_effects_are_named() {
    let fixture = Fixture::new(
        "rng",
        "fn @rng() -> bv32 {
entry:
    %seed: bv32 = read_mem[bv32, le, align=4] 0x03005d80:bv32
    %scaled: bv32 = mul %seed, 0x41c64e6d:bv32
    %next: bv32 = add %scaled, 0x6073:bv32
    write_mem[bv32, le, align=4] 0x03005d80:bv32, %next
    %count: bv32 = read_mem[bv32, le, align=4] 0x020249c0:bv32
    %inc: bv32 = add %count, 1:bv32
    write_mem[bv32, le, align=4] 0x020249c0:bv32, %inc
    %again: bv32 = read_mem[bv32, le, align=4] 0x03005d80:bv32
    %same: bv32 = xor %again, %next
    %out: bv32 = lshr %again, 16:bv32
    ret %out
}",
    );
    let text = fixture.detail(
        &[
            (DependsOn, "bb0:%out:mem:0x020249c0:4"),
            (DependsOn, "bb0:%same:mem:0x03005d80:4"),
        ],
        IrOptions {
            ordinary_ram: true,
            ..Default::default()
        },
        Holds,
    );
    assert_eq!(
        text.matches("INDEPENDENT (proved: neither value nor execution dependence)")
            .count(),
        2,
        "{text}"
    );
    let text = fixture.detail(
        &[(DependsOn, "bb0:%out:mem:0x03005d80:4")],
        IrOptions {
            ordinary_ram: true,
            ..Default::default()
        },
        Refuted,
    );
    let [(_, first), (_, second)] = witnesses(&text);
    assert!(
        first.contains("entry memory ") && first.contains(" 0x3005d81=0x") && first != second,
        "{text}"
    );

    let alias = Fixture::new(
        "alias",
        "fn @alias(%p: bv32, %v: bv8) -> bv8 {
entry:
    write_mem[bv8, le, align=1] %p, %v
    %b: bv8 = read_mem[bv8, le, align=1] 0x02000000:bv32
    ret %b
}",
    );
    // The store's address is encoded: where it covers the loaded byte, the load reads it.
    let text = alias.detail(
        &[(DependsOn, "bb0:%b:%v")],
        IrOptions {
            ordinary_ram: true,
            ..Default::default()
        },
        Refuted,
    );
    let [(_, first), (_, second)] = witnesses(&text);
    assert!(
        first.starts_with("params [0x2000000, ") && second.starts_with("params [0x2000000, "),
        "{text}"
    );
    let call = Fixture::new(
        "call",
        "fn @call() -> bv8 {
entry:
    call 1:bv32, 0x08001000:bv32, after
after:
    %b: bv8 = read_mem[bv8, le, align=1] 0x02000000:bv32
    ret %b
}",
    );
    let text = call.detail(
        &[(DependsOn, "after:%b:mem:0x02000000:1")],
        IrOptions {
            ordinary_ram: true,
            ..Default::default()
        },
        Unknown,
    );
    assert!(
        text.contains("first loss: call (effects not modeled) at the terminator of bb0"),
        "{text}"
    );
    // Review regressions: a byte store at the last address is tracked (no overflow),
    // and a halfword store there always faults, so nothing after it is reached.
    let top = |name: &str, store: &str, load: &str| {
        Fixture::new(
            name,
            &format!(
                "fn @top(%v: bv16) -> bv8 {{
entry:
    {store}
    %b: bv8 = read_mem[bv8, le, align=1] {load}:bv64
    ret %b
}}"
            ),
        )
    };
    let last = top(
        "last-byte",
        "%low: bv8 = trunc[bv8] %v\n    write_mem[bv8, le, align=1] 0xffffffffffffffff:bv64, %low",
        "0xffffffffffffffff",
    );
    witnesses(&last.detail(
        &[(DependsOn, "bb0:%b:%v")],
        IrOptions {
            ordinary_ram: true,
            ..Default::default()
        },
        Refuted,
    ));
    let wrap = top(
        "wrapping-half",
        "write_mem[bv16, le, align=1] 0xffffffffffffffff:bv64, %v",
        "0x0",
    );
    let text = wrap.detail(
        &[(DependsOn, "bb0:%b:%v")],
        IrOptions {
            ordinary_ram: true,
            ..Default::default()
        },
        Refuted,
    );
    assert!(text.contains("UNREACHABLE (proved"), "{text}");
}

/// Registers name the value they hold at a block's terminator; ABI names need --real,
/// and a register the block (and its single non-call predecessors) never accesses
/// fails closed.
#[test]
fn registers_name_their_value_at_the_terminator() {
    let fixture = Fixture::new(
        "registers",
        "fn @regs(%p: bv8) -> () {
entry:
    %x: bv32 = read_reg[0, bv32]
    %low: bv32 = and %x, 15:bv32
    write_reg[1, bv32] %low
    write_reg[2, bv32] 7:bv32
    jump next
next:
    ret
}",
    );
    let text = fixture.detail(
        &[
            (Bounds, "next:reg1"),
            (Assert, "bb1:reg1 < 16"),
            (DependsOn, "bb1:reg1:reg0[4+28]"),
        ],
        Default::default(),
        Holds,
    );
    assert!(
        text.contains("bounds bb1 (next):%2 (reg1): unsigned [0x0, 0xf]"),
        "{text}"
    );
    assert!(
        text.contains("assert bb1: %2 (reg1) < 0x10: PROVED"),
        "{text}"
    );
    assert!(
        text.contains("depends-on bb1:%2 (reg1):reg0[4+28]: INDEPENDENT"),
        "{text}"
    );
    // Review regression: a register whose last write is a constant still answers.
    let text = fixture.detail(&[(Assert, "bb1:reg2 == 8")], Default::default(), Refuted);
    assert!(
        text.contains("assert bb1: 0x7 (reg2) == 0x8: COUNTEREXAMPLE"),
        "{text}"
    );
    fixture.refused(Bounds, "bb1:r1", "needs --real");
    fixture.refused(Bounds, "bb1:reg3", "register 3 is not read or written");
}

#[test]
fn execution_dependence_requires_a_replayed_normal_return() {
    let fixture = Fixture::new(
        "two-reaches",
        "fn @guarded(%p: bv1) -> bv1 {
entry:
    br_if %p, observed, other
observed:
    ret %p
other:
    ret 0:bv1
}",
    );
    let output = fixture.record(
        &[(DependsOn, "observed:%p:%p")],
        Default::default(),
        Refuted,
    );
    let report: serde_json::Value = serde_json::from_str(&output).expect("JSON verdict");
    let row = &report["observations"][0];
    assert_eq!(row["dependence_kind"], "execution", "{report}");
    assert_eq!(
        row["witness_execution"],
        serde_json::json!(["reaches_site", "returns_without_site"]),
        "{report}"
    );
    assert_eq!(row["witnesses"][0]["parameters"][0], "0x1", "{report}");
    assert_eq!(row["witnesses"][1]["parameters"][0], "0x0", "{report}");
    let text = fixture.detail(
        &[(DependsOn, "observed:%p:%p")],
        IrOptions {
            limits: Limits {
                max_calls: 1,
                ..Default::default()
            },
            ..Default::default()
        },
        Unknown,
    );
    assert!(!text.contains("EXECUTION DEPENDENT"), "{text}");

    let unresolved = Fixture::new(
        "two-reaches-unresolved",
        "fn @guarded(%p: bv1) -> bv1 {
        entry: br_if %p, observed, other
        observed: ret %p
        other: indirect_jump 0:bv32, 0x1000:bv64
    }",
    );
    let text = unresolved.detail(
        &[(DependsOn, "observed:%p:%p")],
        Default::default(),
        Unknown,
    );
    assert!(
        text.contains("UNKNOWN") && !text.contains("EXECUTION DEPENDENT"),
        "{text}"
    );
    // No run reaches a block behind a contradiction: that is not independence.
    let never = Fixture::new(
        "never",
        "fn @never(%p: bv8) -> bv8 {
entry:
    %small: bv1 = ult %p, 4:bv8
    br_if %small, test, out
test:
    %big: bv1 = ult 10:bv8, %p
    br_if %big, dead, out
dead:
    ret %p
out:
    ret 0:bv8
}",
    );
    let text = never.detail(&[(DependsOn, "dead:%p:%p")], Default::default(), Refuted);
    assert!(
        text.contains("UNREACHABLE (proved: no execution reaches bb2"),
        "{text}"
    );
}

#[test]
fn required_dependence_reachability_keeps_possible_reentry_undetermined() {
    let fixture = Fixture::new(
        "dependence-reentry",
        "fn @reentry(%p: bv8) -> bv8 {
        entry: br_if 0:bv1, observed, dispatch
        observed: ret %p
        dispatch: indirect_jump 0:bv32, 0x1000:bv64
    }",
    );
    let queries = [(DependsOn, "observed:%p:%p")];
    let options = || IrOptions {
        require_reachable: true,
        ..Default::default()
    };
    let text = fixture.detail(&queries, options(), Unknown);
    assert!(
        text.contains("site reachability: undetermined (required, UNKNOWN"),
        "{text}"
    );
    assert!(!text.contains("required, not met"), "{text}");

    let output = fixture.record(&queries, options(), Unknown);
    let report: serde_json::Value = serde_json::from_str(&output).expect("JSON verdict");
    let row = &report["observations"][0];
    assert_eq!(row["verdict"], "unknown", "{report}");
    assert_eq!(row["site_reachability"], "undetermined", "{report}");
    assert_eq!(row["reachability_requirement"], "undetermined", "{report}");
    assert!(
        row["reachability_reason"]
            .as_str()
            .is_some_and(|s| s.contains("indirect exit")),
        "{report}"
    );
}

#[test]
fn closed_cfg_with_barrier_and_zero_trap_sinks_holds() {
    let fixture = Fixture::new(
        "barrier-closed",
        "fn @closed(%x: bv32) -> bv32 {
        entry: barrier[6]
        ret %x
    }",
    );
    let text = fixture.detail(&[(Sink, "trap")], Default::default(), Holds);
    assert!(text.contains("sink trap: 0 sites"), "{text}");
    assert!(!text.contains("UNKNOWN"), "{text}");
}
