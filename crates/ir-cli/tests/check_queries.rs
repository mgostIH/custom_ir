use std::{fs, path::PathBuf, process::{Command, Output}};

struct Fixture(PathBuf);

impl Fixture {
    fn new(name: &str, ir: &str) -> Self {
        let path = std::env::temp_dir().join(format!("custom-ir-check-queries-{}-{name}.ir", std::process::id()));
        fs::write(&path, ir).expect("write IR fixture");
        Self(path)
    }

    fn check(&self, args: &[&str], code: i32) -> String {
        checked(Command::new(env!("CARGO_BIN_EXE_custom-ir"))
            .args(["check", "--ir"]).arg(&self.0).args(args).output().expect("run custom-ir"), code)
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn checked(output: Output, code: i32) -> String {
    let text = String::from_utf8(output.stdout).expect("UTF-8 stdout");
    assert_eq!(output.status.code(), Some(code), "{text}\n{}", String::from_utf8_lossy(&output.stderr));
    text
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
fn trap_dispatcher_and_block_selector() {
    let fixture = Fixture::new("dispatcher", DISPATCH);
    let text = fixture.check(&["--sink", "trap"], 0);
    assert!(text.contains("sink trap: 3 sites"), "{text}");
    assert!(text.contains("floating-point exception traps are not enumerated"), "{text}");
    assert_eq!(text.matches("REACHABLE; witness").count(), 3, "{text}");
    assert!(text.contains("bb1[0]"), "{text}");
    for code in [1, 4, 60] {
        assert!(text.contains(&format!("code: {{{code:#x}}}")), "{text}");
    }
    let text = fixture.check(&["--sink", "block:stat"], 0);
    assert!(text.contains("1 sites") && text.contains("bb3 terminator") && text.contains("code: {0x4}"), "{text}");
}

/// A reported edge argument's computation counts toward the sink's slice, although
/// the slice graph routes it to the destination's parameter.
#[test]
fn slice_size_counts_reported_edge_arguments() {
    let fixture = Fixture::new("edge-argument", "fn @f(%p: bv8) -> bv8 {
entry:
    %x: bv8 = add %p, 1:bv8
    jump next(%x)
next(%y: bv8):
    ret %y
}");
    let text = fixture.check(&["--sink", "block:bb0"], 0);
    assert!(text.contains("(1 / 1 ops)"), "{text}");
}

#[test]
fn sink_budget_is_unknown() {
    let text = Fixture::new("budget", DISPATCH).check(&["--sink", "trap", "--max-blocks", "1"], 2);
    assert!(text.contains("UNKNOWN") && text.contains("block") && !text.contains("UNREACHABLE"), "{text}");
}

#[test]
fn infeasible_guard_proves_trap_unreachable() {
    let fixture = Fixture::new("infeasible", "fn @infeasible(%x: bv8) -> () {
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
}");
    let text = fixture.check(&["--sink", "trap"], 1);
    assert!(text.contains("bb2 terminator") && text.contains("UNREACHABLE (proved)"), "{text}");
}

#[test]
fn device_write_gets_exact_unsigned_bounds() {
    let fixture = Fixture::new("mmio", "fn @mmio(%x: bv8) -> () {
entry:
    %masked: bv8 = and %x, 15:bv8
    %byte: bv8 = add %masked, 32:bv8
    device_write[3, bv8] %byte
    ret
}");
    let text = fixture.check(&["--sink", "device"], 0);
    assert!(text.contains("bb0[2]") && text.contains("REACHABLE; witness"), "{text}");
    assert!(text.contains("device: {0x3}") && text.contains("value: unsigned [0x20 .. 0x2f]"), "{text}");
}

#[test]
fn indirect_target_gets_a_complete_small_set() {
    let fixture = Fixture::new("indirect", "fn @dispatch(%pick: bv1) -> () {
entry:
    %target: bv32 = select %pick, 0x104:bv32, 0x108:bv32
    indirect_jump 1:bv32, %target
}");
    let text = fixture.check(&["--sink", "indirect"], 0);
    assert!(text.contains("context: {0x1}"), "{text}");
    assert!(text.contains("target: {0x104, 0x108}") || text.contains("target: {0x108, 0x104}"), "{text}");
}

#[test]
fn computed_call_is_an_indirect_sink_but_a_direct_call_and_return_are_not() {
    let fixture = Fixture::new("computed-call", "fn @dispatch(%pick: bv1, %mode: bv1) -> () {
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
}");
    let text = fixture.check(&["--sink", "indirect"], 0);
    assert!(text.contains("2 sites") && text.contains("bb1 terminator call") && text.contains("target: {0x104}"), "{text}");
    assert!(text.contains("bb3 terminator call") && text.contains("target: {0x10c}"), "{text}");
}

#[test]
fn exhaustion_during_enumeration_is_not_a_complete_set_or_bound() {
    let fixture = Fixture::new("short-enumeration", "fn @dispatch(%pick: bv1) -> () {
entry:
    %target: bv32 = select %pick, 0x104:bv32, 0x108:bv32
    indirect_jump 1:bv32, %target
}");
    let text = fixture.check(&["--sink", "indirect", "--max-calls", "1"], 2);
    assert!(text.contains("REACHABLE; witness") && text.contains("target: UNKNOWN (call limit)"), "{text}");
}

#[test]
fn cancelled_taint_and_masked_out_bits_are_independent() {
    let fixture = Fixture::new("cancelled", "fn @cancelled(%x: bv16, %c: bv1) -> bv16 {
entry:
    %cancel: bv16 = xor %x, %x
    %low: bv16 = and %x, 0xff:bv16
    %shift: bv16 = lshr %low, 8:bv16
    %same: bv16 = select %c, %x, %x
    ret %same
}");
    let text = fixture.check(&[
        "--depends-on", "bb0:%cancel:%x",
        "--depends-on", "bb0:%shift:%x",
        "--depends-on", "bb0:%same:%c",
        "--depends-on", "bb0:%low:%x[8+8]",
    ], 0);
    assert_eq!(text.matches("INDEPENDENT (proved)").count(), 4, "{text}");
}

fn witnesses(text: &str) -> [(&str, &str); 2] {
    assert!(text.contains(": DEPENDENT\n"), "{text}");
    let witness = |prefix: &str| {
        text.lines().find_map(|line| line.strip_prefix(prefix))
            .and_then(|line| line.split_once("; ")).expect("witness output and entry state")
    };
    let [first, second] = [witness("  witness 1: "), witness("  witness 2: ")];
    assert_ne!(first.0, second.0, "{text}");
    [first, second]
}

#[test]
fn parameter_and_register_dependence_have_differing_witnesses() {
    let fixture = Fixture::new("param-reg", "fn @vary(%p: bv8) -> bv8 {
entry:
    %r: bv8 = read_reg[0, bv8]
    %out: bv8 = xor %p, %r
    ret %out
}");
    let text = fixture.check(&["--depends-on", "bb0:%out:%p"], 1);
    let [(_, first), (_, second)] = witnesses(&text);
    let split = |state: &str| state.split_once(", entry registers ").map(|(p, r)| (p.to_owned(), r.to_owned())).expect("parameters and registers");
    let ((p1, r1), (p2, r2)) = (split(first), split(second));
    assert_ne!(p1, p2, "{text}");
    assert_eq!(r1, r2, "{text}");

    let text = fixture.check(&["--depends-on", "bb0:%out:reg0[2+1]"], 1);
    let [(_, first), (_, second)] = witnesses(&text);
    let ((p1, r1), (p2, r2)) = (split(first), split(second));
    let reg = |state: &str| u8::from_str_radix(state.strip_prefix("reg0=0x").expect("reg0"), 16).expect("register byte");
    assert_eq!(p1, p2, "{text}");
    assert_eq!(reg(&r1) ^ reg(&r2), 4, "{text}");
}

#[test]
fn memory_dependence_has_differing_entry_bytes() {
    let fixture = Fixture::new("memory", "fn @byte() -> bv8 {
entry:
    %byte: bv8 = read_mem[bv8, le, align=1] 0x02000000:bv32
    ret %byte
}");
    // Without an ordinary-RAM contract a read may be a device reply: both runs'
    // bytes stay unconstrained, and no concrete pair is claimed.
    let text = fixture.check(&["--depends-on", "bb0:%byte:mem:0x02000000:1"], 2);
    assert!(text.contains("UNKNOWN") && text.contains("dependence memory: reads may be device replies"), "{text}");
    // Cross-review regression: only the dependence query uses the RAM contract.
    let refused = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["check", "--ir"]).arg(&fixture.0).args(["--ram", "--reach", "bb0"]).output().expect("run custom-ir");
    let stderr = String::from_utf8_lossy(&refused.stderr);
    assert!(refused.status.code() == Some(2) && stderr.contains("--ram applies to --depends-on only"), "{stderr}");
    let text = fixture.check(&["--ram", "--depends-on", "bb0:%byte:mem:0x02000000:1"], 1);
    let [(_, first), (_, second)] = witnesses(&text);
    for state in [first, second] {
        assert!(state.contains("entry memory 0x2000000=0x"), "{text}");
    }
    assert_ne!(first, second, "{text}");
}

#[test]
fn overlapping_memory_reads_share_entry_bytes() {
    let fixture = Fixture::new("memory-word", "fn @word() -> bv8 {
entry:
    %word: bv16 = read_mem[bv16, be, align=2] 0x02000000:bv32
    %top: bv8 = extract[8, bv8] %word
    %topbyte: bv8 = read_mem[bv8, le, align=1] 0x02000000:bv32
    %cancel: bv8 = xor %top, %topbyte
    ret %cancel
}");
    let text = fixture.check(&["--ram", "--depends-on", "bb0:%cancel:mem:0x02000000:2"], 0);
    assert!(text.contains("INDEPENDENT (proved)"), "{text}");
    let text = fixture.check(&["--ram", "--depends-on", "bb0:%cancel:mem:0x02000000:2", "--max-ops", "1"], 2);
    assert!(text.contains("UNKNOWN") && !text.contains("INDEPENDENT"), "{text}");
}

/// An input callback may write RAM, so `--ram` does not equate a later load's bytes
/// across runs that differ in whether the callback ran.
#[test]
fn input_callbacks_keep_later_loads_uncoupled() {
    let fixture = Fixture::new("callback", "fn @f(%p: bv1) -> bv8 {
entry:
    br_if %p, input, join
input:
    %r: bv8 = read_input[1, bv8]
    jump join
join:
    %v: bv8 = read_mem[bv8, le, align=1] 0x02000000:bv32
    ret %v
}");
    let text = fixture.check(&["--ram", "--depends-on", "bb2:%v:%p"], 2);
    assert!(text.contains("UNKNOWN") && !text.contains("INDEPENDENT"), "{text}");
}

#[test]
fn varying_whether_the_site_is_reached_is_not_output_dependence() {
    let fixture = Fixture::new("two-reaches", "fn @guarded(%p: bv1) -> bv1 {
entry:
    br_if %p, observed, other
observed:
    ret %p
other:
    ret 0:bv1
}");
    let text = fixture.check(&["--depends-on", "observed:%p:%p"], 0);
    assert!(text.contains("INDEPENDENT (proved)"), "{text}");
}

#[test]
fn real_bios_div_has_a_reachable_trap() {
    if std::env::var_os("POKEEMERALD_DIR").is_none() {
        return;
    }
    let output = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["check", "--real", "--symbol", "Div", "--sink", "trap", "--emit-ir"]).output().expect("check real Div");
    // The GBA lifter currently represents the SWI as an Unimplemented
    // trap instruction followed by a trap exit, not an Arch(code) trap.
    let code = output.status.code().expect("normal process exit");
    assert!(matches!(code, 0 | 1), "{}", String::from_utf8_lossy(&output.stderr));
    let text = String::from_utf8(output.stdout).expect("UTF-8 stdout");
    assert!(text.contains("trap[unimplemented]") && text.contains("trap_exit[unimplemented]"), "{text}");
    assert_eq!(text.matches("REACHABLE; witness").count(), 2, "{text}");
    assert!(!text.contains("UNKNOWN"), "{text}");
}

#[test]
fn real_dependence_checks_on_emerald_helpers() {
    if std::env::var_os("POKEEMERALD_DIR").is_none() {
        return;
    }
    let run = |symbol, args: &[&str], code| checked(Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["check", "--real", "--symbol", symbol, "--private-stack"])
        .args(args).output().expect("check real Emerald helper"), code);
    let text = run("SanitizeItemId", &["--depends-on", "bb2:%136:reg0[16+16]"], 0);
    assert!(text.contains("INDEPENDENT (proved)"), "{text}");
    witnesses(&run("SanitizeItemId", &["--depends-on", "bb1:%9:reg0[0+16]"], 1));
    let text = run("SanitizeItemId", &["--sink", "indirect"], 0);
    assert!(text.contains("0 sites"), "{text}");
    // Classifying the final jump as a machine return rests on the private-stack
    // contract; without it the jump stays an indirect sink.
    let strict = checked(Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["check", "--real", "--symbol", "SanitizeItemId", "--sink", "indirect", "--max-ticks", "1"])
        .output().expect("check real SanitizeItemId"), 2);
    assert!(strict.contains("1 sites"), "{strict}");

    // At the direct call, %11 is the truncated argument passed to SanitizeItemId.
    witnesses(&run("GetItemHoldEffect", &["--depends-on", "bb0:%11:reg0[0+16]"], 1));
    // At the return, %257 is the item-table data. Inlining still leaves a
    // table window wider than the default budget.
    let text = run("GetItemHoldEffect", &["--inline-depth", "1", "--depends-on", "bb1:%257:reg0[0+16]"], 2);
    assert!(text.contains("UNKNOWN (table byte limit)"), "{text}");

    // %21 is the word count before the loop; %73 is the final checksum.
    witnesses(&run("CalculateChecksum", &["--depends-on", "bb0:%21:reg1[2+14]"], 1));
    let text = run("CalculateChecksum", &["--depends-on", "bb2:%73:reg1[0+16]"], 2);
    assert!(text.contains("UNKNOWN (unsupported semantics in the slice)"), "{text}");
}
