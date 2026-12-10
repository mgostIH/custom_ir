#![allow(
    clippy::unwrap_used,
    reason = "fixture construction and expected output are test assertions"
)]

use arch_common::{Abi, ArgBankLayout, PointerDisplacement, ReturnAddress};
use ir_analysis::{
    Pc,
    discover::{Discovery, Limits},
    frame::FrameContract,
    view::IrView,
};
use ir_core::{
    ast::*,
    memory::MemoryContract,
    provenance::{Address, Provenance, Site, SourceInst},
    text::parse,
};
use ir_index::{
    Completeness, FunctionSummary, Header, Index, IndirectEvidence, IndirectRecord, SiteKind,
    SiteOrigin,
};
use ir_report::{
    brief::CalleeIndex,
    dossier::{Image, Input, Supplements},
    pseudo::{PresentationOverlay, PseudoOptions, render_pseudo_to_string},
};
use std::{collections::BTreeMap, io::Cursor, sync::Arc};

const ENTRY: Address = address(0x1000);
const CALLEE: Address = address(0x2000);
const DIGEST: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const ABI: Abi<'static> = Abi {
    name: "win64",
    stack_pointer: RegId(4),
    program_counter: None,
    stack_alignment: 8,
    call_return_stack_adjust: 8,
    call_stack_home: 32,
    pointer_width: Width::B64,
    pointer_displacement: PointerDisplacement::Native,
    return_address: ReturnAddress::Stack {
        context: ContextId(0),
        endian: Endian::Little,
    },
    literal_pool_address: None,
    code_pointer: |pc| Some(address(pc)),
    args: &[RegId(1), RegId(2)],
    fp_args: &[],
    results: &[RegId(0)],
    fp_results: &[],
    callee_saved: &[],
    arg_banks: ArgBankLayout::PositionalPaired,
};
fn reg_name(reg: RegId) -> Option<&'static str> {
    match reg.0 {
        0 => Some("rax"),
        1 => Some("rcx"),
        2 => Some("rdx"),
        4 => Some("rsp"),
        17 => Some("cf"),
        18 => Some("pf"),
        19 => Some("af"),
        20 => Some("zf"),
        21 => Some("sf"),
        22 => Some("of"),
        23 => Some("mxcsr"),
        _ => None,
    }
}
const fn address(pc: u64) -> Address {
    Address {
        context: ContextId(0),
        pc,
    }
}
const fn term(n: u32) -> Site {
    Site::Term(BlockId(n))
}
const fn inst(n: u32, i: usize) -> Site {
    Site::Inst(BlockId(n), i)
}

struct Fixture {
    functions: BTreeMap<Address, Function>,
    provenance: BTreeMap<Address, Provenance>,
    discovery: Discovery,
}

impl Fixture {
    fn new(source: &str) -> Self {
        Self {
            functions: [(ENTRY, parse(source).unwrap())].into(),
            provenance: BTreeMap::new(),
            discovery: Discovery::default(),
        }
    }

    fn pc(mut self, site: Site, pc: u64) -> Self {
        self.provenance.entry(ENTRY).or_default().insert(
            site,
            Arc::from([SourceInst {
                address: address(pc),
                bytes: Box::new([]),
            }]),
        );
        self
    }

    fn show(&self, strict: bool) -> String {
        self.render(
            &PseudoOptions {
                strict,
                ..PseudoOptions::default()
            },
            MemoryContract::Normal,
            None,
            None,
        )
    }

    fn render(
        &self,
        opts: &PseudoOptions,
        memory: MemoryContract,
        overlay: Option<&dyn PresentationOverlay>,
        index: Option<&CalleeIndex>,
    ) -> String {
        self.render_frame(
            opts,
            memory,
            overlay,
            index,
            FrameContract::AbiPrivateLocals,
        )
    }

    fn render_frame(
        &self,
        opts: &PseudoOptions,
        memory: MemoryContract,
        overlay: Option<&dyn PresentationOverlay>,
        index: Option<&CalleeIndex>,
        frame: FrameContract,
    ) -> String {
        let analysis = ir_analysis::analyze_with_options(
            &self.functions,
            &ABI,
            100_000,
            &self.provenance,
            frame,
        )
        .unwrap();
        render_pseudo_to_string(
            &Input {
                module: "fixture",
                isa: "x86",
                abi_name: ABI.name,
                abi: &ABI,
                image: Image {
                    origin: "fixture",
                    digest: Some(DIGEST),
                    mappings: &[],
                    readonly: &[(0x3000, b"immutable text\0")],
                },
                discovery: &self.discovery,
                view: IrView::Canonical,
                functions: &self.functions,
                provenance: &self.provenance,
                analysis: &analysis,
                memory,
                frame,
                limits: Limits::default(),
                supplements: Supplements {
                    reg_names: Some(&reg_name),
                    index,
                    ..Supplements::default()
                },
            },
            opts,
            overlay,
        )
        .unwrap()
    }
}

fn integer_cmp(w: u16, condition: &str, computation: &str) -> Fixture {
    Fixture::new(&format!(
        "fn @cmp(%0: bv{w}, %1: bv{w}) -> bv1 {{
entry:
    {computation}
    {condition}
    br_if %cond, yes, no
yes:
    ret 1:bv1
no:
    ret 0:bv1
}}"
    ))
}

fn raw(values: &[u64; 32], arg: &Operand) -> u64 {
    match arg {
        Operand::Imm(bits) => bits.low_u64(),
        Operand::Value(id) => values[id.0 as usize],
    }
}

// Interpret the original SSA instructions independently of the presentation rules.
#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "only fixture opcodes are interpreted"
)]
fn execute(body: &Function, w: u16, a: u64, b: u64) -> bool {
    let mut values = [0; 32];
    let mut regs = [0; 32];
    [values[0], values[1]] = [a, b];
    let mask = u64::MAX >> (64 - w);
    let sign = 1u64 << (w - 1);
    for i in &body.blocks[0].insts {
        let arg = |n: usize| raw(&values, &i.args[n]);
        let mut results = [0; 3];
        results[0] = match i.op {
            Op::Sbb => {
                let a = arg(0);
                let b = arg(1);
                let d = a.wrapping_sub(b).wrapping_sub(arg(2)) & mask;
                results[1] = u64::from(u128::from(a) < u128::from(b) + u128::from(arg(2)));
                results[2] = u64::from(((a ^ b) & (a ^ d) & sign) != 0);
                d
            }
            Op::Binary(Binary::Sub) => arg(0).wrapping_sub(arg(1)) & mask,
            Op::Binary(Binary::And) => arg(0) & arg(1),
            Op::Binary(Binary::Or) => arg(0) | arg(1),
            Op::Binary(Binary::Xor) => arg(0) ^ arg(1),
            Op::Binary(Binary::Eq) => u64::from(arg(0) == arg(1)),
            Op::Binary(Binary::Ne) => u64::from(arg(0) != arg(1)),
            Op::Unary(Unary::Not) => 1 ^ arg(0),
            Op::Extract {
                lo,
                width: Width::B1,
            } => (arg(0) >> lo) & 1,
            Op::ReadReg(r, _) => regs[r.0 as usize],
            Op::WriteReg(r, _) => {
                regs[r.0 as usize] = arg(0);
                0
            }
            _ => panic!("unexpected fixture instruction {i:?}"),
        };
        for (binding, val) in i.results.iter().zip(results) {
            values[binding.id.0 as usize] = val;
        }
    }
    let Term::BranchIf { cond, yes, no } = &body.blocks[0].term else {
        unreachable!()
    };
    let edge = if raw(&values, cond) == 1 { yes } else { no };
    let Term::Return(args) = &body.blocks[edge.block.0 as usize].term else {
        unreachable!()
    };
    raw(&values, &args[0]) == 1
}

#[test]
fn compare_predicates_match_l1_for_every_bv8_pair_and_wider_edges() {
    let cases = [
        ("%cond: bv1 = read_reg[20, bv1]", "=="),
        ("%r: bv1 = read_reg[20, bv1]\n%cond: bv1 = not %r", "!="),
        ("%cond: bv1 = read_reg[17, bv1]", "<"),
        ("%c: bv1 = read_reg[17, bv1]\n%cond: bv1 = not %c", ">="),
        (
            "%c: bv1 = read_reg[17, bv1]\n%z: bv1 = read_reg[20, bv1]\n%cond: bv1 = or %c, %z",
            "<=",
        ),
        (
            "%c: bv1 = read_reg[17, bv1]\n%z: bv1 = read_reg[20, bv1]\n%le: bv1 = or %c, %z\n%cond: bv1 = not %le",
            ">",
        ),
        (
            "%s: bv1 = read_reg[21, bv1]\n%o: bv1 = read_reg[22, bv1]\n%cond: bv1 = xor %s, %o",
            "<",
        ),
        (
            "%s: bv1 = read_reg[21, bv1]\n%o: bv1 = read_reg[22, bv1]\n%l: bv1 = xor %s, %o\n%cond: bv1 = not %l",
            ">=",
        ),
        (
            "%s: bv1 = read_reg[21, bv1]\n%o: bv1 = read_reg[22, bv1]\n%l: bv1 = xor %s, %o\n%z: bv1 = read_reg[20, bv1]\n%cond: bv1 = or %l, %z",
            "<=",
        ),
        (
            "%s: bv1 = read_reg[21, bv1]\n%o: bv1 = read_reg[22, bv1]\n%l: bv1 = xor %s, %o\n%z: bv1 = read_reg[20, bv1]\n%le: bv1 = or %l, %z\n%cond: bv1 = not %le",
            ">",
        ),
    ];
    for w in [8, 16, 32, 64] {
        let sign = 1u64 << (w - 1);
        let max = u64::MAX >> (64 - w);
        let edges = [0, 1, 2, sign - 2, sign - 1, sign, sign + 1, max - 1, max];
        let sbb = format!(
            "%d: bv{w}, %b: bv1, %of: bv1 = sbb %0, %1, 0:bv1
            %n: bv1 = extract[{}, bv1] %d
            %e: bv1 = eq %d, 0:bv{w}
            write_reg[17, bv1] %b
            write_reg[20, bv1] %e
            write_reg[21, bv1] %n
            write_reg[22, bv1] %of",
            w - 1
        );
        for (case, (cond, expected)) in cases.iter().enumerate() {
            let fixture = integer_cmp(w, cond, &sbb);
            let text = fixture.show(false);
            let line = text
                .lines()
                .find(|line| line.trim_start().starts_with("if ("))
                .unwrap();
            let signed = case >= 6;
            let prefix = format!("{}{}", if signed { 's' } else { 'u' }, w);
            assert!(
                line.contains(&format!("if ({prefix}(%0) {expected} {prefix}(%1))")),
                "{text}"
            );
            let op = line.split_whitespace().nth(2).unwrap();
            let compare = |x: u64| {
                if signed && x & sign != 0 {
                    i128::from(x) - (1i128 << w)
                } else {
                    i128::from(x)
                }
            };
            let check = |a, b| {
                let (x, y) = (compare(a), compare(b));
                let expr = match op {
                    "==" => x == y,
                    "!=" => x != y,
                    "<" => x < y,
                    "<=" => x <= y,
                    ">" => x > y,
                    ">=" => x >= y,
                    _ => unreachable!(),
                };
                assert_eq!(
                    execute(&fixture.functions[&ENTRY], w, a, b),
                    expr,
                    "{line}: {a:#x}, {b:#x}"
                );
            };
            if w == 8 {
                for a in 0..=max {
                    for b in 0..=max {
                        check(a, b);
                    }
                }
            } else {
                for a in edges {
                    for b in edges {
                        check(a, b);
                    }
                }
            }
        }
        for (ir_op, test) in [("sub", false), ("and", true)] {
            for (compare, eq) in [("eq", true), ("ne", false)] {
                let fixture = integer_cmp(
                    w,
                    &format!("%cond: bv1 = {compare} %d, 0:bv{w}"),
                    &format!("%d: bv{w} = {ir_op} %0, %1"),
                );
                let operator = if eq { "==" } else { "!=" };
                let expression = if test {
                    format!("(u{w}(%0) & u{w}(%1)) {operator} 0")
                } else {
                    format!("u{w}(%0) {operator} u{w}(%1)")
                };
                assert!(fixture.show(false).contains(&format!("if ({expression})")));
                let check = |a, b| {
                    assert_eq!(
                        execute(&fixture.functions[&ENTRY], w, a, b),
                        (if test { a & b == 0 } else { a == b }) == eq
                    )
                };
                if w == 8 {
                    for a in 0..=max {
                        for b in 0..=max {
                            check(a, b);
                        }
                    }
                } else {
                    for a in edges {
                        for b in edges {
                            check(a, b);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn flag_liveness_preserves_readers_and_non_abi_observers() {
    let fixture = Fixture::new(
        "fn @flags(%a: bv32, %b: bv32, %selector: bv1) -> bv32 {
entry:
    %dead: bv1 = eq %a, %b
    write_reg[17, bv1] %dead
    br_if %selector, a, b
a:
    write_reg[17, bv1] 0:bv1
    jump join
b:
    write_reg[17, bv1] 1:bv1
    jump join
join:
    %cf: bv1 = read_reg[17, bv1]
    %r: bv32, %carry: bv1, %overflow: bv1 = adc %a, %b, %cf
    write_reg[17, bv1] %carry
    %cf2: bv1 = read_reg[17, bv1]
    %s: bv32, %borrow: bv1, %of: bv1 = sbb %r, %b, %cf2
    %u: bv16 = read_input[0, bv16]
    %af: bv1 = extract[4, bv1] %u
    write_reg[19, bv1] %af
    write_reg[20, bv1] %borrow
    %zf: bv1 = read_reg[20, bv1]
    %cmov: bv32 = select %zf, %s, %a
    write_reg[22, bv1] %of
    ret %cmov
}",
    )
    .pc(inst(0, 1), 0x1010)
    .pc(inst(3, 5), 0x1030);
    let pretty = fixture.show(false);
    assert!(pretty.contains("// ABI-dead flags elided"));
    assert!(!pretty.contains("@0x1010"), "{pretty}");
    assert_eq!(pretty.matches("cf:bv1 = ").count(), 3, "{pretty}");
    assert!(
        pretty.contains("adc<bv32>")
            && pretty.contains("sbb<bv32>")
            && pretty.contains("select<bv32>")
    );
    assert!(pretty.contains("zf:bv1 = ") && !pretty.contains("of:bv1 = "));
    assert!(
        pretty.contains("read_input[0, bv16]()")
            && pretty.contains("@0x1030")
            && !pretty.contains("extract<4")
    );
    let strict = fixture.show(true);
    for line in [
        "write_reg[cf, bv1]",
        "write_reg[af, bv1]",
        "write_reg[of, bv1]",
        "@0x1010",
        "extract[4, bv1]",
    ] {
        assert!(strict.contains(line), "{strict}");
    }
    assert!(!strict.contains("ABI-dead flags elided"));
    for exit in ["indirect_jump 0:bv32, %target", "trap_exit[5]"] {
        let text = Fixture::new(&format!(
            "fn @escape(%target: bv64) -> () {{\nentry:\nwrite_reg[17, bv1] 1:bv1\n{exit}\n}}"
        ))
        .show(false);
        assert!(text.contains("cf:bv1 = "), "{text}");
    }
    let fault = Fixture::new(
        "fn @fault(%addr: bv64) -> () {
entry:
    write_reg[17, bv1] 1:bv1
    %value: bv32 = read_mem[bv32, le, align=1] %addr
    ret
}",
    );
    assert!(
        fault
            .render(
                &PseudoOptions::default(),
                MemoryContract::PreciseFaults,
                None,
                None
            )
            .contains("cf:bv1 = ")
    );
}

#[test]
fn guards_keep_trap_kind_resume_and_provenance_unless_proved() {
    let fixture = Fixture::new(
        "fn @guards(%ptr: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %slot: bv64 = sub %sp, 24:bv64
    %low: bv4 = extract[0, bv4] %slot
    %aligned: bv1 = eq %low, 0:bv4
    br_if %aligned, store, bad_sp
bad_sp:
    trap_exit[2]
store:
    write_mem[bv32, le, align=1] %slot, 0:bv32
    %mask: bv64 = and %ptr, 15:bv64
    %bad: bv1 = ne %mask, 0:bv64
    br_if %bad, bad_addr, control
bad_addr:
    trap[2]
    jump control
control:
    %mxcsr: bv32 = read_reg[23, bv32]
    %state: bv32 = and %mxcsr, 0xffff9fc0:bv32
    %supported: bv1 = eq %state, 0x1f80:bv32
    br_if %supported, last, bad_mxcsr
bad_mxcsr:
    trap_exit[fp_control_state]
last:
    trap_exit[5]
}",
    )
    .pc(term(0), 0x1010)
    .pc(term(1), 0x1011)
    .pc(term(2), 0x1020)
    .pc(inst(3, 0), 0x1021)
    .pc(term(3), 0x1022)
    .pc(term(4), 0x1030)
    .pc(term(5), 0x1031)
    .pc(term(6), 0x1040);
    let text = fixture.show(false);
    for fragment in [
        "proved: 16B stack alignment under win64 frame",
        "@0x1010 @0x1011",
        "require_aligned(%0, 16)",
        "trap[2] (resumes)",
        "@0x1020 @0x1021 @0x1022",
        "require_default_mxcsr(); // fp_control_state (exits)",
        "@0x1030 @0x1031",
        "trap_exit[5]; // @0x1040",
    ] {
        assert!(text.contains(fragment), "missing {fragment}: {text}");
    }
    for fragment in ["bb1:", "bb3:", "bb5:", "trap_exit[2]"] {
        assert!(!text.contains(fragment), "{text}");
    }
    let flat = fixture.render_frame(
        &PseudoOptions::default(),
        MemoryContract::Normal,
        None,
        None,
        FrameContract::StrictFlatMemory,
    );
    assert!(
        !flat.contains("proved: 16B")
            && flat.contains("require_aligned(%2, 16); // trap[2] (exits)"),
        "{flat}"
    );
    assert!(flat.contains("@0x1010 @0x1011"), "{flat}");
    let strict = fixture.show(true);
    assert!(!strict.contains("require_") && !strict.contains("proved: 16B"));
    assert!(
        strict.contains("trap_exit[fp_control_state]; // @0x1031")
            && strict.contains("trap[2]; // @0x1021")
    );
    let other_profile = Fixture::new(
        &fixture.functions[&ENTRY]
            .to_string()
            .replace("0xffff9fc0", "0xffff9fc1"),
    )
    .show(false);
    assert!(other_profile.contains("trap_exit[fp_control_state]"));
}

#[test]
fn folding_keeps_effect_order_and_transfers_all_mapped_pcs() {
    let text = Fixture::new(
        "fn @ordered(%addr: bv64) -> bv32 {
entry:
    %old: bv32 = read_mem[bv32, be, align=4] %addr
    write_mem[bv32, le, align=4] %addr, 2:bv32
    %x: bv32 = add %old, 3:bv32
    %y: bv32 = mul %x, 7:bv32
    device_write[3, bv32] %y
    barrier[fence]
    ret 0:bv32
}",
    )
    .pc(inst(0, 0), 0x1010)
    .pc(inst(0, 1), 0x1014)
    .pc(inst(0, 2), 0x1018)
    .pc(inst(0, 3), 0x101c)
    .pc(inst(0, 4), 0x1020)
    .show(false);
    assert!(
        text.contains("*(bv32*)(%0) /* be align=4 */; // @0x1010"),
        "{text}"
    );
    assert!(text.contains("device_write[3, bv32](bv32(bv32(%1 + 0x3:bv32) * 0x7:bv32)); // @0x1018 @0x101c @0x1020"), "{text}");
    assert!(
        !text.contains("%2: bv32") && !text.contains("%3: bv32"),
        "{text}"
    );
    let pc = |pc| text.find(pc).unwrap();
    assert!(
        pc("@0x1010") < pc("@0x1014")
            && pc("@0x1014") < pc("@0x1020")
            && pc("@0x1020") < pc("barrier[fence]")
    );
}

#[test]
fn structures_reducible_cfg_and_leaves_two_entry_cycles_as_gotos() {
    let diamond = Fixture::new(
        "fn @diamond(%c: bv1, %addr: bv64) -> () {
entry:
    br_if %c, yes, no
yes:
    write_mem[bv8, le, align=1] %addr, 1:bv8
    jump join
no:
    write_mem[bv8, le, align=1] %addr, 2:bv8
    jump join
join:
    ret
}",
    )
    .show(false);
    assert!(
        diamond.contains("if (%0) {")
            && diamond.contains("} else {")
            && !diamond.contains("goto bb1")
            && !diamond.contains("goto bb2")
    );
    let pre = Fixture::new(
        "fn @pre(%c: bv1, %addr: bv64) -> () {
entry:
    jump test
test:
    br_if %c, work, done
work:
    write_mem[bv8, le, align=1] %addr, 1:bv8
    jump test
done:
    ret
}",
    )
    .show(false);
    assert!(
        pre.contains("while (%0) {") && pre.matches("*(bv8*)").count() == 1,
        "{pre}"
    );
    let post = Fixture::new(
        "fn @post(%c: bv1, %addr: bv64) -> () {
entry:
    jump work
work:
    write_mem[bv8, le, align=1] %addr, 1:bv8
    jump test
test:
    br_if %c, work, done
done:
    ret
}",
    )
    .show(false);
    assert!(
        post.contains("do {")
            && post.contains("} while (%0);")
            && post.matches("*(bv8*)").count() == 1,
        "{post}"
    );
    let cycle = Fixture::new(
        "fn @cycle(%c: bv1, %d: bv1) -> () {
entry:
    br_if %c, a, b
a:
    barrier[1]
    jump b
b:
    barrier[2]
    br_if %d, a, done
done:
    ret
}",
    )
    .show(false);
    assert!(
        !cycle.contains("while") && cycle.contains("goto bb1;") && cycle.contains("goto bb2;"),
        "{cycle}"
    );
    for item in ["bb1:", "bb2:", "barrier[1]", "barrier[2]"] {
        assert_eq!(cycle.matches(item).count(), 1, "{cycle}");
    }
    let switch = Fixture::new(
        "fn @dispatch(%selector: bv32) -> bv32 {
entry:
    %c1: bv1 = eq %selector, 0:bv32
    br_if %c1, zero, next
next:
    %c2: bv1 = eq %selector, 1:bv32
    br_if %c2, one, fallback
zero:
    ret 10:bv32
one:
    ret 20:bv32
fallback:
    ret 30:bv32
}",
    )
    .pc(inst(1, 0), 0x1101)
    .pc(term(1), 0x1102)
    .show(false);
    assert!(
        switch.contains("switch (u32(%0))") && switch.contains("case 0x1: // bb1 @0x1101 @0x1102"),
        "{switch}"
    );
    assert!(!switch.contains("bb1:"), "{switch}");
    let paired = Fixture::new(
        "fn @dispatch(%ctx: bv32, %pc: bv64) -> () {
entry:
    %c1: bv1 = eq %ctx, 0:bv32
    %p1: bv1 = eq %pc, 0x3000:bv64
    %hit1: bv1 = and %c1, %p1
    br_if %hit1, first, next
next:
    %c2: bv1 = eq %ctx, 1:bv32
    %p2: bv1 = eq %pc, 0x3000:bv64
    %hit2: bv1 = and %c2, %p2
    br_if %hit2, second, fallback
first:
    ret
second:
    ret
fallback:
    indirect_jump %ctx, %pc
}",
    )
    .show(false);
    for fragment in [
        "switch ((u32(%0), u64(%1)))",
        "case (0x0, 0x3000):",
        "case (0x1, 0x3000):",
        "jump_indirect(%0, %1)",
    ] {
        assert!(paired.contains(fragment), "{paired}");
    }
}

struct Overlay;
impl PresentationOverlay for Overlay {
    fn function_name(&self, entry: Address) -> Option<&str> {
        (entry == ENTRY).then_some("named_entry")
    }
    fn param_name(&self, _: Address, reg: &str) -> Option<&str> {
        (reg == "rcx").then_some("receiver")
    }
    fn param_type(&self, _: Address, reg: &str) -> Option<&str> {
        (reg == "rcx").then_some("Record")
    }
    fn function_comment(&self, _: Address) -> Option<&str> {
        Some("function comment")
    }
    fn global_name(&self, addr: u64) -> Option<&str> {
        (addr == 0x3090).then_some("global_slot")
    }
    fn struct_field(&self, hint: &str, off: i64) -> Option<(&str, Option<&str>)> {
        (hint == "Record" && off == 0x128).then_some(("callback", Some("slot")))
    }
    fn site_note(&self, _: Address, pc: Address) -> Option<&str> {
        (pc.pc == 0x1020).then_some("analyst note")
    }
    fn image_preview(&self, addr: u64) -> Option<String> {
        (addr == 0x3008).then(|| "decoded string".into())
    }
}

#[test]
fn overlays_immutable_strings_and_indirect_index_evidence() {
    let mut fixture = Fixture::new(
        "fn @entry() -> () {
entry:
    %base: bv64 = read_reg[1, bv64]
    %addr: bv64 = add %base, 0x128:bv64
    %f: bv64 = read_mem[bv64, le, align=1] %addr
    write_reg[2, bv64] 0x3000:bv64
    write_mem[bv64, le, align=1] 0x3090:bv64, 0x3008:bv64
    call 0:bv32, 0x2000:bv64, next
next:
    call 0:bv32, %f, done
done:
    ret
}",
    )
    .pc(inst(0, 2), 0x1020)
    .pc(term(0), 0x1040)
    .pc(term(1), 0x1050);
    fixture.functions.insert(CALLEE, parse("fn @callee() -> () {\nentry:\n%a: bv64 = read_reg[2, bv64]\nwrite_reg[0, bv64] %a\nret\n}").unwrap());
    let other = Pc(0, 0x2100);
    let snapshot = Index {
        header: Header {
            sha1: DIGEST.into(),
            isa: "x86".into(),
            abi: "win64".into(),
            view: "canonical".into(),
            ..Header::default()
        },
        functions: vec![
            FunctionSummary {
                entry: ENTRY.into(),
                name: "entry".into(),
                blocks: 3,
                ops: 5,
                indirect_sites: Some(vec![IndirectRecord {
                    block: Some(1),
                    source: Some(Pc(0, 0x1050)),
                    kind: SiteKind::ComputedCall,
                    origin: SiteOrigin::Field,
                    completeness: Completeness::Corroborated,
                    location: Some(0x3090),
                    targets: vec![other],
                    reason: None,
                    evidence: IndirectEvidence::default(),
                }]),
                ..FunctionSummary::default()
            },
            FunctionSummary {
                entry: CALLEE.into(),
                name: "fixture.dll!?get@Record@@YAXXZ".into(),
                blocks: 1,
                ops: 2,
                inputs: vec![2],
                ..FunctionSummary::default()
            },
            FunctionSummary {
                entry: other,
                name: "fixture.dll!_ZN6Record7handlerEv".into(),
                blocks: 1,
                ..FunctionSummary::default()
            },
        ],
        ..Index::default()
    };
    let mut bytes = Vec::new();
    snapshot.write(&mut bytes).unwrap();
    let index = CalleeIndex::read(Cursor::new(bytes), DIGEST, "x86", "win64").unwrap();
    let opts = PseudoOptions {
        max_inline_callees: 1,
        ..PseudoOptions::default()
    };
    let text = fixture.render(&opts, MemoryContract::Normal, Some(&Overlay), Some(&index));
    for fragment in [
        "fn named_entry()",
        "// function comment",
        "rcx=receiver",
        "rcx->callback /* +0x128:bv64",
        "[analyst note]",
        "global_slot /* 0x3090 */",
        "0x3000 /* readonly: \"immutable text\" */",
        "0x3008 /* .rdata: \"decoded string\" */",
        "Record::get(rdx",
        "@0x1040",
        "corroborated: 1 field targets",
        "Record::handler",
        "unknown effects",
        "@0x1050",
    ] {
        assert!(text.contains(fragment), "missing {fragment}: {text}");
    }
    let capped = fixture.render(
        &PseudoOptions {
            max_inline_callees: 0,
            ..opts
        },
        MemoryContract::Normal,
        None,
        Some(&index),
    );
    assert!(
        capped.contains("via modeled calls: 1 … (1 more)"),
        "{capped}"
    );
    let verbose = fixture.render(
        &PseudoOptions {
            verbose: true,
            max_inline_callees: 0,
            ..opts
        },
        MemoryContract::Normal,
        None,
        Some(&index),
    );
    assert!(
        verbose.contains("via modeled calls: 1: Record::get"),
        "{verbose}"
    );
}

#[test]
fn resident_unmodeled_callee_keeps_arguments_open() {
    let mut fixture = Fixture::new("fn @entry() -> () { entry: call 0:bv32, 0x2000:bv64, next\nnext: ret }");
    for body in ["trap_exit[unimplemented]", "trap[unimplemented]\nret"] {
        fixture.functions.insert(CALLEE, parse(&format!("fn @callee() -> () {{ entry: {body} }}")).unwrap());
        let text = fixture.show(false);
        assert!(text.contains("callee(?"), "{text}");
    }
}

#[test]
fn resident_indexed_call_states_linked_library_premise() {
    let external = address(0x4000);
    let functions: BTreeMap<_, _> = [
        (ENTRY, parse("fn @entry() -> () { entry: call 0:bv32, 0x2000:bv64, next\nnext: call 0:bv32, 0x4000:bv64, done\ndone: ret }").unwrap()),
        (CALLEE, parse("fn @callee() -> () { entry: ret }").unwrap()),
    ].into();
    let discovery = ir_analysis::discover::discover(&[ENTRY], &ABI, &[], Limits::default(), |entry| {
        Ok(functions.get(&entry).cloned().map(|body| arch_common::Lifted::new(body, Provenance::default(), 1)))
    }, None).unwrap();
    let fixture = Fixture { functions, provenance: BTreeMap::new(), discovery };
    let snapshot = Index {
        header: Header { sha1: DIGEST.into(), isa: "x86".into(), abi: "win64".into(), ..Header::default() },
        functions: vec![
            FunctionSummary { entry: CALLEE.into(), name: "indexed_callee".into(), inputs: vec![2], linked_library: true,
                ..FunctionSummary::default() },
            FunctionSummary { entry: external.into(), name: "external".into(), linked_library: true,
                ..FunctionSummary::default() },
        ],
        ..Index::default()
    };
    let index = CalleeIndex::from_snapshot(&snapshot, DIGEST, "x86", "win64").unwrap();
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("indexed_callee(rdx"), "{text}");
    let (listing, external) = text.split_once("indexed callee 0x4000").unwrap();
    assert!(listing.contains("linked-library premise:"), "{text}");
    assert!(external.contains("linked-library premise:"), "{text}");
}

#[test]
fn callback_and_vtable_spelling_keep_captured_loads_and_strict_dereferences() {
    let fixture = Fixture::new(
        "fn @dispatches() -> () {
entry:
    %receiver: bv64 = read_reg[1, bv64]
    %member: bv64 = add %receiver, 0x28:bv64
    %callback: bv64 = read_mem[bv64, be, align=8] %member
    %vptr: bv64 = add %receiver, 0x10:bv64
    %table: bv64 = read_mem[bv64, le, align=8] %vptr
    %slot: bv64 = add %table, 0x58:bv64
    %method: bv64 = read_mem[bv64, le, align=8] %slot
    call 0:bv32, %callback, next
next:
    call 0:bv32, %method, done
done:
    ret
}",
    )
    .pc(inst(0, 2), 0x1010)
    .pc(inst(0, 6), 0x1020)
    .pc(term(0), 0x1030)
    .pc(term(1), 0x1040);
    let pretty = fixture.show(false);
    assert!(
        pretty.contains("rcx->field_28 /* +0x28:bv64 (Retypd)"),
        "{pretty}"
    );
    assert!(pretty.contains("be align=8 */; // @0x1010"), "{pretty}");
    assert!(
        pretty.contains("rcx->field_28 /* +0x28; Retypd */(?; rcx, rdx)"),
        "{pretty}"
    );
    assert!(
        pretty.contains("%6(?; rcx, rdx); /* captured dispatch: %0->vtable_10->slot_58; vptr+0x10, slot+0x58; dispatch shape */"),
        "{pretty}"
    );
    assert!(
        pretty.find("@0x1020").unwrap() < pretty.find("@0x1030").unwrap(),
        "{pretty}"
    );
    let strict = fixture.show(true);
    assert_eq!(strict.matches("*(bv64*)(").count(), 3, "{strict}");
    assert_eq!(strict.matches("indirect(").count(), 2, "{strict}");
    assert!(
        !strict.contains("->field_") && !strict.contains("->vtable_"),
        "{strict}"
    );
}

#[test]
fn return_flags_observed_in_index_or_live_continuations_are_not_elided() {
    let mut fixture = Fixture::new(
        "fn @callee() -> () {
entry:
    write_reg[17, bv1] 1:bv1
    write_reg[18, bv1] 1:bv1
    write_reg[20, bv1] 1:bv1
    write_reg[21, bv1] 1:bv1
    ret
}",
    );
    let caller = "fn @caller() -> bv1 {
entry:
    call 0:bv32, 0x1000:bv64, next
next:
    %flag: bv1 = read_reg[20, bv1]
    ret %flag
}";
    let snapshot = Index {
        header: Header {
            sha1: DIGEST.into(),
            isa: "x86".into(),
            abi: "win64".into(),
            view: "canonical".into(),
            ..Header::default()
        },
        functions: vec![
            FunctionSummary {
                entry: ENTRY.into(),
                name: "callee".into(),
                blocks: 1,
                ops: 4,
                outputs: vec![21],
                ..FunctionSummary::default()
            },
            FunctionSummary {
                entry: CALLEE.into(),
                name: "caller".into(),
                blocks: 2,
                ops: 1,
                calls: vec![ir_index::CallEdge {
                    target: ENTRY.into(),
                    kind: ir_index::EdgeKind::Direct,
                    source: CALLEE.into(),
                    reads: Some(vec![17]),
                    location: None,
                    args: vec![],
                }],
                ..FunctionSummary::default()
            },
        ],
        ..Index::default()
    };
    let mut bytes = Vec::new();
    snapshot.write(&mut bytes).unwrap();
    let index = CalleeIndex::read(Cursor::new(bytes), DIGEST, "x86", "win64").unwrap();
    let text = fixture.render(
        &PseudoOptions::default(),
        MemoryContract::Normal,
        None,
        Some(&index),
    );
    for flag in ["cf", "sf"] {
        assert!(text.contains(&format!("{flag}:bv1 = ")), "{text}");
    }
    assert!(
        !text.contains("pf:bv1 = ") && !text.contains("zf:bv1 = "),
        "{text}"
    );
    assert!(
        text.contains("ABI-dead flags elided (assumes ABI-conforming callers)"),
        "{text}"
    );
    fixture.functions.insert(CALLEE, parse(caller).unwrap());
    let text = fixture.show(false);
    assert!(text.contains("zf:bv1 = "), "{text}");
}

#[test]
fn open_computed_call_keeps_observed_flag_in_potential_callees() {
    let mut fixture = Fixture::new(
        "fn @caller(%target: bv64) -> bv1 {
entry:
    call 0:bv32, %target, next
next:
    jump read
read:
    %carry: bv1 = read_reg[17, bv1]
    ret %carry
}",
    );
    for (entry, bit) in [(CALLEE, 0), (address(0x3000), 1)] {
        fixture.functions.insert(
            entry,
            parse(&format!(
                "fn @candidate() -> () {{
entry:
    write_reg[17, bv1] {bit}:bv1
    write_reg[20, bv1] 1:bv1
    ret
}}"
            ))
            .unwrap(),
        );
    }
    let text = fixture.show(false);
    for bit in [0, 1] {
        assert!(text.contains(&format!("cf:bv1 = 0x{bit}:bv1;")), "{text}");
    }
    assert!(!text.contains("zf:bv1 = "), "{text}");
}

#[test]
fn observed_flags_follow_tail_chains_and_open_tail_falls_back_to_all_entries() {
    let mut fixture = Fixture::new(
        "fn @caller() -> bv1 {
entry:
    call 0:bv32, 0x5000:bv64, next
next:
    %carry: bv1 = read_reg[17, bv1]
    ret %carry
}",
    );
    for (entry, body) in [
        (
            0x5000,
            "fn @outer() -> () {\nentry:\nindirect_jump 0:bv32, 0x4000:bv64\n}",
        ),
        (
            0x2000,
            "fn @leaf() -> () {\nentry:\nwrite_reg[17, bv1] 1:bv1\nwrite_reg[20, bv1] 1:bv1\nret\n}",
        ),
        (
            0x3000,
            "fn @unrelated() -> () {\nentry:\nwrite_reg[17, bv1] 0:bv1\nret\n}",
        ),
    ] {
        fixture
            .functions
            .insert(address(entry), parse(body).unwrap());
    }
    for (load, open) in [
        ("%target: bv64 = const 0x2000", false),
        ("%target: bv64 = read_reg[1, bv64]", true),
    ] {
        fixture.functions.insert(
            address(0x4000),
            parse(&format!(
                "fn @inner() -> () {{
entry:
    {load}
    indirect_jump 0:bv32, %target
}}"
            ))
            .unwrap(),
        );
        let text = fixture.show(false);
        assert!(text.contains("cf:bv1 = 0x1:bv1;"), "{text}");
        assert_eq!(text.contains("cf:bv1 = 0x0:bv1;"), open, "{text}");
        assert!(!text.contains("zf:bv1 = "), "{text}");
    }
}

#[test]
fn returned_call_flags_follow_observers_through_ordinary_continuations() {
    let mut fixture = Fixture::new(
        "fn @observer() -> bv1 {
entry:
    call 0:bv32, 0x3000:bv64, next
next:
    %carry: bv1 = read_reg[17, bv1]
    ret %carry
}",
    );
    fixture.functions.insert(CALLEE, parse(
        "fn @leaf() -> () {\nentry:\nwrite_reg[17, bv1] 1:bv1\nwrite_reg[20, bv1] 1:bv1\nret\n}",
    ).unwrap());
    for (setup, target, overwrite) in [
        ("", "0x2000:bv64", ""),
        ("%target: bv64 = read_reg[1, bv64]", "%target", ""),
        ("", "0x2000:bv64", "write_reg[17, bv1] 0:bv1"),
        ("%target: bv64 = read_reg[1, bv64]", "%target", "write_reg[17, bv1] 0:bv1"),
    ] {
        fixture.functions.insert(address(0x3000), parse(&format!(
            "fn @wrapper() -> () {{
entry:
    {setup}
    call 0:bv32, {target}, next
next:
    jump done
done:
    {overwrite}
    ret
}}",
        )).unwrap());
        let text = fixture.show(false);
        assert_eq!(text.contains("cf:bv1 = 0x1:bv1;"), overwrite.is_empty(), "{text}");
        assert!(!text.contains("zf:bv1 = "), "{text}");
    }
}

#[test]
fn reachable_calls_read_continuation_flags_before_an_overwrite() {
    let mut fixture = Fixture::new("fn @initial() -> () {\nentry:\nret\n}");
    fixture.functions.insert(CALLEE, parse(
        "fn @producer() -> () {\nentry:\nwrite_reg[17, bv1] 1:bv1\nret\n}",
    ).unwrap());
    fixture.functions.insert(address(0x3000), parse(
        "fn @consumer() -> bv1 {\nentry:\n%carry: bv1 = read_reg[17, bv1]\nret %carry\n}",
    ).unwrap());
    for (setup, target, overwrite) in [
        ("", "0x3000:bv64", ""),
        ("%target: bv64 = read_reg[1, bv64]", "%target", ""),
        ("", "0x3000:bv64", "write_reg[17, bv1] 0:bv1"),
        ("%target: bv64 = read_reg[1, bv64]", "%target", "write_reg[17, bv1] 0:bv1"),
    ] {
        fixture.functions.insert(ENTRY, parse(&format!(
            "fn @chain() -> () {{
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    {overwrite}
    jump use_flag
use_flag:
    {setup}
    call 0:bv32, {target}, done
done:
    ret
}}",
        )).unwrap());
        let text = fixture.show(false);
        assert_eq!(text.contains("cf:bv1 = 0x1:bv1;"), overwrite.is_empty(), "{text}");
    }
}

#[test]
fn linked_tail_calls_forward_caller_flag_observations() {
    let mut fixture = Fixture::new(
        "fn @observer() -> bv1 {
entry:
    call 0:bv32, 0x4000:bv64, next
next:
    %zero: bv1 = read_reg[20, bv1]
    ret %zero
}",
    );
    fixture.functions.insert(address(0x4000), parse(
        "fn @outer() -> () {\nentry:\nindirect_jump 0:bv32, 0x3000:bv64\n}",
    ).unwrap());
    fixture.functions.insert(address(0x3000), parse(
        "fn @linked_tail() -> () {\nentry:\ncall 0:bv32, 0x2000:bv64, resume\nresume:\nret\n}",
    ).unwrap());
    let bundle: Arc<[SourceInst]> = Arc::from([SourceInst {
        address: address(0x3000),
        bytes: Box::from([0xeb, 0]),
    }]);
    fixture.provenance.insert(address(0x3000), BTreeMap::from([(term(0), bundle.clone()), (term(1), bundle)]));
    fixture.functions.insert(CALLEE, parse(
        "fn @leaf() -> () {\nentry:\nwrite_reg[17, bv1] 1:bv1\nwrite_reg[20, bv1] 0:bv1\nret\n}",
    ).unwrap());
    let text = fixture.show(false);
    assert!(text.contains("zf:bv1 = 0x0:bv1;"), "{text}");
    assert!(!text.contains("cf:bv1 = "), "{text}");
}

#[test]
fn mxcsr_guard_uses_capture_after_register_write_or_unknown_call() {
    for change in [
        "write_reg[23, bv32] 0x1f80:bv32",
        "call 0:bv32, 0x2000:bv64, check\ncheck:",
    ] {
        let fixture = Fixture::new(&format!(
            "fn @mxcsr_guard() -> () {{
entry:
    %state: bv32 = read_reg[23, bv32]
    {change}
    %controls: bv32 = and %state, 0xffff9fc0:bv32
    %ok: bv1 = eq %controls, 0x1f80:bv32
    br_if %ok, done, bad
bad:
    trap_exit[fp_control_state]
done:
    ret
}}"
        ));
        let text = fixture.show(false);
        assert!(
            text.contains("require_default_mxcsr(%0); // fp_control_state (exits)"),
            "{text}"
        );
    }
}

#[test]
fn dispatch_inlines_only_without_intervening_clobbers() {
    for (setup, capture, shape) in [
        ("", 2, "field_28"),
        (
            "%slot: bv64 = add %target, 0x58:bv64\n%target2: bv64 = read_mem[bv64, le, align=8] %slot",
            4,
            "vtable_28->slot_58",
        ),
    ] {
        let target = if setup.is_empty() {
            "%target"
        } else {
            "%target2"
        };
        for change in [
            "",
            "write_mem[bv64, le, align=8] %addr, 0:bv64",
            "device_write[3, bv64] 0:bv64",
            "barrier[fence]",
            "write_reg[1, bv64] 0:bv64",
        ] {
            let fixture = Fixture::new(&format!(
                "fn @dispatch() -> () {{
entry:
    %base: bv64 = read_reg[1, bv64]
    %addr: bv64 = add %base, 0x28:bv64
    %target: bv64 = read_mem[bv64, le, align=8] %addr
    {setup}
    {change}
    call 0:bv32, {target}, done
done:
    ret
}}"
            ));
            let text = fixture.render(
                &PseudoOptions::default(),
                MemoryContract::Normal,
                Some(&Overlay),
                None,
            );
            if change.is_empty() {
                assert!(
                    text.lines()
                        .any(|line| line.trim_start().starts_with(&format!("rcx->{shape} /*"))),
                    "{text}"
                );
            } else {
                assert!(
                    text.lines().any(
                        |line| line.trim_start().starts_with(&format!("%{capture}("))
                            && line.contains(&format!("captured dispatch: %0->{shape}"))
                    ),
                    "{text}"
                );
            }
        }
    }
}

#[test]
fn object_fields_use_captured_base_after_write_or_unknown_call() {
    for change in [
        "write_reg[1, bv64] 0:bv64",
        "call 0:bv32, 0x2000:bv64, next\nnext:",
    ] {
        let text = Fixture::new(&format!(
            "fn @field() -> bv32 {{
entry:
    %base: bv64 = read_reg[1, bv64]
    {change}
    %addr: bv64 = add %base, 0x128:bv64
    %value: bv32 = read_mem[bv32, le, align=1] %addr
    ret %value
}}"
        ))
        .render(
            &PseudoOptions::default(),
            MemoryContract::Normal,
            Some(&Overlay),
            None,
        );
        assert!(
            text.contains("= %0->callback /* +0x128:bv32 (overlay)"),
            "{text}"
        );
        assert!(!text.contains("rcx->callback"), "{text}");
    }
}
