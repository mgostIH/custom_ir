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
    results: &[RegId(0)],
    fp_args: &[],
    fp_results: &[],
    callee_saved: &[RegId(3)],
    arg_banks: ArgBankLayout::PositionalPaired,
};
fn reg_name(reg: RegId) -> Option<&'static str> {
    match reg.0 {
        3 => Some("rbx"),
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
        24 => Some("xmm0"),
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

    fn pc(self, site: Site, pc: u64) -> Self {
        self.source(site, pc, &[])
    }

    fn source(mut self, site: Site, pc: u64, bytes: &[u8]) -> Self {
        self.provenance.entry(ENTRY).or_default().insert(
            site,
            Arc::from([SourceInst {
                address: address(pc),
                bytes: bytes.into(),
            }]),
        );
        self
    }

    fn discover(&self) -> Self {
        let discovery = ir_analysis::discover::discover(&[ENTRY], &ABI, &[], Limits::default(), |entry| {
            Ok(self.functions.get(&entry).cloned().map(|body| {
                let provenance = self.provenance.get(&entry).cloned().unwrap_or_default();
                arch_common::Lifted::new(body, provenance, 1)
            }))
        }, None).unwrap();
        Self { functions: discovery.functions.clone(), provenance: discovery.provenance.clone(), discovery }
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
        self.render_abi(opts, memory, overlay, index, (frame, &ABI))
    }

    fn render_abi(
        &self,
        opts: &PseudoOptions,
        memory: MemoryContract,
        overlay: Option<&dyn PresentationOverlay>,
        index: Option<&CalleeIndex>,
        (frame, abi): (FrameContract, &Abi<'_>),
    ) -> String {
        let analysis = ir_analysis::analyze_with_options(
            &self.functions,
            abi,
            100_000,
            &self.provenance,
            frame,
        )
        .unwrap();
        render_pseudo_to_string(
            &Input {
                module: "fixture",
                isa: "x86",
                abi_name: abi.name,
                abi,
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
    .source(inst(3, 5), 0x1030, &[0x85, 0xc0]);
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
    assert!(!pretty.contains("read_input[0, bv16]()") && !pretty.contains("extract<4"), "{pretty}");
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
    write_reg[17, bv1] 1:bv1
    trap[2]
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
            && flat.contains("require_aligned(") && flat.contains(", 16); // trap[2] (exits)"),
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
    assert!(other_profile.contains("trap[fp_control_state] (exits)") || other_profile.contains("trap_exit[fp_control_state]"));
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
fn receiver_hint_survives_preserving_calls_but_not_overwritten_copies() {
    let fixture = Fixture::new("fn @alias() -> () {
entry:
    %receiver: bv64 = read_reg[1, bv64]
    write_reg[3, bv64] %receiver
    call 0:bv32, 0x2000:bv64, next
next:
    %saved: bv64 = read_reg[3, bv64]
    %slot: bv64 = add %saved, 0x128:bv64
    write_mem[bv64, le, align=1] %slot, 42:bv64
    %other: bv64 = read_reg[2, bv64]
    write_reg[3, bv64] %other
    %changed: bv64 = read_reg[3, bv64]
    %changed_slot: bv64 = add %changed, 0x128:bv64
    write_mem[bv64, le, align=1] %changed_slot, 24:bv64
    ret
}");
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, Some(&Overlay), None);
    assert_eq!(text.matches("receiver->callback").count(), 1, "{text}");
    assert!(text.contains("= 0x2a:bv64") && text.contains("= 0x18:bv64"), "{text}");
}

#[test]
fn machine_return_uses_abi_result_and_hides_only_proved_private_spill() {
    let fixture = Fixture::new("fn @spill(%value: bv64, %dest: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %slot, %saved
    write_reg[4, bv64] %slot
    write_reg[3, bv64] %value
    write_mem[bv64, le, align=1] %dest, %value
    %restored: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %restored
    %addr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    write_reg[0, bv64] %value
    indirect_jump 0:bv32, %addr
}").pc(term(0), 0x1010);
    let text = fixture.show(false);
    assert!(text.contains("return %0; // @0x1010") && text.contains("*(bv64*)(%1) = %0"), "{text}");
    assert_eq!(text.matches("*(bv64*)(").count(), 1, "{text}");
    let strict = fixture.show(true);
    assert!(strict.contains("jump_indirect") && strict.matches("*(bv64*)(").count() == 4, "{strict}");
}

#[test]
fn private_spill_restore_stays_when_its_register_is_read_before_return() {
    let text = Fixture::new("fn @observed_restore(%value: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %slot, %saved
    write_reg[4, bv64] %slot
    write_reg[3, bv64] %value
    %restored: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %restored
    %observed: bv64 = read_reg[3, bv64]
    write_reg[0, bv64] %observed
    %addr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %addr
}").show(false);
    assert_eq!(text.matches("*(bv64*)(").count(), 2, "{text}");
    assert_eq!(text.matches("rbx:bv64 = ").count(), 2, "{text}");
    assert!(text.contains("return ") && !text.contains("jump_indirect"), "{text}");
}

#[test]
fn copied_return_target_load_stays_visible_without_proved_alignment() {
    for (offset, hidden) in [(9, false), (16, true)] {
        let text = Fixture::new(&format!("fn @copied_return() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %addr: bv64 = read_mem[bv64, le, align=1] %sp
    %slot: bv64 = sub %sp, {offset}:bv64
    write_mem[bv64, le, align=1] %slot, %addr
    %copy: bv64 = read_mem[bv64, le, align=8] %slot
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %copy
}}")).show(false);
        assert!(text.contains("return;") && !text.contains("jump_indirect"), "{text}");
        assert_eq!(text.contains("le align=8"), !hidden, "{text}");
    }
}

#[test]
fn hoisted_guard_trap_can_observe_private_spill_bytes() {
    for trap in ["trap[2]\n    trap_exit[2]", "trap_exit[2]"] {
        let text = Fixture::new(&format!("fn @guarded_spill(%bad: bv1, %value: bv64) -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %slot, %saved
    write_reg[4, bv64] %slot
    write_reg[3, bv64] %value
    br_if %bad, fault, done
fault:
    {trap}
done:
    %restored: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %restored
    %addr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %addr
}}")).show(false);
        let (before, after) = text.split_once("require(").unwrap();
        assert!(before.contains("*(bv64*)("), "{text}");
        assert!(after.contains("return;"), "{text}");
    }
}

#[test]
fn implicit_fp_trap_can_observe_private_spill_bytes() {
    for (mode, observes_spill) in [(0, false), (7, true)] {
        let text = Fixture::new(&format!("fn @fp_spill(%input: bv32, %value: bv64) -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %slot, %saved
    write_reg[4, bv64] %slot
    write_reg[3, bv64] %value
    %answer: bv32, %flags: bv5 = fsqrt[f32, ieee] %input, {mode}:bv3
    write_reg[0, bv32] %answer
    %restored: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %restored
    %addr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %addr
}}")).show(false);
        let (before_fp, _) = text.split_once("fsqrt[").unwrap();
        assert_eq!(before_fp.contains("*(bv64*)("), observes_spill, "{text}");
    }
}

#[test]
fn nested_host_observers_keep_the_callers_saved_rbx() {
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %slot: bv64 = add %sp, 16:bv64
    %saved: bv64 = read_reg[3, bv64]
    write_mem[bv64, le, align=1] %slot, %saved
    %call_sp: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %call_sp
    call 0:bv32, 0x2000:bv64, done
done:
    %restore: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %restore
    %ret: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %ret
}").pc(inst(0, 3), 0x1008);
    fixture.functions.insert(CALLEE, parse("fn @relay() -> () {
        entry: indirect_jump 0:bv32, 0x2100:bv64
    }").unwrap());
    for (event, observes) in [("", false), ("barrier[fence]", true),
        ("%v: bv32, %flags: bv5 = fsqrt[f32, ieee] 0:bv32, 7:bv3", true)]
    {
        fixture.functions.insert(address(0x2100), parse(&format!("fn @leaf() -> () {{
            entry: {event}\n ret
        }}")).unwrap());
        let text = fixture.show(false);
        assert_eq!(text.lines().any(|line| line.contains("*(bv64*)(") && line.contains("@0x1008")), observes, "{text}");
    }
}

const COMPUTED_SPILL: &str = "fn @caller() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %slot: bv64 = add %sp, 16:bv64
    %saved: bv64 = read_reg[3, bv64]
    write_mem[bv64, le, align=1] %slot, %saved
    %call_sp: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %call_sp
    %selector: bv64 = read_reg[1, bv64]
    %choice: bv1 = extract[0, bv1] %selector
    %target: bv64 = select %choice, 0x2000:bv64, 0x2100:bv64
    call 0:bv32, %target, done
done:
    %restore: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %restore
    %ret: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %ret
}";

#[test]
fn computed_call_to_resident_host_observer_keeps_saved_rbx() {
    let mut fixture = Fixture::new(COMPUTED_SPILL).pc(inst(0, 3), 0x1008).pc(term(0), 0x1010);
    fixture.functions.insert(CALLEE, parse("fn @plain() -> () { entry: ret }").unwrap());
    for (event, observes) in [("", false), ("barrier[fence]", true)] {
        fixture.functions.insert(address(0x2100), parse(&format!("fn @leaf() -> () {{
            entry: {event}\n ret
        }}")).unwrap());
        let text = fixture.discover().show(false);
        assert_eq!(text.lines().any(|line| line.contains("*(bv64*)(") && line.contains("@0x1008")), observes, "{text}");
    }
}

fn remapped_computed_spill(source: &str, call_pc: Option<u64>, event: &str) -> Fixture {
    let source = source.replace("entry:", "entry:\n    call 0:bv32, 0x2200:bv64, dispatch\ndispatch:");
    let mut fixture = Fixture::new(&source).pc(inst(1, 3), 0x1008);
    if let Some(pc) = call_pc { fixture = fixture.pc(term(1), pc); }
    for (pc, event) in [(0x2000, ""), (0x2100, event), (0x2200, "")] {
        fixture.functions.insert(address(pc), parse(&format!("fn @leaf() -> () {{ entry: {event}\n ret }}")).unwrap());
    }
    let mut live = fixture.discover();
    let caller = live.functions.get_mut(&ENTRY).unwrap();
    let Term::Call { continuation, .. } = &caller.blocks[0].term else { panic!("missing preceding call") };
    // Model substitution of the first call by a no-op summary, then fuse its continuation.
    caller.blocks[0].term = Term::Jump(continuation.clone());
    let image = ir_passes::ReadOnlyImage::new(&[]).unwrap();
    let view = ir_passes::canonicalize_with_sources(caller, &live.provenance[&ENTRY], &image).unwrap();
    assert_eq!(view.terminators[0], BlockId(1));
    let pc = view.provenance.get(&term(0)).and_then(|b| b.first()).map(|inst| inst.address);
    assert_eq!(pc, call_pc.map(address));
    live.provenance.insert(ENTRY, view.provenance);
    live
}

#[test]
fn remapped_computed_call_keeps_saved_rbx_in_the_canonical_view() {
    let text = remapped_computed_spill(COMPUTED_SPILL, Some(0x1010), "barrier[fence]").show(false);
    assert!(text.lines().any(|line| line.contains("*(bv64*)(") && line.contains("@0x1008")), "{text}");
}

#[test]
fn remapped_unsourced_discovery_call_keeps_saved_rbx() {
    for (event, observes) in [("", false), ("barrier[fence]", true)] {
        let text = remapped_computed_spill(COMPUTED_SPILL, None, event).show(false);
        assert_eq!(text.lines().any(|line| line.contains("*(bv64*)(") && line.contains("@0x1008")), observes, "{text}");
    }
}

#[test]
fn remapped_unsourced_snapshot_call_keeps_saved_rbx() {
    let source = COMPUTED_SPILL.replace("select %choice, 0x2000:bv64, 0x2100:bv64", "read_reg[2, bv64]");
    let live = remapped_computed_spill(&source, None, "");
    let leaf = address(0x2300);
    for barrier in [false, true] {
        let index = observer_index(vec![
            FunctionSummary { entry: ENTRY.into(), indirect_sites: Some(vec![IndirectRecord {
                block: Some(1), source: None, kind: SiteKind::ComputedCall, origin: SiteOrigin::Param,
                completeness: Completeness::Corroborated, location: None, targets: vec![leaf.into()],
                reason: None, evidence: IndirectEvidence::default(),
            }]), ..Default::default() },
            FunctionSummary { entry: leaf.into(), effects: ir_index::EffectFlags {
                barrier, ..Default::default()
            }, ..Default::default() },
        ]);
        let text = live.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.lines().any(|line| line.contains("*(bv64*)(") && line.contains("@0x1008")), barrier, "{text}");
    }
}

#[test]
fn unsourced_computed_call_keeps_carry_for_edge_only_indexed_observer() {
    let fixture = Fixture::new("fn @caller(%target: bv64) -> () {
        entry:
            write_reg[17, bv1] 1:bv1
            call 0:bv32, %target, next
        next: ret
    }");
    for barrier in [false, true] {
        let index = observer_index(vec![
            FunctionSummary { entry: ENTRY.into(), calls: vec![ir_index::CallEdge {
                target: CALLEE.into(), kind: ir_index::EdgeKind::StaticCall, source: address(0x1080).into(),
                reads: None, location: None, args: vec![],
            }], ..Default::default() },
            FunctionSummary { entry: CALLEE.into(), effects: ir_index::EffectFlags {
                barrier, ..Default::default()
            }, ..Default::default() },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("cf:bv1 = 0x1:bv1;"), barrier, "{text}");
    }
}

#[test]
fn snapshot_only_host_observer_keeps_carry_before_call() {
    let fixture = Fixture::new("fn @caller() -> () {
        entry:
            write_reg[17, bv1] 1:bv1
            call 0:bv32, 0x2000:bv64, next
        next: ret
    }");
    for barrier in [false, true] {
        let snapshot = Index {
            header: Header { sha1: DIGEST.into(), isa: "x86".into(), abi: "win64".into(), ..Default::default() },
            functions: vec![FunctionSummary { entry: CALLEE.into(), name: "indexed_target".into(),
                effects: ir_index::EffectFlags { barrier, ..Default::default() }, ..Default::default() }],
            ..Default::default()
        };
        let index = CalleeIndex::from_snapshot(&snapshot, DIGEST, "x86", "win64").unwrap();
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("cf:bv1 = 0x1:bv1;"), barrier, "{text}");
    }
}

#[test]
fn computed_call_to_snapshot_only_host_observer_keeps_carry() {
    let source = address(0x1010);
    let fixture = Fixture::new("fn @caller(%target: bv64) -> () {
        entry:
            write_reg[17, bv1] 1:bv1
            call 0:bv32, %target, next
        next: ret
    }").pc(term(0), source.pc);
    let observer = address(0x2100);
    for (records, edges) in [(true, false), (false, true), (true, true)] {
        for barrier in [false, true] {
            let targets = if edges { vec![CALLEE.into()] } else { vec![CALLEE.into(), observer.into()] };
            let snapshot = Index {
                header: Header { sha1: DIGEST.into(), isa: "x86".into(), abi: "win64".into(), ..Default::default() },
                functions: vec![
                    FunctionSummary {
                        entry: ENTRY.into(),
                        indirect_sites: records.then(|| vec![IndirectRecord {
                            block: Some(0), source: Some(source.into()), kind: SiteKind::ComputedCall,
                            origin: SiteOrigin::Table, completeness: Completeness::Corroborated,
                            location: None, targets, reason: None, evidence: IndirectEvidence::default(),
                        }]),
                        calls: if edges { vec![ir_index::CallEdge {
                            target: observer.into(), kind: ir_index::EdgeKind::StaticCall, source: source.into(),
                            reads: None, location: None, args: vec![],
                        }] } else { vec![] },
                        ..Default::default()
                    },
                    FunctionSummary { entry: CALLEE.into(), ..Default::default() },
                    FunctionSummary { entry: observer.into(),
                        effects: ir_index::EffectFlags { barrier, ..Default::default() }, ..Default::default() },
                ],
                ..Default::default()
            };
            let index = CalleeIndex::from_snapshot(&snapshot, DIGEST, "x86", "win64").unwrap();
            let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
            assert_eq!(text.contains("cf:bv1 = 0x1:bv1;"), barrier, "{text}");
        }
    }
}

fn observer_index(functions: Vec<FunctionSummary>) -> CalleeIndex {
    let snapshot = Index {
        header: Header { sha1: DIGEST.into(), isa: "x86".into(), abi: "win64".into(), ..Default::default() },
        functions,
        ..Default::default()
    };
    CalleeIndex::from_snapshot(&snapshot, DIGEST, "x86", "win64").unwrap()
}

fn observer_site(source: u64, kind: SiteKind, targets: &[Address]) -> IndirectRecord {
    IndirectRecord {
        block: Some(0), source: Some(address(source).into()), kind, origin: SiteOrigin::Table,
        completeness: Completeness::Corroborated, location: None,
        targets: targets.iter().copied().map(Pc::from).collect(), reason: None,
        evidence: IndirectEvidence::default(),
    }
}

#[test]
fn snapshot_only_trap_preserves_caller_spill_and_carry_only_without_abi_elisions() {
    let fixture = indexed_spill_caller();
    let index = observer_index(vec![FunctionSummary {
        entry: CALLEE.into(),
        effects: ir_index::EffectFlags { trap: true, ..Default::default() },
        ..Default::default()
    }]);
    for (frame, strict, keep) in [
        (FrameContract::AbiPrivateLocals, false, false),
        (FrameContract::StrictFlatMemory, false, true),
        (FrameContract::AbiPrivateLocals, true, true),
    ] {
        let text = fixture.render_frame(
            &PseudoOptions { strict, ..PseudoOptions::default() },
            MemoryContract::Normal, None, Some(&index), frame,
        );
        assert_eq!(text.lines().any(|line| line.contains("*(bv64*)(") && line.contains("@0x1008")), keep, "{text}");
        let carry = if strict { "write_reg[cf, bv1] 1:bv1;" } else { "cf:bv1 = 0x1:bv1;" };
        assert_eq!(text.contains(carry), keep, "{text}");
    }
}

fn indexed_spill_caller() -> Fixture {
    Fixture::new("fn @caller() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %slot: bv64 = add %sp, 16:bv64
    %saved: bv64 = read_reg[3, bv64]
    write_mem[bv64, le, align=1] %slot, %saved
    %call_sp: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %call_sp
    write_reg[17, bv1] 1:bv1
    call 0:bv32, 0x2000:bv64, done
done:
    %restore: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %restore
    %ret: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %ret
}").pc(inst(0, 3), 0x1008)
}

#[test]
fn snapshot_only_relay_cycle_keeps_saved_rbx_and_carry_when_it_reaches_a_barrier() {
    let fixture = indexed_spill_caller();
    let relay = address(0x2100);
    let leaf = address(0x2200);
    for barrier in [false, true] {
        let index = observer_index(vec![
            FunctionSummary { entry: CALLEE.into(), calls: vec![ir_index::CallEdge {
                target: relay.into(), kind: ir_index::EdgeKind::Direct, source: CALLEE.into(),
                reads: None, location: None, args: vec![],
            }], ..Default::default() },
            FunctionSummary { entry: relay.into(), indirect_sites: Some(vec![
                observer_site(relay.pc, SiteKind::ComputedCall, &[CALLEE, leaf]),
            ]), ..Default::default() },
            FunctionSummary { entry: leaf.into(),
                effects: ir_index::EffectFlags { barrier, ..Default::default() }, ..Default::default() },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.lines().any(|line| line.contains("*(bv64*)(") && line.contains("@0x1008")), barrier, "{text}");
        assert_eq!(text.contains("cf:bv1 = 0x1:bv1;"), barrier, "{text}");
    }
}

#[test]
fn immediate_call_to_indexed_trampoline_keeps_carry() {
    let source = 0x1010;
    let fixture = Fixture::new("fn @caller() -> () {
        entry:
            write_reg[17, bv1] 1:bv1
            call 0:bv32, 0x2000:bv64, next
        next: ret
    }").pc(term(0), source);
    let leaf = address(0x2100);
    for (kind, observes) in [(SiteKind::ComputedCall, false), (SiteKind::TrampolineCall, true)] {
        let index = observer_index(vec![
            FunctionSummary { entry: ENTRY.into(), indirect_sites: Some(vec![
                observer_site(source, kind, &[leaf]),
            ]), ..Default::default() },
            FunctionSummary { entry: leaf.into(), effects: ir_index::EffectFlags {
                barrier: true, ..Default::default()
            }, ..Default::default() },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("cf:bv1 = 0x1:bv1;"), observes, "{text}");
    }
}

#[test]
fn immediate_call_to_edge_only_indexed_trampoline_keeps_carry() {
    use ir_index::EdgeKind::{IndirectField, StaticCall};

    let source = address(0x1010);
    let fixture = Fixture::new("fn @caller() -> () {
        entry:
            write_reg[17, bv1] 1:bv1
            call 0:bv32, 0x2000:bv64, next
        next: ret
    }").pc(term(0), source.pc);
    let leaf = address(0x2100);
    for (kind, has_inventory, observes) in [(StaticCall, false, false), (IndirectField, true, false), (IndirectField, false, true)] {
        let index = observer_index(vec![
            FunctionSummary {
                entry: ENTRY.into(), indirect_sites: has_inventory.then(Vec::new),
                calls: vec![ir_index::CallEdge {
                    target: leaf.into(), kind, source: source.into(), reads: None, location: None, args: vec![],
                }],
                ..Default::default()
            },
            FunctionSummary { entry: leaf.into(), effects: ir_index::EffectFlags {
                barrier: true, ..Default::default()
            }, ..Default::default() },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("cf:bv1 = 0x1:bv1;"), observes, "{text}");
    }
}

#[test]
fn first_pc_of_an_indirect_call_bundle_matches_indexed_host_observer() {
    let mut fixture = Fixture::new("fn @caller(%target: bv64) -> () {
        entry:
            write_reg[17, bv1] 1:bv1
            call 0:bv32, %target, next
        next: ret
    }");
    fixture.provenance.entry(ENTRY).or_default().insert(term(0), [0x1010, 0x1014].map(|pc| SourceInst {
        address: address(pc), bytes: Box::new([]),
    }).into());
    for (pc, observes) in [(0x1008, false), (0x1010, true), (0x1014, true)] {
        let index = observer_index(vec![
            FunctionSummary { entry: ENTRY.into(), indirect_sites: Some(vec![
                observer_site(pc, SiteKind::ComputedCall, &[CALLEE]),
            ]), ..Default::default() },
            FunctionSummary { entry: CALLEE.into(), effects: ir_index::EffectFlags {
                barrier: true, ..Default::default()
            }, ..Default::default() },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("cf:bv1 = 0x1:bv1;"), observes, "{text}");
    }
}

#[test]
fn trap_arm_with_memory_or_io_is_not_rewritten_as_a_guard() {
    let fixture = Fixture::new("fn @fault(%bad: bv1, %ptr: bv64) -> () {
entry:
    br_if %bad, fault, done
fault:
    write_mem[bv8, le, align=1] %ptr, 7:bv8
    trap[2]
    trap_exit[2]
done:
    ret
}");
    let text = fixture.show(false);
    assert!(text.contains("*(bv8*)(%1) = 0x7:bv8") && text.contains("trap_exit[2]"), "{text}");
    assert!(!text.contains("require("), "{text}");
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
        "receiver->callback /* +0x128:bv64",
        "[analyst note]",
        "global_slot /* 0x3090 */",
        "0x3000 /* readonly: \"immutable text\" */",
        "0x3008 /* .rdata: \"decoded string\" */",
        "Record::get(rdx",
        "@0x1040",
        "corroborated: 1 field targets",
        "--verbose for list",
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
        !capped.contains("via modeled calls:") && !capped.contains("Record::handler"),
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
        verbose.contains("via modeled calls: 1: Record::get") && verbose.contains("Record::handler"),
        "{verbose}"
    );
}

#[test]
fn compact_unresolved_call_states_its_corroborating_premise() {
    let fixture = Fixture::new("fn @dispatch(%target: bv64) -> () {
entry:
    call 0:bv32, %target, done
done:
    ret
}").pc(term(0), ENTRY.pc);
    for (conditions, premise) in [
        (ir_index::CodePtrConditions { linked_library: true, ..Default::default() }, "linked-library"),
        (ir_index::CodePtrConditions { declared_body: true, ..Default::default() }, "declared-contract"),
    ] {
        let snapshot = Index {
            header: Header { sha1: DIGEST.into(), isa: "x86".into(), abi: "win64".into(), ..Default::default() },
            functions: vec![FunctionSummary {
                entry: ENTRY.into(),
                indirect_sites: Some(vec![IndirectRecord {
                    block: Some(0),
                    source: Some(ENTRY.into()),
                    kind: SiteKind::ComputedCall,
                    origin: SiteOrigin::Table,
                    completeness: Completeness::Corroborated,
                    location: Some(0x3090),
                    targets: vec![CALLEE.into()],
                    reason: conditions.linked_library.then(|| "linked_readonly_dispatch_slot".into()),
                    evidence: IndirectEvidence {
                        conditions,
                        slot: conditions.linked_library.then_some(ir_index::DispatchSlot { offset: 0, vptr: Some(0) }),
                        linked_table: conditions.linked_library.then_some(0x3090),
                        ..Default::default()
                    },
                }]),
                ..Default::default()
            }],
            ..Default::default()
        };
        let index = CalleeIndex::from_snapshot(&snapshot, DIGEST, "x86", "win64").unwrap();
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert!(text.lines().any(|line| line.contains("indirect(")
            && line.contains("corroborated: 1 table targets") && line.contains(premise)), "{text}");
    }
}

#[test]
fn compact_direct_indexed_call_states_its_argument_premises() {
    let mut fixture = Fixture::new("fn @entry() -> () { entry: call 0:bv32, 0x2000:bv64, next\nnext: ret }");
    fixture.discovery = ir_analysis::discover::discover(&[ENTRY], &ABI, &[], Limits::default(), |entry| {
        Ok(fixture.functions.get(&entry).cloned().map(|body| arch_common::Lifted::new(body, Provenance::default(), 1)))
    }, None).unwrap();
    for (declared, premise) in [(true, "declared-contract"), (false, "proved-receipt")] {
        let snapshot = Index {
            header: Header { sha1: DIGEST.into(), isa: "x86".into(), abi: "win64".into(), ..Default::default() },
            functions: vec![FunctionSummary {
                entry: CALLEE.into(),
                name: "indexed_target".into(),
                inputs: vec![2],
                declared,
                declared_here: declared,
                proved_receipt: !declared,
                proved_receipt_here: !declared,
                linked_library: true,
                ..Default::default()
            }],
            ..Default::default()
        };
        let index = CalleeIndex::from_snapshot(&snapshot, DIGEST, "x86", "win64").unwrap();
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert!(text.lines().any(|line| line.contains("indexed_target(rdx);")
            && line.contains("snapshot arguments: index ABI/memory")
            && line.contains(premise) && line.contains("linked-library")), "{text}");
    }
}

#[test]
fn resident_unmodeled_callee_keeps_arguments_open() {
    let mut fixture = Fixture::new("fn @entry() -> () { entry: call 0:bv32, 0x2000:bv64, next\nnext: ret }");
    for body in ["trap_exit[unimplemented]", "trap[unimplemented]\nret"] {
        fixture.functions.insert(CALLEE, parse(&format!("fn @callee() -> () {{ entry: {body} }}")).unwrap());
        let text = fixture.show(false);
        assert!(text.contains("callee(); /* open call: arity unproved */"), "{text}");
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
    assert!(text.contains("indexed_callee();"), "{text}");
    assert!(text.contains("linked-library premise:") && !text.contains("indexed callee 0x4000"), "{text}");
    let verbose = fixture.render(&PseudoOptions { verbose: true, ..Default::default() }, MemoryContract::Normal, None, Some(&index));
    let (listing, external) = verbose.split_once("indexed callee 0x4000").unwrap();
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
        pretty.contains("rcx->field_28 /* +0x28; Retypd */(); /* open call: arity unproved */"),
        "{pretty}"
    );
    assert!(
        pretty.contains("%6(); /* open call: arity unproved */ /* captured dispatch: entry_rcx->vtable_10->slot_58; vptr+0x10, slot+0x58; dispatch shape */"),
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
fn return_flags_are_dead_under_abi_but_snapshot_reads_still_apply_without_it() {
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
    let text = fixture.render_frame(
        &PseudoOptions::default(),
        MemoryContract::Normal,
        None,
        Some(&index),
        FrameContract::StrictFlatMemory,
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
    assert!(!text.contains("zf:bv1 = ") && text.contains("read_reg<bv1>(zf)"), "{text}");
}

#[test]
fn abi_return_does_not_export_flags_to_host_events_in_the_caller() {
    let mut fixture = Fixture::new("fn @callee() -> () {
entry:
    write_reg[20, bv1] 1:bv1
    ret
}");
    for continuation in [
        "device_write[3, bv32] 1:bv32\n    ret",
        "barrier[fence]\n    ret",
        "trap[2]\n    ret",
        "trap_exit[unimplemented]",
        "ret",
    ] {
        fixture.functions.insert(CALLEE, parse(&format!("fn @caller() -> () {{
entry:
    call 0:bv32, 0x1000:bv64, next
next:
    {continuation}
}}")).unwrap());
        let text = fixture.show(false);
        assert!(!text.contains("zf:bv1 = 0x1:bv1;"), "{text}");
    }
}

#[test]
fn resident_callee_host_events_observe_incoming_flags() {
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    write_reg[17, bv1] 1:bv1
    call 0:bv32, 0x2000:bv64, next
next:
    ret
}");
    let barrier = "fn @barrier() -> () { entry: barrier[fence]\nret }";
    let wrapper = "fn @wrapper() -> () { entry: call 0:bv32, 0x3000:bv64, next\nnext: ret }";
    let leaf = address(0x3000);
    for (callee_body, leaf_body, observes_flags) in [
        (barrier, None, true),
        (wrapper, Some(barrier), true),
        (wrapper, Some("fn @recursive() -> () {
entry:
    barrier[fence]
    call 0:bv32, 0x2000:bv64, next
next:
    ret
}"), true),
        (wrapper, Some("fn @quiet() -> () { entry: ret }"), false),
    ] {
        fixture.functions.insert(CALLEE, parse(callee_body).unwrap());
        if let Some(body) = leaf_body {
            fixture.functions.insert(leaf, parse(body).unwrap());
        }
        let text = fixture.show(false);
        assert_eq!(text.contains("cf:bv1 = 0x1:bv1;"), observes_flags, "{text}");
    }
}

#[test]
fn open_calls_do_not_export_volatile_flag_writes_from_possible_callees() {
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
    assert!(!text.contains("cf:bv1 = ") && !text.contains("zf:bv1 = "), "{text}");
    assert!(text.contains("read_reg<bv1>(cf)"), "{text}");
}

#[test]
fn abi_volatile_return_flags_stay_dead_through_tail_chains() {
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
    for load in ["%target: bv64 = const 0x2000", "%target: bv64 = read_reg[1, bv64]"] {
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
        assert!(!text.contains("cf:bv1 = "), "{text}");
        assert!(!text.contains("zf:bv1 = "), "{text}");
    }
}

#[test]
fn ordinary_continuations_do_not_export_abi_volatile_return_flags() {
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
        assert!(!text.contains("cf:bv1 = 0x1:bv1;"), "{text}");
        assert!(!text.contains("zf:bv1 = "), "{text}");
    }
}

#[test]
fn later_calls_do_not_export_abi_volatile_return_flags() {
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
        assert!(!text.contains("cf:bv1 = 0x1:bv1;"), "{text}");
    }
}

#[test]
fn linked_tail_calls_do_not_export_abi_volatile_flags() {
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
    assert!(!text.contains("zf:bv1 = 0x0:bv1;"), "{text}");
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
                        .any(|line| line.trim_start().starts_with(&format!("receiver->{shape} /*"))),
                    "{text}"
                );
            } else {
                assert!(
                    text.lines().any(
                        |line| line.trim_start().starts_with(&format!("%{capture}("))
                            && line.contains(&format!("captured dispatch: receiver->{shape}"))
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
            text.contains("= receiver->callback /* +0x128:bv32 (overlay)"),
            "{text}"
        );
        assert!(!text.contains("rcx->callback"), "{text}");
    }
}

#[test]
fn open_call_prints_reaching_preparations_but_does_not_pass_them_through_an_open_call() {
    let fixture = Fixture::new("fn @caller(%target: bv64, %cond: bv1) -> bv16 {
entry:
    write_reg[1, bv64] 7:bv64
    br_if %cond, setup, invoke
setup:
    write_reg[2, bv64] 8:bv64
    jump invoke
invoke:
    %undef: bv16 = read_input[0, bv16]
    %af: bv1 = extract[4, bv1] %undef
    write_reg[19, bv1] %af
    call 0:bv32, %target, next
next:
    call 0:bv32, %target, done
done:
    %data: bv16 = read_input[0, bv16]
    ret %data
}");
    let text = fixture.source(inst(2, 0), 0x1010, &[0x85, 0xc0]).show(false);
    assert!(text.contains("(rcx); /* open call: arity unproved */"), "{text}");
    assert!(text.contains(")(); /* open call: arity unproved */"), "{text}");
    assert_eq!(text.matches("read_input[0, bv16]()").count(), 1, "{text}");
    assert!(!text.contains("af:bv1 = "), "{text}");
}

#[test]
fn open_win64_call_ignores_fp_setup_on_an_infeasible_path() {
    let abi = Abi { fp_args: &[RegId(24)], ..ABI };
    let text = Fixture::new("fn @caller(%target: bv64) -> () {
entry:
    br_if 0:bv1, unreachable_setup, invoke
unreachable_setup:
    write_reg[24, bv128] 0:bv128
    jump invoke
invoke:
    call 0:bv32, %target, done
done:
    ret
}").render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
    (FrameContract::AbiPrivateLocals, &abi));
    assert!(text.contains("indirect(0x0:bv32, %0)(); /* open call: arity unproved */"), "{text}");
}

#[test]
fn open_sysv_call_keeps_the_variadic_vector_count_in_al() {
    let abi = Abi { name: "sysv", arg_banks: ArgBankLayout::Independent, fp_args: &[RegId(24)], ..ABI };
    let text = Fixture::new("fn @caller(%target: bv64) -> () {
entry:
    write_reg[24, bv128] 0:bv128
    write_reg[0, bv64] 1:bv64
    call 0:bv32, %target, done
done:
    write_reg[0, bv64] 0:bv64
    ret
}").render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
    (FrameContract::AbiPrivateLocals, &abi));
    let (setup, call) = text.split_once("indirect(").unwrap();
    assert!(setup.contains("rax:bv64 = 0x1:bv64;") && call.contains("(xmm0 = "), "{text}");
}

#[test]
fn call_continuation_binds_the_pre_call_register_snapshot() {
    for (setup, capture) in [("", "%s"), ("%derived: bv64 = add %s, 1:bv64", "%derived")] {
        let text = Fixture::new(&format!("fn @caller(%target: bv64) -> bv64 {{
entry:
    %s: bv64 = read_reg[0, bv64]
    {setup}
    call 0:bv32, %target, done({capture}, {capture})
done(%v: bv64, %unused: bv64):
    ret %v
}}")).show(false);
        let (before, call) = text.split_once("indirect(").unwrap();
        assert!(before.contains("%1: bv64 = read_reg<bv64>(rax);"), "{text}");
        assert!(call.contains("goto bb1(") && call.contains("%1") && !call.contains("rax:bv64"), "{text}");
    }
}

#[test]
fn structured_arm_declares_its_bound_parameter() {
    let text = Fixture::new("fn @structured(%cond: bv1, %addr: bv64) -> () {
entry:
    br_if %cond, arm(42:bv64), done
arm(%v: bv64):
    write_mem[bv64, le, align=1] %addr, %v
    jump done
done:
    ret
}").show(false);
    assert!(text.contains("bind bb1(0x2a:bv64);") && text.contains("bb1(%2: bv64):")
        && text.contains(" = %2;"), "{text}");
}

#[test]
fn unused_data_inputs_stay_visible_after_pruning_block_parameters() {
    let text = Fixture::new("fn @data() -> () {
entry:
    %discard: bv16 = read_input[0, bv16]
    %unused: bv16 = read_input[0, bv16]
    jump done(%discard)
done(%unused_param: bv16):
    ret
}").show(false);
    assert_eq!(text.matches("read_input[0, bv16]()").count(), 2, "{text}");
    assert!(!text.contains("bb1("), "{text}");
}

#[test]
fn undefined_flags_require_every_extraction_to_end_in_a_dead_flag_write() {
    for (extra, edge, expected) in [
        ("", "done", false),
        ("", "done(%bit)", true),
        ("write_reg[0, bv1] %bit", "done", true),
        ("write_reg[17, bv1] %bit\n%carry: bv1 = read_reg[17, bv1]\nwrite_reg[0, bv1] %carry", "done", true),
    ] {
        let params = if edge == "done" { "" } else { "(%unused: bv1)" };
        let text = Fixture::new(&format!("fn @flags() -> () {{
entry:
    %u: bv16 = read_input[0, bv16]
    %bit: bv1 = extract[0, bv1] %u
    %low: bv8 = trunc[bv8] %u
    %other: bv1 = extract[1, bv1] %low
    write_reg[19, bv1] %bit
    write_reg[22, bv1] %other
    {extra}
    jump {edge}
done{params}:
    ret
}}")).source(inst(0, 0), 0x1010, &[0x85, 0xc0]).show(false);
        assert_eq!(text.contains("read_input[0, bv16]()"), expected, "{text}");
    }
}

#[test]
fn pc_only_flag_projection_input_stays_visible() {
    let text = Fixture::new("fn @synthetic() -> () {
entry:
    %u: bv16 = read_input[0, bv16]
    %af: bv1 = extract[0, bv1] %u
    write_reg[19, bv1] %af
    ret
}").pc(inst(0, 0), 0x1010).show(false);
    assert!(text.contains("read_input[0, bv16]()") && !text.contains("af:bv1 ="), "{text}");
}

#[test]
fn x86_flag_input_disclosure_and_elision_require_the_abi_premise() {
    let fixture = Fixture::new("fn @flags() -> () {
entry:
    %u: bv16 = read_input[0, bv16]
    %af: bv1 = extract[4, bv1] %u
    write_reg[19, bv1] %af
    ret
}").source(inst(0, 0), 0x1010, &[0x85, 0xc0]);
    let disclosure = "Dead x86 undefined-flag inputs (read_input[0, bv16]) may be elided";
    let pretty = fixture.show(false);
    assert!(pretty.contains(disclosure) && !pretty.contains("read_input[0, bv16]()"), "{pretty}");
    let flat = fixture.render_frame(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        FrameContract::StrictFlatMemory);
    assert!(!flat.contains(disclosure) && flat.contains("read_input[0, bv16]()"), "{flat}");
    let strict = fixture.show(true);
    assert!(!strict.contains(disclosure) && strict.contains("read_input[0, bv16];"), "{strict}");
}

#[test]
fn conditional_argument_setup_stays_visible_before_an_open_call() {
    let text = Fixture::new("fn @caller(%target: bv64, %cond: bv1) -> () {
entry:
    br_if %cond, setup, invoke
setup:
    write_reg[2, bv64] 8:bv64
    jump invoke
invoke:
    call 0:bv32, %target, done
done:
    ret
}").show(false);
    assert!(text.contains("rdx:bv64 = 0x8:bv64;"), "{text}");
    assert!(text.contains(")(); /* open call: arity unproved */"), "{text}");
}

#[test]
fn modeled_sysv_call_can_read_rax_before_the_continuation_overwrites_it() {
    let abi = Abi { name: "sysv", arg_banks: ArgBankLayout::Independent, ..ABI };
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    write_reg[0, bv64] 1:bv64
    call 0:bv32, 0x2000:bv64, next
next:
    write_reg[0, bv64] 0:bv64
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @variadic() -> bv8 {
entry:
    %count: bv64 = read_reg[0, bv64]
    %al: bv8 = extract[0, bv8] %count
    ret %al
}").unwrap());
    let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        (FrameContract::AbiPrivateLocals, &abi));
    let (before, call) = text.split_once("variadic();").unwrap();
    assert!(before.contains("rax:bv64 = 0x1:bv64;") && !call.starts_with(" /* open call"), "{text}");
}

#[test]
fn fp_preparation_on_the_returning_path_does_not_reach_an_open_call() {
    let abi = Abi { fp_args: &[RegId(24)], ..ABI };
    let text = Fixture::new("fn @caller(%target: bv64, %c: bv1) -> () {
entry:
    br_if %c, setup, merge
setup:
    write_reg[24, bv128] 7:bv128
    jump merge
merge:
    br_if %c, done, invoke
invoke:
    call 0:bv32, %target, done
done:
    ret
}").render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        (FrameContract::AbiPrivateLocals, &abi));
    assert!(text.lines().any(|line| line.contains("indirect(")
        && line.contains(")(); /* open call: arity unproved */")), "{text}");
}

#[test]
fn a_custom_eight_byte_entry_alignment_does_not_prove_a_sixteen_byte_spill() {
    let text = Fixture::new("fn @spill(%value: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %old: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=16] %slot, %old
    write_reg[4, bv64] %slot
    write_reg[3, bv64] %value
    %restore: bv64 = read_mem[bv64, le, align=16] %slot
    write_reg[3, bv64] %restore
    %retaddr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %retaddr
}").show(false);
    assert!(text.contains("align=16") && text.contains("return;"), "{text}");
}

#[test]
fn visible_unimplemented_trap_can_observe_a_private_save() {
    let text = Fixture::new("fn @trap_split(%cond: bv1) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %old: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %slot, %old
    write_reg[4, bv64] %slot
    write_reg[3, bv64] 0:bv64
    br_if %cond, fault(1:bv64), done
fault(%p: bv64):
    trap[unimplemented]
    trap_exit[unimplemented]
done:
    %old_again: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %old_again
    %retaddr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %retaddr
}").pc(inst(0, 3), 0x1010).show(false);
    assert!(text.lines().any(|line| line.contains("*(bv64*)(") && line.contains("@0x1010")), "{text}");
    assert!(text.contains("trap_exit[unimplemented]") && text.contains("return;"), "{text}");
}

#[test]
fn strict_flat_memory_preserves_flags_observed_by_callee_fp_fault() {
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    write_reg[20, bv1] 1:bv1
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @callee() -> () {
entry:
    %v: bv32, %flags: bv5 = fsqrt[f32, daz=off, ftz=off, nan=canonical, tininess=after, trap_subnormal=on] 1:bv32, 0:bv3
    ret
}").unwrap());
    let text = fixture.render_frame(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        FrameContract::StrictFlatMemory);
    let (before, _) = text.split_once("callee();").unwrap();
    assert!(before.contains("zf:bv1 = 0x1:bv1;"), "{text}");
}

#[test]
fn snapshot_does_not_close_an_incomplete_resident_call() {
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    write_reg[1, bv64] 7:bv64
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @wrapper() -> () {
entry:
    %target: bv64 = read_reg[1, bv64]
    call 0:bv32, %target, done
done:
    ret
}").unwrap());
    let index = observer_index(vec![FunctionSummary {
        entry: CALLEE.into(), name: "wrapper".into(), declared: true, declared_here: true,
        ..Default::default()
    }]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.lines().any(|line| line.contains("wrapper(rcx")
        && line.contains("open call: arity unproved")), "{text}");
}
