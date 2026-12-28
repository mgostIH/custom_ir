#![allow(
    clippy::unwrap_used,
    reason = "fixture construction and expected output are test assertions"
)]

use ir_index::IndirectReason;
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
    Completeness, PublishedSummary, Header, Index, IndirectEvidence, IndirectRecord, SiteKind,
    SiteOrigin,
};
use ir_report::{
    brief::CalleeIndex,
    dossier::{Image, Input, ReadonlyContract, Supplements},
    pseudo::{PresentationOverlay, PseudoOptions, render_pseudo_to_string},
};
use std::{collections::BTreeMap, fmt::Write as _, io::Cursor, sync::Arc};

#[path = "pseudo/clean.rs"]
mod clean;
#[path = "pseudo/visitor.rs"]
mod visitor;
#[path = "pseudo/pass2.rs"]
mod pass2;

const ENTRY: Address = address(0x1000);
const CALLEE: Address = address(0x2000);
const DIGEST: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const FIXTURE_READONLY: &[(u64, &[u8])] = &[(0x3000, b"immutable text\0")];
const ABI: Abi<'static> = Abi {
    name: "win64",
    stack_pointer: RegId(4),
    program_counter: None,
    stack_alignment: 8,
    entry_stack: Some(arch_common::StackCongruence { modulus: 16, residue: 8 }),
    open_call_flags: &[RegId(17), RegId(20), RegId(21), RegId(22), RegId(18), RegId(19)],
    call_return_stack_adjust: 8,
    call_stack_home: 32,
    pointer_width: Width::B64,
    pointer_displacement: PointerDisplacement::Native,
    return_address: ReturnAddress::Stack {
        context: ContextId(0),
        endian: Endian::Little,
    },
    literal_pool_address: None,
    code_pointer: arch_common::CodePointerKind::X86Long,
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
        7 => Some("rdi"),
        10 => Some("r10"),
        11 => Some("r11"),
        16 => Some("rip"),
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

fn fixture_isa(abi: &Abi<'_>) -> &'static str {
    match abi.name {
        "aapcs" => "gba",
        "o32" => "mips",
        _ => "x86",
    }
}

struct Fixture {
    functions: BTreeMap<Address, Function>,
    provenance: BTreeMap<Address, Provenance>,
    discovery: Discovery,
    view: IrView,
    placement: ir_index::ImagePlacement,
    readonly_contract: ReadonlyContract,
}

impl Fixture {
    fn new(source: &str) -> Self {
        Self {
            functions: [(ENTRY, parse(source).unwrap())].into(),
            provenance: BTreeMap::new(),
            discovery: Discovery::default(),
            view: IrView::Canonical,
            placement: ir_index::ImagePlacement::Unmapped,
            readonly_contract: ReadonlyContract::Supplied,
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
        Self { functions: discovery.bodies.iter().map(|(&a, b)| (a, b.function().clone())).collect(),
            provenance: discovery.bodies.iter().map(|(&a, b)| (a, b.provenance().clone())).collect(), discovery,
            view: self.view, placement: self.placement, readonly_contract: self.readonly_contract }
    }

    fn prepare_view(&mut self, abi: &Abi<'_>, view: IrView) {
        assert_eq!(self.view, IrView::Canonical);
        if view == IrView::Canonical { return; }
        for (&entry, f) in &mut self.functions {
            let sources = self.provenance.entry(entry).or_default();
            (*f, *sources) = ir_analysis::view::prepare(f, sources, abi, FrameContract::AbiPrivateLocals, view).unwrap();
        }
        self.view = view;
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

    fn render_with_body_id(
        &self,
        opts: &PseudoOptions<'_>,
        memory: MemoryContract,
        overlay: Option<&dyn PresentationOverlay>,
        index: Option<&CalleeIndex>,
    ) -> (ir_analysis::body::BodyId, String) {
        self.with_prepared(memory, index, |input| render_pseudo_to_string(input, opts, overlay).unwrap())
    }

    fn with_prepared<T>(&self, memory: MemoryContract, index: Option<&CalleeIndex>, render: impl FnOnce(&Input<'_>) -> T)
        -> (ir_analysis::body::BodyId, T)
    {
        self.with_prepared_abi(&arch_common::abi::WIN64, memory, index, render)
    }

    fn with_prepared_abi<T>(&self, abi: &Abi<'_>, memory: MemoryContract, index: Option<&CalleeIndex>, render: impl FnOnce(&Input<'_>) -> T)
        -> (ir_analysis::body::BodyId, T)
    {
        let frame = FrameContract::AbiPrivateLocals;
        let module = ir_analysis::view::PreparedModule::single(
            ENTRY,
            self.functions[&ENTRY].clone(),
            self.provenance.get(&ENTRY).cloned().unwrap_or_default(),
        )
        .unwrap();
        let body_id = module.bodies[&ENTRY].id();
        let analysis = module.analyze(abi, 1000, frame, FIXTURE_READONLY).unwrap();
        let output = render(
            &Input {
                module: "fixture",
                isa: fixture_isa(abi),
                abi_name: abi.name,
                abi,
                image: Image {
                    origin: "fixture",
                    digest: Some(DIGEST),
                    placement: self.placement,
                    readonly_contract: self.readonly_contract,
                    mappings: &[],
                    readonly: FIXTURE_READONLY,
                },
                discovery: &self.discovery,
                view: self.view,
                functions: &module,
                provenance: &module,
                analysis: &analysis,
                memory,
                frame,
                limits: Limits::default(),
                supplements: Supplements {
                    reg_names: Some(&reg_name),
                    register_admission: Some(ir_index::ImageAdmission::from_ranges(&[], FIXTURE_READONLY)),
                    index,
                    ..Supplements::default()
                },
            },
        );
        (body_id, output)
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
                isa: fixture_isa(abi),
                abi_name: abi.name,
                abi,
                image: Image {
                    origin: "fixture",
                    digest: Some(DIGEST),
                    placement: self.placement,
                    readonly_contract: self.readonly_contract,
                    mappings: &[],
                    readonly: FIXTURE_READONLY,
                },
                discovery: &self.discovery,
                view: self.view,
                functions: &self.functions,
                provenance: &self.provenance,
                analysis: &analysis,
                memory,
                frame,
                limits: Limits::default(),
                supplements: Supplements {
                    reg_names: Some(if abi.name == arch_common::abi::AAPCS.name {
                        &|reg| arch_common::Lifter::register(&arch_gba::Gba, reg).map(|d| d.name)
                    } else if abi.name == arch_common::abi::O32.name {
                        &|reg| arch_common::Lifter::register(&arch_mips::Vr4300, reg).map(|d| d.name)
                    } else {
                        &reg_name
                    }),
                    register_admission: Some(ir_index::ImageAdmission::from_ranges(&[], FIXTURE_READONLY)),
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
            let suffix = if signed { 's' } else { 'u' };
            let expected = if matches!(*expected, "==" | "!=") {
                format!("if (%0 {expected} %1)")
            } else {
                format!("if (%0 {expected}{suffix} %1)")
            };
            assert!(line.contains(&expected), "{text}");
            let op = line.split_whitespace().nth(2).unwrap();
            let op = op.strip_suffix(suffix).unwrap_or(op);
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
                    format!("(%0 & %1) {operator} 0")
                } else {
                    format!("%0 {operator} %1")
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
    assert_eq!(pretty.matches("cf = ").count(), 3, "{pretty}");
    assert!(
        pretty.contains("adc<bv32>")
            && pretty.contains("sbb<bv32>")
            && pretty.contains("select<bv32>")
    );
    assert!(pretty.contains("zf = ") && !pretty.contains("of = "));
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
        assert!(text.contains("cf = "), "{text}");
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
            .contains("cf = ")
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
        "snapshot: { cf = 0x1;",
        "trap[2]();",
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
    for fragment in ["bb1:", "bb3:", "bb5:", "proved: 16B"] {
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
            && flat.contains("require_aligned(") && flat.contains(", 16) else trap_exit[2];"),
        "{flat}"
    );
    assert!(flat.contains("@0x1010 @0x1011"), "{flat}");
    let snapshot = flat.lines().find(|line| line.contains("snapshot: { cf = 0x1;")).unwrap();
    assert!(snapshot.contains("trap[2]();") && snapshot.contains("@0x1010 @0x1011"), "{flat}");
    assert!(flat.contains("else { // trap[2] (resumes)") && flat.contains("trap[2](); // @0x1021"), "{flat}");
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
        text.contains("*%0 /* be align=4 */; // @0x1010"),
        "{text}"
    );
    assert!(text.contains("device_write[3, bv32](((%1 + 3) * 7)); // @0x1018 @0x101c @0x1020"), "{text}");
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
        pre.contains("while (%0) {") && pre.matches("*(bv8*)").count() == 1
            && !pre.contains("bb2:") && !pre.contains("goto bb2") && !pre.contains("bb3:"),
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
            && post.matches("*(bv8*)").count() == 1
            && !post.contains("bb2:") && !post.contains("goto bb2") && !post.contains("bb3:"),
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
        switch.contains("switch (%0)") && switch.contains("case 0x1: // L1 bb1 @0x1101 @0x1102"),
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
        "switch ((%0, %1))",
        "case (0x0, 0x3000):",
        "case (0x1, 0x3000):",
        "jump_indirect(%0, %1)",
    ] {
        assert!(paired.contains(fragment), "{paired}");
    }
}

#[test]
fn equality_infers_width_but_keeps_extensions_and_ordered_comparisons() {
    let source = "fn @widths(%a: bv32, %b: bv64) -> (bv1, bv1, bv1, bv1) {
entry:
    %low: bv32 = trunc[bv32] %b
    %high: bv32 = extract[32, bv32] %b
    %negative: bv64 = sext[bv64] %a
    %unsigned: bv64 = zext[bv64] %a
    %eq: bv1 = eq %low, 0:bv32
    %ne: bv1 = ne %a, %high
    %lt: bv1 = slt %negative, %b
    %le: bv1 = ule %unsigned, %b
    ret %eq, %ne, %lt, %le
}";
    let fixture = Fixture::new(source);
    let text = fixture.show(false);
    for expected in ["(trunc32(%1) == 0)", "(%0 != extract<32, bv32>(%1))",
        "(sext64(%0) <s %1)", "(zext64(%0) <=u %1)"]
    {
        assert!(text.contains(expected), "{expected}: {text}");
    }
    let strict = fixture.render(&PseudoOptions { strict: true, infix: true, ..Default::default() },
        MemoryContract::Normal, None, None);
    assert!(strict.contains("u32(%2) == u32(0x0:bv32)"), "{strict}");
}

#[test]
fn only_a_single_use_return_merge_can_disappear() {
    let source = |extra| format!("fn @choose(%a: bv1, %b: bv1, %p: bv64) -> bv64 {{
entry:
    br_if %a, done(11:bv64), test
test:
    br_if %b, left, right
left:
    write_mem[bv64, le, align=1] %p, 1:bv64
    jump done(22:bv64)
right:
    write_reg[3, bv64] %p
    jump done(33:bv64)
done(%x: bv64):
    {extra}
    ret %x
}}");
    let text = Fixture::new(&source("")).show(false);
    for expected in ["return 0xb:bv64;", "return 0x16:bv64;", "return 0x21:bv64;",
        " = 0x1:bv64;", "rbx = %2;"] {
        assert_eq!(text.matches(expected).count(), 1, "{text}");
    }
    assert!(text.contains("} else if (") && !text.contains("bb4"), "{text}");
    for extra in ["write_mem[bv64, le, align=1] %p, 7:bv64", "write_reg[3, bv64] %x",
        "trap[2]", "%y: bv64 = add %x, 1:bv64", "%y: bv64 = read_mem[bv64, le, align=1] %p"] {
        let text = Fixture::new(&source(extra)).show(false);
        assert!(text.contains("bb4(%3: bv64):") && text.contains("return (%3);"), "{extra}: {text}");
        assert_eq!(text.matches("bind bb4(").count(), 3, "{text}");
    }
}

#[test]
fn bounded_switch_preserves_the_outer_guard_load_and_unequal_default() {
    let source = |context| format!("fn @bounded(%i: bv64, %table: bv64) -> bv64 {{
entry:
    %outside: bv1 = ult 2:bv64, %i
    br_if %outside, outside, load
load:
    %addr: bv64 = add %table, %i
    %target: bv64 = read_mem[bv64, le, align=1] %addr
    %one: bv1 = eq %target, 16:bv64
    %first: bv1 = and {context}:bv1, %one
    br_if %first, a, next
next:
    %two: bv1 = eq %target, 32:bv64
    %second: bv1 = and %two, {context}:bv1
    br_if %second, b, fallback
outside:
    ret 99:bv64
a:
    write_reg[3, bv64] 1:bv64
    jump join
b:
    write_reg[3, bv64] 2:bv64
    jump join
fallback:
    write_reg[3, bv64] 3:bv64
    jump join
join:
    ret %target
}}");
    let text = Fixture::new(&source(1)).show(false);
    let guard = text.find("if (%0 >u 2)").expect(&text);
    let load = text.find("%4: bv64 = *").expect(&text);
    let switch = text.find("switch (").expect(&text);
    assert!(guard < load && load < switch && text.contains("return (0x63:bv64);"), "{text}");
    let (_, cases) = text.split_once("case 0x10:").expect(&text);
    let (a, cases) = cases.split_once("case 0x20:").expect(&text);
    let (b, default) = cases.split_once("default:").expect(&text);
    for (arm, value) in [(a, 1), (b, 2), (default, 3)] {
        assert!(arm.contains(&format!("rbx = 0x{value};")) && arm.contains("break;"), "{text}");
    }
    assert_eq!(text.matches("return (%4);").count(), 1, "{text}");
    let disabled = Fixture::new(&source(0)).show(false);
    assert!(!disabled.contains("switch ("), "{disabled}");
    let nested = source(1).replace("ret 99:bv64", "jump join").replace("ret %target", "ret %i");
    let nested = Fixture::new(&nested).show(false);
    let guard = nested.find("if (%0 <=u 2) {").expect(&nested);
    let switch = nested.find("switch (%4)").expect(&nested);
    let default = nested.find("default:").expect(&nested);
    assert!(guard < switch && switch < default && nested.matches("break;").count() == 2, "{nested}");
}

#[test]
fn switch_binds_parallel_arguments_in_each_edges_own_order() {
    let text = Fixture::new("fn @permute(%key: bv32, %x: bv64, %y: bv64) -> (bv64, bv64) {
entry:
    %first: bv1 = eq %key, 1:bv32
    br_if %first, join(%x, %y), next
next:
    %second: bv1 = eq %key, 2:bv32
    br_if %second, join(%y, %x), fallback
fallback:
    jump join(7:bv64, 8:bv64)
join(%a: bv64, %b: bv64):
    ret %a, %b
}").show(false);
    let (_, cases) = text.split_once("case 0x1:").expect(&text);
    let (a, cases) = cases.split_once("case 0x2:").expect(&text);
    let (b, default) = cases.split_once("default:").expect(&text);
    for (arm, args) in [(a, "%1, %2"), (b, "%2, %1"), (default, "0x7:bv64, 0x8:bv64")] {
        assert!(arm.contains(&format!("bind bb3({args});\n        break;")), "{text}");
    }
    assert_eq!(text.matches("bind bb3(").count(), 3, "{text}");
    assert!(text.contains("bb3(%5: bv64, %6: bv64):\n    return (%5, %6);"), "{text}");
}

#[test]
fn switch_does_not_route_a_nonterminating_default_to_the_cases_exit() {
    let text = Fixture::new("fn @partial(%key: bv32) -> bv32 {
entry:
    %first: bv1 = eq %key, 1:bv32
    br_if %first, a, next
next:
    %second: bv1 = eq %key, 2:bv32
    br_if %second, b, spin
a:
    barrier[1]
    jump done
b:
    barrier[2]
    jump done
spin:
    barrier[3]
    jump spin
done:
    ret %key
}").show(false);
    let (cases, rest) = text.split_once("default:").expect(&text);
    assert_eq!(cases.matches("goto bb5;").count(), 2, "{text}");
    let (default, later) = rest.split_once('}').expect(&text);
    assert_eq!(default.trim(), "goto bb4;", "{text}");
    assert!(later.contains("bb4:\n    barrier[3]();\n    goto bb4;"), "{text}");
    assert_eq!(text.matches("barrier[3]();").count(), 1, "{text}");
    assert!(!text.contains("break;") && !text.contains("while ("), "{text}");
}

#[test]
fn switch_stops_before_a_duplicate_key_or_effectful_test() {
    for (third, effect) in [(2, ""), (3, "barrier[7]")] {
        let text = Fixture::new(&format!("fn @partial(%key: bv32) -> bv32 {{
entry:
    %first: bv1 = eq %key, 1:bv32
    br_if %first, a, next
next:
    %second: bv1 = eq %key, 2:bv32
    br_if %second, b, last
last:
    {effect}
    %third: bv1 = eq %key, {third}:bv32
    br_if %third, c, other
a:
    ret 11:bv32
b:
    ret 22:bv32
c:
    ret 33:bv32
other:
    ret 44:bv32
}}")).show(false);
        let (cases, rest) = text.split_once("default:").expect(&text);
        assert_eq!(cases.matches("case 0x2:").count(), 1, "{text}");
        assert!(cases.contains("return (0x16:bv32);") && !cases.contains("case 0x3:"), "{text}");
        let (default, later) = rest.split_once('}').expect(&text);
        assert_eq!(default.trim(), "goto bb2;", "{text}");
        let (before, after) = later.split_once(&format!("if (%0 == {third})")).expect(&text);
        assert!(before.contains("bb2:") && after.contains("return (0x21:bv32);")
            && after.contains("return (0x2c:bv32);"), "{text}");
        let count = usize::from(!effect.is_empty());
        assert_eq!(before.matches("barrier[7]();").count(), count, "{text}");
        assert_eq!(text.matches("barrier[7]();").count(), count, "{text}");
    }
}

#[test]
fn dead_flag_input_still_orders_the_captured_call_target() {
    let fixture = Fixture::new("fn @dispatch(%object: bv64) -> () {
entry:
    %slot: bv64 = add %object, 0x60:bv64
    %target: bv64 = read_mem[bv64, le, align=1] %slot
    %u: bv16 = read_input[0, bv16]
    %af: bv1 = extract[4, bv1] %u
    write_reg[19, bv1] %af
    call 0:bv32, %target, done
done:
    ret
}").source(inst(0, 2), 0x1110, &[0x85, 0xc0]);
    let text = fixture.show(false);
    assert!(!text.contains("read_input[0, bv16]()"), "{text}");
    let capture = text.find("%2: bv64 = %0->field_60;").expect(&text);
    assert!(capture < text.find("%2(").expect(&text), "{text}");
    assert!(text.contains("captured dispatch: %0->field_60"), "{text}");
}

#[test]
fn same_named_overlay_callbacks_preserve_their_byte_displacements() {
    struct Aliases;
    impl PresentationOverlay for Aliases {
        fn struct_field(&self, hint: &str, off: i64) -> Option<(&str, Option<&str>)> {
            (hint == "rcx" && matches!(off, 0x28 | 0x38)).then_some(("callback", None))
        }
        fn struct_access(
            &self,
            hint: &str,
            off: i64,
            access_bits: u16,
            _endian: ir_core::ast::Endian,
        ) -> Option<ir_report::pseudo::FieldMatch<'_>> {
            (hint == "rcx" && matches!(off, 0x28 | 0x38) && access_bits == 64).then_some(
                ir_report::pseudo::FieldMatch::Exact(ir_report::pseudo::FieldCandidate {
                    name: "callback",
                    offset: off,
                    width_bits: 64,
                    type_hint: None,
                }),
            )
        }
    }
    for offset in [0x28, 0x38] {
        let text = Fixture::new(&format!("fn @dispatch() -> () {{
entry:
    %receiver: bv64 = read_reg[1, bv64]
    %slot: bv64 = add %receiver, {offset}:bv64
    %target: bv64 = read_mem[bv64, le, align=1] %slot
    call 0:bv32, %target, done
done:
    ret
}}")).render(&PseudoOptions::default(), MemoryContract::Normal, Some(&Aliases), None);
        assert!(text.contains(&format!("%2: bv64 = entry_rcx->callback /* +{offset:#x}:bv64 (overlay)")), "{text}");
        assert!(text.contains("%2(rcx = entry_rcx);") && !text.contains("field_N:"), "{text}");
    }
}

#[test]
fn dispatch_never_delays_a_load_across_an_observable_operation() {
    let source = |between, after| format!("fn @call(%object: bv64) -> () {{
entry:
    %table: bv64 = read_mem[bv64, le, align=1] %object
    {between}
    %slot: bv64 = add %table, 0x60:bv64
    %method: bv64 = read_mem[bv64, le, align=1] %slot
    {after}
    call 0:bv32, %method, done
done:
    ret
}}");
    let mut fixture = Fixture::new(&source("", "")).pc(inst(0, 0), 0x1110).pc(inst(0, 2), 0x1120)
        .pc(term(1), 0x1120);
    fixture.provenance.get_mut(&ENTRY).unwrap().insert(term(0), Arc::from([
        SourceInst { address: address(0x1120), bytes: Box::default() },
        SourceInst { address: Address { context: ContextId(1), pc: 0x1120 }, bytes: Box::default() },
        SourceInst { address: address(0x1110), bytes: Box::default() },
    ]));
    let compact = fixture.show(false);
    assert!(compact.contains("%0->vtable->slot_60(") && !compact.contains(" = *%0;")
        && !compact.contains("%3: bv64 =") && !compact.contains("field_N:"), "{compact}");
    let call = compact.lines().find(|line| line.contains("->slot_60(")).expect(&compact);
    assert!(call.ends_with(" // @0x1110 @0x1120 @0x1120:c1"), "{compact}");
    assert!(compact.contains("return; // @0x1120"), "{compact}");
    let precise = fixture.render(&PseudoOptions::default(), MemoryContract::PreciseFaults, None, None);
    assert!(precise.contains("%1: bv64 = *%0;") && precise.contains("%3: bv64 ="), "{precise}");
    let verbose = fixture.render(&PseudoOptions { verbose: true, ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(verbose.contains("/* +0x60:bv64 (Retypd); base=%1 */") && verbose.contains("captured dispatch:"), "{verbose}");
    for (barrier, marker) in [
        ("write_mem[bv64, le, align=1] %object, 0:bv64", " = 0x0:bv64;"),
        ("trap[3]", "trap[3]();"),
        ("call 0:bv32, 0x2000:bv64, resume\nresume:", "sub_2000("),
    ] {
        for first in [true, false] {
            let code = if first { source(barrier, "") } else { source("", barrier) };
            let text = Fixture::new(&code).show(false);
            let capture = text.find(if first { "%1: bv64 = *%0;" } else { "%3: bv64 =" }).expect(&text);
            assert!(capture < text.find(marker).expect(&text), "{text}");
            assert!(!text.lines().any(|line| line.trim_start().starts_with("%0->vtable->slot_60(")), "{text}");
            if !first { assert!(text.contains("%3("), "{text}"); }
        }
    }
    let saved = Fixture::new(&source("", "write_reg[3, bv64] %table")).show(false);
    assert!(saved.contains("%1: bv64 = *%0;") && saved.contains("rbx = %1;")
        && saved.contains("%1->slot_60("), "{saved}");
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
    fn struct_access(
        &self,
        hint: &str,
        off: i64,
        access_bits: u16,
        _endian: ir_core::ast::Endian,
    ) -> Option<ir_report::pseudo::FieldMatch<'_>> {
        (hint == "Record" && off == 0x128 && access_bits == 64).then_some(
            ir_report::pseudo::FieldMatch::Exact(ir_report::pseudo::FieldCandidate {
                name: "callback",
                offset: 0x128,
                width_bits: 64,
                type_hint: Some("slot"),
            }),
        )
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
    assert!(text.contains("bv64 local_0 = %2;") && text.contains("rbx = %2;")
        && text.contains("%2: bv64 = read_reg<bv64>(rbx);"), "{text}");
    assert_eq!(text.matches("rbx = ").count(), 2, "{text}");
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
        assert!(before.contains("bv64 local_0 ="), "{text}");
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
        assert_eq!(before_fp.contains("bv64 local_0 ="), observes_spill, "{text}");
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
        ("%v: bv32, %flags: bv5 = fsqrt[f32, ieee] 0:bv32, 7:bv3", false)]
    {
        fixture.functions.insert(address(0x2100), parse(&format!("fn @leaf() -> () {{
            entry: {event}\n ret
        }}")).unwrap());
        let text = fixture.show(false);
        assert_eq!(spill_store_at(&text, "@0x1008"), observes, "{text}");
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
        assert_eq!(spill_store_at(&text, "@0x1008"), observes, "{text}");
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
    let input = ir_passes::VerifiedBody::canonical(caller.clone(), live.provenance[&ENTRY].clone()).unwrap();
    let view = ir_passes::canonicalize(input, &image).unwrap();
    assert_eq!(view.terminators[0], BlockId(1));
    let (body, source) = view.transformed.body.into_parts();
    *caller = body;
    let pc = source.get(&term(0)).and_then(|b| b.first()).map(|inst| inst.address);
    assert_eq!(pc, call_pc.map(address));
    live.provenance.insert(ENTRY, source);
    live
}

#[test]
fn remapped_computed_call_keeps_saved_rbx_in_the_canonical_view() {
    let text = remapped_computed_spill(COMPUTED_SPILL, Some(0x1010), "barrier[fence]").show(false);
    assert!(spill_store_at(&text, "@0x1008"), "{text}");
}

#[test]
fn remapped_unsourced_discovery_call_keeps_saved_rbx() {
    for (event, observes) in [("", false), ("barrier[fence]", true)] {
        let text = remapped_computed_spill(COMPUTED_SPILL, None, event).show(false);
        assert_eq!(spill_store_at(&text, "@0x1008"), observes, "{text}");
    }
}

#[test]
fn remapped_unsourced_snapshot_call_keeps_saved_rbx() {
    let source = COMPUTED_SPILL.replace("select %choice, 0x2000:bv64, 0x2100:bv64", "read_reg[2, bv64]");
    let live = remapped_computed_spill(&source, None, "");
    let leaf = address(0x2300);
    for barrier in [false, true] {
        let index = observer_index(vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_joined().indirect_sites = Some(vec![IndirectRecord {
                block: Some(1), source: None, kind: SiteKind::ComputedCall, origin: SiteOrigin::Param,
                completeness: Completeness::Corroborated, location: None, targets: vec![leaf.into()],
                reason: None, evidence: IndirectEvidence::default(),
            }]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = leaf.into();
                fixture.edit_machine().effects = ir_index::EffectFlags {
                barrier, host_observer: barrier, arch_host_observer: barrier, ..Default::default()
            };
                fixture
            },
        ]);
        let text = live.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(spill_store_at(&text, "@0x1008"), barrier, "{text}");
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
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_joined().calls = vec![ir_index::CallEdge {
                target: CALLEE.into(), kind: ir_index::EdgeKind::StaticCall, source: address(0x1080).into(),
                reads: None, location: None, args: vec![],
            }];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_machine().effects = ir_index::EffectFlags {
                barrier, host_observer: barrier, arch_host_observer: barrier, ..Default::default()
            };
                fixture
            },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("cf = 0x1;"), barrier, "{text}");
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
        let index = observer_index(vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_identity().name = "indexed_target".into();
            fixture.edit_machine().effects = ir_index::EffectFlags { barrier, host_observer: barrier, arch_host_observer: barrier, ..Default::default() };
            fixture
        }]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("cf = 0x1;"), barrier, "{text}");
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
            let index = observer_index(vec![
                    {
                        let mut fixture = PublishedSummary::fixture();
                        fixture.edit_identity().entry = ENTRY.into();
                        fixture.edit_joined().indirect_sites = records.then(|| vec![IndirectRecord {
                            block: Some(0), source: Some(source.into()), kind: SiteKind::ComputedCall,
                            origin: SiteOrigin::Table, completeness: Completeness::Corroborated,
                            location: None, targets, reason: None, evidence: IndirectEvidence::default(),
                        }]);
                        fixture.edit_joined().calls = if edges { vec![ir_index::CallEdge {
                            target: observer.into(), kind: ir_index::EdgeKind::StaticCall, source: source.into(),
                            reads: None, location: None, args: vec![],
                        }] } else { vec![] };
                        fixture
                    },
                    {
                        let mut fixture = PublishedSummary::fixture();
                        fixture.edit_identity().entry = CALLEE.into();
                        fixture
                    },
                    {
                        let mut fixture = PublishedSummary::fixture();
                        fixture.edit_identity().entry = observer.into();
                        fixture.edit_machine().effects = ir_index::EffectFlags { barrier, host_observer: barrier, arch_host_observer: barrier, ..Default::default() };
                        fixture
                    },
            ]);
            let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
            assert_eq!(text.contains("cf = 0x1;"), barrier, "{text}");
        }
    }
}

fn observer_index(functions: Vec<PublishedSummary>) -> CalleeIndex {
    observer_index_with_contract(ir_index::SnapshotView::Canonical, false, "fixture", functions)
}

fn observer_index_with_contract(view: ir_index::SnapshotView, assumed_mxcsr: bool, prose: &str, functions: Vec<PublishedSummary>) -> CalleeIndex {
    observer_index_with_frame(view, assumed_mxcsr, prose, FrameContract::AbiPrivateLocals, functions)
}

fn observer_index_with_frame(view: ir_index::SnapshotView, assumed_mxcsr: bool, prose: &str, frame: FrameContract, functions: Vec<PublishedSummary>) -> CalleeIndex {
    let mut semantic_contract = ir_index::SemanticContract::new(DIGEST, "x86", "win64", Default::default());
    semantic_contract.admission = ir_index::ImageAdmission::from_ranges(&[], FIXTURE_READONLY);
    semantic_contract.view = view;
    semantic_contract.assumptions.frame = frame;
    if assumed_mxcsr { semantic_contract.assumptions.assume_default_mxcsr = ir_index::MxcsrAssumption::DefaultControlsAtOpSites; }
    observer_index_with_semantics(semantic_contract, prose, functions)
}

fn observer_index_with_semantics(semantic_contract: ir_index::SemanticContract, prose: &str, functions: Vec<PublishedSummary>) -> CalleeIndex {
    let snapshot = Index {
        header: Header {
            semantic_contract,
            contracts: vec![prose.into()],
        },
        functions,
        ..Default::default()
    };
    let contract = &snapshot.header.semantic_contract;
    CalleeIndex::from_snapshot(&snapshot, DIGEST, &contract.isa, &contract.abi).unwrap()
}

fn joined_edge(source: u64, target: Pc) -> ir_index::CallEdge {
    ir_index::CallEdge { target, source: address(source).into(), kind: ir_index::EdgeKind::IndirectTableRun,
        reads: None, location: None, args: vec![] }
}

fn observer_site(source: u64, kind: SiteKind, targets: &[Address]) -> IndirectRecord {
    IndirectRecord {
        block: Some(0), source: Some(address(source).into()), kind, origin: SiteOrigin::Table,
        completeness: Completeness::Corroborated, location: None,
        targets: targets.iter().copied().map(Pc::from).collect(), reason: None,
        evidence: IndirectEvidence::default(),
    }
}

fn fixture_views(abi: &Abi<'_>) -> [IrView; 2] {
    use ir_passes::saturate::RulePacks;
    let packs = match fixture_isa(abi) {
        "gba" => RulePacks::for_gba(),
        "mips" => RulePacks::for_mips(),
        _ => RulePacks::for_x86(),
    };
    [IrView::Canonical, IrView::Clean { packs, private_stack: false }]
}

fn graph_index(abi: &Abi<'_>, rows: Vec<PublishedSummary>, compatible: bool) -> CalleeIndex {
    let mut contract = ir_index::SemanticContract::new(DIGEST, fixture_isa(abi), abi.name, Default::default());
    contract.admission = ir_index::ImageAdmission::from_ranges(&[], FIXTURE_READONLY);
    if !compatible { contract.view = ir_index::SnapshotView::FactGuided; }
    observer_index_with_semantics(contract, "generated graph", rows)
}

fn seeded_choices(mut seed: u32) -> impl FnMut() -> u32 {
    move || {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        seed
    }
}

#[test]
fn seeded_undefined_flag_lanes_require_acyclic_discharged_sinks() {
    let mut next = seeded_choices(0xc1f1_a65e);
    for sink in [
        "write_reg[19, bv1] %bit\nret",
        "write_reg[17, bv1] %bit\n%carry: bv1 = read_reg[17, bv1]\nwrite_reg[0, bv1] %carry\nret",
        "write_reg[0, bv1] %bit\nret",
        "%byte: bv8 = zext[bv8] %bit\nwrite_mem[bv8, le, align=1] %ptr, %byte\nret",
        "ret",
        "write_reg[19, bv1] %bit\nbr_if %cond, sink(%bit), exit\nexit: ret",
    ] {
        for _ in 0..5 {
            let hops = next() % 5 + 1;
            let mut source = format!("fn @lanes(%cond: bv1, %ptr: bv64) -> () {{
                entry:
                  %input: bv16 = read_input[0, bv16]
                  %lo: bv8 = trunc[bv8] %input
                  %other: bv1 = extract[{}, bv1] %input
                  br_if %cond, relay0(%lo), direct(%other)
                direct(%flag: bv1):
                  write_reg[22, bv1] %flag
                  ret\n", next() % 16);
            for n in 0..hops {
                writeln!(source, "relay{n}(%v{n}: bv8): jump relay{}(%v{n})", n + 1).unwrap();
            }
            writeln!(source, "relay{hops}(%v{hops}: bv8):
                %lane: bv1 = extract[{}, bv1] %v{hops}
                jump sink(%lane)
                sink(%bit: bv1): {sink}
            }}", next() % 8).unwrap();
            let fixture = Fixture::new(&source).source(inst(0, 0), ENTRY.pc, &[0x85, 0xc0]);
            let text = fixture.show(false);
            let discharged = sink == "write_reg[19, bv1] %bit\nret";
            assert_eq!(!text.contains("read_input[0, bv16]()"), discharged, "{source}\n{text}");
            assert!(fixture.show(true).contains("read_input[0, bv16];"));
        }
    }
    // Both arms have distinct incoming flag and data producers. Only
    // the data lane must survive, whichever position it occupies.
    for swap in [false, true] {
        let lanes = if swap { "%data: bv1, %flag: bv1" } else { "%flag: bv1, %data: bv1" };
        let mut source = String::from("fn @join(%cond: bv1) -> bv1 {\nentry: br_if %cond, left, right\n");
        for side in ["left", "right"] {
            let args = if swap { format!("%{side}d, %{side}f") } else { format!("%{side}f, %{side}d") };
            writeln!(source, "{side}:
                %{side}a: bv16 = read_input[0, bv16]
                %{side}f: bv1 = extract[{}, bv1] %{side}a
                %{side}b: bv16 = read_input[0, bv16]
                %{side}d: bv1 = trunc[bv1] %{side}b
                jump join({args})", next() % 16).unwrap();
        }
        writeln!(source, "join({lanes}): write_reg[19, bv1] %flag\nret %data\n}}").unwrap();
        let text = Fixture::new(&source)
            .source(inst(1, 0), 0x1010, &[0x85, 0xc0]).source(inst(1, 2), 0x1012, &[0x85, 0xd2])
            .source(inst(2, 0), 0x1020, &[0x85, 0xc9]).source(inst(2, 2), 0x1022, &[0x85, 0xdb])
            .show(false);
        assert_eq!(text.matches("read_input[0, bv16]()").count(), 2, "{text}");
        assert!(text.contains("@0x1012") && text.contains("@0x1022"), "{text}");
        assert!(!text.contains("@0x1010") && !text.contains("@0x1020"), "{text}");
    }
}

#[test]
fn seeded_fault_snapshots_keep_private_spills_and_only_observed_commits() {
    let x86 = Abi { program_counter: Some(RegId(16)), ..ABI };
    let mut next = seeded_choices(0xc2fa_0175);
    for (abi, saved, sp_name, pc_name, endian, return_setup, context) in [
        (&x86, 3, "rsp", "rip", "le",
            "%target: bv64 = read_mem[bv64, le, align=1] %sp\n%pop: bv64 = add %sp, 8:bv64", "0:bv32"),
        (&arch_common::abi::AAPCS, 4, "sp", "pc", "le",
            "%lr: bv32 = read_reg[14, bv32]
             %bit: bv1 = extract[0, bv1] %lr
             %ctx: bv32 = zext[bv32] %bit
             %mask: bv32 = select %bit, 0xfffffffe:bv32, 0xfffffffc:bv32
             %target: bv32 = and %lr, %mask
             write_reg[20, bv1] %bit", "%ctx"),
        (&arch_common::abi::O32, 16, "$sp", "$pc", "be", "%target: bv64 = read_reg[31, bv64]", "0:bv32"),
    ] {
        let w = abi.pointer_width.bits();
        let sp = abi.stack_pointer.0;
        let pc = abi.program_counter.unwrap().0;
        let normal_sp = if pc_name == "rip" { "%pop" } else { "%sp" };
        for reason in ["4", "5", "fp_control_state"] {
            for callback in [true, false] {
                let fault_pc = 0x3000 + (next() % 256) * 4;
                let offset = 8 * (next() % 4 + 1);
                let trap = if callback { format!("trap[{reason}]") } else { String::new() };
                let source = format!("fn @guarded(%bad: bv1) -> () {{
                    entry:
                      %sp: bv{w} = read_reg[{sp}, bv{w}]
                      %saved: bv{w} = read_reg[{saved}, bv{w}]
                      %slot: bv{w} = sub %sp, {offset}:bv{w}
                      write_mem[bv{w}, {endian}, align=1] %slot, %saved
                      write_reg[{saved}, bv{w}] 7:bv{w}
                      write_reg[{sp}, bv{w}] %slot
                      br_if %bad, fault, done
                    fault:
                      write_reg[{sp}, bv{w}] 0x7ff0:bv{w}
                      write_reg[{pc}, bv{w}] {fault_pc}:bv{w}
                      {trap}
                      trap_exit[{reason}]
                    done:
                      %restored: bv{w} = read_mem[bv{w}, {endian}, align=1] %slot
                      write_reg[{saved}, bv{w}] %restored
                      {return_setup}
                      write_reg[{sp}, bv{w}] {normal_sp}
                      write_reg[{pc}, bv{w}] %target
                      indirect_jump {context}, %target
                }}");
                let fixture = Fixture::new(&source).pc(inst(0, 3), 0x1004);
                let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
                    (FrameContract::AbiPrivateLocals, abi));
                let spill = text.lines().find(|line| line.contains("@0x1004")).unwrap_or_default();
                assert!(spill.contains(" = ") && (spill.contains("local_") || spill.contains("*(")), "{text}");
                assert!(text.contains("return;") && text.contains(&format!("trap_exit[{reason}];")), "{text}");
                assert!(text.contains(&format!("{pc_name} = {fault_pc:#x};")), "{text}");
                assert_eq!(text.matches(&format!("{pc_name} = ")).count(), 1, "{text}");
                assert!(text.contains(&format!("{sp_name} = 0x7ff0;")), "{text}");
                assert_eq!(text.matches(&format!("{sp_name} = ")).count(), 2, "{text}");
                let displacement = if offset < 10 { offset.to_string() } else { format!("0x{offset:x}") };
                assert!(text.contains(&format!(" - {displacement})")) && !text.contains("t:bv1 = "), "{text}");
            }
        }
    }
    for observer in ["trap_exit[5]", "barrier[fence]\nret", "ret"] {
        let initial = 0x1000 + (next() % 256) * 4;
        let repeated = 0x2000 + (next() % 256) * 4;
        let text = Fixture::new(&format!("fn @join() -> () {{
            entry: write_reg[16, bv64] {initial}:bv64
              jump head
            head: %done: bv1 = read_input[1, bv1]
              br_if %done, exit, again
            again: write_reg[16, bv64] {repeated}:bv64
              jump head
            exit: {observer}
        }}")).render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
            (FrameContract::AbiPrivateLocals, &x86));
        for pc in [initial, repeated] {
            assert_eq!(text.contains(&format!("rip = {pc:#x};")), observer != "ret", "{text}");
        }
    }
}

#[test]
fn only_reachable_inline_guards_observe_inherited_registers() {
    let abi = Abi { program_counter: Some(RegId(16)), ..ABI };
    for (ptr, proved) in [("%sp", true), ("%ptr", false)] {
        let reason = if proved { 2 } else { 5 };
        let text = Fixture::new(&format!("fn @guarded(%ptr: bv64) -> () {{
            entry:
              write_reg[16, bv64] 0x1234:bv64
              write_reg[1, bv64] 0x5678:bv64
              write_reg[19, bv1] 1:bv1
              %sp: bv64 = read_reg[4, bv64]
              %slot: bv64 = sub {ptr}, 24:bv64
              %low: bv4 = extract[0, bv4] %slot
              %aligned: bv1 = eq %low, 0:bv4
              br_if %aligned, store, bad
            bad: trap_exit[{reason}]
            store: write_mem[bv32, le, align=1] %slot, 0:bv32
              ret
        }}")).render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
            (FrameContract::AbiPrivateLocals, &abi));
        assert!(text.contains(if proved { "proved: 16B stack alignment" } else { "trap[5] (exits)" }), "{text}");
        for write in ["rip = 0x1234;", "rcx = 0x5678;", "af = 0x1;"] {
            assert_eq!(text.contains(write), !proved, "{text}");
        }
    }
}

#[test]
fn normal_return_mechanics_respect_caller_pc_and_mode_reads() {
    let abi = Abi { program_counter: Some(RegId(16)), ..ABI };
    let snapshot = graph_index(&abi, vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = address(0x3000).into();
        fixture.edit_joined().calls = vec![ir_index::CallEdge {
            target: CALLEE.into(), source: address(0x3000).into(), kind: ir_index::EdgeKind::Direct,
            reads: Some(vec![16]), location: None, args: vec![],
        }];
        fixture
    }], true);
    for read in [true, false] {
        let mut f = Fixture::new(&format!("fn @caller() -> () {{
            entry: call 0:bv32, 0x2000:bv64, next
            next: {}
              ret
        }}", if read { "%pc: bv64 = read_reg[16, bv64]\nwrite_reg[0, bv64] %pc" } else { "" }));
        f.functions.insert(CALLEE, parse("fn @callee() -> () {
            entry: barrier[fence]
              write_reg[16, bv64] 0x1234:bv64
              ret
        }").unwrap());
        for index in [None, Some(&snapshot)] {
            let text = f.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, index,
                (FrameContract::AbiPrivateLocals, &abi));
            assert_eq!(text.contains("rip = 0x1234;"), read || index.is_some(), "{text}");
        }

        for equivalent in [true, false] {
            let mut f = Fixture::new(&format!("fn @caller() -> () {{
                entry: call 0:bv32, 0x2000:bv32, next
                next: {}
                  ret
            }}", if read { "%mode: bv1 = read_reg[20, bv1]\n%pc: bv32 = read_reg[15, bv32]
                %v: bv32 = select %mode, %pc, 0:bv32\nwrite_reg[0, bv32] %v" } else { "" }));
            f.functions.insert(CALLEE, parse(&format!("fn @callee(%bad: bv1) -> () {{
                entry: br_if %bad, fault, done
                fault: trap_exit[4]
                done: %lr: bv32 = read_reg[14, bv32]
                  %bit: bv1 = extract[0, bv1] %lr
                  %ctx: bv32 = zext[bv32] %bit
                  %mask: bv32 = select %bit, 0xfffffffe:bv32, 0xfffffffc:bv32
                  %target: bv32 = and %lr, %mask
                  write_reg[20, bv1] {}
                  write_reg[15, bv32] {}
                  indirect_jump %ctx, %target
            }}", if equivalent { "%bit" } else { "0:bv1" }, if equivalent { "%target" } else { "7:bv32" })).unwrap());
            let text = f.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
                (FrameContract::AbiPrivateLocals, &arch_common::abi::AAPCS));
            for write in ["t = ", "pc = "] {
                assert_eq!(text.contains(write), read || !equivalent, "{text}");
            }
        }
    }
}

#[test]
fn rip_return_demand_reaches_producers_before_tail_and_opaque_jumps() {
    let abi = Abi { program_counter: Some(RegId(16)), ..ABI };
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = ENTRY.into();
        fixture.edit_joined().indirect_sites = Some(vec![
        observer_site(ENTRY.pc, SiteKind::IndirectJump, &[address(0x3000)]),
    ]);
        fixture
    }]);
    for (exit, reader, event) in [
        ("indirect_jump 0:bv32, 0x3000:bv64", Some(true), "barrier[fence]"),
        ("indirect_jump 0:bv32, %opaque", None, "barrier[fence]"),
        ("indirect_jump 0:bv32, %opaque", None, ""),
        (TAIL_DISPATCH, Some(true), ""), (TAIL_DISPATCH, Some(false), ""),
    ] {
        for overwrite in [false, true] {
            let mut f = Fixture::new(&format!("fn @caller(%opaque: bv64) -> () {{
                entry:
                  %sp: bv64 = read_reg[4, bv64]
                  %saved: bv64 = read_reg[3, bv64]
                  %call_sp: bv64 = sub %sp, 40:bv64
                  write_reg[4, bv64] %call_sp
                  call 0:bv32, 0x2000:bv64, next
                next:
                  write_reg[4, bv64] %sp
                  write_reg[3, bv64] %saved
                  {}
                  {exit}
            }}", if overwrite { "write_reg[16, bv64] 0x5678:bv64" } else { "" })).pc(term(1), ENTRY.pc);
            f.functions.insert(CALLEE, parse(&format!("fn @producer() -> () {{
                entry: {event}
                  write_reg[16, bv64] 0x1234:bv64
                  ret
            }}")).unwrap());
            if let Some(reads) = reader {
                f.functions.insert(address(0x3000), parse(if reads {
                    "fn @reader() -> bv64 { entry: %pc: bv64 = read_reg[16, bv64]\nret %pc }"
                } else { "fn @quiet() -> () { entry: ret }" }).unwrap());
            }
            let snapshot = (exit == TAIL_DISPATCH).then_some(&index);
            let text = f.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, snapshot,
                (FrameContract::AbiPrivateLocals, &abi));
            if snapshot.is_some() { assert!(text.contains("return tail_call "), "{text}"); }
            if reader.is_none() { assert!(text.contains("jump_indirect("), "{text}"); }
            let observed = reader.unwrap_or(true);
            assert_eq!(text.contains("rip = 0x1234;"), observed && !overwrite, "{text}");
            // A tail can print the replacement as an argument assignment.
            let replacement = text.contains("rip = 0x5678;") || text.contains("rip = 0x5678:bv64");
            assert_eq!(replacement, observed && overwrite, "{text}");
        }
    }
}

#[test]
fn resident_jump_wrappers_forward_rip_reads_until_overwritten() {
    let abi = Abi { program_counter: Some(RegId(16)), ..ABI };
    for overwrite in [false, true] {
        let mut f = Fixture::new("fn @caller() -> () {
            entry: write_reg[16, bv64] 0x1234:bv64
              call 0:bv32, 0x2000:bv64, done
            done: ret
        }");
        f.functions.insert(CALLEE, parse(&format!("fn @wrapper() -> () {{
            entry: {}
              indirect_jump 0:bv32, 0x3000:bv64
        }}", if overwrite { "write_reg[16, bv64] 0x5678:bv64" } else { "" })).unwrap());
        f.functions.insert(address(0x3000), parse("fn @reader() -> bv64 {
            entry: %pc: bv64 = read_reg[16, bv64]
              ret %pc
        }").unwrap());
        let text = f.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
            (FrameContract::AbiPrivateLocals, &abi));
        assert_eq!(text.contains("rip = 0x1234;"), !overwrite, "{text}");
        assert_eq!(text.contains("rip = 0x5678;"), overwrite, "{text}");
    }
}

#[test]
fn rip_demand_flows_back_across_edges_and_stops_at_overwrites() {
    let abi = Abi { program_counter: Some(RegId(16)), ..ABI };
    for observer in ["trap_exit[5]", "trap[unimplemented]\ntrap_exit[unimplemented]",
        "%p: bv64 = read_reg[16, bv64]\nwrite_reg[0, bv64] %p\nret", "barrier[fence]\nret"] {
        let fixture = Fixture::new(&format!("fn @reaching(%bad: bv1) -> () {{
            entry:
              write_reg[16, bv64] 0x1200:bv64
              write_reg[16, bv64] 0x1204:bv64
              jump check
            check:
              br_if %bad, observe, normal
            observe:
              {observer}
            normal:
              write_reg[16, bv64] 0x1208:bv64
              ret
        }}"));
        let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
            (FrameContract::AbiPrivateLocals, &abi));
        if observer.starts_with("trap[unimplemented]") {
            // Local unmodeled instructions force verbatim L1 even in compact mode.
            assert_eq!(text.matches("write_reg[rip, bv64]").count(), 3, "{text}");
        } else {
            assert!(text.contains("rip = 0x1204;"), "{text}");
            assert!(!text.contains("0x1200:bv64") && !text.contains("0x1208:bv64"), "{text}");
        }
    }
}

#[test]
fn seeded_call_graph_observations_across_views_and_abis() {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum EdgeKind { Direct, Computed, Trampoline, Tail }
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Event { Quiet, Barrier, Read, Continuation, Produced, Failed, Unknown }
    use EdgeKind::*;
    use Event::*;
    let mut next = seeded_choices(0x41c0_ffee);
    for abi in [&ABI, &arch_common::abi::AAPCS, &arch_common::abi::O32] {
        let w = abi.pointer_width.bits();
        for edge in [Direct, Computed, Trampoline, Tail] {
            for event in [Quiet, Barrier, Read, Continuation, Produced, Failed, Unknown] {
                if edge == Tail && matches!(event, Continuation | Produced) { continue; }
                if event == Produced && !abi.open_call_flags.is_empty() { continue; }
                // Vary the length and resident prefix of a chain. A known
                // callee may itself jump back into a resident observer.
                for resident in [false, true] {
                    if resident && event == Failed { continue; } // A failed lift has no resident body.
                    // Force a snapshot-only wrapper between an O32 caller
                    // and a resident producer; the caller never writes a1.
                    if event == Produced && !resident { continue; }
                    let wraps = if event == Produced { 1 } else { usize::from(next() as u8 % 3) };
                    let leaf = address(CALLEE.pc + wraps as u64 * 0x100);
                    let flag = match fixture_isa(abi) {
                        "x86" => Some([17, 18, 19, 20, 21, 22][next() as usize % 6]),
                        "gba" => Some(16 + (next() % 4) as u16),
                        _ => None,
                    };
                    // O32 has no arithmetic flag bank. Exercise the live a1 lane.
                    let lane = flag.unwrap_or(5);
                    let width = if flag.is_some() { 1 } else { w };
                    let constant = if flag.is_some() { 1 } else { 0x5a };
                    let write = format!("write_reg[{lane}, bv{width}] {constant}:bv{width}");
                    let read = format!("%f: bv{width} = read_reg[{lane}, bv{width}]\nret %f");
                    let transfer = match edge {
                        Direct => format!("call 0:bv32, 0x2000:bv{w}, done"),
                        Computed => "call 0:bv32, %target, done".into(),
                        Trampoline => format!("call 0:bv32, 0x4000:bv{w}, done"),
                        Tail => {
                            let endian = if abi.name == "o32" { "be" } else { "le" };
                            format!("%this: bv{w} = read_reg[{}, bv{w}]
                                %table: bv{w} = read_mem[bv{w}, {endian}, align=1] %this
                                %slot: bv{w} = add %table, 16:bv{w}
                                %method: bv{w} = read_mem[bv{w}, {endian}, align=1] %slot
                                indirect_jump 0:bv32, %method", abi.args[0].0)
                        }
                    };
                    let live = matches!(event, Continuation | Produced);
                    let result = if live { format!("bv{width}") } else { "()".into() };
                    let after = if edge == Tail { String::new() } else {
                        format!("done: {}", if live { &read } else { "ret" })
                    };
                    let setup = if event == Produced { "" } else { &write };
                    let mut fixture = Fixture::new(&format!("fn @root(%target: bv{w}) -> {result} {{
                        entry: {setup}\n{transfer}\n{after}
                    }}")).pc(term(0), ENTRY.pc);
                    let mut rows = vec![{
                        let mut fixture = PublishedSummary::fixture();
                        fixture.edit_identity().entry = ENTRY.into();
                        fixture.edit_joined().indirect_sites = (edge != Direct).then(|| {
                            let kind = match edge {
                                Trampoline => SiteKind::TrampolineCall,
                                Tail => SiteKind::IndirectJump,
                                Computed => SiteKind::ComputedCall,
                                Direct => unreachable!(),
                            };
                            vec![observer_site(ENTRY.pc, kind, &[CALLEE])]
                        });
                        fixture
                    }];
                    let mut all_resident = resident;
                    for i in 0..wraps {
                        let at = address(CALLEE.pc + i as u64 * 0x100);
                        let child = address(at.pc + 0x100);
                        if event != Produced && next() & 1 == 0 {
                            fixture.functions.insert(at, parse(&format!("fn @wrapper{i}() -> () {{
                                entry: call 0:bv32, {:#x}:bv{w}, next\nnext: ret
                            }}", child.pc)).unwrap());
                        } else {
                            all_resident = false;
                            rows.push({
                                let mut fixture = PublishedSummary::fixture();
                                fixture.edit_identity().entry = at.into();
                                fixture.edit_identity().name = format!("wrapper{i}");
                                fixture.edit_joined().calls = vec![ir_index::CallEdge { kind: ir_index::EdgeKind::Direct, ..joined_edge(at.pc, child.into()) }];
                                fixture
                            });
                        }
                    }
                    let reads_flag = event == Read;
                    if resident {
                        let ty = format!("bv{width}");
                        let produced = format!("{write}\nret");
                        let (body, result) = match event {
                            Produced => (produced.as_str(), "()"),
                            Barrier => ("barrier[fence]\nret", "()"),
                            Read => (read.as_str(), ty.as_str()),
                            Unknown => ("trap_exit[unimplemented]", "()"),
                            Quiet | Continuation => ("ret", "()"),
                            Failed => unreachable!(),
                        };
                        fixture.functions.insert(leaf, parse(&format!("fn @leaf() -> {result} {{ entry: {body} }}")).unwrap());
                    } else {
                        let inputs: Vec<_> = reads_flag.then_some(lane).into_iter().collect();
                        rows.push({
                            let mut fixture = PublishedSummary::fixture();
                            fixture.edit_identity().entry = leaf.into();
                            fixture.edit_identity().name = "leaf".into();
                            fixture.edit_local().inputs = inputs.clone();
                            fixture.edit_local().direct_inputs = inputs;
                            fixture.edit_local().unmodeled = event == Unknown;
                            fixture.edit_local().unmodeled_here = event == Unknown;
                            fixture.edit_machine().effects = ir_index::EffectFlags {
                                barrier: event == Barrier, host_observer: event == Unknown, unknown_call: event == Unknown,
                                ..Default::default()
                            };
                            if let Some(error) = (event == Failed).then(|| "lift failed".into()) { fixture.fixture_failure(error); }
                            fixture
                        });
                    }
                    let matched = graph_index(abi, rows.clone(), true);
                    let mismatched = graph_index(abi, rows, false);
                    for view in fixture_views(abi) {
                        fixture.prepare_view(abi, view);
                        for (snapshot, compatible) in [(None, false), (Some(&matched), true), (Some(&mismatched), false)] {
                            let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, snapshot,
                                (FrameContract::AbiPrivateLocals, abi));
                            let root = text.split_once("fn root(").unwrap().1.split("\n}").next().unwrap();
                            let reaches = snapshot.is_some() || all_resident && edge == Direct;
                            let host = event == Barrier && reaches;
                            let case = format_args!("{edge:?}/{event:?} resident={resident} wraps={wraps} compatible={compatible}\n{text}");
                            assert_eq!(root.contains("tail_call "), edge == Tail, "{case}");
                            assert_eq!(root.contains("host observes state"), host, "{case}");
                            if flag.is_some() {
                                let failed = event == Failed && !resident && snapshot.is_some() && compatible && view == IrView::Canonical;
                                assert_eq!(root.contains(" = 0x1;") || root.contains(" = 0x1:bv1"), host || live || reads_flag && reaches || failed, "{case}");
                            } else {
                                assert!(!text.contains("arithmetic flags"), "{case}");
                                if event == Produced {
                                    let leaf = text.split_once("fn leaf(").unwrap().1.split("\n}").next().unwrap();
                                    assert_eq!(leaf.contains("$a1 = 0x5a;"), reaches, "{case}");
                                    assert!(root.contains("return ($a1);"), "{case}");
                                } else if live || reads_flag && reaches {
                                    assert!(root.contains("0x5a"), "{case}");
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn only_policy_compatible_fault_observations_are_host_evidence() {
    let mut fixture = Fixture::new("fn @caller() -> () {
        entry: write_reg[17, bv1] 1:bv1
        call 0:bv32, 0x2000:bv64, done
        done: ret
    }");
    for view in fixture_views(&ABI) {
        fixture.prepare_view(&ABI, view);
        for (frame, memory, mxcsr) in [
            (FrameContract::AbiPrivateLocals, MemoryContract::Normal, false),
            (FrameContract::StrictFlatMemory, MemoryContract::Normal, false),
            (FrameContract::AbiPrivateLocals, MemoryContract::PreciseFaults, false),
            (FrameContract::AbiPrivateLocals, MemoryContract::Normal, true),
        ] {
            for barrier in [true, false] {
                let mut contract = ir_index::SemanticContract::new(DIGEST, "x86", "win64", Default::default());
                contract.assumptions.frame = frame;
                contract.assumptions.memory = memory;
                if mxcsr { contract.assumptions.assume_default_mxcsr = ir_index::MxcsrAssumption::DefaultControlsAtOpSites; }
                let index = observer_index_with_semantics(contract, "fault visibility", vec![{
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = CALLEE.into();
                    fixture.edit_machine().effects = ir_index::EffectFlags {
                        barrier, trap: true, host_observer: true, arch_host_observer: true, ..Default::default()
                    };
                    fixture
                }]);
                let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
                let claims_host = barrier || frame == FrameContract::AbiPrivateLocals && memory == MemoryContract::Normal && !mxcsr;
                assert_eq!(text.contains("host observes state"), claims_host, "{text}");
                assert_eq!(text.contains(" = 0x1;"), claims_host, "{text}");
            }
        }
    }
}

#[test]
fn resident_candidate_reads_cross_wrappers_but_not_overwrites() {
    let x86 = Abi { program_counter: Some(RegId(16)), ..ABI };
    for (abi, reg, width) in [(&ABI, ABI.open_call_flags[0].0, 1),
        (&arch_common::abi::AAPCS, arch_common::abi::AAPCS.open_call_flags[0].0, 1), (&x86, 16, 64)] {
        let w = abi.pointer_width.bits();
        for overwrite in [false, true] {
            let mut f = Fixture::new(&format!("fn @root() -> () {{
                entry: write_reg[{reg}, bv{width}] 1:bv{width}
                call 0:bv32, 0x2000:bv{w}, done
                done: ret
            }}"));
            let write = if overwrite { format!("write_reg[{reg}, bv{width}] 0:bv{width}") } else { String::new() };
            f.functions.insert(CALLEE, parse(&format!("fn @wrapper(%target: bv{w}) -> () {{
                entry: {write}
                call 0:bv32, %target, done
                done: ret
            }}")).unwrap());
            let leaf = address(0x2100);
            f.functions.insert(leaf, parse(&format!("fn @reader() -> bv{width} {{
                entry: %f: bv{width} = read_reg[{reg}, bv{width}]\nret %f
            }}")).unwrap());
            f.provenance.insert(CALLEE, ir_core::provenance::Provenance::from([(term(0), Arc::from([SourceInst {
                address: CALLEE, bytes: Box::new([]),
            }]))]));
            let index = graph_index(abi, vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_joined().indirect_sites = Some(vec![observer_site(CALLEE.pc, SiteKind::ComputedCall, &[leaf])]);
                fixture
            }], true);
            for view in fixture_views(abi) {
                f.prepare_view(abi, view);
                for snapshot in [None, Some(&index)] {
                    let text = f.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, snapshot,
                        (FrameContract::AbiPrivateLocals, abi));
                    let root = text.split_once("fn root(").unwrap().1.split("\n}").next().unwrap();
                    assert_eq!(root.contains(" = 0x1;"), snapshot.is_some() && !overwrite, "{text}");
                    if overwrite && snapshot.is_some() { assert!(text.contains("0x0"), "{text}"); }
                }
            }
        }
    }
}

#[test]
fn returned_lanes_cross_snapshot_wrappers_and_immediate_trampolines_as_possible_only() {
    for abi in [&ABI, &arch_common::abi::AAPCS, &arch_common::abi::O32] {
        let w = abi.pointer_width.bits();
        let (reg, width) = abi.open_call_flags.first().map_or((5, w), |reg| (reg.0, 1));
        for trampoline in [false, true] {
            let mut f = Fixture::new(&format!("fn @root() -> bv{width} {{
                entry: call 0:bv32, 0x2000:bv{w}, done
                done: %f: bv{width} = read_reg[{reg}, bv{width}]\nret %f
            }}")).pc(term(0), ENTRY.pc);
            let bridge = address(0x2100);
            f.functions.insert(bridge, parse(&format!("fn @bridge() -> () {{
                entry: call 0:bv32, 0x2200:bv{w}, done
                done: ret
            }}")).unwrap());
            f.functions.insert(address(0x2200), parse(&format!("fn @producer() -> () {{
                entry: write_reg[{reg}, bv{width}] 1:bv{width}\nret
            }}")).unwrap());
            let row = if trampoline {
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = ENTRY.into();
                    fixture.edit_joined().indirect_sites = Some(vec![
                    observer_site(ENTRY.pc, SiteKind::TrampolineCall, &[bridge]),
                ]);
                    fixture
                }
            } else {
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = CALLEE.into();
                    fixture.edit_joined().calls = vec![ir_index::CallEdge {
                    kind: ir_index::EdgeKind::Direct, ..joined_edge(CALLEE.pc, bridge.into())
                }];
                    fixture
                }
            };
            let matched = graph_index(abi, vec![row.clone()], true);
            let mismatched = graph_index(abi, vec![row], false);
            for view in fixture_views(abi) {
                f.prepare_view(abi, view);
                for snapshot in [None, Some(&matched), Some(&mismatched)] {
                    let text = f.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, snapshot,
                        (FrameContract::AbiPrivateLocals, abi));
                    let producer = text.split_once("fn producer(").unwrap().1.split("\n}").next().unwrap();
                    assert_eq!(producer.contains(" = 0x1;"), snapshot.is_some(), "{text}");
                    assert!(!text.contains(" = producer("), "{text}");
                }
            }
        }
    }
}

#[test]
fn failed_snapshot_retains_the_call_push_without_asserting_a_callback_only_when_matched() {
    let abi = Abi { program_counter: Some(RegId(16)), ..ABI };
    let mut fixture = Fixture::new("fn @caller() -> () {
        entry:
            %incoming: bv64 = read_reg[4, bv64]
            %push: bv64 = sub %incoming, 8:bv64
            write_mem[bv64, le, align=1] %push, 0x1005:bv64
            write_reg[4, bv64] %push
            write_reg[16, bv64] 0x2000:bv64
            write_reg[17, bv1] 1:bv1
            call 0:bv32, 0x2000:bv64, next
        next: ret
    }").source(inst(0, 2), 0x1000, &[0xe8, 0xfb, 0xf, 0, 0])
        .source(term(0), 0x1000, &[0xe8, 0xfb, 0xf, 0, 0]);
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = CALLEE.into();
        fixture.fixture_failure("analysis failed".into());
        fixture
    }]);
    for view in fixture_views(&abi) {
        fixture.prepare_view(&abi, view);
        for snapshot in [None, Some(&index)] {
            let retain = snapshot.is_some() && view == IrView::Canonical;
            let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, snapshot,
                (FrameContract::AbiPrivateLocals, &abi));
            assert!(!text.contains("host observes state"), "{text}");
            assert_eq!(text.contains("state-retained: failed-analysis"), retain, "{text}");
            for write in ["0x1005", "rip=", "cf="] {
                assert_eq!(text.contains(write), retain, "{write}: {text}");
            }
            if retain {
                assert!(text.contains("push_return64.le(0x1005);"), "{text}");
                assert!(text.contains("commit {"), "{text}");
            }
        }
    }
}

#[test]
fn indexed_register_proofs_are_not_transferred_to_clean_or_mismatched_views() {
    for preserves in [true, false] {
        let preparation = if preserves { "" } else { "write_reg[1, bv64] 9:bv64" };
        for compatible in [true, false] {
            let mut fixture = Fixture::new(&format!("fn @caller() -> bv64 {{
                entry: {preparation}\ncall 0:bv32, 0x2000:bv64, next
                next: %x: bv64 = read_reg[1, bv64]\nret %x
            }}"));
            let row = {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_local().machine_returns = 1;
                fixture.edit_joined().indirect_sites = Some(vec![]);
                fixture.edit_transfers().preserved = if preserves { vec![1] } else { vec![] };
                fixture.edit_local().outputs = if preserves { vec![] } else { vec![1] };
                fixture.edit_transfers().must_write_regs = if preserves { vec![] } else { vec![1] };
                fixture
            };
            let index = graph_index(&ABI, vec![row], compatible);
            for view in fixture_views(&ABI) {
                fixture.prepare_view(&ABI, view);
                for snapshot in [None, Some(&index)] {
                    let proof = snapshot.is_some() && compatible && view == IrView::Canonical;
                    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, snapshot);
                    assert!(!text.contains("host observes state"), "{text}");
                    if preserves {
                        assert_eq!(text.contains("return (entry_rcx);"), proof, "{text}");
                    } else {
                        assert_eq!(text.contains("0x9"), !proof, "{text}");
                    }
                }
            }
        }
    }
}

#[test]
fn compact_image_contract_tracks_numeric_admission_not_dispatch_placement() {
    use ir_index::{ElfPlacement, ImagePlacement, PeLoaderModel, PltGotModel, RelroModel};
    let mut fixture = Fixture::new("fn @leaf() -> () { entry: ret }");
    let elf = |relro| ImagePlacement::Elf64 {
        mode: ElfPlacement::Fixed, load_base: 0, relro, pltgot: PltGotModel::BoundPltMutableResolverSlots,
    };
    let pe = ImagePlacement::Pe32Plus { load_base: 0x1000, loader: PeLoaderModel::BoundIatMutableDelayAndLoaderSlots };
    for placement in [pe, elf(RelroModel::NotAssumed), elf(RelroModel::ProtectedFullPages)] {
        fixture.placement = placement;
        fixture.readonly_contract = ReadonlyContract::LoadBound;
        let text = fixture.show(false);
        assert_eq!(text.contains("PT_LOAD/RELRO"), placement == elf(RelroModel::ProtectedFullPages), "{text}");
        assert_eq!(text.contains("load-bound IAT"), placement == pe, "{text}");
        assert_eq!(text.contains("bound imports immutable"), placement != pe, "{text}");
        for initial_data in [false, true] {
            for relro in [false, true] {
                if relro && placement != elf(RelroModel::ProtectedFullPages) { continue; }
                fixture.readonly_contract = ReadonlyContract::Eval { relro, initial_data };
                let text = fixture.show(false);
                assert!(text.contains("eval immutable mappings only; no synthetic import bytes"), "{text}");
                assert!(!text.contains("load-bound IAT") && !text.contains("bound imports immutable"), "{text}");
                assert_eq!(text.contains("RELRO"), relro, "{text}");
                assert_eq!(text.contains("initial data assumed at entry only"), initial_data, "{text}");
            }
        }
    }
}

#[test]
fn v20_bare_trap_is_not_a_host_observer_but_real_hosts_keep_state() {
    let fixture = indexed_spill_caller();
    let abi = Abi { program_counter: Some(RegId(16)), ..ABI };
    let concrete = ir_index::EffectFlags { host_observer: true, arch_host_observer: true, ..Default::default() };
    for (effects, unmodeled, open) in [
        (ir_index::EffectFlags { trap: true, ..Default::default() }, false, false),
        (ir_index::EffectFlags { trap: true, ..concrete }, false, true),
        (ir_index::EffectFlags { barrier: true, ..concrete }, false, true),
        (ir_index::EffectFlags { device_read: true, ..concrete }, false, true),
        (ir_index::EffectFlags { device_write: true, ..concrete }, false, true),
        (ir_index::EffectFlags { trap: true, trap_resumes: true, ..concrete }, false, true),
        (ir_index::EffectFlags { trap: true, unknown_call: true, host_observer: true, ..Default::default() }, false, true),
        (ir_index::EffectFlags { trap: true, host_observer: true, ..Default::default() }, true, true),
    ] {
        let host = effects.arch_host_observer;
        let index = observer_index(vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_identity().name = "indexed_trap_target".into();
            fixture.edit_machine().effects = effects;
            fixture.edit_local().unmodeled = unmodeled;
            fixture.edit_local().unmodeled_here = unmodeled;
            fixture.edit_joined().indirect_sites = Some(vec![]);
            fixture
        }]);
        for (frame, memory, strict) in [
            (FrameContract::AbiPrivateLocals, MemoryContract::Normal, false),
            (FrameContract::StrictFlatMemory, MemoryContract::Normal, false),
            (FrameContract::AbiPrivateLocals, MemoryContract::PreciseFaults, false),
            (FrameContract::AbiPrivateLocals, MemoryContract::Normal, true),
        ] {
            let conservative = frame == FrameContract::StrictFlatMemory || memory != MemoryContract::Normal || strict;
            let text = fixture.render_abi(
                &PseudoOptions { strict, ..PseudoOptions::default() },
                memory, None, Some(&index), (frame, &abi),
            );
            assert_eq!(spill_store_at(&text, "@0x1008"), conservative || host, "{text}");
            let carry = if strict { "write_reg[cf, bv1] 1:bv1;" } else { "cf=0x1:bv1" };
            let pc = if strict { "write_reg[rip, bv64]" } else { "rip=0x1010:bv64" };
            assert_eq!(text.contains(carry), conservative || host, "{text}");
            assert_eq!(text.contains(pc), conservative || host, "{text}");
            if !conservative {
                let call = text.lines().find(|line| line.contains("indexed_trap_target(")).unwrap();
                assert_eq!(call.contains("host observes state"), host, "{text}");
                assert!(!(host && call.contains("state-retained: failed-analysis")), "{text}");
                assert_eq!(call.contains("open call: arity unproved"), open, "{text}");
            }
        }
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
    write_reg[16, bv64] 4112:bv64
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
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_joined().calls = vec![ir_index::CallEdge {
                target: relay.into(), kind: ir_index::EdgeKind::Direct, source: CALLEE.into(),
                reads: None, location: None, args: vec![],
            }];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = relay.into();
                fixture.edit_joined().indirect_sites = Some(vec![
                observer_site(relay.pc, SiteKind::ComputedCall, &[CALLEE, leaf]),
            ]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = leaf.into();
                fixture.edit_machine().effects = ir_index::EffectFlags { barrier, host_observer: barrier, arch_host_observer: barrier, ..Default::default() };
                fixture
            },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(spill_store_at(&text, "@0x1008"), barrier, "{text}");
        assert_eq!(text.contains("cf=0x1:bv1"), barrier, "{text}");
    }
}

#[test]
fn record_only_indexed_tail_reaches_a_barrier() {
    let fixture = indexed_spill_caller();
    let leaf = address(0x2200);
    let mut tail = observer_site(CALLEE.pc, SiteKind::IndirectJump, &[leaf]);
    tail.source = None;
    let snapshot = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_joined().indirect_sites = Some(vec![tail]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = leaf.into();
            fixture.edit_machine().effects = ir_index::EffectFlags {
            barrier: true, host_observer: true, arch_host_observer: true, ..Default::default()
        };
            fixture
        },
    ]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&snapshot));
    assert!(spill_store_at(&text, "@0x1008") && text.contains("cf=0x1:bv1"), "{text}");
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
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_joined().indirect_sites = Some(vec![
                observer_site(source, kind, &[leaf]),
            ]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = leaf.into();
                fixture.edit_machine().effects = ir_index::EffectFlags {
                barrier: true, ..Default::default()
            };
                fixture
            },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("cf = 0x1;"), observes, "{text}");
    }
}

#[test]
fn shared_call_provenance_does_not_supply_fixed_call_arguments() {
    let mut fixture = Fixture::new("fn @caller(%p: bv1, %target: bv64) -> () {
entry:
    br_if %p, taken, skipped
taken:
    call 0:bv32, %target, done
skipped:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}");
    let source = address(0x1010);
    let fixed = address(0x3000);
    let veneer = address(0x4000);
    let bundle = Arc::from([SourceInst { address: source, bytes: [].into() }]);
    fixture.provenance.insert(ENTRY, [(term(1), Arc::clone(&bundle)), (term(2), bundle)].into());
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().calls = vec![ir_index::CallEdge {
                target: fixed.into(), kind: ir_index::EdgeKind::Direct, source: source.into(),
                reads: None, location: None, args: vec![],
            }];
            fixture.edit_joined().indirect_sites = Some(vec![
                observer_site(source.pc, SiteKind::ComputedCall, &[CALLEE]),
                observer_site(source.pc, SiteKind::TrampolineCall, &[veneer]),
            ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_local().inputs = vec![2];
            fixture.edit_local().linked_library = true;
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = veneer.into();
            fixture.edit_local().inputs = vec![1];
            fixture.edit_local().linked_library = true;
            fixture
        },
    ]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    let computed = text.lines().find(|line| line.contains("indirect(")).unwrap();
    assert!(computed.contains("rdx") && computed.contains("linked-library") && !computed.contains("rcx"), "{text}");
    let fixed = text.lines().find(|line| line.contains("sub_3000(")).unwrap();
    assert!(fixed.contains("sub_3000();") && !fixed.contains("linked-library"), "{text}");
}

#[test]
fn renumbered_computed_call_keeps_indexed_arguments_and_corroboration() {
    let mut fixture = Fixture::new("fn @caller(%p: bv1, %target: bv64) -> () {
entry:
    jump taken
taken:
    call 0:bv32, %target, done
done:
    ret
}").pc(term(1), 0x1010);
    // SMT pruning removes `skipped`, remapping the computed call to block 1.
    let bundle = &fixture.provenance[&ENTRY][&term(1)];
    fixture.discovery = Discovery::default();
    fixture.discovery.insert_standalone(ENTRY, parse("fn @caller(%p: bv1, %target: bv64) -> () {
entry:
    br_if %p, taken, skipped
skipped:
    call 0:bv32, 0x3000:bv64, done
taken:
    call 0:bv32, %target, done
done:
    ret
}").unwrap(), [(term(1), bundle.clone()), (term(2), bundle.clone())].into()).expect("verified fixture");
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(0x1010, SiteKind::ComputedCall, &[CALLEE]),
        ]);
            fixture.edit_joined().calls = vec![joined_edge(0x1010, CALLEE.into())];
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_local().inputs = vec![2];
            fixture.edit_local().linked_library = true;
            fixture
        },
    ]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    let call = text.lines().find(|line| line.contains("indirect(")).unwrap();
    assert!(call.contains("rdx = incoming(rdx)") && call.contains("linked-library")
        && call.contains("corroborated -> 0x2000 table"), "{text}");
}

#[test]
fn renumbered_trampoline_call_keeps_indexed_arguments_and_corroboration() {
    let mut fixture = Fixture::new("fn @caller(%p: bv1) -> () {
entry:
    jump taken
taken:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}").pc(term(1), 0x1010);
    use ir_core::provenance::{ExitRole, MachineOrigin, SiteOrigin as Origin};
    let origin = Origin::Original(MachineOrigin { window_address: address(0x1010), original_local_site: term(2), phase: 0 });
    let live = fixture.provenance.get_mut(&ENTRY).unwrap();
    live.set_term_origin(BlockId(1), origin, Some(ExitRole::Call));
    let mut canonical = Provenance::new();
    canonical.copy_site(live, term(1), term(2));
    fixture.discovery = Discovery::default();
    fixture.discovery.insert_standalone(ENTRY, parse("fn @caller(%p: bv1) -> () {
entry:
    br_if %p, taken, skipped
skipped:
    ret
taken:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}").unwrap(), canonical).expect("verified fixture");
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().calls = vec![ir_index::CallEdge {
                target: address(0x3000).into(), kind: ir_index::EdgeKind::Direct, source: address(0x1010).into(),
                reads: None, location: None, args: vec![],
            }, joined_edge(0x1010, CALLEE.into())];
            fixture.edit_joined().indirect_sites = Some(vec![observer_site(0x1010, SiteKind::TrampolineCall, &[CALLEE])]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_local().inputs = vec![2];
            fixture.edit_local().linked_library = true;
            fixture
        },
    ]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    let call = text.lines().find(|line| line.contains("sub_3000(")).unwrap();
    assert!(call.contains("rdx = incoming(rdx)") && call.contains("linked-library")
        && call.contains("corroborated -> 0x2000 table"), "{text}");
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
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_joined().indirect_sites = has_inventory.then(Vec::new);
                fixture.edit_joined().calls = vec![ir_index::CallEdge {
                    target: leaf.into(), kind, source: source.into(), reads: None, location: None, args: vec![],
                }];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = leaf.into();
                fixture.edit_machine().effects = ir_index::EffectFlags {
                barrier: true, host_observer: true, arch_host_observer: true, ..Default::default()
            };
                fixture
            },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("cf = 0x1;"), observes, "{text}");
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
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_joined().indirect_sites = Some(vec![
                observer_site(pc, SiteKind::ComputedCall, &[CALLEE]),
            ]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_machine().effects = ir_index::EffectFlags {
                barrier: true, host_observer: true, arch_host_observer: true, ..Default::default()
            };
                fixture
            },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("cf = 0x1;"), observes, "{text}");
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
            semantic_contract: ir_index::SemanticContract::new(DIGEST, "x86", "win64", Default::default()),
            ..Header::default()
        },
        functions: vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_identity().name = "entry".into();
                fixture.edit_identity().blocks = 3;
                fixture.edit_identity().ops = 5;
                fixture.edit_joined().calls = vec![ir_index::CallEdge { kind: ir_index::EdgeKind::IndirectField, ..joined_edge(0x1050, other) }];
                fixture.edit_joined().indirect_sites = Some(vec![IndirectRecord {
                    block: Some(1),
                    source: Some(Pc(0, 0x1050)),
                    kind: SiteKind::ComputedCall,
                    origin: SiteOrigin::Field,
                    completeness: Completeness::Corroborated,
                    location: Some(0x3090),
                    targets: vec![other],
                    reason: None,
                    evidence: IndirectEvidence::default(),
                }]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_identity().name = "fixture.dll!?get@Record@@YAXXZ".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_identity().ops = 2;
                fixture.edit_local().inputs = vec![2];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = other;
                fixture.edit_identity().name = "fixture.dll!_ZN6Record7handlerEv".into();
                fixture.edit_identity().blocks = 1;
                fixture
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
        "fn named_entry(receiver: bv64",
        "// function comment",
        "receiver->callback /* +0x128:bv64",
        "[analyst note]",
        "global_slot:bv64 /* 0x3090 */",
        "0x3000 /* readonly: \"immutable text\" */",
        "0x3008:bv64 /* .rdata: \"decoded string\" */",
        "Record::get(rdx",
        "@0x1040",
        "corroborated -> Record::handler (0x2100) field",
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
        !capped.contains("via modeled calls:") && capped.contains("corroborated -> Record::handler (0x2100)"),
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
fn repeated_dispatch_contracts_are_scoped_once_and_strict_keeps_per_site_evidence() {
    let fixture = Fixture::new("fn @dispatch(%target: bv64) -> () {
entry:
    call 0:bv32, %target, next
next:
    call 0:bv32, %target, done
done:
    ret
}").pc(term(0), ENTRY.pc).pc(term(1), ENTRY.pc + 8);
    let sites = (0..2).map(|i| {
        let mut s = observer_site(ENTRY.pc + i * 8, SiteKind::ComputedCall, &[CALLEE]);
        s.block = Some(i as u32);
        s.evidence.conditions.stack_frame = true;
        s.evidence.conditions.declared_body = true;
        s.reason = Some(IndirectReason::SingletonGlobalAssumingNoExternalRuntimeRegistrationOverride);
        s.evidence.boot_memory = Some(ir_index::BootMemory::ImmutablePayload);
        s
    }).collect();
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().indirect_sites = Some(sites);
            fixture.edit_joined().calls = vec![joined_edge(ENTRY.pc, CALLEE.into()), joined_edge(ENTRY.pc + 8, CALLEE.into())];
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_identity().name = "callback".into();
            fixture
        },
    ]);
    let render = |strict| fixture.render(&PseudoOptions { strict, ..Default::default() }, MemoryContract::Normal, None, Some(&index));
    let compact = render(false);
    assert_eq!(compact.matches("corroborated -> callback (0x2000)").count(), 2, "{compact}");
    assert_eq!(compact.matches("found in a row resting on a declared body").count(), 1);
    assert!(compact.find("[frame] ABI-conditional").unwrap() < compact.find("bb0:").unwrap());
    assert_eq!(compact.matches("[frame] [declared-contract]").count(), 2);
    assert_eq!(compact.matches("no_external_runtime_registration_override").count(), 1);
    assert_eq!(compact.matches("immutable_boot_rodata_contract").count(), 1);
    assert_eq!(compact.matches("[boot] [registration]").count(), 2);
    let strict = render(true);
    assert_eq!(strict.matches("corroborated: 1 table targets").count(), 2, "{strict}");
    assert_eq!(strict.matches("found in a row resting on a declared body").count(), 2);
    assert!(!strict.contains("[frame]") && !strict.contains("corroborated ->"));
}

#[test]
fn verbose_exhaustive_singleton_keeps_the_explicit_target_and_context() {
    let fixture = Fixture::new("fn @dispatch(%target: bv64) -> () {
entry:
    call 0:bv32, %target, done
done:
    ret
}").pc(term(0), ENTRY.pc);
    let mut record = observer_site(ENTRY.pc, SiteKind::ComputedCall, &[CALLEE]);
    record.completeness = Completeness::Exhaustive;
    record.evidence.derivation = Some(ir_index::TargetDerivation::All);
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = ENTRY.into();
        fixture.edit_joined().indirect_sites = Some(vec![record]);
        fixture
    }]);
    let render = |verbose| fixture.render(&PseudoOptions { verbose, ..Default::default() },
        MemoryContract::Normal, None, Some(&index));
    let compact = render(false);
    assert!(compact.contains("exhaustive -> 0x2000 table"), "{compact}");
    let verbose = render(true);
    assert!(verbose.contains("exhaustive: 1 table targets: sub_2000 (0x2000:c0)"), "{verbose}");
}

#[test]
fn trace_only_singleton_is_not_a_static_call_derivation() {
    let fixture = Fixture::new("fn @dispatch(%target: bv64) -> () {
entry:
    call 0:bv32, %target, done
done:
    ret
}").pc(term(0), ENTRY.pc);
    let site = observer_site(ENTRY.pc, SiteKind::ComputedCall, &[CALLEE]);
    let trace = ir_index::CallEdge { kind: ir_index::EdgeKind::TraceCall, ..joined_edge(ENTRY.pc, CALLEE.into()) };
    for (calls, supported) in [(vec![trace.clone(), joined_edge(ENTRY.pc + 1, CALLEE.into())], false),
        (vec![trace, joined_edge(ENTRY.pc, CALLEE.into())], true)] {
        let index = observer_index(vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().calls = calls;
            fixture.edit_joined().indirect_sites = Some(vec![site.clone()]);
            fixture
        }]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("corroborated ->"), supported, "{text}");
        assert_eq!(text.contains("no independent static derivation"), !supported, "{text}");
    }
}

#[test]
fn compact_dispatch_partitions_observations_and_scopes_static_premises() {
    let fixture = Fixture::new("fn @dispatch(%target: bv64) -> () {
entry:
    call 0:bv32, %target, done
done:
    ret
}").pc(term(0), ENTRY.pc);
    let mut site = observer_site(ENTRY.pc, SiteKind::ComputedCall, &[CALLEE, address(0x3000)]);
    site.evidence.conditions.stack_frame = true;
    for derived in [false, true] {
        let mut calls: Vec<_> = site.targets.iter().map(|&target| ir_index::CallEdge {
            kind: ir_index::EdgeKind::TraceCall, ..joined_edge(ENTRY.pc, target)
        }).collect();
        if derived { calls.push(joined_edge(ENTRY.pc, CALLEE.into())); }
        let index = observer_index(vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().calls = calls;
            fixture.edit_joined().indirect_sites = Some(vec![site.clone()]);
            fixture
        }]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        let call = text.lines().find(|line| line.contains("indirect(")).expect("call");
        assert_eq!(text.contains("[frame]"), derived, "{text}");
        assert_eq!(call.contains("corroborated"), derived, "{text}");
        let (proof, observation) = call.split_once("observed: ").expect("separate observation");
        assert_eq!(proof.contains("0x2000"), derived, "{text}");
        assert_eq!(observation.contains("0x2000"), !derived, "{text}");
        assert!(observation.contains("0x3000") && !observation.contains("[frame]"), "{text}");
        let strict = fixture.render(&PseudoOptions { strict: true, ..Default::default() }, MemoryContract::Normal, None, Some(&index));
        assert!(strict.contains("corroborated: 2 table targets") && !strict.contains("observed: "), "{strict}");
    }
}

#[test]
fn a_jump_certificate_cannot_name_a_call_at_the_same_pc() {
    let fixture = Fixture::new("fn @dispatch(%target: bv64) -> () {
entry:
    call 0:bv32, %target, done
done:
    ret
}").pc(term(0), ENTRY.pc);
    let call = observer_site(ENTRY.pc, SiteKind::ComputedCall, &[CALLEE]);
    let mut jump = observer_site(ENTRY.pc, SiteKind::IndirectJump, &[CALLEE]);
    jump.block = Some(1);
    jump.evidence.derivation = Some(ir_index::TargetDerivation::All);
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = ENTRY.into();
        fixture.edit_joined().indirect_sites = Some(vec![call, jump]);
        fixture.edit_joined().calls = vec![joined_edge(ENTRY.pc, CALLEE.into())];
        fixture
    }]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("no independent static derivation") && !text.contains("corroborated ->"), "{text}");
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
            header: Header { semantic_contract: ir_index::SemanticContract::new(DIGEST, "x86", "win64", Default::default()), ..Default::default() },
            functions: vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_joined().calls = vec![joined_edge(ENTRY.pc, CALLEE.into())];
                fixture.edit_joined().indirect_sites = Some(vec![IndirectRecord {
                    block: Some(0),
                    source: Some(ENTRY.into()),
                    kind: SiteKind::ComputedCall,
                    origin: SiteOrigin::Table,
                    completeness: Completeness::Corroborated,
                    location: Some(0x3090),
                    targets: vec![CALLEE.into()],
                    reason: conditions.linked_library.then_some(IndirectReason::LinkedReadonlyDispatchSlot),
                    evidence: IndirectEvidence {
                        conditions,
                        slot: conditions.linked_library.then_some(ir_index::DispatchSlot { offset: 0, vptr: Some(0) }),
                        linked_table: conditions.linked_library.then_some(0x3090),
                        ..Default::default()
                    },
                }]);
                fixture
            }, {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_local().inputs = vec![1, 3];
                fixture
            }],
            ..Default::default()
        };
        let index = CalleeIndex::from_snapshot(&snapshot, DIGEST, "x86", "win64").unwrap();
        for verbose in [false, true] {
            let text = fixture.render(&PseudoOptions { verbose, ..Default::default() }, MemoryContract::Normal, None, Some(&index));
            let line = text.lines().find(|line| line.contains("indirect(") && line.contains("(rcx = incoming(rcx), rbx);")).expect(&text);
            assert_eq!(line.matches("/*").count(), 1, "{text}");
            assert_eq!(line.matches("*/").count(), 1, "{text}");
            assert!(line.contains("arity unproved") && line.contains("corroborated -> 0x2000 table")
                && line.contains(premise), "{text}");
            assert_eq!(line.contains("from 0x3090"), verbose, "{text}");
            assert_eq!(line.matches("0x2000").count(), 1, "{text}");
        }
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
            header: Header { semantic_contract: ir_index::SemanticContract::new(DIGEST, "x86", "win64", Default::default()), ..Default::default() },
            functions: vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_identity().name = "indexed_target".into();
                fixture.edit_local().inputs = vec![2];
                fixture.edit_machine().declared = declared;
                fixture.edit_joined().declared_here = declared;
                fixture.edit_local().proved_receipt = !declared;
                fixture.edit_joined().proved_receipt_here = !declared;
                fixture.edit_local().linked_library = true;
                fixture
            }],
            ..Default::default()
        };
        let index = CalleeIndex::from_snapshot(&snapshot, DIGEST, "x86", "win64").unwrap();
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert!(text.lines().any(|line| line.contains("indexed_target(rdx = incoming(rdx));")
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
        assert!(text.contains("callee(); /* open call: arity unproved; suspected win64"), "{text}");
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
    let fixture = Fixture { functions, provenance: BTreeMap::new(), discovery,
        view: IrView::Canonical, placement: ir_index::ImagePlacement::Unmapped, readonly_contract: ReadonlyContract::Supplied };
    let snapshot = Index {
        header: Header { semantic_contract: ir_index::SemanticContract::new(DIGEST, "x86", "win64", Default::default()), ..Header::default() },
        functions: vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_identity().name = "indexed_callee".into();
                fixture.edit_local().inputs = vec![2];
                fixture.edit_local().linked_library = true;
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = external.into();
                fixture.edit_identity().name = "external".into();
                fixture.edit_local().linked_library = true;
                fixture
            },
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
        pretty.contains("entry_rcx->field_28 /* be align=8 */") && !pretty.contains("(Retypd)"),
        "{pretty}"
    );
    assert!(pretty.contains("be align=8 */; // @0x1010"), "{pretty}");
    assert!(
        pretty.contains("%2(rcx = entry_rcx); /* [O,U]; captured dispatch: entry_rcx->field_28"),
        "{pretty}"
    );
    assert!(
        pretty.contains("%6(); /* [O,U]; captured dispatch: entry_rcx->vtable_10->slot_58"),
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
fn return_flags_follow_live_callers_and_strict_flat_snapshot_reads() {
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
            semantic_contract: ir_index::SemanticContract::new(DIGEST, "x86", "win64", Default::default()),
            ..Header::default()
        },
        functions: vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_identity().name = "callee".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_identity().ops = 4;
                fixture.edit_local().outputs = vec![21];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_identity().name = "caller".into();
                fixture.edit_identity().blocks = 2;
                fixture.edit_identity().ops = 1;
                fixture.edit_joined().calls = vec![ir_index::CallEdge {
                    target: ENTRY.into(),
                    kind: ir_index::EdgeKind::Direct,
                    source: CALLEE.into(),
                    reads: Some(vec![17]),
                    location: None,
                    args: vec![],
                }];
                fixture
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
        assert!(text.contains(&format!("{flag} = ")), "{text}");
    }
    assert!(
        !text.contains("pf = ") && !text.contains("zf = "),
        "{text}"
    );
    assert!(
        text.contains("ABI-dead flags elided (assumes ABI-conforming callers)"),
        "{text}"
    );
    fixture.functions.insert(CALLEE, parse(caller).unwrap());
    let text = fixture.show(false);
    assert!(text.contains("zf = 0x1;") && text.contains("zf = callee();"), "{text}");
}

#[test]
fn caller_snapshots_observe_return_flags_before_overwrite() {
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
        assert_eq!(text.contains("zf = 0x1;"), continuation != "ret", "{text}");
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
        ("fn @terminal_fault() -> () { entry: trap[4]\ntrap_exit[4] }", None, false),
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
        assert_eq!(text.contains("cf = 0x1;"), observes_flags, "{text}");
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
    assert!(text.contains("cf = indirect(") && text.contains("read_reg<bv1>(cf)"), "{text}");
}

#[test]
fn observed_flags_follow_resolved_tail_transfers() {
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
        assert_eq!(text.contains("cf = 0x1;"), load.contains("const"), "{text}");
        assert!(!text.contains("cf:bv1 = 0x0:bv1;"), "{text}");
        assert!(!text.contains("zf:bv1 = "), "{text}");
    }
}

#[test]
fn return_flag_propagation_stops_at_continuation_overwrites() {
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
        assert_eq!(text.contains("cf = 0x1;"), setup.is_empty() && overwrite.is_empty(), "{text}");
        assert_eq!(text.contains("cf = leaf();"), setup.is_empty() && overwrite.is_empty(), "{text}");
        assert!(!text.contains("zf:bv1 = "), "{text}");
    }
}

#[test]
fn known_later_call_reads_keep_the_producers_flag_output() {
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
        let observed = setup.is_empty() && overwrite.is_empty();
        assert_eq!(text.contains("cf = 0x1;"), observed, "{text}");
        assert_eq!(text.contains("cf = producer();"), observed, "{text}");
    }
}

#[test]
fn linked_tail_transfers_keep_the_flag_the_caller_reads() {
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
    fixture.provenance.insert(address(0x3000), ir_core::provenance::Provenance::from([(term(0), bundle.clone()), (term(1), bundle)]));
    fixture.functions.insert(CALLEE, parse(
        "fn @leaf() -> () {\nentry:\nwrite_reg[17, bv1] 1:bv1\nwrite_reg[20, bv1] 0:bv1\nret\n}",
    ).unwrap());
    let text = fixture.show(false);
    assert!(text.contains("zf = 0x0;") && text.contains("zf = outer();"), "{text}");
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
            // The compact call syntax cannot express an alignment check.
            assert!(text.contains("/* le align=8 */"), "{text}");
            assert!(text.lines().any(|line| line.trim_start().starts_with(&format!("%{capture}("))
                && line.contains(&format!("captured dispatch: receiver->{shape}"))), "{text}");
            let mut plain = fixture;
            for inst in &mut plain.functions.get_mut(&ENTRY).unwrap().blocks[0].insts {
                if let Op::ReadMem(access) = &mut inst.op { access.align = 1; }
            }
            let text = plain.render(&PseudoOptions::default(), MemoryContract::Normal, Some(&Overlay), None);
            if change.is_empty() {
                assert!(text.lines().any(|line| line.trim_start().starts_with(&format!("receiver->{shape}("))), "{text}");
            } else {
                assert!(text.lines().any(|line| line.trim_start().starts_with(&format!("%{capture}("))
                    && line.contains(&format!("captured dispatch: receiver->{shape}"))), "{text}");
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
            "fn @field() -> bv64 {{
entry:
    %base: bv64 = read_reg[1, bv64]
    {change}
    %addr: bv64 = add %base, 0x128:bv64
    %value: bv64 = read_mem[bv64, le, align=1] %addr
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
            text.contains("= receiver->callback /* +0x128:bv64 (overlay)"),
            "{text}"
        );
        assert!(!text.contains("rcx->callback"), "{text}");
    }
}

mod anchored_locals {
    use super::*;
    use ir_index::overlay::{
        AbiParamAnchor, AnchoredLocal, FrameSlotAnchor, LocalAnchor, MachineOriginAnchor,
        Overlay, OverlayProvenance, Stamped, pc_key,
    };
    use ir_report::pseudo::render_pseudo_json_to_string;
    use serde_json::Value;

    fn fixture() -> Fixture {
        Fixture::new("fn @slots() -> bv64 {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %arg: bv64 = read_reg[1, bv64]
    %a: bv64 = sub %sp, 16:bv64
    %b: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %a, %arg
    write_mem[bv64, le, align=1] %b, 42:bv64
    %x: bv64 = read_mem[bv64, le, align=1] %a
    %y: bv64 = read_mem[bv64, le, align=1] %b
    %sum: bv64 = xor %x, %y
    ret %sum
}").pc(Site::Inst(BlockId(0), 4), 0x1004)
    }

    pub(super) fn local(offset: i64, name: &str) -> AnchoredLocal {
        AnchoredLocal {
            body_id: None,
            anchor: LocalAnchor::Frame(FrameSlotAnchor { entry_sp_offset: offset, width_bits: 64, scope_end_offset: None }),
            name: Stamped::new(name.into(), OverlayProvenance::Analyst),
            type_hint: None, enum_ref: None, comment: None,
        }
    }

    fn param(name: &str) -> AnchoredLocal {
        AnchoredLocal { anchor: LocalAnchor::AbiParam(AbiParamAnchor { reg: "rcx".into() }), ..local(0, name) }
    }

    pub(super) fn overlay(locals: Vec<AnchoredLocal>) -> Overlay {
        let mut overlay = Overlay::new(DIGEST).unwrap();
        overlay.functions.entry(pc_key(ENTRY.into()).to_string()).or_default().locals = locals;
        overlay
    }

    fn render(input: &Input<'_>, overlay: Option<&dyn PresentationOverlay>, strict: bool) -> (String, String) {
        let opts = PseudoOptions { strict, ..Default::default() };
        (render_pseudo_to_string(input, &opts, overlay).unwrap(),
            render_pseudo_json_to_string(input, &opts, overlay).unwrap())
    }

    fn function(json: &str) -> Value {
        serde_json::from_str::<Value>(json).unwrap()["functions"][0].take()
    }

    #[test]
    fn exact_and_remapped_names_reach_accesses_and_parameters_but_not_strict_output() {
        let f = fixture();
        f.with_prepared(MemoryContract::Normal, None, |input| {
            let id = input.functions.body_id(&ENTRY).unwrap();
            let mut hex = String::new();
            for byte in id.digest() { write!(hex, "{byte:02X}").unwrap(); }
            assert_ne!(hex, hex.to_ascii_lowercase());
            let mut exact = local(-16, "saved_input");
            exact.body_id = Some(hex);
            let mut remap = local(-8, "answer");
            remap.body_id = Some("00".repeat(32));
            let param = param("input_word");
            let mut machine = local(0, "never_attached");
            machine.anchor = LocalAnchor::MachineOrigin(MachineOriginAnchor {
                window_pc: 0x1004, window_ctx: 0, local_site: 0, phase: 0, op_ordinal: 0, width_bits: 64,
            });
            let overlay = overlay(vec![exact, remap, param, local(-24, "missing"), machine]);
            let (text, json) = render(input, Some(&overlay), false);
            let doc = function(&json);
            let notes = &doc["overlay"]["local_resolutions"];
            assert_eq!(notes[0]["status"], "exact", "{text}");
            assert_eq!(notes[1]["status"], "remapped");
            assert_eq!(notes[2]["status"], "remapped");
            for i in [3, 4] {
                assert_eq!(notes[i]["status"], "orphaned");
                assert_eq!(notes[i]["reason"], "not-found");
            }
            for expected in ["; exact", "; remapped", "; orphaned (NotFound)", "bv64 saved_input", "bv64 answer", "input_word: bv64"] {
                assert!(text.contains(expected), "{expected}: {text}");
            }
            assert!(!text.contains("local_0") && !text.contains("local_8"), "{text}");
            assert_eq!(text.matches("never_attached").count(), 1);
            let params = doc["params"].as_array().unwrap();
            assert!(params.iter().any(|p| p["reg"] == "rcx" && p["alias"] == "input_word"), "{params:?}");
            let insts: Vec<_> = doc["nodes"].as_array().unwrap().iter()
                .filter(|node| node["kind"] == "statement" && node["block"] == 0).collect();
            for (i, name) in [(4, "saved_input"), (5, "answer"), (6, "saved_input"), (7, "answer")] {
                assert_eq!(insts[i]["access"]["local_name"], name, "{}", insts[i]);
            }
            let default = render(input, None, false);
            assert!(default.0.contains("bv64 local_0") && default.0.contains("bv64 local_8"), "{}", default.0);
            let empty = Overlay::new(DIGEST).unwrap();
            let mut unrelated = Overlay::new(DIGEST).unwrap();
            unrelated.functions.entry(pc_key(CALLEE.into()).to_string()).or_default().locals.push(local(-16, "unused"));
            let blank = render(input, Some(&empty), false);
            assert_eq!(blank.0, default.0);
            assert_eq!(render(input, Some(&unrelated), false), blank);
            assert!(!blank.1.contains("local_resolutions") && !default.1.contains("local_name"));
            assert_eq!(render(input, Some(&overlay), true), render(input, None, true));
        });
    }

    #[test]
    fn missing_body_orphans_only_bound_slots_and_keeps_the_original_displacement_base() {
        let mut bound = local(-8, "wrong_body");
        bound.body_id = Some("aa01".into());
        let overlay = overlay(vec![local(-16, "saved_input"), bound]);
        // The raw function table has the same two frame slots but no BodyId.
        let text = fixture().render(&PseudoOptions::default(), MemoryContract::Normal, Some(&overlay), None);
        assert!(text.contains("wrong_body body=aa01 [overlay:analyst]; orphaned (MissingBody)"), "{text}");
        assert!(text.contains("bv64 saved_input") && text.contains("bv64 local_8"), "{text}");
        assert!(!text.contains("bv64 wrong_body") && !text.contains("bv64 local_0"), "{text}");
        assert!(text.contains("// local_N: entry rsp-0x10 + hex byte offset N"), "{text}");
    }

    #[test]
    fn implicit_spill_does_not_keep_a_dangling_local_legend() {
        let f = Fixture::new("fn @spill(%value: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %spill: bv64 = sub %sp, 8:bv64
    %slot: bv64 = sub %sp, 16:bv64
    write_mem[bv64, le, align=1] %spill, %saved
    write_reg[4, bv64] %slot
    write_reg[3, bv64] %value
    write_mem[bv64, le, align=1] %slot, %value
    %restored: bv64 = read_mem[bv64, le, align=1] %spill
    write_reg[3, bv64] %restored
    %addr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    write_reg[0, bv64] %value
    indirect_jump 0:bv32, %addr
}");
        let overlay = overlay(vec![local(-16, "payload")]);
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, Some(&overlay), None);
        assert!(text.contains("implicit for: rbx") && text.contains("bv64 payload"), "{text}");
        assert!(!text.contains("local_N:") && !text.contains("local_8"), "{text}");
    }

    #[test]
    fn abi_and_frame_claims_cannot_share_a_name() {
        fixture().with_prepared(MemoryContract::Normal, None, |input| {
            let overlay = overlay(vec![param("shared"), local(-8, "shared")]);
            let (text, json) = render(input, Some(&overlay), false);
            let doc = function(&json);
            let notes = doc["overlay"]["local_resolutions"].as_array().unwrap();
            assert_eq!(notes.len(), 2);
            assert!(notes.iter().all(|n| n["reason"] == "name-collision"), "{notes:?}");
            assert!(text.contains("entry_rcx: bv64") && text.contains("bv64 local_8"), "{text}");
        });
    }

    #[test]
    fn synthesized_loop_control_cannot_be_shadowed_by_an_anchor_or_parameter_alias() {
        let f = Fixture::new("fn @count() -> bv64 {
entry:
    %initial: bv64 = read_reg[1, bv64]
    jump head(%initial)
head(%i: bv64):
    %next: bv64 = sub %i, 1:bv64
    %more: bv1 = ne %next, 0:bv64
    br_if %more, head(%next), done(%i)
done(%last: bv64):
    ret %last
}");
        f.with_prepared(MemoryContract::Normal, None, |input| {
            let bound = overlay(vec![param("bb1")]);
            let (text, json) = render(input, Some(&bound), false);
            let doc = function(&json);
            let note = &doc["overlay"]["local_resolutions"][0];
            assert_eq!(note["status"], "orphaned", "{text}");
            assert_eq!(note["reason"], "reserved-name");
            assert!(text.contains("orphaned (ReservedName)") && text.contains("entry_rcx: bv64"), "{text}");
            assert!(text.contains("loop {") && text.contains("continue bb1("), "{text}");
            assert_eq!(render(input, Some(&bound), true), render(input, None, true));

            let mut alias = overlay(Vec::new());
            alias.functions.get_mut(&pc_key(ENTRY.into()).to_string()).unwrap()
                .param_names.insert("rcx".into(), Stamped::new("bb1".into(), OverlayProvenance::Analyst));
            let (text, json) = render(input, Some(&alias), false);
            assert!(text.contains("entry_rcx: bv64") && !text.contains("bb1: bv64"), "{text}");
            assert!(function(&json)["params"][0]["alias"].is_null());
            let distinct = overlay(vec![param("bb1x")]);
            assert!(render(input, Some(&distinct), false).0.contains("bb1x: bv64"));
        });
    }

    #[test]
    fn ambiguous_names_and_storage_claims_never_bind_by_input_order() {
        fixture().with_prepared(MemoryContract::Normal, None, |input| {
            let mut competing = local(-16, "stale");
            competing.body_id = Some("ab".repeat(32));
            for (locals, reason) in [
                (vec![local(-16, "duplicate"), local(-8, "duplicate")], "name-collision"),
                (vec![competing, local(-16, "other")], "name-collision"),
                (vec![local(-8, "arg_label")], "name-collision"),
                (vec![param("alternate_rcx")], "name-collision"),
                (vec![local(-8, "_Atomic"), local(-16, "nullptr")], "reserved-name"),
                (vec![local(-8, "_Complex"), local(-16, "_Noreturn")], "reserved-name"),
                (vec![local(-8, "_BitInt"), local(-16, "typeof_unqual")], "reserved-name"),
                (vec![local(-8, "_Imaginary"), local(-16, "_Decimal32")], "reserved-name"),
                (vec![local(-8, "_Decimal64"), local(-16, "_Decimal128")], "reserved-name"),
                (vec![local(-8, "entry_rcx"), local(-16, "rbx")], "reserved-name"),
                (vec![local(-8, "if"), local(-16, "local_8")], "reserved-name"),
                (vec![local(-8, "not-valid"), local(-16, "xs::name")], "invalid-identifier"),
            ] {
                let mut overlay = overlay(locals);
                overlay.functions.get_mut(&pc_key(ENTRY.into()).to_string()).unwrap()
                    .param_names.insert("rcx".into(), Stamped::new("arg_label".into(), OverlayProvenance::Analyst));
                let (text, json) = render(input, Some(&overlay), false);
                let doc = function(&json);
                let notes = doc["overlay"]["local_resolutions"].as_array().unwrap();
                assert!(!notes.is_empty() && notes.iter().all(|n| n["status"] == "orphaned" && n["reason"] == reason),
                    "{reason}: {notes:?}\n{text}");
                assert!(text.contains("bv64 local_0") && text.contains("bv64 local_8") && text.contains("arg_label: bv64"), "{text}");
                assert!(!json.contains("\"local_name\""));
            }
        });
    }

    #[test]
    fn overlapping_extents_and_distinct_webs_are_not_one_variable() {
        for offset in [8, 12] {
            let f = Fixture::new(&format!("fn @reuse() -> bv64 {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %a: bv64 = sub %sp, 8:bv64
    %b: bv64 = sub %sp, {offset}:bv64
    write_mem[bv64, le, align=1] %a, 11:bv64
    %x: bv64 = read_mem[bv64, le, align=1] %a
    write_mem[bv64, le, align=1] %b, 42:bv64
    %y: bv64 = read_mem[bv64, le, align=1] %b
    %sum: bv64 = add %x, %y
    ret %sum
}}"));
            let overlay = overlay(vec![local(-8, "single_var")]);
            f.with_prepared(MemoryContract::Normal, None, |input| {
                let (text, json) = render(input, Some(&overlay), false);
                assert_eq!(function(&json)["overlay"]["local_resolutions"][0]["reason"], "overlapping-lifetime", "{text}");
                assert_eq!(text.matches("single_var").count(), 1, "{text}");
                assert!(text.contains("orphaned (OverlappingLifetime)"), "{text}");
                assert!(text.contains(if offset == 8 { "bv64 local_0" } else { "*(bv64*)" }), "{text}");
            });
        }
    }
}

#[test]
fn phase60_5_presentation_hints_enums_and_strict_suppression() {
    use ir_index::overlay::{
        AbiParamAnchor, AnchoredLocal, EnumDef, FrameSlotAnchor, LocalAnchor, Overlay as DiskOverlay,
        OverlayProvenance, ReturnLaneHint, Stamped,
    };
    let mut ov = DiskOverlay::new(&"01".repeat(20)).expect("overlay");
    let fn_note = ov.functions.entry(ir_index::overlay::pc_key(ENTRY.into()).to_string()).or_default();
    fn_note.return_hint = Some(Stamped::new(
        ReturnLaneHint { name: Some("status".into()), type_hint: Some("u32".into()), enum_ref: Some("Flags".into()) },
        OverlayProvenance::Analyst,
    ));
    fn_note.locals.push(AnchoredLocal {
        body_id: None,
        anchor: LocalAnchor::Frame(FrameSlotAnchor { entry_sp_offset: -16, width_bits: 32, scope_end_offset: None }),
        name: Stamped::new("count".into(), OverlayProvenance::Analyst),
        type_hint: None, enum_ref: None, comment: None,
    });
    fn_note.locals.push(AnchoredLocal {
        body_id: None,
        anchor: LocalAnchor::AbiParam(AbiParamAnchor { reg: "rcx".into() }),
        name: Stamped::new("ctx".into(), OverlayProvenance::Analyst),
        type_hint: None, enum_ref: None, comment: None,
    });
    let mut members = std::collections::BTreeMap::new();
    members.insert(1, Stamped::new("FLAG_A".into(), OverlayProvenance::Analyst));
    members.insert(2, Stamped::new("FLAG_B".into(), OverlayProvenance::Analyst));
    ov.enums.insert("Flags".into(), EnumDef { width: 32, bitflags: true, members });

    let f = Fixture::new("fn @check(%v: bv32) -> bv32 {
entry:
    %masked: bv32 = and %v, 0x81:bv32
    %same: bv1 = eq %masked, 0x81:bv32
    %res: bv32 = select %same, 0x1:bv32, 0x0:bv32
    ret %res
}");
    let normal = f.render(&PseudoOptions::default(), MemoryContract::Normal, Some(&ov), None);
    assert!(normal.contains("return hint: name=status type=u32 enum=Flags [overlay]"), "{normal}");
    assert!(normal.contains("local hint: frame[entry_sp-0x10:bv32] = count [overlay:analyst]"), "{normal}");
    assert!(normal.contains("local hint: abi[rcx] = ctx [overlay:analyst]"), "{normal}");
    assert!(normal.contains("FLAG_A | 0x80 (overlay: Flags)"), "{normal}");
    assert!(normal.contains(" & 0x81)") && normal.contains(" == 0x81)"), "{normal}");
    let strict = f.render(&PseudoOptions { strict: true, ..PseudoOptions::default() }, MemoryContract::Normal, Some(&ov), None);
    assert!(!strict.contains("return hint:"), "{strict}");
    assert!(!strict.contains("local hint:"), "{strict}");
    assert!(!strict.contains("FLAG_A | 0x80"), "{strict}");
    // Legacy width-0 struct_access fallback is gone: default trait returns None.
    struct OnlyField;
    impl PresentationOverlay for OnlyField {
        fn struct_field(&self, _hint: &str, _offset: i64) -> Option<(&str, Option<&str>)> {
            Some(("wrong", None))
        }
    }
    assert!(OnlyField.struct_access("S", 0, 32, ir_core::ast::Endian::Little).is_none());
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
    assert_eq!(text.matches("O=open arity (win64)").count(), 1, "{text}");
    assert!(text.contains("(rcx); /* [O,U]"), "{text}");
    assert!(text.contains(")(); /* [O,U]"), "{text}");
    assert_eq!(text.matches("read_input[0, bv16]()").count(), 1, "{text}");
    assert!(!text.contains("af = "), "{text}");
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
    assert!(text.contains("indirect(0x0:bv32, %0)(); /* open call: arity unproved; suspected win64"), "{text}");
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
    assert!(setup.contains("rax = 0x1;") && call.contains("(xmm0 = "), "{text}");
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
        let (expected, result) = if setup.is_empty() {
            ("%1: bv64 = read_reg<bv64>(rax);", "return (%1);")
        } else {
            ("%2: bv64 = (rax + 1);", "return (%2);")
        };
        assert!(before.contains(expected) && call.contains(result) && !call.contains("rax:bv64"), "{text}");
    }
}

#[test]
fn multi_use_call_result_is_captured_before_a_clobbering_continuation() {
    let mut fixture = Fixture::new("fn @caller(%out: bv64) -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    %first: bv64 = read_reg[0, bv64]
    write_mem[bv64, le, align=1] %out, %first
    %derived: bv64 = add %first, 1:bv64
    call 0:bv32, 0x2100:bv64, done(%derived)
done(%old: bv64):
    ret %old
}");
    for (addr, name, result) in [(CALLEE, "producer", 7), (address(0x2100), "overwrite", 29)] {
        fixture.functions.insert(addr, parse(&format!("fn @{name}() -> () {{
entry:
    write_reg[0, bv64] {result}:bv64
    ret
}}")).unwrap());
    }
    let text = fixture.show(false);
    let caller = text.split("fn producer(").next().unwrap();
    let (capture, after) = caller.split_once("overwrite(").unwrap();
    assert!(capture.contains("*(bv64*)(%0) = rax;") && capture.contains("%2: bv64 = (rax + 1);")
        && after.contains("return (%2);") && !after.contains("rax:bv64"), "{text}");
}

#[test]
fn structured_arm_substitutes_its_constant_parameter() {
    let text = Fixture::new("fn @structured(%cond: bv1, %addr: bv64) -> () {
entry:
    br_if %cond, arm(42:bv64), done
arm(%v: bv64):
    write_mem[bv64, le, align=1] %addr, %v
    jump done
done:
    ret
}").show(false);
    assert!(text.contains("if (%0)") && text.contains(" = 0x2a:bv64;")
        && !text.contains("bb1(") && !text.contains("%2"), "{text}");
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
fn flag_projection_requires_an_exact_undefined_flags_encoding() {
    for bytes in [&[][..], &[0x90], &[0x85], &[0x85, 0xc0, 0x90]] {
        let text = Fixture::new("fn @synthetic() -> () {
entry:
    %u: bv16 = read_input[0, bv16]
    %af: bv1 = extract[0, bv1] %u
    jump done(%af)
done(%bit: bv1):
    write_reg[19, bv1] %bit
    ret
}").source(inst(0, 0), 0x1010, bytes).show(false);
        assert!(text.contains("read_input[0, bv16]()") && !text.contains("af:bv1 ="), "{text}");
    }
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
    let disclosure = "x86: dead undefined-flag inputs may be elided";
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
    assert!(text.contains("rdx = 0x8;"), "{text}");
    assert!(text.contains(")(); /* open call: arity unproved; suspected win64"), "{text}");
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
    assert!(text.contains("variadic(rax = 0x1:bv64);") && !text.contains("open call: arity unproved"), "{text}");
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
        && line.contains(")(); /* open call: arity unproved; suspected win64")), "{text}");
}

#[test]
fn a_custom_eight_byte_entry_alignment_does_not_prove_a_sixteen_byte_spill() {
    let fixture = Fixture::new("fn @spill(%value: bv64) -> () {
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
}");
    let custom = Abi { entry_stack: None, ..ABI };
    let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        (FrameContract::AbiPrivateLocals, &custom));
    assert!(text.contains("align=16") && text.contains("return;"), "{text}");
    let win64 = fixture.show(false);
    assert!(!win64.contains("align=16") && win64.contains("return;"), "{win64}");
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
    assert!(spill_store_at(&text, "@0x1010"), "{text}");
    assert!(text.contains("trap_exit[unimplemented]") && text.contains("jump_indirect("), "{text}");
}

#[test]
fn callee_fp_fault_preserves_incoming_flags_under_conservative_frame_contract() {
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
    for frame in [FrameContract::AbiPrivateLocals, FrameContract::StrictFlatMemory] {
        let text = fixture.render_frame(&PseudoOptions::default(), MemoryContract::Normal, None, None, frame);
        let (before, _) = text.split_once("callee();").unwrap();
        assert_eq!(before.contains("zf = 0x1;"), frame == FrameContract::StrictFlatMemory, "{text}");
    }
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
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = CALLEE.into();
        fixture.edit_identity().name = "wrapper".into();
        fixture.edit_machine().declared = true;
        fixture.edit_joined().declared_here = true;
        fixture
    }]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.lines().any(|line| line.contains("wrapper(rcx")
        && line.contains("open call: arity unproved; suspected win64")), "{text}");
}

#[test]
fn open_call_outputs_follow_live_continuation_reads() {
    let fixture = Fixture::new("fn @caller(%target: bv64, %cond: bv1, %addr: bv64) -> () {
entry:
    call 0:bv32, %target, next
next:
    br_if %cond, first, second
first:
    %a: bv64 = read_reg[0, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %sum: bv64 = add %a, %saved
    write_mem[bv64, le, align=1] %addr, %sum
    ret
second:
    write_reg[0, bv64] 0:bv64
    %b: bv64 = read_reg[2, bv64]
    %c: bv1 = read_reg[17, bv1]
    write_mem[bv64, le, align=1] %addr, %b
    br_if %c, one, zero
one:
    barrier[1]
    ret
zero:
    ret
}");
    let text = fixture.show(false);
    assert!(text.contains("(rax, rdx, cf) = indirect(") && text.contains("ABI preservation assumed"), "{text}");
    let strict = fixture.show(true);
    assert!(!strict.contains("assumed preserved:") && !strict.contains(") = indirect("), "{strict}");
}

#[test]
fn complete_callee_reads_non_abi_ports_and_only_writes_observed_outputs() {
    let mut fixture = Fixture::new("fn @caller(%out: bv64) -> () {
entry:
    write_reg[3, bv64] 7:bv64
    call 0:bv32, 0x2000:bv64, next
next:
    %changed: bv64 = read_reg[2, bv64]
    %preserved: bv64 = read_reg[0, bv64]
    %sum: bv64 = add %changed, %preserved
    write_mem[bv64, le, align=1] %out, %sum
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @helper() -> () {
entry:
    %extra: bv64 = read_reg[3, bv64]
    write_reg[2, bv64] %extra
    ret
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("rdx = helper(rbx = 0x7:bv64);") && !text.contains("open call: arity unproved"), "{text}");
    assert!(text.lines().any(|line| line.contains("rdx =") && line.contains("rbx")), "{text}");
}

#[test]
fn open_call_keeps_entry_ports_only_in_the_prepared_bank() {
    let fixture = Fixture::new("fn @caller(%target: bv64) -> () {
entry:
    write_reg[24, bv128] 7:bv128
    call 0:bv32, %target, done
done:
    ret
}");
    for (layout, entry) in [(ArgBankLayout::Independent, false), (ArgBankLayout::PositionalPaired, true)] {
        let abi = Abi { fp_args: &[RegId(25), RegId(24)], arg_banks: layout, ..ABI };
        let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
            (FrameContract::AbiPrivateLocals, &abi));
        assert_eq!(text.contains("rcx = incoming(rcx)"), entry, "{text}");
        assert_eq!(text.contains("r#25 = incoming(r#25)"), !entry, "{text}");
        assert!(text.contains("xmm0 = 0x7:bv128"), "{text}");
    }
}

#[test]
fn unused_machine_origin_flag_input_is_discarded_without_discarding_data_input() {
    let fixture = Fixture::new("fn @flags() -> bv64 {
entry:
    %f: bv16 = read_input[0, bv16]
    %v: bv64 = read_input[1, bv64]
    ret %v
}").source(inst(0, 0), 0x1010, &[0x85, 0xc0]);
    let text = fixture.show(false);
    assert!(!text.contains("read_input[0, bv16]()") && text.contains("read_input[1, bv64]()"), "{text}");
    assert!(fixture.show(true).contains("read_input[0, bv16];"));
}

#[test]
fn mxcsr_status_elision_preserves_control_guards_and_real_status_reads() {
    let commit = "write_reg[23, bv32] %combined";
    for (result, before, observed) in [("%rounding", false, false), ("%rounding", true, true),
        ("%status", false, true), ("%status", true, true)] {
        let fixture = Fixture::new(&format!("fn @state(%bits: bv6) -> bv1 {{
entry:
    %saved: bv32 = read_reg[23, bv32]
    %sticky: bv32 = zext[bv32] %bits
    %combined: bv32 = or %saved, %sticky
    {}
    %mask: bv32 = and %combined, 0xffff9fc0:bv32
    %ok: bv1 = eq %mask, 0x1f80:bv32
    br_if %ok, done, unsupported
unsupported:
    trap_exit[fp_control_state]
done:
    {}
    %actual: bv32 = read_reg[23, bv32]
    %rounding: bv1 = extract[13, bv1] %actual
    %status: bv1 = extract[0, bv1] %actual
    ret {result}
}}", if before { commit } else { "" }, if before { "" } else { commit }));
        let text = fixture.show(false);
        assert!(text.contains("require_default_mxcsr("), "{text}");
        assert_eq!(text.contains("MXCSR sticky writes: 1 elided, 0 retained"), !observed, "{text}");
        assert_eq!(text.contains("mxcsr = "), observed, "{text}");
        assert!(fixture.show(true).contains("write_reg[mxcsr, bv32]"));
    }
}

#[test]
fn virtual_tail_requires_the_entry_stack_and_intact_return_address() {
    for (restore, tail) in [("write_reg[4, bv64] %sp", true), ("", false),
        ("write_reg[4, bv64] %sp\nwrite_mem[bv64, le, align=1] %sp, 0:bv64", false)]
    {
        let fixture = Fixture::new(&format!("fn @tail() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %local: bv64 = sub %sp, 32:bv64
    write_reg[4, bv64] %local
    %this: bv64 = read_reg[1, bv64]
    %table: bv64 = read_mem[bv64, le, align=1] %this
    %slot: bv64 = add %table, 16:bv64
    %target: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[2, bv64] 0:bv64
    {restore}
    indirect_jump 0:bv32, %target
}}"));
        let abi = Abi { callee_saved: &[RegId(3), RegId(4)], ..ABI };
        let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
            (FrameContract::AbiPrivateLocals, &abi));
        assert_eq!(text.contains("return tail_call "), tail, "{text}");
        assert_eq!(text.contains("jump_indirect("), !tail, "{text}");
        if tail { assert!(text.contains("rcx = entry_rcx, rdx = 0x0:bv64") && !text.contains("rsp:bv64 ="), "{text}"); }
        assert!(fixture.show(true).contains("jump_indirect("));
    }
}

#[test]
fn latch_with_live_backedge_bindings_updates_only_the_continuing_edge() {
    let text = Fixture::new("fn @count(%initial: bv64) -> bv64 {
entry:
    jump loop(%initial)
loop(%i: bv64):
    %next: bv64 = sub %i, 1:bv64
    %more: bv1 = ne %next, 0:bv64
    br_if %more, loop(%next), done(%i)
done(%last: bv64):
    ret %last
}").show(false);
    assert_eq!(text.matches("bb1(%1: bv64):").count(), 1, "{text}");
    assert!(text.contains("bind bb1(%0);") && text.contains("continue bb1((%1 - 1));"), "{text}");
    assert!(text.contains("break;") && !text.contains("while (") && text.contains("return (%1);")
        && !text.contains("goto bb1("), "{text}");
}

#[test]
fn multi_exit_and_effectful_pretest_loops_keep_gotos() {
    for (header, end, extra) in [
        ("", "br_if %second, test, early", "early:\n    barrier[2]\n    ret"),
        ("barrier[3]", "jump test", ""),
    ] {
        let text = Fixture::new(&format!("fn @walk(%first: bv1, %second: bv1) -> () {{
entry:
    jump test
test:
    {header}
    br_if %first, body, done
body:
    barrier[1]
    {end}
{extra}
done:
    ret
}}")).show(false);
        assert!(text.contains("goto bb1;") && text.contains("goto bb2;")
            && !text.contains("while (") && !text.contains("do {") && !text.contains("break;"), "{text}");
    }
}

#[test]
fn modeled_callee_control_reads_do_not_observe_caller_mxcsr_status() {
    let mut fixture = Fixture::new("fn @caller(%bits: bv6) -> () {
entry:
    %state: bv32 = read_reg[23, bv32]
    %sticky: bv32 = zext[bv32] %bits
    %merged: bv32 = or %state, %sticky
    write_reg[23, bv32] %merged
    call 0:bv32, 0x2000:bv64, next
next:
    ret
}");
    for (bit, mask, observed) in [(0, 0x3f, true), (13, 0xffc0, false), (0, 0xffc0, false)] {
        fixture.functions.insert(CALLEE, parse(&format!("fn @reader() -> bv1 {{
entry:
    %state: bv32 = read_reg[23, bv32]
    %keep: bv32 = and %state, {mask}:bv32
    %wide: bv64 = zext[bv64] %keep
    %bit: bv1 = extract[{bit}, bv1] %wide
    ret %bit
}}")).unwrap());
        let text = fixture.show(false);
        assert_eq!(text.contains("reader(mxcsr = (%1 | zext32(%0)))"), observed, "{text}");
        assert_eq!(text.contains("MXCSR sticky writes: 1 elided, 0 retained"), !observed, "{text}");
    }
}

#[test]
fn preserving_call_does_not_absorb_a_mixed_path_open_argument_assignment() {
    let mut fixture = Fixture::new("fn @caller(%target: bv64, %local: bv1) -> () {
entry:
    br_if %local, setup, invoke
setup:
    write_reg[1, bv64] 7:bv64
    call 0:bv32, 0x2000:bv64, invoke
invoke:
    call 0:bv32, %target, done
done:
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @preserves() -> bv64 {
entry:
    %read: bv64 = read_reg[1, bv64]
    ret %read
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("rcx = 0x7;") && text.contains("preserves(rcx);"), "{text}");
    assert!(text.lines().any(|line| line.contains("indirect(") && line.contains(")();")), "{text}");
}

#[test]
fn mxcsr_status_write_remains_visible_at_an_explicit_trap_exit() {
    let text = Fixture::new("fn @write(%bits: bv6) -> () {
entry:
    %state: bv32 = read_reg[23, bv32]
    %sticky: bv32 = zext[bv32] %bits
    %merged: bv32 = or %state, %sticky
    write_reg[23, bv32] %merged
    trap_exit[fp_control_state]
}").show(false);
    assert!(text.contains("mxcsr = ") && text.contains("trap_exit[fp_control_state]"), "{text}");
    assert!(!text.contains("MXCSR sticky writes:"), "{text}");
}

#[test]
fn mxcsr_status_read_after_call_keeps_the_producer_write() {
    let mut fixture = Fixture::new("fn @observer(%dest: bv64) -> () {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %value: bv32 = read_reg[23, bv32]
    write_mem[bv32, le, align=1] %dest, %value
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    %state: bv32 = read_reg[23, bv32]
    %merged: bv32 = or %state, 1:bv32
    write_reg[23, bv32] %merged
    ret
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("mxcsr = producer(") && text.contains("mxcsr = "), "{text}");
    assert!(!text.contains("MXCSR sticky writes:"), "{text}");
}

#[test]
fn mxcsr_status_copied_into_a_reset_word_keeps_the_producer_write() {
    let mut fixture = Fixture::new("fn @observer(%dest: bv64) -> () {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %value: bv32 = read_reg[23, bv32]
    %saved: bv1 = extract[0, bv1] %value
    write_reg[23, bv32] 0x1f80:bv32
    %reset: bv32 = read_reg[23, bv32]
    %bit: bv32 = zext[bv32] %saved
    %merged: bv32 = or %reset, %bit
    write_reg[23, bv32] %merged
    %stored: bv32 = read_reg[23, bv32]
    write_mem[bv32, le, align=1] %dest, %stored
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    %old: bv32 = read_reg[23, bv32]
    %set: bv32 = or %old, 1:bv32
    write_reg[23, bv32] %set
    ret
}").unwrap());
    let text = fixture.show(false);
    let (_, producer) = text.split_once("fn producer(").unwrap();
    assert!(text.contains("mxcsr = producer(") && producer.contains("mxcsr = "), "{text}");
}

#[test]
fn unresolved_jump_after_call_keeps_the_producer_mxcsr_status() {
    let mut fixture = Fixture::new("fn @observer(%target: bv64) -> () {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    indirect_jump 0:bv32, %target
}");
    fixture.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    %state: bv32 = read_reg[23, bv32]
    %merged: bv32 = or %state, 1:bv32
    write_reg[23, bv32] %merged
    ret
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("jump_indirect(") && text.contains("mxcsr = producer(")
        && text.contains("mxcsr = "), "{text}");
}

#[test]
fn a_table_jump_at_entry_sp_does_not_imply_a_function_transfer() {
    let text = Fixture::new("fn @dispatch(%idx: bv64) -> () {
entry:
    %off: bv64 = shl %idx, 3:bv64
    %addr: bv64 = add %off, 0x5000:bv64
    %target: bv64 = read_mem[bv64, le, align=1] %addr
    indirect_jump 0:bv32, %target
}").show(false);
    assert!(text.contains("jump_indirect(") && !text.contains("tail_call"), "{text}");
}

const TAIL_DISPATCH: &str = "
    %this: bv64 = read_reg[1, bv64]
    %table: bv64 = read_mem[bv64, le, align=1] %this
    %slot: bv64 = add %table, 16:bv64
    %target: bv64 = read_mem[bv64, le, align=1] %slot
    indirect_jump 0:bv32, %target";

#[test]
fn virtual_jump_with_unrestored_callee_saved_register_is_not_a_tail_call() {
    let text = Fixture::new(&format!("fn @dispatch() -> () {{
entry:
    write_reg[3, bv64] 5:bv64
    {TAIL_DISPATCH}
}}")).show(false);
    assert!(text.contains("rbx = 0x5;") && text.contains("jump_indirect(")
        && !text.contains("tail_call"), "{text}");
}

#[test]
fn opaque_sysv_tail_preserves_unprinted_variadic_al() {
    let abi = Abi { name: "sysv", arg_banks: ArgBankLayout::Independent, ..ABI };
    let fixture = Fixture::new(&format!("fn @dispatch() -> () {{
entry:
    write_reg[0, bv64] 1:bv64
    {TAIL_DISPATCH}
}}"));
    let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        (FrameContract::AbiPrivateLocals, &abi));
    assert!(text.contains("rax = 0x1;") && text.contains("return tail_call "), "{text}");
}

#[test]
fn opaque_tail_preserves_conditional_abi_setup() {
    let text = Fixture::new(&format!("fn @dispatch(%local: bv1) -> () {{
entry:
    br_if %local, setup, invoke
setup:
    write_reg[2, bv64] 9:bv64
    jump invoke
invoke:
    {TAIL_DISPATCH}
}}")).show(false);
    assert!(text.contains("rdx = 0x9;"), "{text}");
    let tail = text.lines().find(|line| line.contains("return tail_call ")).expect(&text);
    assert!(tail.contains("rcx = entry_rcx") && !tail.contains("rdx"), "{text}");
}

#[test]
fn corroborated_tail_reads_keep_flag_and_spill_restore_inputs() {
    let fixture = Fixture::new(&format!("fn @dispatch() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %save: bv64 = read_reg[3, bv64]
    %local: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %local, %save
    write_reg[4, bv64] %local
    write_reg[3, bv64] 5:bv64
    %restore: bv64 = read_mem[bv64, le, align=1] %local
    write_reg[3, bv64] %restore
    write_reg[4, bv64] %sp
    write_reg[17, bv1] 1:bv1
    {TAIL_DISPATCH}
}}")).pc(term(0), ENTRY.pc);
    for (saved_input, real_read, preserved, observed) in [
        (false, false, false, false),
        (true, true, false, true),
        (true, false, true, false),
        (true, true, true, true),
        (true, false, false, true),
    ] {
        let inputs = if saved_input { vec![3, 17] } else { vec![17] };
        let direct_inputs = if real_read { vec![3, 17] } else { vec![17] };
        let index = observer_index(vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_joined().indirect_sites = Some(vec![
                observer_site(ENTRY.pc, SiteKind::IndirectJump, &[CALLEE]),
            ]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_local().inputs = inputs;
                fixture.edit_local().direct_inputs = direct_inputs;
                fixture.edit_transfers().preserved = if preserved { vec![3] } else { vec![] };
                fixture.edit_local().outputs = if saved_input && !preserved && !real_read { vec![3] } else { vec![] };
                fixture.edit_local().machine_returns = 1;
                fixture.edit_joined().indirect_sites = Some(vec![]);
                fixture
            },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        let call = text.lines().find(|line| line.contains("return tail_call ")).expect(&text);
        assert!(call.contains("cf = 0x1:bv1"), "{text}");
        assert_eq!(call.contains("rbx = ") || text.lines().any(|line| {
            line.contains("rbx = ") && !line.contains(" = 0x5:")
        }), observed, "{text}");
        assert_eq!(text.contains("bv64 local_0 ="), observed, "{text}");
    }
}

#[test]
fn resident_candidate_with_open_inputs_keeps_the_register_forwarded_to_an_indexed_callee() {
    let mut fixture = Fixture::new(&format!("fn @dispatch() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %save: bv64 = read_reg[3, bv64]
    %local: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %local, %save
    write_reg[4, bv64] %local
    write_reg[3, bv64] 5:bv64
    %restore: bv64 = read_mem[bv64, le, align=1] %local
    write_reg[3, bv64] %restore
    write_reg[4, bv64] %sp
    {TAIL_DISPATCH}
}}")).pc(term(0), ENTRY.pc);
    let child = address(0x2100);
    fixture.functions.insert(CALLEE, parse("fn @wrapper() -> () {
entry:
    %saved: bv64 = read_reg[3, bv64]
    call 0:bv32, 0x2100:bv64, done
done:
    write_reg[3, bv64] %saved
    ret
}").unwrap());
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(ENTRY.pc, SiteKind::IndirectJump, &[CALLEE]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = child.into();
            fixture.edit_local().inputs = vec![3];
            fixture.edit_local().direct_inputs = vec![3];
            fixture
        },
    ]);
    let analysis = ir_analysis::analyze_with_options(
        &fixture.functions, &ABI, 100_000, &fixture.provenance, FrameContract::AbiPrivateLocals,
    ).unwrap();
    let effects = ir_analysis::effects::summarize_with_memory(&fixture.functions, &analysis, &ABI, MemoryContract::Normal).unwrap();
    let wrapper = &effects[&CALLEE];
    let saved = RegId(3);
    // Isolate openness: the restoration is proved and the save is the only
    // locally visible input witness for this lane.
    assert!(wrapper.preserves(saved) && wrapper.preserved_registers.contains(&saved)
        && wrapper.register_inputs_open && !wrapper.direct_inputs_incomplete
        && wrapper.raw_register_inputs.contains(&saved) && !wrapper.direct_inputs.contains(&saved)
        && !wrapper.register_inputs.contains(&saved) && !wrapper.register_outputs.contains(&saved), "{wrapper:?}");
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    let caller = text.split("fn wrapper(").next().unwrap();
    assert!(caller.contains("return tail_call") && caller.lines().any(|line| {
        line.contains("rbx = ") && !line.contains(" = 0x5:")
    }), "{text}");
}

#[test]
fn reachable_mxcsr_guard_remains_inside_the_structured_loop() {
    let text = Fixture::new("fn @walk(%again: bv1) -> () {
entry:
    jump loop
loop:
    %state: bv32 = read_reg[23, bv32]
    %mask: bv32 = and %state, 0xffff9fc0:bv32
    %ok: bv1 = eq %mask, 0x1f80:bv32
    br_if %ok, step, fault
step:
    br_if %again, loop, done
fault:
    trap_exit[fp_control_state]
done:
    ret
}").show(false);
    let (_, body) = text.split_once("do {").unwrap();
    assert!(body.contains("require_default_mxcsr") && body.contains("} while (%0);")
        && !text.contains("goto bb1;"), "{text}");
}

#[test]
fn mxcsr_disclosure_tracks_removed_register_write_even_when_ssa_is_used() {
    let text = Fixture::new("fn @snapshot() -> bv32 {
entry:
    %state: bv32 = read_reg[23, bv32]
    %merged: bv32 = or %state, 1:bv32
    write_reg[23, bv32] %merged
    ret %merged
}").show(false);
    assert!(text.contains("MXCSR sticky writes: 1 elided, 0 retained") && text.contains("| 1)")
        && !text.contains("mxcsr = "), "{text}");
}

#[test]
fn sse_status_and_sse_complete_match_exact_x86_pack_and_reject_bad_shapes() {
    let pack = |bit0: u16, bit1: u16, de_expr: &str, de_setup: &str, second_flags: &str| {
        format!("fn @sse(%m: bv32, %f: bv5, %g: bv5, %a: bv32, %b: bv32, %raw: bv1) -> bv32 {{
entry:
    {de_setup}
    %f0: bv1 = extract[{bit0}, bv1] %f
    %f1: bv1 = extract[{bit1}, bv1] %f
    %f2: bv1 = extract[2, bv1] %f
    %f3: bv1 = extract[3, bv1] %f
    %f4: bv1 = extract[4, bv1] {second_flags}
    %s2: bv2 = concat %f0, %f1
    %s3: bv3 = concat %s2, %f2
    %s4: bv4 = concat %s3, %f3
    %s5: bv5 = concat %s4, {de_expr}
    %s6: bv6 = concat %s5, %f4
    %w: bv32 = zext[bv32] %s6
    %out: bv32 = or %m, %w
    ret %out
}}")
    };
    let plain = Fixture::new(&pack(0, 1, "0:bv1", "", "%f"));
    let text = plain.show(false);
    assert!(text.contains("sse_complete(%0, %1)"), "{text}");
    assert!(text.contains("FP bookkeeping: expand") && !text.contains("sse_status(f):bv6 ="), "{text}");
    assert!(!text.contains("concat<bv6>"), "{text}");
    let strict_text = plain.show(true);
    assert!(strict_text.contains("concat ") && !strict_text.contains("sse_complete(") && !strict_text.contains("sse_status("), "{strict_text}");

    let gated_setup = "%hi: bv2 = extract[3, bv2] %f\n    %neither: bv1 = eq %hi, 0:bv2\n    %de: bv1 = and %raw, %neither";
    let other_text = Fixture::new(&pack(0, 1, "%de", gated_setup, "%f")).show(false);
    assert!(other_text.contains("sse_complete(%0, %1, de=%5)"), "{other_text}");
    assert!(!other_text.contains("default de=0."), "{other_text}");

    let one_setup = "%mag: bv32 = and %a, 0x7fffffff:bv32\n    %off: bv32 = sub %mag, 1:bv32\n    %sub: bv1 = ule %off, 0x7ffffe:bv32\n    %hi: bv2 = extract[3, bv2] %f\n    %neither: bv1 = eq %hi, 0:bv2\n    %de: bv1 = and %sub, %neither";
    let one_text = Fixture::new(&pack(0, 1, "%de", one_setup, "%f")).show(false);
    assert!(one_text.contains("sse_complete(%0, %1, de=denormal_f32(%3))"), "{one_text}");
    for (bits, expected) in [("0x3f800000", "sse_complete(%0, %1)"), ("0x80000001", "sse_complete(%0, %1, de=1)")] {
        let setup = one_setup.replace("and %a,", &format!("and {bits}:bv32,"));
        let folded = Fixture::new(&pack(0, 1, "%de", &setup, "%f")).show(false);
        assert!(folded.contains(expected), "{folded}");
    }

    let two_setup = "%rmag: bv32 = and %a, 0x7fffffff:bv32\n    %lmag: bv32 = and %b, 0x7fffffff:bv32\n    %roff: bv32 = sub %rmag, 1:bv32\n    %loff: bv32 = sub %lmag, 1:bv32\n    %rsub: bv1 = ule %roff, 0x7ffffe:bv32\n    %lsub: bv1 = ule %loff, 0x7ffffe:bv32\n    %rnot: bv1 = ule %rmag, 0x7f800000:bv32\n    %lnot: bv1 = ule %lmag, 0x7f800000:bv32\n    %rde: bv1 = and %rsub, %lnot\n    %lde: bv1 = and %lsub, %rnot\n    %den: bv1 = or %rde, %lde\n    %hi: bv2 = extract[3, bv2] %f\n    %neither: bv1 = eq %hi, 0:bv2\n    %de: bv1 = and %den, %neither";
    let two_text = Fixture::new(&pack(0, 1, "%de", two_setup, "%f")).show(false);
    assert!(two_text.contains("sse_complete(%0, %1, de=denormal_f32(%3, %4))"), "{two_text}");
    for (bits, expected) in [("0x3f800000", "sse_complete(%0, %1, de=denormal_f32(%3))"), ("0x7f800001", "sse_complete(%0, %1)")] {
        let setup = two_setup.replace("and %b,", &format!("and {bits}:bv32,"));
        let folded = Fixture::new(&pack(0, 1, "%de", &setup, "%f")).show(false);
        assert!(folded.contains(expected), "{folded}");
    }

    let bad_f64_pack = "fn @sse64(%m: bv32, %f: bv5, %a: bv64) -> bv32 {
entry:
    %mag: bv64 = and %a, 0x7fffffffffffffff:bv64
    %off: bv64 = sub %mag, 1:bv64
    %sub: bv1 = ule %off, 0xffffffffffffe:bv64
    %hi: bv2 = extract[3, bv2] %f
    %neither: bv1 = eq %hi, 0:bv2
    %de: bv1 = and %sub, %neither
    %f0: bv1 = extract[0, bv1] %f
    %f1: bv1 = extract[1, bv1] %f
    %f2: bv1 = extract[2, bv1] %f
    %f3: bv1 = extract[3, bv1] %f
    %f4: bv1 = extract[4, bv1] %f
    %s2: bv2 = concat %f0, %f1
    %s3: bv3 = concat %s2, %f2
    %s4: bv4 = concat %s3, %f3
    %s5: bv5 = concat %s4, %de
    %s6: bv6 = concat %s5, %f4
    %w: bv32 = zext[bv32] %s6
    %out: bv32 = or %m, %w
    ret %out
}";
    let f64_text = Fixture::new(bad_f64_pack).show(false);
    assert!(f64_text.contains("sse_complete(%0, %1, de=denormal_f64(%2))"), "{f64_text}");
    let one = Fixture::new(&bad_f64_pack.replace("and %a,", "and 0x3ff0000000000000:bv64,")).show(false);
    assert!(one.contains("sse_complete(%0, %1)") && !one.contains("denormal_f64("), "{one}");

    for bad in [
        pack(1, 0, "0:bv1", "", "%f"),
        pack(0, 1, "%raw", "", "%f"),
        pack(0, 1, "0:bv1", "", "%g"),
    ] {
        let text = Fixture::new(&bad).show(false);
        assert!(!text.contains("sse_status(") && !text.contains("sse_complete("), "{text}");
    }
}

#[test]
fn insert_low_rewrites_only_exact_preserving_concats() {
    let text = Fixture::new("fn @ins(%old64: bv64, %low8: bv8, %old128: bv128, %low32: bv32) -> (bv64, bv128, bv64) {
entry:
    %hi56: bv56 = extract[8, bv56] %old64
    %out64: bv64 = concat %hi56, %low8
    %hi96: bv96 = extract[32, bv96] %old128
    %out128: bv128 = concat %hi96, %low32
    %zero64: bv64 = zext[bv64] %low32
    ret %out64, %out128, %zero64
}").show(false);
    assert!(text.contains("insert_low8(%0, %1)"), "{text}");
    assert!(text.contains("insert_low32(%2, %3)"), "{text}");
    assert!(text.contains("zext64(%3)"), "{text}");
    assert!(text.contains("insert_low8(x:bv64, v:bv8):bv64 = concat(x[63:8], v)."), "{text}");
    assert!(text.contains("insert_low32(x:bv128, v:bv32):bv128 = concat(x[127:32], v)."), "{text}");

    let wrong = Fixture::new("fn @bad(%old64: bv64, %low16: bv16, %low8: bv8) -> (bv64, bv64) {
entry:
    %hi48: bv48 = extract[16, bv48] %old64
    %out16: bv64 = concat %hi48, %low16
    %lo56: bv56 = extract[0, bv56] %old64
    %out_lo: bv64 = concat %lo56, %low8
    ret %out16, %out_lo
}").show(false);
    assert!(!wrong.contains("insert_low"), "{wrong}");
}

#[test]
fn pseudo_windows_and_slice_projection_keep_flat_blocks_and_mappings() {
    use ir_report::pseudo::PseudoWindow;
    use std::collections::BTreeSet;
    let mut fixture = Fixture::new("fn @win(%x: bv64, %c: bv1) -> bv64 {
entry:
    %a: bv64 = read_mem[bv64, le, align=1] %x
    br_if %c, left, right
left:
    %b: bv64 = add %a, 2:bv64
    jump join(%b)
right:
    %d: bv64 = add %x, 3:bv64
    jump join(%d)
join(%r: bv64):
    %dead: bv64 = add %r, 99:bv64
    %t: bv64 = add %r, 4:bv64
    ret %t
}");
    fixture.provenance.entry(ENTRY).or_default().insert(
        Site::Inst(BlockId(1), 0),
        Arc::from([SourceInst { address: address(0x1010), bytes: Box::from([0x90]) }]),
    );
    let blocks_win = PseudoWindow::Blocks {
        blocks: BTreeSet::from([3]),
        limit_blocks: None,
    };
    let blocks_text = fixture.render(
        &PseudoOptions { window: Some(&blocks_win), ..PseudoOptions::default() },
        MemoryContract::Normal, None, None,
    );
    assert!(blocks_text.contains("Window: shown 1/4 blocks; omitted 3 blocks (window omission, not semantic elision)."), "{blocks_text}");
    assert!(blocks_text.contains("omitted incoming: bb1 @ 0x1010, bb2"), "{blocks_text}");
    assert!(!blocks_text.contains("if ("), "{blocks_text}");

    let around_win = PseudoWindow::AroundPc {
        pc: 0x1010,
        context: Some(ContextId(0)),
        radius_blocks: 0,
        limit_blocks: None,
    };
    let around_text = fixture.render(
        &PseudoOptions { window: Some(&around_win), ..PseudoOptions::default() },
        MemoryContract::Normal, None, None,
    );
    assert!(around_text.contains("around 0x1010/ctx0 (radius=0 blocks)"), "{around_text}");
    assert!(around_text.contains("bb1:") && around_text.contains("omitted incoming: bb0") && around_text.contains("omitted outgoing: bb3"), "{around_text}");
    assert!(around_text.contains("external defs:"), "{around_text}");

    let slice_win = PseudoWindow::Slice {
        direction: "backward",
        seed: "site:bb3:0".into(),
        seed_sites: BTreeSet::from([Site::Inst(BlockId(3), 0), Site::Inst(BlockId(3), 1)]),
        retained_sites: BTreeSet::from([Site::Inst(BlockId(3), 1), Site::Term(BlockId(3))]),
        retained_blocks: BTreeSet::from([0, 3]),
        radius_blocks: Some(0),
        limit_blocks: None,
        header_notes: vec!["view=Canonical".into()],
    };
    let slice_text = fixture.render(
        &PseudoOptions { window: Some(&slice_win), ..PseudoOptions::default() },
        MemoryContract::Normal, None, None,
    );
    assert!(slice_text.contains("May-dependence on normal success at the seed, not executable IR or a reachability proof."), "{slice_text}");
    assert!(slice_text.contains("seed bb3:0 -> raw L1 fallback:"), "{slice_text}");
    assert!(slice_text.contains("seed bb3:1 -> bb3:term (folded"), "{slice_text}");
}

#[test]
fn ssa_join_masked_fp_demand_and_zext_rounding_origin() {
    let make = |tail: &str| format!("fn @join(%cond: bv1) -> bv1 {{
entry:
    %m: bv32 = read_reg[23, bv32]
    %s: bv32 = or %m, 0x1:bv32
    write_reg[23, bv32] %s
    br_if %cond, left, right
left:
    jump merge(%s)
right:
    jump merge(%m)
merge(%joined: bv32):
    {tail}
}}");
    let control_only = Fixture::new(&make("%b13: bv1 = extract[13, bv1] %joined\n    %b14: bv1 = extract[14, bv1] %joined\n    %x: bv1 = xor %b13, %b14\n    %rm2: bv2 = concat %x, %b14\n    %rm3: bv3 = zext[bv3] %rm2\n    %bit: bv1 = extract[0, bv1] %rm3\n    ret %bit"));
    let text = control_only.show(false);
    assert!(text.contains("MXCSR sticky writes: 1 elided, 0 retained"), "{text}");
    assert!(!text.contains("mxcsr = ") && !text.contains("| 1)"), "{text}");

    let sticky_read = Fixture::new(&make("%bit: bv1 = extract[0, bv1] %joined\n    ret %bit"));
    let kept = sticky_read.show(false);
    // Dead architectural write is elided, while the SSA sticky value stays live for %joined[0].
    assert!(kept.contains("| 1)") && !kept.contains("mxcsr = "), "{kept}");

    let reg_read = Fixture::new(&make("%live: bv32 = read_reg[23, bv32]\n    %bit: bv1 = extract[0, bv1] %live\n    ret %bit"));
    let reg_kept = reg_read.show(false);
    assert!(!reg_kept.contains("MXCSR sticky writes: 1 elided"), "{reg_kept}");
    assert!(reg_kept.contains("mxcsr = "), "{reg_kept}");

    // Direct rounding origin normalization with a real Op::Fp and ZExt(bv3) mode:
    // keep %s independently live (via bit 0) so aliasing cannot hide capture->origin.
    let fp_rounding = Fixture::new("fn @round(%a: bv32, %b: bv32) -> bv32 {
entry:
    %m: bv32 = read_reg[23, bv32]
    %s: bv32 = or %m, 0x1:bv32
    write_reg[23, bv32] %s
    %b13: bv1 = extract[13, bv1] %s
    %b14: bv1 = extract[14, bv1] %s
    %x: bv1 = xor %b13, %b14
    %rm2: bv2 = concat %x, %b14
    %rm3: bv3 = zext[bv3] %rm2
    %res: bv32, %fl: bv5 = fadd[f32, daz=off, ftz=off, nan=first_negative, tininess=after, trap_subnormal=off] %a, %b, %rm3
    %mix: bv32 = xor %res, %s
    ret %mix
}");
    let fp_text = fp_rounding.show(false);
    assert!(fp_text.contains("MXCSR sticky writes: 1 elided, 0 retained"), "{fp_text}");
    let m_var = fp_text.lines()
        .find(|line| line.contains("read_reg<bv32>(mxcsr)"))
        .and_then(|line| line.trim_start().split(':').next())
        .unwrap_or_else(|| panic!("missing mxcsr read:\n{fp_text}"));
    let expected_rm = format!("= rm({m_var});");
    assert!(fp_text.lines().any(|line| line.trim_end().ends_with(&expected_rm)),
        "expected {expected_rm} from control_origin:\n{fp_text}");
    assert!(fp_text.contains(&format!("({m_var} | 1)")),
        "expected un-aliased sticky SSA value:\n{fp_text}");

    // Interprocedural masked SSA-join rounding callee must not retain the caller's sticky write.
    let mut interproc = Fixture::new("fn @caller(%cond: bv1) -> bv1 {
entry:
    %m: bv32 = read_reg[23, bv32]
    %s: bv32 = or %m, 0x1:bv32
    write_reg[23, bv32] %s
    call 0:bv32, 0x2000:bv64, done
done:
    ret %cond
}");
    interproc.functions.insert(CALLEE, parse("fn @callee(%cond: bv1) -> bv1 {
entry:
    %m: bv32 = read_reg[23, bv32]
    br_if %cond, left, right
left:
    jump merge(%m)
right:
    %m2: bv32 = or %m, 0x1:bv32
    jump merge(%m2)
merge(%joined: bv32):
    %b13: bv1 = extract[13, bv1] %joined
    %b14: bv1 = extract[14, bv1] %joined
    %x: bv1 = xor %b13, %b14
    %rm2: bv2 = concat %x, %b14
    %rm3: bv3 = zext[bv3] %rm2
    %bit: bv1 = extract[0, bv1] %rm3
    ret %bit
}").unwrap());
    let interproc_text = interproc.show(false);
    assert!(interproc_text.contains("MXCSR sticky writes: 1 elided, 0 retained"), "{interproc_text}");
    assert!(!interproc_text.contains("mxcsr = "), "{interproc_text}");
}

#[test]
fn retained_call_push_rejects_modified_ret_or_unusual_delta() {
    let build = |ret_pc: u64, delta: u64, prefix_write: &str, push_prov: bool, sp_prov: Option<u64>| {
        let mut fixture = Fixture::new(&format!("fn @caller() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    {prefix_write}
    %next: bv64 = sub %sp, {delta}:bv64
    write_mem[bv64, le, align=1] %next, {ret_pc:#x}:bv64
    write_reg[4, bv64] %next
    write_reg[16, bv64] 0x2000:bv64
    write_reg[17, bv1] 1:bv1
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}}"));
        let push_idx = usize::from(!prefix_write.is_empty()) + 2;
        let source = SourceInst { address: address(0x1000), bytes: Box::from([0xe8, 0, 0, 0, 0]) };
        let prov = fixture.provenance.entry(ENTRY).or_default();
        if push_prov {
            prov.insert(Site::Inst(BlockId(0), push_idx), Arc::from([source.clone()]));
        }
        if let Some(sp_pc) = sp_prov {
            prov.insert(Site::Inst(BlockId(0), push_idx + 1), Arc::from([SourceInst { address: address(sp_pc), bytes: Box::from([0x48, 0x83, 0xec, 0x08]) }]));
        }
        prov.insert(Site::Term(BlockId(0)), Arc::from([source]));
        fixture
    };
    let mut row = PublishedSummary::fixture();
    row.edit_identity().entry = CALLEE.into();
    row.fixture_failure("analysis failed".into());
    let index = observer_index(vec![row]);

    let fixture = build(0x1005, 8, "", true, None);
    let exact = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(exact.contains("push_return64.le(0x1005);"), "{exact}");
    assert!(exact.contains("*(bvN*)(sp - N/8) = ret; sp -= N/8"), "{exact}");
    assert!(exact.contains("commit {"), "{exact}");
    assert!(exact.contains("state-retained: failed-analysis"), "{exact}");

    let overlay = anchored_locals::overlay(vec![anchored_locals::local(-8, "saved_return")]);
    let annotated = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, Some(&overlay), Some(&index));
    assert!(annotated.contains("push_return64.le(0x1005);"), "{annotated}");
    assert!(annotated.contains("saved_return [overlay:analyst]; orphaned (AmbiguousDerived)"), "{annotated}");
    assert!(!annotated.contains("// local_N:"), "{annotated}");
    // With summaries disabled the same slot really is visible.
    let verbose = fixture.render(&PseudoOptions { verbose: true, ..Default::default() },
        MemoryContract::Normal, Some(&overlay), Some(&index));
    assert!(verbose.contains("saved_return [overlay:analyst]; remapped") && verbose.contains("bv64 saved_return = "), "{verbose}");
    let strict = PseudoOptions { strict: true, ..Default::default() };
    assert_eq!(fixture.render(&strict, MemoryContract::Normal, Some(&overlay), Some(&index)),
        fixture.render(&strict, MemoryContract::Normal, None, Some(&index)));

    let bad_ret = build(0x1006, 8, "", true, None).render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(!bad_ret.contains("push_return64.le("), "{bad_ret}");
    assert!(bad_ret.contains("0x1006"), "{bad_ret}");

    let bad_delta = build(0x1005, 16, "", true, None).render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(!bad_delta.contains("push_return64.le("), "{bad_delta}");
    assert!(bad_delta.contains("0x1005"), "{bad_delta}");

    // A write preceding the push that reads pre-push SP must stay before push_return64.le.
    let pre_write = build(0x1005, 8, "write_reg[1, bv64] %sp", true, None).render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    let push_pos = pre_write.find("push_return64.le(0x1005);").unwrap_or_else(|| panic!("{pre_write}"));
    let rcx_pos = pre_write.find("rcx = ").unwrap_or_else(|| panic!("{pre_write}"));
    assert!(rcx_pos < push_pos, "write before push moved past push_return64.le:\n{pre_write}");

    // Missing push provenance or distinct SP-write provenance must reject push collapsing.
    let no_prov = build(0x1005, 8, "", false, None).render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(!no_prov.contains("push_return64.le("), "{no_prov}");
    let split_prov = build(0x1005, 8, "", true, Some(0x0ff8)).render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(!split_prov.contains("push_return64.le("), "{split_prov}");

    // PreciseFaults retention must be labeled as a contract reason, not failed-analysis.
    let precise = build(0x1005, 8, "", true, None).render(&PseudoOptions::default(), MemoryContract::PreciseFaults, None, None);
    assert!(precise.contains("state-retained: contract"), "{precise}");
    assert!(!precise.contains("state-retained: failed-analysis"), "{precise}");
    assert!(precise.contains("*(bvN*)(sp - N/8) = ret; sp -= N/8"), "{precise}");

    // An intervening memory read between push store and SP write rejects push collapsing.
    let mut mem_between = Fixture::new("fn @caller() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %next: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %next, 0x1005:bv64
    %obs: bv64 = read_mem[bv64, le, align=1] %next
    write_reg[4, bv64] %next
    write_reg[1, bv64] %obs
    write_reg[16, bv64] 0x2000:bv64
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}");
    let source = SourceInst { address: address(0x1000), bytes: Box::from([0xe8, 0, 0, 0, 0]) };
    let prov = mem_between.provenance.entry(ENTRY).or_default();
    prov.insert(Site::Inst(BlockId(0), 2), Arc::from([source.clone()]));
    prov.insert(Site::Term(BlockId(0)), Arc::from([source]));
    let mem_text = mem_between.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(!mem_text.contains("push_return64.le("), "{mem_text}");
    assert!(mem_text.contains("0x1005"), "{mem_text}");
}

#[test]
fn nonresident_unsourced_indirect_candidate_keeps_mxcsr_sticky_write() {
    let fixture = Fixture::new("fn @caller(%target: bv64) -> () {
entry:
    %m: bv32 = read_reg[23, bv32]
    %s: bv32 = or %m, 0x1:bv32
    write_reg[23, bv32] %s
    call 0:bv32, %target, done
done:
    ret
}");
    let mut caller_row = PublishedSummary::fixture();
    caller_row.edit_identity().entry = ENTRY.into();
    caller_row.edit_joined().calls.push(ir_index::CallEdge {
        target: CALLEE.into(),
        kind: ir_index::EdgeKind::IndirectField,
        source: ENTRY.into(),
        reads: None,
        location: None,
        args: Vec::new(),
    });
    let mut callee_row = PublishedSummary::fixture();
    callee_row.edit_identity().entry = CALLEE.into();
    callee_row.edit_local().inputs = vec![23];
    let index = observer_index(vec![caller_row, callee_row]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("mxcsr = "), "expected sticky write kept for nonresident unsourced candidate:\n{text}");
    assert!(!text.contains("MXCSR sticky writes: 1 elided"), "{text}");
}

#[test]
fn known_callee_keeps_stack_pointer_when_returned_as_data() {
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @capture() -> bv64 {
entry:
    %sp: bv64 = read_reg[4, bv64]
    ret %sp
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("capture(rsp);") && !text.contains("open call: arity unproved"), "{text}");

    fixture.functions.insert(CALLEE, parse("fn @frame_only() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %retaddr: bv64 = read_mem[bv64, le, align=1] %sp
    %post: bv64, %carry: bv1, %overflow: bv1 = adc %sp, 8:bv64, 0:bv1
    write_reg[4, bv64] %post
    write_reg[17, bv1] %carry
    indirect_jump 0:bv32, %retaddr
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("frame_only();"), "{text}");
}

#[test]
fn semantic_stack_port_flows_through_a_known_wrapper() {
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @wrapper() -> () {
entry:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}").unwrap());
    fixture.functions.insert(address(0x3000), parse("fn @capture() -> bv64 {
entry:
    %sp: bv64 = read_reg[4, bv64]
    ret %sp
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("wrapper(rsp);") && text.contains("capture(rsp);"), "{text}");
}

#[test]
fn corroborated_argument_snapshot_discloses_target_contracts_in_both_modes() {
    let fixture = Fixture::new("fn @caller(%target: bv64) -> () {
entry:
    call 0:bv32, %target, done
done:
    ret
}").pc(term(0), ENTRY.pc);
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(ENTRY.pc, SiteKind::ComputedCall, &[CALLEE, address(0x3000)]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_local().inputs = vec![1];
            fixture.edit_joined().declared_here = true;
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = address(0x3000).into();
            fixture.edit_local().inputs = vec![2];
            fixture.edit_joined().proved_receipt_here = true;
            fixture.edit_local().linked_library = true;
            fixture
        },
    ]);
    for verbose in [false, true] {
        let text = fixture.render(&PseudoOptions { verbose, ..Default::default() }, MemoryContract::Normal, None, Some(&index));
        assert!(text.lines().any(|line| line.contains("rcx = incoming(rcx), rdx = incoming(rdx)")
            && line.contains("snapshot arguments: index ABI/memory; declared-contract; proved-receipt; linked-library")), "{text}");
    }
}

#[test]
fn partial_resident_callee_keeps_its_witnessed_non_abi_argument() {
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    write_reg[0, bv64] 9:bv64
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @partial(%target: bv64, %dest: bv64) -> () {
entry:
    %value: bv64 = read_reg[0, bv64]
    write_mem[bv64, le, align=1] %dest, %value
    call 0:bv32, %target, done
done:
    ret
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("partial(rax = 0x9:bv64);") && text.lines().any(|line| {
        line.contains("partial(rax") && line.contains("open call: arity unproved")
    }), "{text}");
}

#[test]
fn indexed_consumer_input_keeps_the_producer_register_write() {
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    write_reg[2, bv64] 9:bv64
    ret
}").unwrap());
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = address(0x3000).into();
        fixture.edit_local().inputs = vec![2];
        fixture.edit_local().direct_inputs = vec![2];
        fixture
    }]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("rdx = producer();") && text.contains("rdx = 0x9;"), "{text}");
}

#[test]
fn corroborated_dynamic_tails_forward_all_observed_register_returns() {
    let mut fixture = Fixture::new("fn @caller(%dest: bv64) -> bv1 {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %state: bv32 = read_reg[23, bv32]
    write_mem[bv32, le, align=1] %dest, %state
    %data: bv64 = read_reg[2, bv64]
    write_mem[bv64, le, align=1] %dest, %data
    %carry: bv1 = read_reg[17, bv1]
    ret %carry
}");
    fixture.functions.insert(CALLEE, parse(&format!("fn @dispatch() -> () {{\nentry:\n{TAIL_DISPATCH}\n}}")).unwrap());
    fixture.provenance.entry(CALLEE).or_default().insert(term(0), Arc::from([SourceInst {
        address: CALLEE, bytes: [].into(),
    }]));
    let targets = [address(0x3000), address(0x4000)];
    for (target, val) in targets.into_iter().zip([9, 10]) {
        fixture.functions.insert(target, parse(&format!("fn @producer() -> () {{
entry:
    %state: bv32 = read_reg[23, bv32]
    %merged: bv32 = or %state, 1:bv32
    write_reg[23, bv32] %merged
    write_reg[2, bv64] {val}:bv64
    write_reg[17, bv1] 1:bv1
    ret
}}")).unwrap());
    }
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = CALLEE.into();
        fixture.edit_joined().indirect_sites = Some(vec![
        observer_site(CALLEE.pc, SiteKind::IndirectJump, &targets),
    ]);
        fixture
    }]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("return tail_call") && text.contains("open dispatch target (tail transfer assumed under ABI)"), "{text}");
    assert!(text.contains("rdx = 0x9;") && text.contains("rdx = 0xa;"), "{text}");
    assert_eq!(text.matches("cf = 0x1;").count(), 2, "{text}");
    assert_eq!(text.matches("mxcsr = ").count(), 2, "{text}");
}

#[test]
fn precise_load_observes_open_call_result_before_overwrite() {
    let fixture = Fixture::new("fn @caller(%target: bv64, %addr: bv64) -> () {
entry:
    call 0:bv32, %target, next
next:
    %loaded: bv64 = read_mem[bv64, le, align=1] %addr
    write_reg[0, bv64] %loaded
    %value: bv64 = read_reg[0, bv64]
    write_mem[bv64, le, align=1] %addr, %value
    ret
}");
    for (memory, live) in [(MemoryContract::Normal, false), (MemoryContract::PreciseFaults, true)] {
        let text = fixture.render(&PseudoOptions::default(), memory, None, None);
        let call = text.lines().find(|line| line.contains("open call: arity unproved")).expect(&text);
        assert_eq!(call.split(" = indirect").next().unwrap().contains("rax"), live, "{text}");
    }
}

#[test]
fn mxcsr_status_survives_local_and_interprocedural_snapshot_callbacks() {
    for (callback, observes) in [
        ("barrier[1]\n    ret", true),
        ("%fp: bv32, %flags: bv5 = fsqrt[f32, ieee] %input, 7:bv3\n    write_reg[0, bv32] %fp\n    ret", true),
        ("%fp: bv32, %flags: bv5 = fsqrt[f32, ieee] %input, 0:bv3\n    write_reg[0, bv32] %fp\n    ret", false),
        ("%mask: bv64 = and %ptr, 15:bv64\n    %bad: bv1 = ne %mask, 0:bv64
    br_if %bad, fault, done
fault:
    trap[2]
    jump done
done:
    ret", true),
        ("%mask: bv64 = and %ptr, 15:bv64\n    %bad: bv1 = ne %mask, 0:bv64
    br_if %bad, fault, done
fault:
    trap_exit[2]
done:
    ret", false),
    ] {
        let sticky = "%state: bv32 = read_reg[23, bv32]\n    %merged: bv32 = or %state, 1:bv32\n    write_reg[23, bv32] %merged";
        for nested in [false, true] {
            let mut fixture = Fixture::new(&format!("fn @caller(%ptr: bv64, %input: bv32) -> () {{
entry:
    {}
    {callback}
}}", if nested { "call 0:bv32, 0x2000:bv64, next\nnext:" } else { sticky }));
            if nested {
                fixture.functions.insert(CALLEE, parse(&format!("fn @producer() -> () {{\nentry:\n    {sticky}\n    ret\n}}")).unwrap());
            }
            let text = fixture.show(false);
            // A bare exit observes local reaching commits but does not
            // introduce a host callback across the call boundary.
            let local_exit = !nested && callback.contains("trap_exit[2]");
            assert_eq!(text.contains("mxcsr = "), observes || local_exit, "{text}");
            if callback.contains("fault:") { assert!(text.contains("require_aligned"), "{text}"); }
        }
    }
}

#[test]
fn resuming_guard_cannot_prove_an_open_argument_is_untouched_entry_state() {
    let text = Fixture::new("fn @caller(%ptr: bv64, %target: bv64) -> () {
entry:
    %mask: bv64 = and %ptr, 15:bv64
    %bad: bv1 = ne %mask, 0:bv64
    br_if %bad, fault, invoke
fault:
    trap[2]
    jump invoke
invoke:
    write_reg[2, bv64] 1:bv64
    call 0:bv32, %target, done
done:
    ret
}").show(false);
    assert!(text.contains("require_aligned") && text.contains("rdx = 0x1:bv64")
        && !text.contains("rcx = entry_rcx"), "{text}");
}

#[test]
fn open_receiver_tail_discloses_the_unproved_function_transfer() {
    let text = Fixture::new(&format!("fn @dispatch() -> () {{\nentry:\n{TAIL_DISPATCH}\n}}")).show(false);
    assert!(text.contains("return tail_call ") && text.contains("frame-ready; open dispatch target (tail transfer assumed under ABI)")
        && !text.contains("frame-verified"), "{text}");
}

#[test]
fn witnessed_returning_clobbers_prevent_saved_lane_tail_certification() {
    let mut fixture = Fixture::new(&format!("fn @dispatch() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %call_sp: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %call_sp
    call 0:bv32, 0x2000:bv64, invoke
invoke:
    write_reg[4, bv64] %sp
    {TAIL_DISPATCH}
}}"));
    let before = fixture.show(false);
    fixture.functions.insert(CALLEE, parse("fn @partial(%target: bv64) -> () {
entry:
    call 0:bv32, %target, next
next:
    write_reg[3, bv64] 5:bv64
    ret
}").unwrap());
    let resident = fixture.show(false);
    fixture.functions.remove(&CALLEE);
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = CALLEE.into();
        fixture.edit_local().outputs = vec![3];
        fixture.edit_machine().local_unresolved = true;
        fixture
    }]);
    let indexed = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(before.contains("return tail_call"), "{before}");
    for text in [resident, indexed] {
        assert!(text.contains("jump_indirect(") && !text.contains("return tail_call"), "{text}");
    }
}

#[test]
fn open_indexed_writes_do_not_override_disclosed_saved_lane_preservation() {
    let fixture = Fixture::new("fn @caller(%out: bv64) -> () {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    %result: bv64 = read_reg[0, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %both: bv64 = add %saved, %result
    write_mem[bv64, le, align=1] %out, %both
    ret
}");
    for unknown_call in [true, false] {
        let index = observer_index(vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_local().outputs = vec![0, 3];
            fixture.edit_transfers().must_write_regs = vec![3];
            fixture.edit_machine().effects = ir_index::EffectFlags { unknown_call, ..Default::default() };
            fixture
        }]);
        let text = fixture.render(&PseudoOptions { verbose: true, ..Default::default() }, MemoryContract::Normal, None, Some(&index));
        let call = text.lines().find(|line| line.contains("callee: 0x2000")).expect(&text);
        assert_eq!(call.contains("assumed preserved: rbx"), unknown_call, "{text}");
        assert_eq!(call.contains("(rax, rbx) = "), !unknown_call, "{text}");
        if unknown_call { assert!(call.contains("rax = "), "{text}"); }
    }
}

#[test]
fn resident_open_spill_restore_is_not_a_returning_clobber() {
    let mut fixture = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %result: bv64 = read_reg[0, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %both: bv64 = add %saved, %result
    ret %both
}");
    let template = "fn @partial(%target: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %slot, %saved
    %call_sp: bv64 = sub %sp, 48:bv64
    write_reg[4, bv64] %call_sp
    call 0:bv32, %target, done
done:
    write_reg[4, bv64] %sp
    %restored: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] RESTORE
    write_reg[0, bv64] 9:bv64
    ret
}";
    for (restore, clobber) in [("%restored", false), ("5:bv64", true)] {
        fixture.functions.insert(CALLEE, parse(&template.replace("RESTORE", restore)).unwrap());
        let text = fixture.show(false);
        let call = text.lines().find(|line| line.contains("partial(") && !line.trim_start().starts_with("fn ")).expect(&text);
        assert!(call.contains("arity unproved"), "{text}");
        assert_eq!(call.contains("(rax, rbx) = partial("), clobber, "{text}");
        if !clobber { assert!(call.contains("rax = partial("), "{text}"); }
    }
}

#[test]
fn folded_call_continuation_discloses_the_exact_assumed_saved_lane() {
    let mut fixture = Fixture::new("fn @caller(%skip: bv1) -> bv64 {
entry:
    br_if %skip, done(0:bv64), invoke
invoke:
    %saved: bv64 = read_reg[3, bv64]
    call 0:bv32, 0x2000:bv64, done(%saved)
done(%old: bv64):
    write_reg[0, bv64] %old
    ret %old
}");
    let text = fixture.show(false);
    assert!(text.contains("ABI preservation assumed") && text.contains("bb2(rbx)"), "{text}");
    let verbose = fixture.render(&PseudoOptions { verbose: true, ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(verbose.contains("assumed preserved: rbx"), "{verbose}");
    fixture.functions.insert(CALLEE, parse("fn @partial(%target: bv64) -> () {
entry:
    write_reg[3, bv64] 5:bv64
    call 0:bv32, %target, next
next:
    ret
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("read_reg<bv64>(rbx);") && text.contains("bb2(%1)") && !text.lines().any(|line| {
        line.contains("partial(") && line.contains("ABI preservation assumed")
    }), "{text}");
}

#[test]
fn open_call_can_inline_argument_setup_with_only_implicit_forward_demand() {
    let text = Fixture::new("fn @caller(%target: bv64, %next: bv64) -> () {
entry:
    write_reg[2, bv64] 9:bv64
    call 0:bv32, %target, invoke
invoke:
    call 0:bv32, %next, done
done:
    ret
}").show(false);
    assert!(text.contains("rdx = 0x9:bv64") && !text.contains("rdx:bv64 = "), "{text}");
}

#[test]
fn callback_observes_producer_outputs_before_overwrite() {
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    barrier[1]
    write_reg[2, bv64] 0:bv64
    write_reg[17, bv1] 0:bv1
    ret 0:bv64
}");
    f.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    write_reg[2, bv64] 9:bv64
    write_reg[17, bv1] 1:bv1
    ret
}").unwrap());
    let text = f.show(false);
    assert!(text.contains("(rdx, cf) = producer(") && text.contains("cf = 0x1;"), "{text}");
}

#[test]
fn indexed_mxcsr_input_preserves_producer_status() {
    let mut f = Fixture::new("fn @caller() -> () {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}");
    f.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    %state: bv32 = read_reg[23, bv32]
    %sticky: bv32 = or %state, 1:bv32
    write_reg[23, bv32] %sticky
    write_reg[17, bv1] 1:bv1
    write_reg[2, bv64] 9:bv64
    ret
}").unwrap());
    for (barrier, unknown_call, inputs) in [(true, false, vec![]), (false, true, vec![23]), (false, false, vec![23])] {
        let host_observer = barrier || unknown_call;
        let index = observer_index(vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = address(0x3000).into();
            fixture.edit_local().direct_inputs = inputs.clone();
            fixture.edit_local().inputs = inputs;
            fixture.edit_machine().effects = ir_index::EffectFlags { barrier, host_observer, arch_host_observer: barrier, unknown_call, ..Default::default() };
            fixture
        }]);
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert!(text.contains("mxcsr = ") && text.lines().any(|line| line.contains("producer(") && line.contains("mxcsr")), "{text}");
        assert_eq!(text.contains("cf = 0x1;"), barrier, "{text}");
        assert_eq!(text.contains("rdx = 0x9;"), barrier, "{text}");
        assert_eq!(text.lines().any(|line| line.contains("producer(") && line.contains("rdx")), barrier, "{text}");
        if unknown_call { assert!(text.lines().any(|line| line.contains("sub_3000(") && line.contains("arity unproved")), "{text}"); }
    }
    f.functions.insert(address(0x3000), parse("fn @wrapper() -> () {
entry:
    call 0:bv32, 0x4000:bv64, done
done:
    ret
}").unwrap());
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = address(0x4000).into();
        fixture.edit_local().inputs = vec![23];
        fixture.edit_local().direct_inputs = vec![23];
        fixture.edit_machine().effects = ir_index::EffectFlags { unknown_call: true, host_observer: true, ..Default::default() };
        fixture
    }]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("mxcsr = producer(") && text.contains("mxcsr = "), "{text}");
}

#[test]
fn precise_snapshot_binds_a_modeled_write_without_a_register_read() {
    let mut f = Fixture::new("fn @caller(%ptr: bv64) -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    %data: bv64 = read_mem[bv64, le, align=1] %ptr
    write_reg[0, bv64] 0:bv64
    ret %data
}");
    f.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    write_reg[0, bv64] 9:bv64
    ret
}").unwrap());
    let text = f.render(&PseudoOptions::default(), MemoryContract::PreciseFaults, None, None);
    assert!(text.contains("rax = producer("), "{text}");
    f.functions.insert(ENTRY, parse("fn @caller(%ptr: bv64, %target: bv64) -> bv64 {
entry:
    call 0:bv32, %target, next
next:
    %data: bv64 = read_mem[bv64, le, align=1] %ptr
    write_reg[0, bv64] 0:bv64
    ret %data
}").unwrap());
    f = f.pc(term(0), ENTRY.pc);
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = ENTRY.into();
        fixture.edit_joined().indirect_sites = Some(vec![
        observer_site(ENTRY.pc, SiteKind::ComputedCall, &[CALLEE]),
    ]);
        fixture
    }]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::PreciseFaults, None, Some(&index));
    assert!(text.contains("rax = indirect("), "{text}");
}

#[test]
fn observed_carry_at_tail_site_binds_the_preceding_producer() {
    let mut f = Fixture::new("fn @caller() -> bv1 {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %carry: bv1 = read_reg[17, bv1]
    ret %carry
}");
    f.functions.insert(CALLEE, parse(&format!("fn @wrapper() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %call_sp: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %call_sp
    call 0:bv32, 0x3000:bv64, next
next:
    write_reg[4, bv64] %sp
    {TAIL_DISPATCH}
}}")).unwrap());
    f.functions.insert(address(0x3000), parse("fn @producer() -> () {
entry:
    write_reg[17, bv1] 1:bv1
    ret
}").unwrap());
    f.functions.insert(address(0x4000), parse("fn @leaf() -> () {
entry:
    ret
}").unwrap());
    f.provenance.entry(CALLEE).or_default().insert(term(1), Arc::from([SourceInst { address: CALLEE, bytes: [].into() }]));
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = CALLEE.into();
        fixture.edit_joined().indirect_sites = Some(vec![
        observer_site(CALLEE.pc, SiteKind::IndirectJump, &[address(0x4000)]),
    ]);
        fixture
    }]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("return tail_call") && text.contains("cf = producer("), "{text}");
}

#[test]
fn resident_wrapper_forwards_corroborated_returning_clobber() {
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %saved: bv64 = read_reg[3, bv64]
    ret %saved
}");
    f.functions.insert(CALLEE, parse("fn @wrapper(%target: bv64) -> () {
entry:
    call 0:bv32, %target, done
done:
    ret
}").unwrap());
    f.provenance.entry(CALLEE).or_default().insert(term(0), Arc::from([SourceInst { address: CALLEE, bytes: [].into() }]));
    let leaf = address(0x3000);
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(CALLEE.pc, SiteKind::ComputedCall, &[leaf]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = leaf.into();
            fixture.edit_local().outputs = vec![3];
            fixture
        },
    ]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("rbx = wrapper("), "{text}");
    f.functions.insert(CALLEE, parse(&format!("fn @wrapper() -> () {{\nentry:\n{TAIL_DISPATCH}\n}}")).unwrap());
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(CALLEE.pc, SiteKind::IndirectJump, &[leaf]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = leaf.into();
            fixture.edit_local().outputs = vec![3];
            fixture
        },
    ]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("return tail_call") && text.contains("rbx = wrapper("), "{text}");
}

#[test]
fn frame_restore_before_call_does_not_hide_a_nested_tail_clobber() {
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %saved: bv64 = read_reg[3, bv64]
    ret %saved
}");
    f.functions.insert(CALLEE, parse("fn @wrapper() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %save: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %slot, %save
    write_reg[3, bv64] 5:bv64
    %restored: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %restored
    %call_sp: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %call_sp
    call 0:bv32, 0x3000:bv64, done
done:
    write_reg[4, bv64] %sp
    ret
}").unwrap());
    let thunk = address(0x3000);
    let leaf = address(0x4000);
    f.functions.insert(thunk, parse(&format!("fn @thunk() -> () {{\nentry:\n{TAIL_DISPATCH}\n}}")).unwrap());
    f.provenance.entry(thunk).or_default().insert(term(0), Arc::from([SourceInst { address: thunk, bytes: [].into() }]));
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = thunk.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(thunk.pc, SiteKind::IndirectJump, &[leaf]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = leaf.into();
            fixture.edit_local().outputs = vec![3];
            fixture
        },
    ]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("return tail_call") && text.contains("rbx = wrapper("), "{text}");
}

#[test]
fn host_snapshot_observes_indexed_writes_through_a_resident_wrapper() {
    let mut f = Fixture::new("fn @caller() -> () {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    call 0:bv32, 0x4000:bv64, done
done:
    ret
}");
    f.functions.insert(CALLEE, parse("fn @wrapper() -> () {
entry:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}").unwrap());
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = address(0x3000).into();
            fixture.edit_local().outputs = vec![2];
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = address(0x4000).into();
            fixture.edit_machine().effects = ir_index::EffectFlags { barrier: true, host_observer: true, arch_host_observer: true, ..Default::default() };
            fixture
        },
    ]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("rdx = wrapper(") && text.lines().any(|line| {
        line.contains("rdx = ") && line.contains("sub_3000(")
    }), "{text}");
}

#[test]
fn returning_clobber_walk_includes_the_path_before_a_preserving_tail() {
    check_returning_clobber_before_tail(true);
}

#[test]
fn returning_clobber_walk_includes_the_path_before_an_open_tail() {
    check_returning_clobber_before_tail(false);
}

fn check_returning_clobber_before_tail(named_tail: bool) {
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %saved: bv64 = read_reg[3, bv64]
    ret %saved
}");
    f.functions.insert(CALLEE, parse(&format!("fn @wrapper() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %call_sp: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %call_sp
    call 0:bv32, 0x3000:bv64, done
done:
    write_reg[4, bv64] %sp
    {TAIL_DISPATCH}
}}")).unwrap());
    let thunk = address(0x3000);
    let clobber = address(0x4000);
    let preserve = address(0x5000);
    f.functions.insert(thunk, parse(&format!("fn @thunk() -> () {{\nentry:\n{TAIL_DISPATCH}\n}}")).unwrap());
    for (owner, block) in [(CALLEE, 1), (thunk, 0)] {
        f.provenance.entry(owner).or_default().insert(term(block), Arc::from([SourceInst { address: owner, bytes: [].into() }]));
    }
    let mut rows = vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = thunk.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(thunk.pc, SiteKind::IndirectJump, &[clobber]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = clobber.into();
            fixture.edit_local().outputs = vec![3];
            fixture
        },
    ];
    if named_tail {
        rows.extend([
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_joined().indirect_sites = Some(vec![
                observer_site(CALLEE.pc, SiteKind::IndirectJump, &[preserve]),
            ]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = preserve.into();
                fixture.edit_transfers().preserved = vec![3];
                fixture
            },
        ]);
    }
    let index = observer_index(rows);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("rbx = wrapper(") && text.contains("jump_indirect("), "{text}");
}

#[test]
fn uncertified_virtual_tail_exposes_the_resident_callees_own_clobber() {
    let mut fixture = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %saved: bv64 = read_reg[3, bv64]
    ret %saved
}");
    fixture.functions.insert(CALLEE, parse(&format!("fn @wrapper() -> () {{
entry:
    write_reg[3, bv64] 5:bv64
    {TAIL_DISPATCH}
}}")).unwrap());
    let leaf = address(0x3000);
    fixture.functions.insert(leaf, parse("fn @leaf() -> () { entry: ret }").unwrap());
    fixture.provenance.entry(CALLEE).or_default().insert(term(0), Arc::from([SourceInst { address: CALLEE, bytes: [].into() }]));
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = CALLEE.into();
        fixture.edit_joined().indirect_sites = Some(vec![
        observer_site(CALLEE.pc, SiteKind::IndirectJump, &[leaf]),
    ]);
        fixture
    }]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("rbx = wrapper(") && text.contains("jump_indirect(")
        && !text.contains("ABI preservation assumed") && !text.contains("return tail_call"), "{text}");
}

fn spill_store_at(text: &str, pc: &str) -> bool {
    text.lines().any(|line| {
        let line = line.trim_start();
        (line.starts_with("*(bv64*)(") || line.starts_with("bv64 local_")) && line.contains(pc)
    })
}

#[test]
fn indexed_leaf_preservation_requires_closed_nonobserving_coverage() {
    let f = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    %x: bv64 = read_reg[1, bv64]
    ret %x
}");
    for (trap, unmodeled, failure, keeps_entry) in [
        (false, false, false, true), (true, false, false, false),
        (false, true, false, false), (false, false, true, false),
    ] {
        let index = observer_index(vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_identity().name = "target".into();
            fixture.edit_local().unmodeled = unmodeled;
            fixture.edit_transfers().preserved = vec![1];
            fixture.edit_local().machine_returns = 1;
            fixture.edit_joined().indirect_sites = Some(vec![]);
            fixture.edit_machine().effects = ir_index::EffectFlags { trap, ..Default::default() };
            if let Some(error) = failure.then(|| "failed".into()) { fixture.fixture_failure(error); }
            fixture
        }]);
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("entry_rcx: bv64"), keeps_entry, "{text}");
        assert_eq!(text.contains("return (entry_rcx);"), keeps_entry, "{text}");
        assert_eq!(text.lines().any(|line| line.trim_start().starts_with("rcx = ")), !keeps_entry, "{text}");
        if keeps_entry { assert!(text.contains("rest on the matched canonical snapshot"), "{text}"); }
    }
}

#[test]
fn secondary_return_remains_a_lane_even_when_it_feeds_the_primary_result() {
    let abi = Abi { results: &[RegId(0), RegId(2)], ..ABI };
    let body = "fn @callee(%x: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %retaddr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    %secondary: bv64 = xor %x, 0x33:bv64
    %primary: bv64 = add SOURCE, 2:bv64
    write_reg[2, bv64] %secondary
    write_reg[0, bv64] %primary
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %retaddr
}";
    let render = |f: &Fixture| f.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        (FrameContract::AbiPrivateLocals, &abi));
    let returns_pair = |text: &str| text.lines().any(|line| {
        line.trim_start().starts_with("return_state { rax: ") && line.contains(", rdx: ")
    });
    for (src, tuple) in [("%secondary", false), ("%x", true)] {
        let text = render(&Fixture::new(&body.replace("SOURCE", src)));
        assert_eq!(returns_pair(&text), tuple, "{text}");
        assert_eq!(text.contains("rdx ="), !tuple, "{text}");
    }
    let indexed_caller = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = CALLEE.into();
        fixture.edit_joined().calls = vec![
        ir_index::CallEdge { target: ENTRY.into(), kind: ir_index::EdgeKind::Direct, source: CALLEE.into(),
            reads: Some(vec![0, 2]), location: None, args: vec![] },
    ];
        fixture
    }]);
    let indexed = Fixture::new(&body.replace("SOURCE", "%secondary")).render_abi(
        &PseudoOptions::default(), MemoryContract::Normal, None, Some(&indexed_caller),
        (FrameContract::AbiPrivateLocals, &abi),
    );
    assert!(!returns_pair(&indexed) && indexed.contains("rdx ="), "{indexed}");
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    %second: bv64 = read_reg[2, bv64]
    ret %second
}");
    f.functions.insert(CALLEE, parse(&body.replace("SOURCE", "%secondary")).unwrap());
    let text = render(&f);
    assert!(text.contains("rdx = callee(") && returns_pair(&text), "{text}");
    f.functions.insert(ENTRY, parse("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    %first: bv64 = read_reg[0, bv64]
    ret %first
}").unwrap());
    let text = render(&f);
    let (_, callee) = text.split_once("fn callee(").unwrap();
    assert!(!text.contains("rdx = callee(") && callee.contains("rdx =") && !returns_pair(callee), "{text}");
}

#[test]
fn candidate_input_keeps_preparation_without_binding_a_preceding_call_result() {
    let f = Fixture::new("fn @chain(%first: bv64, %second: bv64, %out: bv64) -> () {
entry:
    write_reg[2, bv64] 9:bv64
    call 0:bv32, %first, next
next:
    %value: bv64 = read_reg[0, bv64]
    write_mem[bv64, le, align=1] %out, %value
    call 0:bv32, %second, done
done:
    ret
}").pc(term(1), ENTRY.pc + 4);
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(ENTRY.pc + 4, SiteKind::ComputedCall, &[CALLEE]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_local().inputs = vec![2];
            fixture.edit_local().direct_inputs = vec![2];
            fixture
        },
    ]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("rdx = 0x9;"), "{text}");
    assert!(text.lines().any(|line| line.trim_start().starts_with("rax = indirect(0x0:bv32, %0)("))
        && text.contains("indirect(0x0:bv32, %1)(rdx);")
        && !text.contains("(rax, rdx) ="), "{text}");
}

#[test]
fn candidate_host_observer_keeps_writes_without_binding_preceding_output() {
    let producer = address(0x3000);
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(ENTRY.pc + 4, SiteKind::ComputedCall, &[CALLEE]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_machine().effects = ir_index::EffectFlags { barrier: true, host_observer: true, ..Default::default() };
            fixture
        },
    ]);
    for (target, binds_output) in [("%second", false), ("0x2000:bv64", true)] {
        let mut f = Fixture::new(&format!("fn @chain(%second: bv64) -> () {{
entry:
    call 0:bv32, 0x3000:bv64, next
next:
    write_reg[2, bv64] 9:bv64
    call 0:bv32, {target}, done
done:
    ret
}}")).pc(term(1), ENTRY.pc + 4);
        f.functions.insert(producer, parse("fn @producer() -> () {
entry:
    write_reg[0, bv64] 7:bv64
    write_reg[17, bv1] 1:bv1
    ret
}").unwrap());
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        let chain = text.split("fn producer(").next().unwrap();
        assert!(chain.contains("rdx = 0x9;"), "{chain}");
        assert!(chain.contains("host observes state"), "{chain}");
        assert_eq!(chain.lines().any(|line| line.contains("= producer(")), binds_output, "{chain}");
    }

    // Resident wrapper calling an unresolved site with a barrier-bearing candidate
    // preserves host visibility and write retention, without binding producer output.
    let wrapper = address(0x4000);
    let wrapper_index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = wrapper.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(wrapper.pc + 4, SiteKind::ComputedCall, &[CALLEE]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_machine().effects = ir_index::EffectFlags { barrier: true, host_observer: true, ..Default::default() };
            fixture
        },
    ]);
    for (wrapper_target, binds_output) in [("%cb", false), ("0x2000:bv64", true)] {
        let mut f = Fixture::new("fn @chain(%cb: bv64) -> () {
entry:
    call 0:bv32, 0x3000:bv64, next
next:
    write_reg[2, bv64] 9:bv64
    call 0:bv32, 0x4000:bv64, done
done:
    ret
}");
        f.functions.insert(producer, parse("fn @producer() -> () {
entry:
    write_reg[0, bv64] 7:bv64
    write_reg[17, bv1] 1:bv1
    ret
}").unwrap());
        f.functions.insert(wrapper, parse(&format!("fn @wrapper(%cb: bv64) -> () {{
entry:
    call 0:bv32, {wrapper_target}, done
done:
    ret
}}")).unwrap());
        f.provenance.entry(wrapper).or_default().insert(
            term(0),
            Arc::from([SourceInst { address: address(wrapper.pc + 4), bytes: [].into() }]),
        );
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&wrapper_index));
        let chain = text.split("fn producer(").next().unwrap();
        assert!(chain.contains("rdx = 0x9;"), "{chain}");
        assert!(chain.contains("host observes state"), "{chain}");
        assert_eq!(chain.lines().any(|line| line.contains("= producer(")), binds_output, "{chain}");
    }

    // Indexed/snapshot wrapper with only an indirect candidate to a barrier-bearing
    // callee likewise preserves visibility & writes without binding producer output.
    for (direct_edge, binds_output) in [(false, false), (true, true)] {
        let snap_index = observer_index(vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = wrapper.into();
                fixture.edit_joined().calls = if direct_edge { vec![ir_index::CallEdge {
                    target: CALLEE.into(), kind: ir_index::EdgeKind::Direct, source: wrapper.into(),
                    reads: None, location: None, args: vec![],
                }] } else { vec![] };
                fixture.edit_joined().indirect_sites = (!direct_edge).then(|| vec![
                    observer_site(wrapper.pc + 4, SiteKind::ComputedCall, &[CALLEE]),
                ]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_machine().effects = ir_index::EffectFlags { barrier: true, host_observer: true, ..Default::default() };
                fixture
            },
        ]);
        let mut f = Fixture::new("fn @chain() -> () {
entry:
    call 0:bv32, 0x3000:bv64, next
next:
    write_reg[2, bv64] 9:bv64
    call 0:bv32, 0x4000:bv64, done
done:
    ret
}");
        f.functions.insert(producer, parse("fn @producer() -> () {
entry:
    write_reg[0, bv64] 7:bv64
    write_reg[17, bv1] 1:bv1
    ret
}").unwrap());
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&snap_index));
        let chain = text.split("fn producer(").next().unwrap();
        assert!(chain.contains("rdx = 0x9;"), "{chain}");
        assert!(chain.contains("host observes state"), "{chain}");
        assert_eq!(chain.lines().any(|line| line.contains("= producer(")), binds_output, "{chain}");
    }
}

#[test]
fn modular_subtraction_does_not_rewrite_the_signed_minimum() {
    for (width, negative, minimum, magnitude) in [
        (32, "0xffffff78", "0x80000000", "0x88"),
        (64, "0xffffffffffffffff", "0x8000000000000000", "0x1"),
        (128, "0xffffffffffffffffffffffffffffffff", "0x80000000000000000000000000000000", "0x1"),
    ] {
        let text = Fixture::new(&format!("fn @wrap(%x: bv{width}) -> (bv{width}, bv{width}) {{
entry:
    %a: bv{width} = add %x, {negative}:bv{width}
    %b: bv{width} = add %x, {minimum}:bv{width}
    ret %a, %b
}}")).show(false);
        assert!(text.contains(&format!("(%0 - {magnitude})"))
            && text.contains(&format!("(%0 + {minimum})")), "{text}");
    }
}

#[test]
fn typed_entry_store_and_displacement_preserve_access_details() {
    let f = Fixture::new("fn @place() -> bv64 {
        entry:
          %p:bv64 = read_reg[1, bv64]
          write_mem[bv64, be, align=8] %p, 7:bv64
          %prev:bv64 = add %p, 0xfffffffffffffff8:bv64
          ret %prev
    }");
    let text = f.show(false);
    assert!(text.contains("bv64 *entry_rcx /* be align=8 */ = 0x7:bv64"), "{text}");
    assert!(text.contains(" - 0x8)"), "{text}");
    let strict = f.show(true);
    assert!(strict.contains("*(bv64*)(%0) /* be align=8 */") && strict.contains("0xfffffffffffffff8:bv64"), "{strict}");
}

#[test]
fn struct_field_rewrite_uses_offset_zero_and_removes_address_only_producers() {
    let text = Fixture::new("fn @fields() -> (bv64, bv64) {
entry:
    %base: bv64 = read_reg[1, bv64]
    %field: bv64 = add %base, 0x18:bv64
    %first: bv64 = read_mem[bv64, le, align=1] %base
    %second: bv64 = read_mem[bv64, le, align=1] %field
    write_mem[bv64, le, align=1] %field, %first
    ret %first, %second
}").show(false);
    assert!(!text.contains("->field_0") && text.matches("->field_18").count() == 2, "{text}");
    assert_eq!(text.matches("field_N: inferred hex byte offset N").count(), 1, "{text}");
    assert!(!text.contains("= bv64(") && text.contains("= *entry_rcx;"), "{text}");
}

#[test]
fn parallel_loop_latch_swap_does_not_change_exit_parameters() {
    let text = Fixture::new("fn @swap(%x: bv64, %y: bv64) -> (bv64, bv64) {
entry:
    jump loop(%x, %y)
loop(%a: bv64, %b: bv64):
    %again: bv1 = ult %a, %b
    br_if %again, loop(%b, %a), done(%a, %b)
done(%left: bv64, %right: bv64):
    ret %left, %right
}").show(false);
    assert!(text.contains("bind bb1(%0, %1);") && text.contains("loop {"), "{text}");
    let (body, exit) = text.split_once("break;").unwrap();
    assert!(body.contains("if (%2 <u %3) {\n        continue bb1(%3, %2); // parallel"), "{text}");
    assert!(exit.contains("return (%2, %3);"), "{text}");
}

#[test]
fn else_if_chain_stays_exclusive_and_merges_after_all_arms() {
    let text = Fixture::new("fn @cascade(%first: bv1, %second: bv1, %out: bv64) -> () {
entry:
    br_if %first, a, other
other:
    br_if %second, b, c
a:
    write_mem[bv64, le, align=1] %out, 1:bv64
    jump done
b:
    write_mem[bv64, le, align=1] %out, 2:bv64
    jump done
c:
    write_mem[bv64, le, align=1] %out, 3:bv64
    jump done
done:
    ret
}").show(false);
    assert!(text.contains("if (%0) {") && text.contains("} else if (%1) {")
        && text.contains("} else {") && text.matches("return;").count() == 1, "{text}");
}

#[test]
fn shrink_wrapped_shared_restore_requires_an_untouched_fast_path() {
    for (fast, elides) in [("", true), ("write_reg[3, bv64] 0x41:bv64", false)] {
        let text = Fixture::new(&format!("fn @shrink(%slow: bv1, %x: bv64) -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %old: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    br_if %slow, slow, fast
fast:
    {fast}
    jump done(%old)
slow:
    write_mem[bv64, le, align=1] %slot, %old
    write_reg[3, bv64] %x
    %saved: bv64 = read_mem[bv64, le, align=1] %slot
    jump done(%saved)
done(%restore: bv64):
    write_reg[3, bv64] %restore
    %retaddr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %retaddr
}}")).pc(inst(2, 0), ENTRY.pc + 8).show(false);
        assert_eq!(spill_store_at(&text, "@0x1008"), !elides, "{text}");
        assert_eq!(text.contains("rbx ="), !elides, "{text}");
    }
}

#[test]
fn indexed_wrapper_local_restore_cannot_disprove_a_child_clobber() {
    let f = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    %saved: bv64 = read_reg[3, bv64]
    ret %saved
}");
    let child = address(0x3000);
    for (failure, unknown_call, unresolved_indirect) in [
        (None, false, false), (None, true, false), (None, false, true), (Some("analysis failed"), false, false),
    ] {
        let index = observer_index(vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_identity().name = "wrapper".into();
                fixture.edit_transfers().preserved = vec![3];
                fixture.edit_machine().effects = ir_index::EffectFlags {
                    unknown_call, unresolved_indirect, host_observer: unknown_call || unresolved_indirect,
                    ..Default::default()
                };
                fixture.edit_local().machine_returns = 1;
                fixture.edit_joined().indirect_sites = Some(vec![]);
                fixture.edit_joined().calls = vec![ir_index::CallEdge {
                    target: child.into(), kind: ir_index::EdgeKind::Direct, source: CALLEE.into(),
                    reads: None, location: None, args: vec![],
                }];
                if let Some(error) = failure.map(str::to_owned) { fixture.fixture_failure(error); }
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = child.into();
                fixture.edit_local().outputs = vec![3];
                fixture.edit_transfers().must_write_regs = vec![3];
                fixture
            },
        ]);
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert!(text.contains("rbx = wrapper(") && !text.contains("ABI preservation assumed"), "{text}");
    }
}

#[test]
fn synthesized_tail_return_keeps_secondary_lane_unless_definitely_overwritten() {
    let abi = Abi { results: &[RegId(0), RegId(2)], ..ABI };
    let mut f = Fixture::new("fn @wrapper() -> () {
entry:
    write_reg[2, bv64] 9:bv64
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}").source(term(0), ENTRY.pc, &[0xeb, 0]).source(term(1), ENTRY.pc, &[0xeb, 0]);
    for (second_write, keep) in [("", true), ("write_reg[2, bv64] 12:bv64", false)] {
        f.functions.insert(CALLEE, parse(&format!("fn @tail() -> () {{
entry:
    write_reg[0, bv64] 42:bv64
    {second_write}
    ret
}}")).unwrap());
        let text = f.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
            (FrameContract::AbiPrivateLocals, &abi));
        assert_eq!(text.contains("rdx = 0x9;"), keep, "{text}");
    }
}

#[test]
fn folded_terminal_callback_observes_callee_flag_and_undefined_input() {
    let mut f = Fixture::new("fn @producer() -> () {
entry:
    %u: bv16 = read_input[0, bv16]
    %bit: bv1 = extract[0, bv1] %u
    write_reg[17, bv1] %bit
    ret
}").source(inst(0, 0), ENTRY.pc, &[0x85, 0xc0]);
    for (callback, observes) in [("trap[7]", true), ("", false)] {
        f.functions.insert(CALLEE, parse(&format!("fn @caller(%bad: bv1) -> () {{
entry:
    call 0:bv32, 0x1000:bv64, test
test:
    br_if %bad, fault, done
fault:
    {callback}
    trap_exit[7]
done:
    ret
}}")).unwrap());
        let text = f.show(false);
        assert!(text.contains("require("), "{text}");
        assert_eq!(text.contains("trap[7]();"), observes, "{text}");
        for observed in ["cf = producer(", "cf = ", "= read_input[0, bv16]()"] {
            assert_eq!(text.contains(observed), observes, "{text}");
        }
    }
}

#[test]
fn exact_open_callee_witness_binds_preceding_output_in_live_and_indexed_bodies() {
    let mut f = Fixture::new("fn @caller() -> () {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}");
    f.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    write_reg[2, bv64] 9:bv64
    ret
}").unwrap());
    let consumer = address(0x3000);
    let indexed: Vec<_> = [FrameContract::AbiPrivateLocals, FrameContract::StrictFlatMemory].into_iter().map(|frame| {
        let index = observer_index_with_frame(ir_index::SnapshotView::Canonical, false, "fixture", frame, vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = consumer.into();
            fixture.edit_identity().name = "consumer".into();
            fixture.edit_local().inputs = vec![2];
            fixture.edit_local().direct_inputs = vec![2];
            fixture.edit_machine().effects = ir_index::EffectFlags { unknown_call: true, ..Default::default() };
            fixture
        }]);
        f.render_frame(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index), frame)
    }).collect();
    f.functions.insert(consumer, parse("fn @consumer(%target: bv64) -> () {
entry:
    %payload: bv64 = read_reg[2, bv64]
    %addr: bv64 = read_reg[1, bv64]
    write_mem[bv64, le, align=1] %addr, %payload
    call 0:bv32, %target, done
done:
    ret
}").unwrap());
    for text in indexed {
        assert!(text.contains("rdx = producer("), "{text}");
    }
    let text = f.show(false);
    assert!(text.contains("rdx = producer("), "{text}");
    assert!(text.lines().any(|line| line.contains("consumer(") && line.contains("open call: arity unproved")), "{text}");
}

#[test]
fn only_definite_call_overwrite_kills_direct_continuation_demand() {
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    call 0:bv32, 0x3000:bv64, done
done:
    %result: bv64 = read_reg[2, bv64]
    ret %result
}");
    f.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    write_reg[2, bv64] 9:bv64
    ret
}").unwrap());
    for (other, possible_forward) in [("", true), ("write_reg[2, bv64] 17:bv64", false)] {
        f.functions.insert(address(0x3000), parse(&format!("fn @relay(%sometimes: bv1) -> () {{
entry:
    br_if %sometimes, overwrite, other
overwrite:
    write_reg[2, bv64] 42:bv64
    ret
other:
    {other}
    ret
}}")).unwrap());
        let text = f.show(false);
        assert_eq!(text.contains("rdx = producer("), possible_forward, "{text}");
        assert!(text.contains("rdx = relay("), "{text}");
    }
}

#[test]
fn indexed_overwrite_cannot_elide_live_preparation_under_mismatched_premises() {
    let f = Fixture::new("fn @caller() -> bv64 {
entry:
    write_reg[1, bv64] 9:bv64
    call 0:bv32, 0x2000:bv64, done
done:
    %value: bv64 = read_reg[1, bv64]
    ret %value
}");
    use ir_index::SnapshotView::{Canonical, FactGuided};
    for (replacement, view, mxcsr, prose, keep) in [
        (0, Canonical, false, "fixture", false),
        (0, Canonical, false, "unrelated replacement prose", false),
        (1, Canonical, false, "fixture", true),
        (2, Canonical, false, "fixture", true),
        (3, Canonical, false, "fixture", true),
        (4, Canonical, false, "fixture", true),
        (5, Canonical, false, "fixture", true),
        (0, FactGuided, false, "fixture", true),
        (0, Canonical, true, "fixture", true),
    ] {
        let index = observer_index_with_contract(view, mxcsr, prose, vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_transfers().must_write_regs = vec![1];
            fixture.edit_local().outputs = vec![1];
            fixture.edit_joined().indirect_sites = Some(vec![]);
            fixture.edit_machine().declared = replacement == 1;
            fixture.edit_joined().declared_here = replacement == 2;
            fixture.edit_local().proved_receipt = replacement == 3;
            fixture.edit_joined().proved_receipt_here = replacement == 4;
            fixture.edit_local().linked_library = replacement == 5;
            fixture
        }]);
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("rcx = 0x9;"), keep, "{text}");
    }
}

#[test]
fn indexed_register_proofs_require_same_readonly_code_and_bus() {
    use ir_analysis::project::CodeRange;
    use ir_index::{ImageAdmission, MemoryBusPolicy, SemanticContract};
    let fixture = Fixture::new("fn @caller() -> bv64 {
entry:
    write_reg[1, bv64] 9:bv64
    call 0:bv32, 0x2000:bv64, done
done:
    %value: bv64 = read_reg[1, bv64]
    ret %value
}");
    let same = ImageAdmission::from_ranges(&[], FIXTURE_READONLY);
    let shorter = ImageAdmission::from_ranges(&[], &[(FIXTURE_READONLY[0].0, &FIXTURE_READONLY[0].1[..3])]);
    let restricted = ImageAdmission::from_ranges(&[CodeRange { context: 0, start: 0x1000, end: 0x2004 }], FIXTURE_READONLY);
    for (admission, bus, retain) in [
        (same, MemoryBusPolicy::PlainRam, false),
        (shorter, MemoryBusPolicy::PlainRam, true),
        (restricted, MemoryBusPolicy::PlainRam, true),
        (same, MemoryBusPolicy::GenericBus, true),
    ] {
        let mut semantic = SemanticContract::new(DIGEST, "x86", "win64", Default::default());
        semantic.admission = admission;
        semantic.assumptions.memory_bus = bus;
        let index = observer_index_with_semantics(semantic, "fixture", vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_transfers().must_write_regs = vec![1];
            fixture.edit_local().outputs = vec![1];
            fixture.edit_joined().indirect_sites = Some(vec![]);
            fixture
        }]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("rcx = 0x9;"), retain, "{text}");
    }
}

#[test]
fn mismatched_readonly_snapshot_keeps_unlisted_argument_preparation() {
    let fixture = Fixture::new("fn @caller() -> () {
entry:
    write_reg[1, bv64] 9:bv64
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}");
    for matches in [true, false] {
        let mut semantic = ir_index::SemanticContract::new(DIGEST, "x86", "win64", Default::default());
        let (base, bytes) = FIXTURE_READONLY[0];
        semantic.admission = ir_index::ImageAdmission::from_ranges(
            &[], &[(base, if matches { bytes } else { &bytes[..3] })],
        );
        let index = observer_index_with_semantics(semantic, "fixture", vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_identity().name = "indexed_target".into();
            fixture.edit_local().inputs = vec![2];
            fixture.edit_local().direct_inputs = vec![2];
            fixture.edit_joined().indirect_sites = Some(vec![]);
            fixture
        }]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("rdx = entry_rdx"), matches, "{text}");
        assert_eq!(text.contains("rdx = incoming(rdx)"), !matches, "{text}");
        assert_eq!(text.contains("0x9:bv64"), !matches, "{text}");
        assert_eq!(text.contains("open call: arity unproved"), !matches, "{text}");
    }
}

#[test]
fn named_private_vtable_load_does_not_orphan_its_captured_dispatch_base() {
    let text = Fixture::new("fn @vcall(%out: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    %table: bv64 = read_mem[bv64, le, align=1] %slot
    %method: bv64 = add %table, 16:bv64
    %target: bv64 = read_mem[bv64, le, align=1] %method
    write_mem[bv64, le, align=1] %out, 1:bv64
    call 0:bv32, %target, done
done:
    ret
}").show(false);
    assert!(text.contains("= local_0;"), "{text}");
    let (_, annotated) = text.split_once("captured dispatch: ").unwrap();
    let (base, _) = annotated.split_once("->vtable_m8").unwrap();
    assert!(if base.starts_with('%') { text.contains(&format!("{base}: bv64 =")) } else { base == "rsp:bv64" },
        "{text}");
}

#[test]
fn only_wholly_private_nonescaping_stack_bytes_get_slot_names() {
    for (offset, transfer, private) in [
        (8, "", true),
        (1, "", false),
        (8, "write_reg[1, bv64] %slot\n    call 0:bv32, 0x2000:bv64, done\ndone:", false),
    ] {
        let text = Fixture::new(&format!("fn @slot() -> bv64 {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %slot: bv64 = sub %sp, {offset}:bv64
    write_mem[bv64, le, align=1] %slot, 42:bv64
    {transfer}
    %value: bv64 = read_mem[bv64, le, align=1] %slot
    ret %value
}}")).show(false);
        assert_eq!(text.contains("local_0"), private, "{text}");
        assert!(!text.contains("frame_0"), "{text}");
        if !private { assert!(text.contains("*(bv64*)("), "{text}"); }
    }
}

#[test]
fn guarded_header_with_unconditional_backedge_never_branches_to_hidden_trap() {
    let text = Fixture::new("fn @walk() -> () {
entry:
    jump loop
loop:
    %state: bv32 = read_reg[23, bv32]
    %mask: bv32 = and %state, 0xffff9fc0:bv32
    %ok: bv1 = eq %mask, 0x1f80:bv32
    br_if %ok, step, fault
step:
    jump loop
fault:
    write_reg[17, bv1] 1:bv1
    trap[fp_control_state]
    trap_exit[fp_control_state]
}").show(false);
    assert!(text.contains("require_default_mxcsr(") && text.contains("goto bb1;"), "{text}");
    assert!(text.contains("require_default_mxcsr() else trap_exit[fp_control_state];")
        && text.contains("trap[fp_control_state](); snapshot: { cf = 0x1;"), "{text}");
    assert!(!text.contains("while (") && !text.contains("goto bb3;"), "{text}");
}

#[test]
fn overwrite_after_bypass_phi_keeps_shared_spill_restore() {
    for (overwrite, slow_observer, keep) in [
        ("", "", false),
        ("write_reg[3, bv64] 65:bv64", "", true),
        ("", "%computed: bv64 = read_reg[3, bv64]\n    write_mem[bv64, le, align=1] %out, %computed", true),
    ] {
        let f = Fixture::new(&format!("fn @shrink(%slow: bv1, %out: bv64) -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %old: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    br_if %slow, slow, fast(%old)
fast(%entry_value: bv64):
    {overwrite}
    %visible: bv64 = read_reg[3, bv64]
    write_mem[bv64, le, align=1] %out, %visible
    jump done(%entry_value)
slow:
    write_mem[bv64, le, align=1] %slot, %old
    write_reg[3, bv64] 77:bv64
    {slow_observer}
    %saved: bv64 = read_mem[bv64, le, align=1] %slot
    jump done(%saved)
done(%restore: bv64):
    write_reg[3, bv64] %restore
    ret
}}")).pc(inst(2, 0), ENTRY.pc + 8);
        let text = f.show(false);
        assert_eq!(spill_store_at(&text, "@0x1008"), keep, "{text}");
        if keep { assert!(text.contains("rbx = %"), "{text}"); }
    }
}

#[test]
fn exact_indexed_inputs_distinguish_direct_and_speculative_lanes() {
    let mut f = Fixture::new("fn @caller() -> () {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}");
    f.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    write_reg[1, bv64] 8:bv64
    write_reg[2, bv64] 9:bv64
    write_reg[17, bv1] 1:bv1
    write_reg[20, bv1] 1:bv1
    ret
}").unwrap());
    let consumer = address(0x3000);
    for incomplete in [false, true] {
        let index = observer_index(vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = consumer.into();
            fixture.edit_identity().name = "consumer".into();
            fixture.edit_local().inputs = vec![1, 2, 17, 20];
            fixture.edit_local().direct_inputs = vec![1, 17];
            fixture.edit_local().direct_inputs_incomplete = incomplete;
            fixture
        }]);
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        let output = text.lines().find(|line| line.contains("producer(") && !line.trim_start().starts_with("fn ")).unwrap();
        // Exhaustion can widen direct_inputs to the entire inventory.
        // None of those lanes witnesses an output until collection completes.
        for lane in ["rcx", "cf"] { assert_eq!(output.contains(lane), !incomplete, "{text}"); }
        assert!(!output.contains("rdx") && !output.contains("zf"), "{text}");
        assert!(text.contains("rcx = 0x8;"), "{text}");
        assert!(text.contains("cf = 0x1;"), "{text}");
        assert!(text.contains("zf = 0x1;"), "{text}");
        assert!(text.contains("rdx = 0x9;"), "{text}");
    }
}

#[test]
fn ambiguous_resident_return_does_not_project_continuation_rsp() {
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    %incoming: bv64 = read_reg[4, bv64]
    %push: bv64 = sub %incoming, 8:bv64
    write_mem[bv64, le, align=1] %push, 0x1005:bv64
    write_reg[4, bv64] %push
    call 0:bv32, 0x2000:bv64, next
next:
    %sp: bv64 = read_reg[4, bv64]
    %slot: bv64 = sub %sp, 16:bv64
    %v: bv64 = read_mem[bv64, le, align=1] %slot
    ret %v
}").source(inst(0, 2), 0x1000, &[0xe8, 0, 0, 0, 0])
        .source(term(0), 0x1000, &[0xe8, 0, 0, 0, 0]);
    f.functions.insert(CALLEE, parse("fn @callee(%choose: bv1) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %pc: bv64 = read_mem[bv64, le, align=1] %sp
    br_if %choose, short, long
short:
    %a: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %a
    indirect_jump 0:bv32, %pc
long:
    %b: bv64 = add %sp, 24:bv64
    write_reg[4, bv64] %b
    indirect_jump 0:bv32, %pc
}").unwrap());
    let text = f.show(false);
    let caller = text.split("fn callee(").next().unwrap();
    let load = caller.lines().find(|line| line.contains("= *(")).unwrap();
    assert!(load.contains("rsp") && !load.contains("entry_rsp") && !caller.contains("local_"), "{text}");
}

#[test]
fn computed_call_with_adjusting_candidate_keeps_actual_continuation_rsp() {
    let mut f = Fixture::new("fn @caller(%target: bv64) -> bv64 {
entry:
    %incoming: bv64 = read_reg[4, bv64]
    %push: bv64 = sub %incoming, 8:bv64
    write_mem[bv64, le, align=1] %push, 0x1002:bv64
    write_reg[4, bv64] %push
    call 0:bv32, %target, next
next:
    %sp: bv64 = read_reg[4, bv64]
    %slot: bv64 = sub %sp, 16:bv64
    %v: bv64 = read_mem[bv64, le, align=1] %slot
    ret %v
}").source(inst(0, 2), 0x1000, &[0xff, 0xd0])
        .source(term(0), 0x1000, &[0xff, 0xd0]);
    f.functions.insert(CALLEE, parse("fn @candidate() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %pc: bv64 = read_mem[bv64, le, align=1] %sp
    %delta: bv64 = add %sp, 24:bv64
    write_reg[4, bv64] %delta
    indirect_jump 0:bv32, %pc
}").unwrap());
    let snapshot = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(0x1000, SiteKind::ComputedCall, &[CALLEE]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture
        },
    ]);
    let base = f.show(false);
    let base_load = base.lines().find(|line| line.contains("= *(")).unwrap();
    assert!(base_load.contains("entry_rsp"), "{base}");
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&snapshot));
    let caller = text.split("fn candidate(").next().unwrap();
    let load = caller.lines().find(|line| line.contains("= *(")).unwrap();
    assert!(load.contains("rsp") && !load.contains("entry_rsp") && !caller.contains("local_"), "{text}");

    f.functions.insert(CALLEE, parse("fn @candidate() -> () {
entry:
    %incoming: bv64 = read_reg[4, bv64]
    %push: bv64 = sub %incoming, 8:bv64
    write_mem[bv64, le, align=1] %push, 0x2005:bv64
    write_reg[4, bv64] %push
    call 0:bv32, 0x2100:bv64, next
next:
    %sp: bv64 = read_reg[4, bv64]
    %delta: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %delta
    ret
}").unwrap());
    for delta in [8, 24] {
        f.functions.insert(address(0x2100), parse(&format!("fn @nested() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %delta: bv64 = add %sp, {delta}:bv64
    write_reg[4, bv64] %delta
    ret
}}")).unwrap());
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&snapshot));
        let caller = text.split("fn candidate(").next().unwrap();
        let load = caller.lines().find(|line| line.contains("= *(")).unwrap();
        assert_eq!(load.contains("entry_rsp"), delta == 8, "{text}");
    }

    f.functions.insert(CALLEE, parse("fn @candidate() -> () {
entry:
    %incoming: bv64 = read_reg[4, bv64]
    %return_sp: bv64 = add %incoming, 8:bv64
    write_reg[3, bv64] %return_sp
    %push: bv64 = sub %incoming, 8:bv64
    write_mem[bv64, le, align=1] %push, 0x2005:bv64
    write_reg[4, bv64] %push
    call 0:bv32, 0x2100:bv64, next
next:
    %saved: bv64 = read_reg[3, bv64]
    write_reg[4, bv64] %saved
    ret
}").unwrap());
    f.functions.insert(address(0x2100), parse("fn @nested() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %clobber: bv64 = add %sp, 32:bv64
    write_reg[3, bv64] %clobber
    %delta: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %delta
    ret
}").unwrap());
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&snapshot));
    let load = text.lines().find(|line| line.contains("= *(")).unwrap();
    assert!(load.contains("rsp") && !load.contains("entry_rsp"), "{text}");
}

#[test]
fn computed_candidate_clobber_keeps_continuation_load_through_rbx() {
    let mut f = Fixture::new("fn @caller(%target: bv64) -> bv64 {
entry:
    %incoming: bv64 = read_reg[4, bv64]
    %slot: bv64 = sub %incoming, 16:bv64
    write_reg[3, bv64] %slot
    %push: bv64 = sub %incoming, 8:bv64
    write_mem[bv64, le, align=1] %push, 0x1002:bv64
    write_reg[4, bv64] %push
    call 0:bv32, %target, next
next:
    %addr: bv64 = read_reg[3, bv64]
    %v: bv64 = read_mem[bv64, le, align=1] %addr
    ret %v
}").source(inst(0, 4), 0x1000, &[0xff, 0xd0])
        .source(term(0), 0x1000, &[0xff, 0xd0]);
    let snapshot = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(0x1000, SiteKind::ComputedCall, &[CALLEE]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture
        },
    ]);
    for clobber in ["", "write_reg[3, bv64] %sp"] {
        f.functions.insert(CALLEE, parse(&format!("fn @candidate() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    {clobber}
    %delta: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %delta
    ret
}}")).unwrap());
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&snapshot));
        let continuation = text.split("indirect(").nth(1).unwrap().split("fn candidate(").next().unwrap();
        assert_eq!(continuation.contains("entry_rsp"), clobber.is_empty(), "{text}");
        if !clobber.is_empty() { assert!(continuation.contains("rbx"), "{text}"); }
    }
}

#[test]
fn wrapper_preserves_possible_flag_without_binding_a_witnessed_output() {
    let mut f = Fixture::new("fn @caller() -> () {
entry:
    call 0:bv32, 0x2000:bv64, consume
consume:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}");
    f.functions.insert(CALLEE, parse("fn @wrapper() -> () {
entry:
    call 0:bv32, 0x2100:bv64, done
done:
    ret
}").unwrap());
    f.functions.insert(address(0x2100), parse("fn @producer() -> () {
entry:
    write_reg[2, bv64] 9:bv64
    write_reg[20, bv1] 1:bv1
    ret
}").unwrap());
    for (compatible, failed, direct) in [
        (true, false, false), (true, false, true), (true, true, false), (false, false, true),
    ] {
        let snapshot = graph_index(&ABI, vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = address(0x3000).into();
            fixture.edit_local().inputs = if failed { vec![] } else { vec![2, 20] };
            fixture.edit_local().direct_inputs = if direct { vec![2, 20] } else { vec![] };
            if let Some(error) = failed.then(|| "lift failed".into()) { fixture.fixture_failure(error); }
            fixture
        }], compatible);
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&snapshot));
        for call in ["producer(", "wrapper("] {
            let line = text.lines().find(|line| line.starts_with("    ") && line.contains(call)).unwrap();
            for lane in ["zf", "rdx"] {
                assert_eq!(line.contains(lane), direct && compatible, "{text}");
            }
        }
        assert!(text.contains("zf = 0x1;") && text.contains("rdx = 0x9;"), "{text}");
        assert!(!text.contains("host observes state"), "{text}");
    }
}

#[test]
fn entry_alias_cannot_shadow_architectural_register() {
    struct Collision(std::cell::Cell<usize>);
    impl PresentationOverlay for Collision {
        fn param_name(&self, _: Address, register: &str) -> Option<&str> {
            (register == "rcx").then(|| {
                self.0.set(self.0.get() + 1);
                "rax"
            })
        }
    }
    let f = Fixture::new("fn @caller() -> bv64 {
entry:
    %original: bv64 = read_reg[1, bv64]
    write_reg[0, bv64] 9:bv64
    %new: bv64 = read_reg[0, bv64]
    %out: bv64 = xor %original, %new
    ret %out
}");
    let overlay = Collision(std::cell::Cell::new(0));
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, Some(&overlay), None);
    assert_eq!(overlay.0.get(), 1, "{text}");
    assert!(text.contains("fn caller(entry_rcx: bv64") && text.contains("entry_rcx"), "{text}");
    assert!(!text.contains("fn caller(rax:"), "{text}");
}

#[test]
fn captured_call_proof_stays_inside_one_comment() {
    let f = Fixture::new("fn @caller(%context: bv32) -> () {
entry:
    %object: bv64 = read_reg[1, bv64]
    %ptr: bv64 = add %object, 0x28:bv64
    %target: bv64 = read_mem[bv64, le, align=8] %ptr
    call %context, %target, done
done:
    ret
}");
    let module = ir_analysis::view::PreparedModule::single(
        ENTRY,
        f.functions[&ENTRY].clone(),
        f.provenance.get(&ENTRY).cloned().unwrap_or_default(),
    )
    .unwrap();
    let body_id = module.bodies[&ENTRY].id();
    let proofs = BTreeMap::from([(ENTRY, ir_report::pseudo::FunctionProofs {
        subject_entry: Some(ENTRY),
        body_id: Some(body_id),
        authority: ir_report::pseudo::ProofAuthority::sat_smt(
            None,
            ir_report::pseudo::ProofCompleteness::Complete,
            Vec::new(),
        ),
        constants: BTreeMap::from([(ValueId(0), Bits::from_u64(Width::B32, 0))]),
        branches: Vec::new(),
        site_receipts: Vec::new(),
    })]);
    let options = PseudoOptions { proofs: Some(&proofs), verbose: true, ..Default::default() };
    let (_, text) = f.render_with_body_id(&options, MemoryContract::Normal, Some(&Overlay), None);
    let site = text.lines().find(|line| line.contains("captured context=")).unwrap();
    assert_eq!(site.matches("/*").count(), 1, "{text}");
    assert_eq!(site.matches("*/").count(), 1, "{text}");
    assert!(site.contains("(proved by sat-smt), target="), "{text}");
}

#[test]
fn split_prologue_can_hide_a_save_that_dominates_every_return() {
    let text = Fixture::new("fn @split(%out: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %old: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    jump save
save:
    write_mem[bv64, le, align=1] %slot, %old
    write_reg[3, bv64] 77:bv64
    %value: bv64 = read_reg[3, bv64]
    write_mem[bv64, le, align=1] %out, %value
    %saved: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %saved
    ret
}").pc(inst(1, 0), ENTRY.pc + 8).show(false);
    assert!(!spill_store_at(&text, "@0x1008"), "{text}");
    assert!(text.contains("Prologue saves and exit restores are implicit for: rbx"), "{text}");
    assert!(text.contains("rbx = 0x4d;"), "{text}");
}

#[test]
fn resuming_guard_binds_the_register_value_captured_before_the_callback() {
    let text = Fixture::new("fn @resume(%bad: bv1) -> bv64 {
entry:
    %saved: bv64 = read_reg[0, bv64]
    %result: bv64 = add %saved, 1:bv64
    br_if %bad, fault, done(%result)
fault:
    trap[7]
    jump done(%result)
done(%value: bv64):
    ret %value
}").show(false);
    let (before, after) = text.split_once("trap[7]();").unwrap();
    assert!(before.contains("%2: bv64 = (rax + 1);"), "{text}");
    assert!(after.contains("return (%2);") && !after.contains("rax:bv64"), "{text}");
}

#[test]
fn shrink_wrapped_restore_cancels_a_child_clobber_before_return() {
    let mut f = Fixture::new("fn @shrink(%slow: bv1) -> bv64 {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %old: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    br_if %slow, save, fast
save:
    write_mem[bv64, le, align=1] %slot, %old
    call 0:bv32, 0x2000:bv64, restore
restore:
    %changed: bv64 = read_reg[3, bv64]
    %saved: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %saved
    ret %changed
fast:
    ret 0:bv64
}").pc(inst(1, 0), ENTRY.pc + 8);
    f.functions.insert(CALLEE, parse("fn @child() -> () {
entry:
    write_reg[3, bv64] 77:bv64
    ret
}").unwrap());
    let text = f.show(false);
    assert!(spill_store_at(&text, "@0x1008"), "{text}");
    assert!(text.contains("rbx = child(") && text.contains("rbx = %"), "{text}");

    f.functions.remove(&CALLEE);
    let open = f.show(false);
    assert!(open.contains("open call: arity unproved"), "{open}");
    assert!(spill_store_at(&open, "@0x1008") && open.contains("rbx = %"), "{open}");
}

#[test]
fn caller_observing_saved_lane_keeps_shared_restore_explicit() {
    let mut f = Fixture::new("fn @callee(%slow: bv1) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %old: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    br_if %slow, save, done(%old)
save:
    write_mem[bv64, le, align=1] %slot, %old
    write_reg[3, bv64] 77:bv64
    %saved: bv64 = read_mem[bv64, le, align=1] %slot
    jump done(%saved)
done(%restore: bv64):
    write_reg[3, bv64] %restore
    ret
}").pc(inst(1, 0), ENTRY.pc + 8);
    assert!(!spill_store_at(&f.show(false), "@0x1008"));
    f.functions.insert(CALLEE, parse("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x1000:bv64, done
done:
    %value: bv64 = read_reg[3, bv64]
    ret %value
}").unwrap());
    let text = f.show(false);
    assert!(spill_store_at(&text, "@0x1008") && text.contains("rbx = %"), "{text}");
}

#[test]
fn terminating_mxcsr_callback_observes_callee_carry() {
    let mut f = Fixture::new("fn @producer() -> () {
entry:
    write_reg[17, bv1] 1:bv1
    ret
}");
    f.functions.insert(CALLEE, parse("fn @caller() -> () {
entry:
    call 0:bv32, 0x1000:bv64, test
test:
    %state: bv32 = read_reg[23, bv32]
    %mask: bv32 = and %state, 0xffff9fc0:bv32
    %ok: bv1 = eq %mask, 0x1f80:bv32
    br_if %ok, done, fault
fault:
    trap[fp_control_state]
    trap_exit[fp_control_state]
done:
    ret
}").unwrap());
    let text = f.show(false);
    assert!(text.contains("cf = producer(") && text.contains("cf = 0x1;"), "{text}");
    assert!(text.contains("require_default_mxcsr() else {") && text.contains("trap[fp_control_state]();"), "{text}");
}

#[test]
fn v20_exact_indexed_calls_respect_win64_and_sysv_contracts() {
    let fixture = Fixture::new("fn @caller() -> () {
entry:
    write_reg[17, bv1] 1:bv1
    call 0:bv32, 0x2000:bv64, next
next:
    ret
}");
    let sysv = Abi {
        name: "sysv", arg_banks: ArgBankLayout::Independent,
        args: &[RegId(7), RegId(6), RegId(2), RegId(1)],
        call_stack_home: 0,
        ..ABI
    };
    for (abi, other, reg, name) in [(&ABI, &sysv, 1, "rcx"), (&sysv, &ABI, 7, "rdi")] {
        let mut semantic_contract = ir_index::SemanticContract::new(DIGEST, "x86", abi.name, Default::default());
        semantic_contract.admission = ir_index::ImageAdmission::from_ranges(&[], FIXTURE_READONLY);
        let snapshot = Index {
            header: Header { semantic_contract, ..Default::default() },
            functions: vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_identity().name = "callee".into();
                fixture.edit_local().inputs = vec![reg, 17];
                fixture.edit_local().direct_inputs = vec![reg, 17];
                fixture.edit_joined().indirect_sites = Some(vec![]);
                fixture
            }],
            ..Default::default()
        };
        assert!(CalleeIndex::from_snapshot(&snapshot, DIGEST, "x86", other.name).is_err());
        let index = CalleeIndex::from_snapshot(&snapshot, DIGEST, "x86", abi.name).unwrap();
        let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index),
            (FrameContract::AbiPrivateLocals, abi));
        let call = text.lines().find(|line| line.contains("callee(")).unwrap();
        assert!(call.contains(&format!("{name} = entry_{name}")) && call.contains("cf"), "{text}");
        assert!(!call.contains("arity unproved"), "{text}");
    }
}

#[test]
fn compact_open_signature_declares_only_witnessed_entry_aliases() {
    let fixture = Fixture::new("fn @caller(%target: bv64, %dest: bv64) -> () {
entry:
    %payload: bv64 = read_reg[1, bv64]
    write_mem[bv64, le, align=1] %dest, %payload
    call 0:bv32, %target, next
next:
    ret
}");
    for (overlay, name) in [(None, "entry_rcx"), (Some(&Overlay as &dyn PresentationOverlay), "receiver")] {
        for verbose in [false, true] {
            let text = fixture.render(&PseudoOptions { verbose, ..Default::default() }, MemoryContract::Normal, overlay, None);
            let signature = text.lines().find(|line| line.starts_with("fn ")).unwrap();
            assert!(signature.contains(&format!("{name}: bv64")) && !signature.contains("entry_rdx"), "{text}");
            assert!(signature.contains("...") && signature.contains("open entry, arity unproved"), "{text}");
            let expected = if verbose { format!("= {name}:bv64;") } else { format!("= {name};") };
            assert!(text.contains(&expected), "{text}");
        }
    }
    let strict = fixture.show(true);
    assert!(!strict.contains("entry_rcx") && strict.contains("read_reg[rcx, bv64]"), "{strict}");
}

#[test]
fn compact_shift_and_shift_add_spelling_preserve_width_and_base() {
    for (operation, spelling) in [("shl", "<<"), ("lshr", ">>u"), ("ashr", ">>s")] {
        let fixture = Fixture::new(&format!("fn @shift(%x: bv32, %n: bv32) -> bv32 {{
entry:
    %r: bv32 = {operation} %x, %n
    ret %r
}}"));
        let text = fixture.show(false);
        assert!(text.contains(&format!("(%0 {spelling} %1)")), "{text}");
        let strict = fixture.show(true);
        assert!(strict.contains(&format!("= {operation} %0, %1")) && !strict.contains("bv32(%0"), "{strict}");
    }
    for (amount, base, factor) in [(2, "%x", Some("0x5")), (0, "%x", None),
        (2, "%y", None), (32, "%x", None)] {
        let text = Fixture::new(&format!("fn @scale(%x: bv32, %y: bv32) -> bv32 {{
entry:
    %shift: bv32 = shl %x, {amount}:bv32
    %sum: bv32 = add {base}, %shift
    ret %sum
}}")).show(false);
        if let Some(factor) = factor {
            assert!(text.contains(&format!("(%0 * {factor})")) && !text.contains(" << "), "{text}");
        } else {
            assert!(!text.contains(" * ") && text.contains(" << ") && text.contains(" + "), "{text}");
        }
    }
    let text = Fixture::new("fn @two_shifts(%x: bv32) -> (bv32, bv32) {
entry:
    %a: bv32 = shl %x, 1:bv32
    %b: bv32 = shl %x, 3:bv32
    %far: bv32 = shl %x, 31:bv32
    %sum: bv32 = add %a, %b
    %wrapped: bv32 = add %far, %far
    ret %sum, %wrapped
}").show(false);
    assert!(text.contains("(%0 * 0xa)") && text.contains("(%0 * 0x0)"), "{text}");
    let text = Fixture::new("fn @difference(%x: bv64) -> bv64 {
entry:
    %shift: bv64 = shl %x, 3:bv64
    %result: bv64 = sub %shift, %x
    ret %result
}").show(false);
    assert!(text.contains("(%0 * 0x7)") && !text.contains(" << "), "{text}");
    let text = Fixture::new("fn @mixed(%x: bv32) -> bv64 {
entry:
    %shift: bv32 = shl %x, 2:bv32
    %left: bv64 = zext[bv64] %shift
    %right: bv64 = zext[bv64] %x
    %sum: bv64 = add %left, %right
    ret %sum
}").show(false);
    assert!(!text.contains(" * ") && text.contains(" << ") && text.contains(" + "), "{text}");
}

#[test]
fn affine_stack_display_stays_in_one_pointer_width() {
    for (delta, expected) in [(48, "(entry_rsp + 0x8)"), (40, "entry_rsp")] {
        let f = Fixture::new(&format!("fn @offset() -> bv64 {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %frame: bv64 = sub %sp, 40:bv64
    %out: bv64 = add %frame, {delta}:bv64
    ret %out
}}"));
        let text = f.show(false);
        assert!(text.contains(&format!("return ({expected});")), "{text}");
        let strict = f.show(true);
        assert!(strict.contains("sub %0,") && strict.contains("add %1,") && !strict.contains("entry_rsp"), "{strict}");
    }
    for (middle, visible) in [
        ("%lo: bv32 = trunc[bv32] %frame\n%base: bv64 = zext[bv64] %lo", "zext64"),
        ("%lo: bv32 = trunc[bv32] %frame\n%base: bv64 = sext[bv64] %lo", "sext64"),
        ("%base: bv64 = add %frame, %index", "0x28"),
    ] {
        let text = Fixture::new(&format!("fn @offset(%index: bv64) -> bv64 {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %frame: bv64 = sub %sp, 40:bv64
    {middle}
    %out: bv64 = add %base, 48:bv64
    ret %out
}}")).show(false);
        assert!(text.contains(visible) && text.contains("0x30") && !text.contains("entry_rsp"), "{text}");
    }
}

#[test]
fn a_link_register_return_does_not_prove_a_restored_stack() {
    let abi = &arch_common::abi::O32;
    let fixture = Fixture::new("fn @unbalanced() -> () {
entry:
    %sp: bv64 = read_reg[29, bv64]
    %frame: bv64 = sub %sp, 32:bv64
    write_reg[29, bv64] %frame
    %target: bv64 = read_reg[31, bv64]
    indirect_jump 0:bv32, %target
}");
    let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        (FrameContract::AbiPrivateLocals, abi));
    assert!(text.contains("return;") && text.contains("$sp = ") && text.contains("0x20"), "{text}");
}

#[test]
fn rendered_sp_demand_distinguishes_proved_returns_from_observations() {
    for (observer, live) in [
        ("", false),
        ("barrier[1]", true),
        ("trap[unimplemented]", true),
        ("call 0:bv32, 0x2000:bv64, next\nnext:", true),
        ("br_if %cond, fault, next\nfault: trap[5]\ntrap_exit[5]\nnext:", true),
        ("br_if %cond, a, b\na: jump use\nb: jump use\nuse:\n%current: bv64 = read_reg[4, bv64]\nwrite_mem[bv64, le, align=1] %out, %current", true),
    ] {
        let f = Fixture::new(&format!("fn @stack(%cond: bv1, %out: bv64) -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %frame: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %frame
    {observer}
    %pc: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %pc
}}"));
        let text = f.show(false);
        if observer == "trap[unimplemented]" {
            assert!(text.contains("write_reg[rsp, bv64] %3;\n    trap[unimplemented];"), "{text}");
        } else {
            assert_eq!(text.contains("rsp = ") && text.contains("0x28"), live, "{text}");
        }
        if !live { assert!(text.contains("return;") && !text.contains("0x28"), "{text}"); }
        assert_eq!(f.show(true).matches("write_reg[rsp, bv64]").count(), 2);
    }
    for exit in ["ret", "indirect_jump 0:bv32, %next"] {
        let text = Fixture::new(&format!("fn @exposed(%next: bv64) -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %frame: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %frame
    {exit}
}}")).show(false);
        assert!(text.contains("rsp = ") && text.contains("0x28"), "{text}");
    }
}

#[test]
fn compact_recursive_expressions_keep_bounded_nesting() {
    const DEPTH: usize = 48;
    let mut source = String::from("fn @deep(%seed: bv64, %mask: bv64) -> bv64 {\nentry:\n");
    for i in 0..DEPTH {
        let previous = if i == 0 { "%seed".to_owned() } else { format!("%x{}", i - 1) };
        writeln!(source, "%x{i}: bv64 = xor {previous}, %mask").unwrap();
    }
    writeln!(source, "ret %x{}\n}}", DEPTH - 1).unwrap();
    let text = Fixture::new(&source).show(false);
    assert_eq!(text.matches(" ^ ").count(), DEPTH, "{text}");
    assert!(text.lines().any(|line| line.contains(": bv64 =") && line.contains(" ^ ")), "{text}");
    for line in text.lines() {
        assert!(line.matches(" ^ ").count() <= 9, "{text}");
    }
}

#[test]
fn compact_mxcsr_rounding_shorthand_requires_the_exact_capture_and_bit_mapping() {
    for (top, low, high, source, short) in [
        (0, 13, 14, "%mxcsr", true),
        (1, 13, 14, "%mxcsr", false),
        (0, 12, 14, "%mxcsr", false),
        (0, 13, 15, "%mxcsr", false),
        (0, 13, 14, "%other", false),
    ] {
        let fixture = Fixture::new(&format!("fn @rounding(%other: bv32) -> bv3 {{
entry:
    %mxcsr: bv32 = read_reg[23, bv32]
    %lo: bv1 = extract[{low}, bv1] {source}
    %hi: bv1 = extract[{high}, bv1] %mxcsr
    %mixed: bv1 = xor %lo, %hi
    %pair: bv2 = concat %mixed, %hi
    %mode: bv3 = concat {top}:bv1, %pair
    ret %mode
}}"));
        let text = fixture.show(false);
        assert_eq!(text.lines().any(|line| line.trim_start().starts_with("return ") && line.contains("rm(")), short, "{text}");
        if short {
            assert!(text.contains("FP bookkeeping: expand"), "{text}");
        } else {
            assert!(text.contains("concat") && text.contains("extract"), "{text}");
        }
        let strict = fixture.show(true);
        assert!(!strict.contains("rm(") && strict.contains("concat"), "{strict}");
    }
}

#[test]
fn v20_aapcs_link_mode_requires_a_matching_direct_link_write() {
    let mut semantic_contract = ir_index::SemanticContract::new(DIGEST, "gba", "aapcs", Default::default());
    semantic_contract.admission = ir_index::ImageAdmission::from_ranges(&[], FIXTURE_READONLY);
    let snapshot = Index {
        header: Header { semantic_contract, ..Default::default() },
        functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_identity().name = "arm_leaf".into();
            fixture.edit_local().inputs = vec![0];
            fixture.edit_local().direct_inputs = vec![0];
            fixture.edit_machine().effects = ir_index::EffectFlags { unresolved_indirect: true, host_observer: true, ..Default::default() };
            fixture.edit_local().effects_mode = Some(ir_index::LinkModeEffects { bit: false, ..Default::default() });
            fixture.edit_joined().indirect_sites = Some(vec![]);
            fixture
        }],
        ..Default::default()
    };
    let abi = &arch_common::abi::AAPCS;
    let index = CalleeIndex::from_snapshot(&snapshot, DIGEST, "gba", abi.name).unwrap();
    for (setup, closed) in [
        ("write_reg[14, bv32] 0x1010:bv32", true),
        ("write_reg[14, bv32] 0x1011:bv32", false),
        ("", false),
    ] {
        let fixture = Fixture::new(&format!("fn @caller() -> () {{
entry:
    {setup}
    call 0:bv32, 0x2000:bv32, next
next:
    ret
}}"));
        let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index),
            (FrameContract::AbiPrivateLocals, abi));
        let call = text.lines().find(|line| line.contains("arm_leaf(")).unwrap();
        assert!(call.contains("r0"), "{text}");
        assert!(!call.contains("host observes state"), "{text}");
        assert_eq!(call.contains("arity unproved"), !closed, "{text}");
    }
}

#[test]
fn width_aware_overlay_separates_exact_overlapping_and_unmatched_accesses() {
    use ir_index::overlay::{FunctionNote, Overlay, OverlayProvenance, Stamped, StructDef, StructField};
    let mut overlay = Overlay::new("0123456789abcdef0123456789abcdef01234567").unwrap();
    overlay.structs.insert("Record".into(), StructDef {
        size: Some(Stamped::new(16, OverlayProvenance::Analyst)),
        fields: vec![
            StructField { offset: 4, width: 32, name: "tag".into(), type_hint: Some("u32".into()), enum_ref: None, comment: Some("proved".into()), provenance: OverlayProvenance::Analyst },
            StructField { offset: 8, width: 16, name: "lo".into(), type_hint: None, enum_ref: None, comment: None, provenance: OverlayProvenance::Analyst },
            StructField { offset: 10, width: 16, name: "hi".into(), type_hint: None, enum_ref: None, comment: None, provenance: OverlayProvenance::Analyst },
        ],
    });
    let mut fn_ov = FunctionNote::default();
    fn_ov.param_types.insert("rcx".into(), Stamped::new("Record*".into(), OverlayProvenance::Analyst));
    overlay.functions.insert(ir_index::overlay::pc_key(ENTRY.into()).to_string(), fn_ov);

    let text = Fixture::new("fn @overlay_widths() -> (bv32, bv16, bv32, bv16) {
entry:
    %base: bv64 = read_reg[1, bv64]
    %p4: bv64 = add %base, 4:bv64
    %exact: bv32 = read_mem[bv32, le, align=1] %p4
    %sub: bv16 = read_mem[bv16, be, align=1] %p4
    %p8: bv64 = add %base, 8:bv64
    %span: bv32 = read_mem[bv32, le, align=1] %p8
    %p12: bv64 = add %base, 12:bv64
    %miss: bv16 = read_mem[bv16, le, align=1] %p12
    ret %exact, %sub, %span, %miss
}").render(&PseudoOptions::default(), MemoryContract::Normal, Some(&overlay), None);

    // Exact match uses the field name (never elevating overlay comment "proved").
    assert!(text.contains("entry_rcx->tag /* +0x4:bv32 (overlay) (u32);"), "{text}");
    let body = text.split_once("bb0:").expect("bb0").1;
    assert!(!body.contains("proved"), "{body}");
    // Subfield access uses explicit byte view + non-authoritative alternative + L1 big-endian note.
    assert!(text.contains("*(bv16*)(entry_rcx + 0x4) /* +0x4:bv16 (overlay alt, non-authoritative): tag@+0x4:bv32;") && text.contains("/* be align=1 */"), "{text}");
    // Cross-field access lists both overlapping candidates explicitly.
    assert!(text.contains("*(bv32*)(entry_rcx + 0x8) /* +0x8:bv32 (overlay alt, non-authoritative): lo@+0x8:bv16, hi@+0xa:bv16;"), "{text}");
    // Unmatched offset stays raw overlay-type fallback (never labeled as tag/lo/hi).
    assert!(text.contains("entry_rcx->field_c /* +0xc:bv16 (overlay type);"), "{text}");
}

#[test]
fn function_proofs_rejects_mismatched_subject_body_and_unverified_authority() {
    use ir_report::pseudo::{FunctionProofs, ProofAuthority, ProofCompleteness, ProofSource, ProofValidity};
    let f = Fixture::new("fn @bound() -> bv32 {
entry:
    %x: bv32 = read_reg[1, bv32]
    ret %x
}");
    let other_entry = Address { context: ENTRY.context, pc: ENTRY.pc + 0x100 };
    let (body_id, _) = f.render_with_body_id(&PseudoOptions::default(), MemoryContract::Normal, None, None);

    // Mismatched subject_entry is ignored.
    let wrong_subject = BTreeMap::from([(ENTRY, FunctionProofs {
        subject_entry: Some(other_entry),
        body_id: Some(body_id),
        authority: ProofAuthority::sat_smt(None, ProofCompleteness::Complete, Vec::new()),
        constants: BTreeMap::from([(ValueId(0), Bits::from_u64(Width::B32, 7))]),
        branches: vec!["stale branch".into()],
        site_receipts: Vec::new(),
    })]);
    let (_, text) = f.render_with_body_id(&PseudoOptions { proofs: Some(&wrong_subject), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(!text.contains("proved by sat-smt") && !text.contains("stale branch"), "{text}");

    // None == None body_id on a raw table is rejected (never accepts missing BodyIds).
    let none_body = BTreeMap::from([(ENTRY, FunctionProofs {
        subject_entry: Some(ENTRY),
        body_id: None,
        authority: ProofAuthority::sat_smt(None, ProofCompleteness::Complete, Vec::new()),
        constants: BTreeMap::from([(ValueId(0), Bits::from_u64(Width::B32, 7))]),
        branches: vec!["stale branch".into()],
        site_receipts: Vec::new(),
    })]);
    let text = f.render(&PseudoOptions { proofs: Some(&none_body), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(!text.contains("proved by sat-smt") && !text.contains("stale branch"), "{text}");

    // Unverified / External authority is never stamped as proved.
    let unverified = BTreeMap::from([(ENTRY, FunctionProofs {
        subject_entry: Some(ENTRY),
        body_id: Some(body_id),
        authority: ProofAuthority {
            source: ProofSource::External,
            run: None,
            scope: None,
            completeness: ProofCompleteness::Unknown,
            validity: ProofValidity::Unverified,
            premises: Vec::new(),
        },
        constants: BTreeMap::from([(ValueId(0), Bits::from_u64(Width::B32, 7))]),
        branches: vec!["unverified branch".into()],
        site_receipts: Vec::new(),
    })]);
    let (_, text) = f.render_with_body_id(&PseudoOptions { proofs: Some(&unverified), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(!text.contains("proved by sat-smt") && !text.contains("unverified branch"), "{text}");

    // Conditional SatSmt proof explicitly surfaces its premises (including on branches).
    let conditional = BTreeMap::from([(ENTRY, FunctionProofs {
        subject_entry: Some(ENTRY),
        body_id: Some(body_id),
        authority: ProofAuthority::sat_smt(Some("test".into()), ProofCompleteness::Partial, vec!["default-mxcsr".into()]),
        constants: BTreeMap::from([(ValueId(0), Bits::from_u64(Width::B32, 7))]),
        branches: vec!["pruned branch".into()],
        site_receipts: Vec::new(),
    })]);
    let (_, text) = f.render_with_body_id(&PseudoOptions { proofs: Some(&conditional), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(text.contains("proved by sat-smt (partial; conditional: default-mxcsr)"), "{text}");
    assert!(text.contains("pruned branch (partial; conditional: default-mxcsr)"), "{text}");

    // Missing subject_entry is rejected.
    let no_subject = BTreeMap::from([(ENTRY, FunctionProofs {
        subject_entry: None,
        body_id: Some(body_id),
        authority: ProofAuthority::sat_smt(None, ProofCompleteness::Complete, Vec::new()),
        constants: BTreeMap::from([(ValueId(0), Bits::from_u64(Width::B32, 7))]),
        branches: Vec::new(),
        site_receipts: Vec::new(),
    })]);
    let (_, text) = f.render_with_body_id(&PseudoOptions { proofs: Some(&no_subject), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(!text.contains("proved by sat-smt"), "{text}");

    // Empty conditional premises cannot print "(conditional: )".
    let empty_premises = BTreeMap::from([(ENTRY, FunctionProofs {
        subject_entry: Some(ENTRY),
        body_id: Some(body_id),
        authority: ProofAuthority {
            source: ProofSource::SatSmt,
            run: None,
            scope: None,
            completeness: ProofCompleteness::Complete,
            validity: ProofValidity::Conditional,
            premises: Vec::new(),
        },
        constants: BTreeMap::from([(ValueId(0), Bits::from_u64(Width::B32, 7))]),
        branches: Vec::new(),
        site_receipts: Vec::new(),
    })]);
    let (_, text) = f.render_with_body_id(&PseudoOptions { proofs: Some(&empty_premises), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(text.contains("conditional: unspecified premises"), "{text}");
}

#[test]
fn structured_call_renders_site_receipt_and_capability_conflicts() {
    use ir_report::pseudo::{FunctionProofs, ProofAuthority, ProofCompleteness, ProofSource, ProofValidity, SiteReceiptAnnotation};
    let f = Fixture::new(
        "fn @caller() -> () {
          bb0:
            %p: bv32 = read_reg[0, bv32]
            call 0:bv32, 0x2000:bv32, bb1
          bb1:
            ret
        }",
    );
    let (body_id, _) = f.render_with_body_id(&PseudoOptions::default(), MemoryContract::Normal, None, None);
    let proofs = BTreeMap::from([(ENTRY, FunctionProofs {
        subject_entry: Some(ENTRY),
        body_id: Some(body_id),
        authority: ProofAuthority::sat_smt(Some("caller".into()), ProofCompleteness::Complete, Vec::new()),
        constants: BTreeMap::new(),
        branches: Vec::new(),
        site_receipts: vec![SiteReceiptAnnotation {
            call_block: BlockId(0),
            invocation: Address { context: ENTRY.context, pc: 0x2000 },
            source: ProofSource::SatSmt,
            scope: Some("structured call".into()),
            observer: "GbaPhysical".into(),
            premises: vec!["a=b".into()],
            completeness: ProofCompleteness::Complete,
            validity: ProofValidity::Conditional,
            guard_status: "Guarded".into(),
            termination: "Total".into(),
            reads: "Empty".into(),
            writes: "Preserve".into(),
            original_used: false,
        }],
    })]);
    let (_, text) = f.render_with_body_id(&PseudoOptions { proofs: Some(&proofs), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(text.contains("receipt@0x2000/ctx"), "{text}");
    assert!(text.contains("scope=\"structured call\""), "{text}");
    assert!(text.contains("premises=[\"a=b\"]"), "{text}");
    assert!(text.contains("original_used=false"), "{text}");
    f.with_prepared(MemoryContract::Normal, None, |input| {
        let opts = PseudoOptions { proofs: Some(&proofs), ..Default::default() };
        let json = ir_report::pseudo::render_pseudo_json_to_string(input, &opts, None).unwrap();
        let doc: serde_json::Value = serde_json::from_str(&json).unwrap();
        let receipt = &doc["functions"][0]["site_receipt_annotations"][0];
        assert_eq!(receipt["scope"], "structured call");
        assert_eq!(receipt["premises"][0], "a=b");
        assert!(receipt.get("summary").is_none());
    });
    let (_, strict) = f.render_with_body_id(&PseudoOptions { strict: true, proofs: Some(&proofs), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(!strict.contains("receipt@0x2000"), "{strict}");
    // Site receipts remain visible with matching body_id even when function-wide
    // authority is default (while function-wide branches/constants stay suppressed).
    let default_auth = BTreeMap::from([(ENTRY, FunctionProofs {
        subject_entry: Some(ENTRY),
        body_id: Some(body_id),
        authority: ProofAuthority::default(),
        constants: BTreeMap::new(),
        branches: vec!["should-not-print".into()],
        site_receipts: proofs[&ENTRY].site_receipts.clone(),
    })]);
    let (_, default_text) = f.render_with_body_id(&PseudoOptions { proofs: Some(&default_auth), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(default_text.contains("receipt@0x2000/ctx"), "{default_text}");
    assert!(!default_text.contains("should-not-print"), "{default_text}");
}

#[test]
fn strict_pseudo_window_and_root_only_window_behave_cleanly() {
    use ir_report::pseudo::PseudoWindow;
    let f = Fixture::new(
        "fn @win(%c: bv1, %x: bv32, %y: bv32) -> bv32 {
          bb0:
            br_if %c, bb1(%x), bb2
          bb1(%p: bv32):
            %a: bv32 = add %p, 1:bv32
            br_if %c, bb3, bb4
          bb2:
            jump bb1(%y)
          bb3:
            ret %p
          bb4:
            ret %x
        }",
    );
    let blocks = std::collections::BTreeSet::from([1usize]);
    let window = PseudoWindow::Blocks { blocks, limit_blocks: None };
    let (_, strict) = f.render_with_body_id(
        &PseudoOptions { strict: true, window: Some(&window), ..Default::default() },
        MemoryContract::Normal,
        None,
        None,
    );
    assert!(strict.contains("bb1"), "{strict}");
    assert!(!strict.contains("bb0:"), "{strict}");
    let (_, non_root) = f.render_with_body_id(
        &PseudoOptions {
            window: Some(&window),
            window_root: Some(Address { context: ENTRY.context, pc: ENTRY.pc + 0x100 }),
            ..Default::default()
        },
        MemoryContract::Normal,
        None,
        None,
    );
    assert!(non_root.contains("bb0:") && non_root.contains("return (%3);"), "{non_root}");
    assert!(!non_root.contains("omitted incoming:"), "{non_root}");
    let bb3_only = PseudoWindow::Blocks {
        blocks: std::collections::BTreeSet::from([3usize]),
        limit_blocks: None,
    };
    let (_, ext_param) = f.render_with_body_id(
        &PseudoOptions { window: Some(&bb3_only), ..Default::default() },
        MemoryContract::Normal,
        None,
        None,
    );
    assert!(ext_param.contains("external defs:") && ext_param.contains("bb1"), "{ext_param}");
}
