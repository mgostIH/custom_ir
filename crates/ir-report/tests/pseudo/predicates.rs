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
