use ir_analysis::value::{AbsVal, Relation, analyze};
use ir_core::{
    ast::{Binary, Bits, BlockId, Function, Operand, Unary, ValueId, Width},
    provenance::Site,
    text::parse,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, Step};

const RELATIONS: [Relation; 6] = [
    Relation::Eq, Relation::Ne, Relation::Ult, Relation::Ule, Relation::Slt, Relation::Sle,
];
const WIDTHS: [Width; 4] = [
    Width::B1,
    Width::new(2).expect("nonzero width"),
    Width::B3,
    Width::new(4).expect("nonzero width"),
];

struct NoEvents;

impl MachineEnv for NoEvents {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        Err(format!("unexpected event in integer soundness oracle: {event:?}"))
    }
}

fn concrete_relation(lhs: &Bits, rhs: &Bits, relation: Relation) -> bool {
    assert_eq!(lhs.width(), rhs.width());
    let shift = 64 - lhs.width().bits();
    let (a, b) = (lhs.low_u64(), rhs.low_u64());
    let (sa, sb) = (((a << shift) as i64) >> shift, ((b << shift) as i64) >> shift);
    match relation {
        Relation::Eq => a == b,
        Relation::Ne => a != b,
        Relation::Ult => a < b,
        Relation::Ule => a <= b,
        Relation::Slt => sa < sb,
        Relation::Sle => sa <= sb,
    }
}

// A binding from an omitted block cannot be in scope on any path that avoids it.
// Compute this separately: the evaluator keeps old dynamic bindings after leaving
// their scope, and using the analysis to decide which ones to check is circular.
fn reachable_without(f: &Function, omitted: usize) -> Vec<bool> {
    let mut seen = vec![false; f.blocks.len()];
    let mut pending = vec![0];
    while let Some(block) = pending.pop() {
        if block == omitted || seen[block] {
            continue;
        }
        seen[block] = true;
        pending.extend(f.blocks[block].term.edges().map(|edge| edge.block.0 as usize));
    }
    seen
}

#[derive(Default)]
struct ExitFacts {
    values: Vec<(ValueId, AbsVal)>,
    relations: Vec<(ValueId, ValueId, Relation)>,
}

fn check_concrete(
    f: &Function,
    inputs: impl IntoIterator<Item = Vec<Bits>>,
    fuel: usize,
    expect_revisit: bool,
) -> Result<(), String> {
    let executable = Executable::new(f).map_err(|error| format!("{}: {error}", f.name))?;
    let analysis = analyze(f).map_err(|error| format!("{}: {error}", f.name))?;
    let avoid: Vec<_> = (0..f.blocks.len()).map(|block| reachable_without(f, block)).collect();
    let definitions: Vec<_> = f.params.iter().map(|param| (param.id, None)).chain(
        f.blocks.iter().enumerate().flat_map(|(block, data)| {
            data.params.iter().chain(data.insts.iter().flat_map(|inst| &inst.results))
                .map(move |binding| (binding.id, Some(block)))
        }),
    ).collect();
    let mut exits = Vec::with_capacity(f.blocks.len());
    for (index, _) in f.blocks.iter().enumerate() {
        let block = BlockId(index as u32);
        let reachable = analysis.reachable(block);
        let in_scope = |definition: Option<usize>| definition.is_none_or(|b| !avoid[b][index]);
        let mut facts = ExitFacts::default();
        facts.relations.extend(analysis.relations(block));
        for &(lhs, definition) in &definitions {
            let value = analysis.operand(block, &Operand::Value(lhs));
            assert_eq!(value.is_some(), reachable && in_scope(definition),
                "{}: wrong scope or reachability for {lhs:?} at {block:?}", f.name);
            if let Some(value) = value {
                facts.values.push((lhs, value));
            }
            facts.relations.extend(analysis.upper_bounds(block, lhs).map(|(rel, rhs)| (lhs, rhs, rel)));
            for &(rhs, _) in &definitions {
                for rel in RELATIONS {
                    if analysis.relation(block, lhs, rhs, rel) {
                        facts.relations.push((lhs, rhs, rel));
                    }
                }
            }
        }
        facts.relations.sort_unstable();
        facts.relations.dedup();
        for &(lhs, rhs, rel) in &facts.relations {
            assert!(facts.values.iter().any(|&(id, _)| id == lhs)
                && facts.values.iter().any(|&(id, _)| id == rhs),
                "{}: out-of-scope relation {lhs:?} {rel:?} {rhs:?} at {block:?}", f.name);
        }
        exits.push(reachable.then_some(facts));
    }

    let mut last_visit = vec![None; f.blocks.len()];
    for (run, args) in inputs.into_iter().enumerate() {
        let mut machine = executable.start(&args)?;
        let mut returned = false;
        let mut repeated = false;
        for step in 0..fuel {
            if let Some(Site::Term(block)) = machine.site() {
                let index = block.0 as usize;
                repeated |= last_visit[index].replace(run) == Some(run);
                let facts = exits[index].as_ref().unwrap_or_else(|| {
                    panic!("{}: concrete path reached abstractly unreachable {block:?}, step {step}, inputs {args:?}", f.name)
                });
                for &(value, abstract_value) in &facts.values {
                    let actual = machine.value(value).expect("in-scope value must have a concrete binding");
                    assert_eq!(abstract_value.width(), actual.width());
                    assert!(abstract_value.contains(actual.low_u64()),
                        "{}: {block:?}, step {step}, inputs {args:?}: {value:?} = {actual:?} is outside {abstract_value:?}", f.name);
                }
                for &(lhs, rhs, rel) in &facts.relations {
                    let a = machine.value(lhs).expect("relation lhs must have a concrete binding");
                    let b = machine.value(rhs).expect("relation rhs must have a concrete binding");
                    assert!(concrete_relation(a, b, rel),
                        "{}: {block:?}, step {step}, inputs {args:?}: {lhs:?} {rel:?} {rhs:?} fails for {a:?}, {b:?}", f.name);
                }
            }
            match machine.step(&mut NoEvents)? {
                Step::Advanced(_) => {}
                Step::Exit(Exit::Return(_)) => {
                    returned = true;
                    break;
                }
                Step::Exit(exit) => panic!("{}: unexpected exit {exit:?}, inputs {args:?}", f.name),
            }
        }
        assert!(returned, "{}: concrete execution exhausted fuel, inputs {args:?}", f.name);
        assert_eq!(repeated, expect_revisit, "{}: unexpected loop coverage, inputs {args:?}", f.name);
    }
    Ok(())
}

fn input_grid<'a>(inputs: &'a [(&'a str, Width)]) -> impl Iterator<Item = Vec<Bits>> + 'a {
    let bits = inputs.iter().map(|&(_, width)| width.bits()).sum::<u16>();
    (0..1u64 << bits).map(move |mut n| {
        inputs.iter().map(|&(_, width)| {
            let value = Bits::from_u64(width, n & ((1u64 << width.bits()) - 1));
            n >>= width.bits();
            value
        }).collect()
    })
}

fn parse_case(name: &str, source: &str) -> Result<Function, String> {
    parse(source).map_err(|error| format!("{name}: {error}\n{source}"))
}

fn check_scalar(
    name: &str,
    inputs: &[(&str, Width)],
    output: Width,
    expression: &str,
    split: &str,
) -> Result<(), String> {
    let params = inputs.iter().map(|(name, width)| format!("%{name}: {width}"))
        .collect::<Vec<_>>().join(", ");
    let guards = if output == Width::B1 {
        // Rejoin before testing each spelling so both outcomes are tested from
        // the original flag, not just from an already constrained branch.
        "%word: bv8 = zext[bv8] %out
        br_if %out, direct_true, direct_false
        direct_true:
            jump widened_zero
        direct_false:
            jump widened_zero
        widened_zero:
            %zero: bv1 = eq %word, 0:bv8
            br_if %zero, zero_true, zero_false
        zero_true:
            jump widened_one
        zero_false:
            jump widened_one
        widened_one:
            %one: bv1 = eq 1:bv8, %word
            br_if %one, one_true, one_false
        one_true:
            jump probe
        one_false:
            jump probe"
    } else {
        "jump probe"
    };
    let narrow = |side: &str| {
        let some_y = inputs.iter().find_map(|&(name, width)| (name == "y").then_some(width));
        if let Some(width) = some_y {
            let half = 1u64 << (width.bits() - 1);
            let cut = if half > 1 { half + 1 } else { half };
            format!(
                "{side}:
                    %{side}_few: bv1 = ult %y, {cut}:{width}
                    br_if %{side}_few, {side}_low, {side}_high
                {side}_low:
                    %{side}_low_value: {output} = {expression}
                    jump join(%{side}_low_value)
                {side}_high:
                    %{side}_high_value: {output} = {expression}
                    jump join(%{side}_high_value)"
            )
        } else {
            format!(
                "{side}:
                    %{side}_value: {output} = {expression}
                    jump join(%{side}_value)"
            )
        }
    };
    let first = narrow("first");
    let second = narrow("second");
    let f = parse_case(name, &format!(
        "fn @{name}({params}) -> () {{
        entry:
            %out: {output} = {expression}
            {guards}
        probe:
            {split}, first, second
        {first}
        {second}
        join(%merged: {output}):
            ret
        }}",
    ))?;
    check_concrete(&f, input_grid(inputs), 48, false)
}

#[test]
fn exhaustive_scalar_operations_and_guards() -> Result<(), String> {
    for width in WIDTHS {
        let cut = 1u64 << (width.bits() - 1);
        let split = format!("%split: bv1 = ult %x, {cut}:{width}\n            br_if %split");
        let one = [("x", width)];
        let two = [("x", width), ("y", width)];
        for &op in Unary::ALL {
            let op = op.name();
            check_scalar(&format!("{op}_{width}"), &one, width, &format!("{op} %x"), &split)?;
        }
        for &op in Binary::ALL {
            let output = if op.is_comparison() { Width::B1 } else { width };
            let op = op.name();
            check_scalar(&format!("{op}_{width}"), &two, output, &format!("{op} %x, %y"), &split)?;
            check_scalar(&format!("{op}_self_{width}"), &one, output, &format!("{op} %x, %x"), &split)?;
        }
        check_scalar(&format!("select_{width}"), &[("x", width), ("y", width), ("flag", Width::B1)],
            width, "select %flag, %x, %y", "br_if %flag")?;
        check_scalar(&format!("select_self_{width}"), &[("x", width), ("flag", Width::B1)],
            width, "select %flag, %x, %x", &split)?;
    }
    Ok(())
}

// The seed is part of every case name, so one failing CFG can be reconstructed
// without relying on process randomness or running previous cases.
struct Rng(u64);

impl Rng {
    fn below(&mut self, limit: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1);
        (self.0 >> 32) % limit
    }
}

fn generated_cfg(seed: u64) -> Result<(Function, Width, bool), String> {
    let mut rng = Rng(seed);
    let width = WIDTHS[rng.below(WIDTHS.len() as u64) as usize];
    let max = (1u64 << width.bits()) - 1;
    let delta = 1 + rng.below(max);
    let other = 1 + rng.below(max);
    let (counter_op, start, stop) = if rng.below(2) == 0 {
        ("add", 6, 1 + rng.below(3))
    } else {
        ("sub", 1, 5 + rng.below(3))
    };
    let orders = ["ult", "ule", "slt", "sle", "eq", "ne"];
    let guards = ["and", "or", "xor"];
    let order = orders[rng.below(orders.len() as u64) as usize];
    let right_order = orders[rng.below(orders.len() as u64) as usize];
    let left_bool = guards[rng.below(guards.len() as u64) as usize];
    let right_bool = guards[rng.below(guards.len() as u64) as usize];
    let flag_value = rng.below(2);
    let ordered_branch = match rng.below(3) {
        0 => "br_if %order".to_owned(),
        1 => format!("%test: bv1 = eq %wide, {flag_value}:bv8\n            br_if %test"),
        _ => format!("%test: bv1 = eq {flag_value}:bv8, %wide\n            br_if %test"),
    };
    let shape = seed % 4;
    let name = format!("generated_{seed:016x}");
    let (routing, extra) = match shape {
        0 => (
            "br_if %direction, done, finish(%q, %p, %keep)".to_owned(),
            format!("finish(%f: {width}, %g: {width}, %stop: bv1):\n            jump done"),
        ),
        1 => (
            "br_if %direction, header(%next, %p, %q, %keep), header(%next, %q, %p, %keep)".to_owned(),
            String::new(),
        ),
        2 => (
            "br_if %direction, header(%next, %p, %q, %keep), rotate(%p, %q, %keep)".to_owned(),
            format!("rotate(%r0: {width}, %r1: {width}, %r2: bv1):\n            jump header(%next, %r1, %r0, %r2)"),
        ),
        _ => (
            "br_if %direction, rotate(%p, %q, %keep), rotate(%q, %p, %order)".to_owned(),
            format!("rotate(%r0: {width}, %r1: {width}, %r2: bv1):\n            %flip: bv1 = not %r2\n            jump header(%next, %r1, %r0, %flip)"),
        ),
    };
    let f = parse_case(&name, &format!(
        "fn @{name}(%a: {width}, %b: {width}, %flag: bv1) -> () {{
        entry:
            %negative: bv1 = slt %a, 0:{width}
            %mode: bv1 = xor %flag, %negative
            br_if %mode, header({start}:bv3, %a, %b, %flag), header({start}:bv3, %b, %a, %mode)
        header(%i: bv3, %x: {width}, %y: {width}, %toggle: bv1):
            %more: bv1 = ne %i, {stop}:bv3
            br_if %more, body, done
        body:
            %next: bv3 = {counter_op} %i, 1:bv3
            %order: bv1 = {order} %x, %y
            %wide: bv8 = zext[bv8] %order
            {ordered_branch}, left(%x, %y, %toggle), right(%y, %x, %toggle)
        left(%u: {width}, %v: {width}, %cond: bv1):
            %inc: {width} = add %u, {delta}:{width}
            %dec: {width} = sub %v, {other}:{width}
            %aux: bv1 = {left_bool} %order, %cond
            %inv: bv1 = not %cond
            %left_out: {width} = select %aux, %inc, %dec
            br_if %aux, mix(%left_out, %dec, %inv), mix(%dec, %left_out, %cond)
        right(%r: {width}, %s: {width}, %mask: bv1):
            %rfirst: {width} = sub %r, {delta}:{width}
            %rsecond: {width} = add %s, {other}:{width}
            %rflag: bv1 = {right_bool} %order, %mask
            %right_test: bv1 = {right_order} %rfirst, %rsecond
            br_if %right_test, mix(%rfirst, %rsecond, %rflag), mix(%rsecond, %rfirst, %mask)
        mix(%p: {width}, %q: {width}, %keep: bv1):
            %choice: {width} = select %keep, %p, %q
            %direction: bv1 = eq %choice, %q
            {routing}
        {extra}
        done:
            ret
        }}",
    ))?;
    Ok((f, width, shape != 0))
}

#[test]
fn seeded_cfgs_and_loops_on_concrete_paths() -> Result<(), String> {
    for case in 0..288u64 {
        let seed = 0x7f04_2480_67f9_bdf3u64.wrapping_add(case.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let (f, width, loops) = generated_cfg(seed)?;
        let max = (1u64 << width.bits()) - 1;
        let sign = 1u64 << (width.bits() - 1);
        let boundary = [(0, max), (max, 0), (max, max), (0, 0), (sign - 1, sign), (sign, sign - 1)];
        let mut rng = Rng(seed ^ 0x984a_49d0_e21c_385f);
        let random = (0..6).map(|_| (rng.below(max + 1), rng.below(max + 1)));
        let mut tested = [0u16; 16];
        let inputs = boundary.into_iter().chain(random).filter(|&(a, b)| {
            let bit = 1u16 << b;
            let row = &mut tested[a as usize];
            let seen = *row & bit != 0;
            *row |= bit;
            !seen
        }).flat_map(|(a, b)| {
            (0..=1).map(move |flag| {
                vec![
                    Bits::from_u64(width, a),
                    Bits::from_u64(width, b),
                    Bits::from_u64(Width::B1, flag),
                ]
            })
        });
        check_concrete(&f, inputs, 160, loops)?;
    }
    Ok(())
}
