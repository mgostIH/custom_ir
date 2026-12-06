use super::*;

fn function(body: &str) -> Result<Function, String> {
    ir_core::text::parse(&format!("fn @tick() -> () {{\n entry:\n{body}\n}}"))
}

#[test]
fn reachable_basis_separates_predicate_effect_and_mutating_helpers() -> Result<(), String> {
    let c:Contract=serde_json::from_str(r#"{"initial":0,"state":{"address":16,"width":8},"inputs":[{"name":"reset","address":32,"width":8,"values":[0,1]}],"result_register":2,"link_register":31}"#).map_err(|e|e.to_string())?;
    let p = Program {
        immutable: vec![],
        handlers: vec![10, 11, 12, 13, 14],
        bodies: BTreeMap::from([
            (
                10,
                function(
                    "call 0:bv32, 90:bv32, test\n test:\n %p: bv8 = read_reg[2, bv8]\n %yes: bv1 = ne %p, 0:bv8\n br_if %yes, to_one, done\n to_one:\n write_mem[bv8, le, align=1] 16:bv32, 1:bv8\n jump done\n done:\n ret",
                )?,
            ),
            (11, function("call 0:bv32, 91:bv32, done\n done:\n ret")?),
            (
                12,
                function(
                    "call 0:bv32, 92:bv32, done\n done:\n write_mem[bv8, le, align=1] 16:bv32, 3:bv8\n ret",
                )?,
            ),
            (
                13,
                function(
                    "%x: bv8 = read_mem[bv8, le, align=1] 32:bv32\n %z: bv1 = eq %x, 0:bv8\n %s: bv8 = select %z, 3:bv8, 0:bv8\n write_mem[bv8, le, align=1] 16:bv32, %s\n ret",
                )?,
            ),
            (14, function("trap_exit[42]")?),
            (90, function("write_reg[2, bv8] 0:bv8\n ret")?),
            (
                91,
                function("write_mem[bv8, le, align=1] 16:bv32, 2:bv8\n ret")?,
            ),
            (
                92,
                function("write_mem[bv8, le, align=1] 64:bv32, 42:bv8\n ret")?,
            ),
        ]),
    };
    let m = Machine::new(&c, &p)?;
    assert!(matches!(m.mode[&91], Helper::Execute));
    let graph = tree::learn(0, &m.axes, |s, l| m.step(s, l))?;
    assert_eq!(graph.states, [0, 1, 2, 3]);
    assert!(graph.replayed_counterexamples.iter().any(|w| w.len() >= 4));
    for state in 0..4 {
        for reset in 0..2 {
            for pred in 0..2 {
                let letter = BTreeMap::from([
                    ("reset".to_owned(), reset),
                    ("call_ret@0x5a".to_owned(), pred),
                ]);
                let matches: Vec<_> = graph
                    .transitions
                    .iter()
                    .filter(|t| {
                        t.state == state
                            && t.guard
                                .iter()
                                .all(|(k, values)| values.contains(&letter[k]))
                    })
                    .collect();
                let [row] = matches.as_slice() else {
                    return Err("not a deterministic, total row".into());
                };
                assert_eq!(
                    row.output.next,
                    match state {
                        0 => pred,
                        1 => 2,
                        2 => 3,
                        _ if reset == 0 => 3,
                        _ => 0,
                    }
                );
                let event = match state {
                    0 => Some("call 0x5a"),
                    1 => Some("call 0x5b"),
                    2 => Some("call 0x5c"),
                    _ => None,
                };
                assert_eq!(
                    row.output
                        .emits
                        .iter()
                        .map(String::as_str)
                        .collect::<Vec<_>>(),
                    event.into_iter().collect::<Vec<_>>()
                );
            }
        }
    }
    Ok(())
}
