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
    let graph = tree::learn(0, &m.finite_axes().ok_or("not finite")?, |s, l| {
        m.step(s, l)
    })?;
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

#[test]
fn finite_predicate_result_drives_state_through_an_executed_helper() -> Result<(), String> {
    let c: Contract = serde_json::from_str(r#"{"initial":0,"state":{"address":16,"width":8},"result_register":2,"link_register":31,"assume_disjoint":[90]}"#).map_err(|e|e.to_string())?;
    let p = Program {
        handlers: vec![10, 11],
        bodies: BTreeMap::from([
            (10, function("call 0:bv32, 90:bv32, store\n store:\n call 0:bv32, 91:bv32, done\n done:\n ret")?),
            (11, function("ret")?),
            (91, function("%p: bv8 = read_reg[2, bv8]\n write_mem[bv8, le, align=1] 16:bv32, %p\n ret")?),
        ]),
        ..Default::default()
    };
    let m = Machine::new(&c, &p)?;
    let graph = tree::learn(0, &m.finite_axes().ok_or("not finite")?, |s, l| m.step(s, l))?;
    assert!(graph.transitions.iter().any(|row| row.state == 0 && row.output.next == 1
        && row.guard.get("call_ret@0x5a").is_some_and(|values| values == &[1])),
        "predicate return 1 must reach state 1 through the executed helper");
    Ok(())
}

#[test]
fn private_slot_is_not_a_proof_about_a_reloaded_pointer() -> Result<(), String> {
    let c: Contract = serde_json::from_str(r#"{"abi":"aapcs","private_stack":true,"initial":"0x0","state":{"address":"0x10","width":8},"result_register":"r0","link_register":"lr","registers":{"sp":"0x1000"}}"#).map_err(|e|e.to_string())?;
    let store = "%sp: bv32 = read_reg[13, bv32]\n %slot: bv32 = sub %sp, 4:bv32\n write_mem[bv32, le, align=4] %slot, 16:bv32";
    assert!(matches!(
        classify(&function(&format!("{store}\n ret"))?, &c)?,
        Helper::Private
    ));
    let alias = function(&format!(
        "{store}\n %alias: bv32 = read_mem[bv32, le, align=4] %slot\n write_mem[bv8, le, align=1] %alias, 1:bv8\n ret"
    ))?;
    assert!(matches!(classify(&alias, &c)?, Helper::Execute));
    Ok(())
}

#[test]
fn missing_targets_are_reported_together() -> Result<(), String> {
    let c: Contract = serde_json::from_str(r#"{"initial":0,"state":{"address":0,"width":8},"result_register":0,"link_register":1,"assume_disjoint":["0x63"]}"#).map_err(|e|e.to_string())?;
    let p = Program {
        handlers: vec![0],
        bodies: BTreeMap::from([(
            0,
            function("call 0:bv32, 90:bv32, a\n a:\n call 0:bv32, 91:bv32, b\n b:\n ret")?,
        )]),
        ..Default::default()
    };
    let e = Machine::new(&c, &p)
        .err()
        .ok_or("accepted missing helpers")?;
    assert!(e.contains("0x5a") && e.contains("0x5b"), "{e}");
    Ok(())
}

fn symbolic_contract() -> Result<Contract, String> {
    serde_json::from_str(r#"{"initial":0,"state":{"address":"0x10","width":8},"inputs":[{"name":"switch","address":"0x20","width":32,"domain":"full"}],"result_register":0,"link_register":1}"#).map_err(|e|e.to_string())
}

#[test]
fn symbolic_needle_in_nested_body_requires_replayed_access_word() -> Result<(), String> {
    let c = symbolic_contract()?;
    let p = Program {
        handlers: vec![0, 1, 2],
        bodies: BTreeMap::from([
            (0, function("call 0:bv32, 90:bv32, done\n done:\n ret")?),
            (
                90,
                function(
                    "%x: bv32 = read_mem[bv32, le, align=1] 32:bv32\n %hit: bv1 = eq %x, 0x1337:bv32\n %s: bv8 = zext[bv8] %hit\n write_mem[bv8, le, align=1] 16:bv32, %s\n ret",
                )?,
            ),
            (
                1,
                function("write_mem[bv8, le, align=1] 16:bv32, 2:bv8\n ret")?,
            ),
            (2, function("ret")?),
        ]),
        ..Default::default()
    };
    let m = Machine::new(&c, &p)?;
    let mut bytes = Vec::new();
    symbolic::run(&m, BTreeMap::new(), "json", &mut bytes)?;
    let v: serde_json::Value = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    let tree = &v["machine"];
    assert_eq!(tree["states"], json!([0, 1, 2]));
    let replay = tree["replayed_counterexamples"]
        .as_array()
        .ok_or("missing replay")?;
    assert!(
        replay
            .iter()
            .any(|r| r["state"] == 1 && r["word"][0][0] == 0x1337 && r["observed"]["next"] == 2)
    );
    assert!(
        tree["transitions"]
            .as_array()
            .ok_or("no rows")?
            .iter()
            .any(|r| r["state"] == 0
                && r["guard"][0]["operator"] == "=="
                && r["guard"][0]["value"] == 0x1337
                && r["output"]["next"] == 1
                && r["output"]["emits"] == json!(["call 0x5a"]))
    );
    Ok(())
}

#[test]
fn symbolic_open_or_nonreturning_path_is_not_equivalence() -> Result<(), String> {
    let c = symbolic_contract()?;
    for (body, reason) in [
        ("jump spin\n spin:\n jump spin", "loop/instruction budget"),
        (
            "%x: bv32 = read_mem[bv32, le, align=1] 32:bv32\n indirect_jump 0:bv32, %x",
            "open indirect jump",
        ),
    ] {
        let p = Program {
            handlers: vec![0],
            bodies: BTreeMap::from([(0, function(body)?)]),
            ..Default::default()
        };
        let m = Machine::new(&c, &p)?;
        let mut bytes = Vec::new();
        let error = symbolic::run(&m, BTreeMap::new(), "json", &mut bytes)
            .expect_err("incomplete tick was certified");
        assert!(bytes.is_empty() && error.contains(reason), "{error}");
    }
    Ok(())
}

#[test]
fn symbolic_call_order_is_observable_even_when_state_never_changes() -> Result<(), String> {
    let c: Contract = serde_json::from_str(r#"{"initial":0,"state":{"address":0,"width":8},"inputs":[{"name":"x","address":4,"width":32,"range":["0x1","0xfffe"]}],"result_register":2,"link_register":31,"assume_disjoint":["0xa","0xb"]}"#).map_err(|e| e.to_string())?;
    let handler = function(
        "%x: bv32 = read_mem[bv32, le, align=4] 4:bv32\n %bad: bv1 = eq %x, 0:bv32\n br_if %bad, fault, check\n fault:\n trap_exit[1]\n check:\n %y: bv1 = ult %x, 50000:bv32\n br_if %y, first, second\n first:\n call 0:bv32, 10:bv32, next_b\n next_b:\n call 0:bv32, 11:bv32, done\n second:\n call 0:bv32, 11:bv32, next_a\n next_a:\n call 0:bv32, 10:bv32, done\n done:\n ret",
    )?;
    let p = Program {
        handlers: vec![0],
        bodies: BTreeMap::from([(0, handler)]),
        ..Default::default()
    };
    let mut bytes = Vec::new();
    symbolic::run(&Machine::new(&c, &p)?, BTreeMap::new(), "json", &mut bytes)?;
    let v: serde_json::Value = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    let rows = v["machine"]["transitions"]
        .as_array()
        .ok_or("missing rows")?;
    for (op, events) in [
        ("<", ["call 0xa", "call 0xb"]),
        (">=", ["call 0xb", "call 0xa"]),
    ] {
        assert!(rows.iter().any(|r| r["guard"][0]["operator"] == op
            && r["guard"][0]["value"] == 50000
            && r["output"]["emits"] == json!(events)));
    }
    Ok(())
}

#[test]
fn symbolic_spilled_destination_keeps_its_alias_to_state() -> Result<(), String> {
    let c: Contract = serde_json::from_str(r#"{
        "abi":"aapcs", "private_stack":true, "registers":{"sp":"0x1000"},
        "result_register":"r0", "link_register":"lr", "initial":0,
        "state":{"address":16,"width":8},
        "inputs":[{"name":"address","address":32,"width":32,"range":[16,17]}]
    }"#).map_err(|e| e.to_string())?;
    let helper = function("%sp: bv32 = read_reg[13, bv32]
        %slot: bv32 = sub %sp, 4:bv32
        %dst: bv32 = read_mem[bv32, le, align=4] 32:bv32
        write_mem[bv32, le, align=4] %slot, %dst
        %reload: bv32 = read_mem[bv32, le, align=4] %slot
        write_mem[bv8, le, align=1] %reload, 1:bv8
        ret")?;
    let p = Program {
        handlers: vec![0, 1],
        bodies: BTreeMap::from([(0, function("call 0:bv32, 90:bv32, done\n done:\n ret")?),
                                (1, function("ret")?), (90, helper)]),
        ..Default::default()
    };
    let mut output = Vec::new();
    symbolic::run(&Machine::new(&c, &p)?, BTreeMap::new(), "json", &mut output)?;
    let result: serde_json::Value = serde_json::from_slice(&output).map_err(|e| e.to_string())?;
    let replays = result["machine"]["replayed_counterexamples"].as_array().ok_or("no replays")?;
    assert!(replays.iter().any(|r| r["state"] == 0 && r["word"] == json!([[16]])
        && r["observed"]["next"] == 1 && r["observed"]["emits"] == json!(["call 0x5a"])));
    Ok(())
}

#[test]
fn finite_and_symbolic_cells_preserve_register_high_bits_and_accept_signed_offsets() -> Result<(), String> {
    let make = |domain| {
        serde_json::from_value::<Contract>(json!({
            "initial":0, "abi":"sysv", "state":{"register":"rax","width":8},
            "inputs":[{"name":"byte","reg":"rdi","offset":"-0x10","width":8,"values":domain},
                {"name":"trigger","register":"rsi","width":1,"values":[0,1]}],
            "registers":{"rdi":"0x1010","rsi":"0x10","rax":"0xab00"}
        })).map_err(|e| e.to_string())
    };
    let c = make([0, 7])?;
    let rax = wire::register("rax", c.abi)?;
    let rsi = wire::register("rsi", c.abi)?;
    let f = function(&format!(
        "%a: bv64 = read_reg[{rax}, bv64]\n %b: bv64 = read_reg[{rsi}, bv64]\n\
         %x: bv8 = read_mem[bv8, le, align=1] 0x1000:bv64\n\
         %yes: bv1 = eq %b, 17:bv64\n %high: bv1 = ule 0xab00:bv64, %a\n\
         %both: bv1 = and %yes, %high\n %n: bv8 = select %both, %x, 0:bv8\n\
         %word: bv64 = zext[bv64] %n\n write_reg[{rax}, bv64] %word\n ret"
    ))?;
    let p = Program { handlers: vec![10], bodies: BTreeMap::from([(10, f)]), ..Default::default() };
    let finite = Machine::new(&c, &p)?;
    assert_eq!(finite.step(0, &[7, 1])?.next, 7);
    assert_eq!(finite.step(7, &[7, 0])?.next, 0);
    let mut c = make([0, 7])?;
    c.inputs[1].values = None;
    c.inputs[1].domain = Some("full".into());
    let m = Machine::new(&c, &p)?;
    let mut out = Vec::new();
    symbolic::run(&m, BTreeMap::new(), "json", &mut out)?;
    let result: serde_json::Value = serde_json::from_slice(&out).map_err(|e| e.to_string())?;
    assert_eq!(result["equivalence"], "unsat-lifted-ir");
    assert_eq!(result["machine"]["states"], json!([0, 7]));
    Ok(())
}

#[test]
fn invalid_cells_fail_before_running_handler() -> Result<(), String> {
    let p = Program { handlers: vec![0], bodies: BTreeMap::from([(0, function("ret")?)]), ..Default::default() };
    let parse = |state, input| serde_json::from_value::<Contract>(json!({
        "abi":"win64", "initial":0, "state":state, "registers":{"rcx":4},
        "inputs":[input]
    }));
    let input = json!({"name":"byte","address":4,"width":8,"values":[0]});
    for (state, reason) in [
        (json!({"address":0,"register":"rcx","width":8}), "exactly one"),
        (json!({"reg":"rcx","offset":-5,"width":8}), "overflows"),
        (json!({"reg":"rcx","offset":0,"width":8}), "overlapping"),
        (json!({"reg":"rdx","offset":0,"width":8}), "explicit initial"),
        (json!({"address":0,"width":7}), "cell width"),
    ] {
        let c = parse(state, input.clone()).map_err(|e| e.to_string())?;
        let error = Machine::new(&c, &p).err().ok_or("invalid cell admitted")?;
        assert!(error.contains(reason), "{error}");
    }
    let c = parse(json!({"register":"rcx","width":8}), json!({"name":"byte","register":"rcx","width":1,"values":[0]}))
        .map_err(|e| e.to_string())?;
    assert!(Machine::new(&c, &p).err().is_some_and(|e| e.contains("overlapping register")));
    assert!(parse(json!({"address":0,"width":8}), json!({"name":"byte","address":4,"width":8,"values":[0],"unknown":0})).is_err());
    Ok(())
}
