use super::*;
fn symbolic_report(m: &Machine<'_>) -> Result<Value, String> {
    Ok(model_value(&Model::Symbolic {
        tree: symbolic_model(m)?,
        axis_order: m.names.clone(),
    }))
}
fn report(c: &Contract, p: &Program, setup: Setup) -> Result<Value, String> {
    Ok(model_value(&train(&Machine::with_setup(c, p, setup)?)?))
}
#[test]
fn contract_read_error_names_the_path() {
    // A child of a regular file cannot exist, regardless of parallel tests.
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("Cargo.toml")
        .join("MACHINE.json");
    let error = read_contract(&path).err().expect("unreadable contract");
    assert!(
        error.starts_with(&format!("{}: ", path.display())),
        "{error}"
    );
}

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
    let graph = tree::learn(
        basis(&c, &[]),
        &m.finite_axes().ok_or("not finite")?,
        |s, l| m.step(s, l),
    )?;
    assert_eq!(graph.states, [0, 1, 2, 3].map(State::scalar));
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
                        t.state == State::scalar(state)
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
                    State::scalar(match state {
                        0 => pred,
                        1 => 2,
                        2 => 3,
                        _ if reset == 0 => 3,
                        _ => 0,
                    })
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
            (
                10,
                function(
                    "call 0:bv32, 90:bv32, store\n store:\n call 0:bv32, 91:bv32, done\n done:\n ret",
                )?,
            ),
            (11, function("ret")?),
            (
                91,
                function(
                    "%p: bv8 = read_reg[2, bv8]\n write_mem[bv8, le, align=1] 16:bv32, %p\n ret",
                )?,
            ),
        ]),
        ..Default::default()
    };
    let m = Machine::new(&c, &p)?;
    let graph = tree::learn(
        basis(&c, &[]),
        &m.finite_axes().ok_or("not finite")?,
        |s, l| m.step(s, l),
    )?;
    assert!(
        graph
            .transitions
            .iter()
            .any(|row| row.state == State::scalar(0)
                && row.output.next == State::scalar(1)
                && row
                    .guard
                    .get("call_ret@0x5a")
                    .is_some_and(|values| values == &[1])),
        "predicate return 1 must reach state 1 through the executed helper"
    );
    Ok(())
}

#[test]
fn private_slot_is_not_a_proof_about_a_reloaded_pointer() -> Result<(), String> {
    let c: Contract = serde_json::from_str(r#"{"abi":"aapcs","private_stack":true,"initial":"0x0","state":{"address":"0x10","width":8},"result_register":"r0","link_register":"lr","registers":{"sp":"0x1000"}}"#).map_err(|e|e.to_string())?;
    let store = "%sp: bv32 = read_reg[13, bv32]\n %slot: bv32 = sub %sp, 4:bv32\n write_mem[bv32, le, align=4] %slot, 16:bv32";
    assert!(matches!(
        classify(&function(&format!("{store}\n ret"))?, &c)?,
        Helper::Execute
    ));
    let alias = function(&format!(
        "{store}\n %alias: bv32 = read_mem[bv32, le, align=4] %slot\n write_mem[bv8, le, align=1] %alias, 1:bv8\n ret"
    ))?;
    assert!(matches!(classify(&alias, &c)?, Helper::Execute));
    Ok(())
}

#[test]
fn missing_targets_are_reported_together() -> Result<(), String> {
    let c: Contract = serde_json::from_str(r#"{"initial":0,"state":{"address":0,"width":8},"result_register":0,"link_register":1,"registers":{"1":123},"assume_disjoint":["0x63"]}"#).map_err(|e|e.to_string())?;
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
    serde_json::from_str(r#"{"initial":0,"state":{"address":"0x10","width":8},"inputs":[{"name":"switch","address":"0x20","width":32,"domain":"full"}],"result_register":0,"link_register":1,"registers":{"1":123}}"#).map_err(|e|e.to_string())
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
    let v = symbolic_report(&m)?;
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
        let error = symbolic_report(&m).expect_err("incomplete tick was certified");
        assert!(error.contains(reason), "{error}");
    }
    Ok(())
}

#[test]
fn symbolic_call_order_is_observable_even_when_state_never_changes() -> Result<(), String> {
    let c: Contract = serde_json::from_str(r#"{"initial":0,"state":{"address":0,"width":8},"inputs":[{"name":"x","address":4,"width":32,"range":["0x1","0xfffe"]}],"result_register":2,"link_register":31,"registers":{"31":123},"assume_disjoint":["0xa","0xb"]}"#).map_err(|e| e.to_string())?;
    let handler = function(
        "%x: bv32 = read_mem[bv32, le, align=4] 4:bv32\n %bad: bv1 = eq %x, 0:bv32\n br_if %bad, fault, check\n fault:\n trap_exit[1]\n check:\n %y: bv1 = ult %x, 50000:bv32\n br_if %y, first, second\n first:\n call 0:bv32, 10:bv32, next_b\n next_b:\n call 0:bv32, 11:bv32, done\n second:\n call 0:bv32, 11:bv32, next_a\n next_a:\n call 0:bv32, 10:bv32, done\n done:\n ret",
    )?;
    let p = Program {
        handlers: vec![0],
        bodies: BTreeMap::from([(0, handler)]),
        ..Default::default()
    };
    let v = symbolic_report(&Machine::new(&c, &p)?)?;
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
    let c: Contract = serde_json::from_str(
        r#"{
        "abi":"aapcs", "private_stack":true, "registers":{"sp":"0x1000","lr":123},
        "result_register":"r0", "link_register":"lr", "initial":0,
        "state":{"address":16,"width":8},
        "inputs":[{"name":"address","address":32,"width":32,"range":[16,17]}]
    }"#,
    )
    .map_err(|e| e.to_string())?;
    let helper = function(
        "%sp: bv32 = read_reg[13, bv32]
        %slot: bv32 = sub %sp, 4:bv32
        %dst: bv32 = read_mem[bv32, le, align=4] 32:bv32
        write_mem[bv32, le, align=4] %slot, %dst
        %reload: bv32 = read_mem[bv32, le, align=4] %slot
        write_mem[bv8, le, align=1] %reload, 1:bv8
        ret",
    )?;
    let p = Program {
        handlers: vec![0, 1],
        bodies: BTreeMap::from([
            (0, function("call 0:bv32, 90:bv32, done\n done:\n ret")?),
            (1, function("ret")?),
            (90, helper),
        ]),
        ..Default::default()
    };
    let result = symbolic_report(&Machine::new(&c, &p)?)?;
    let replays = result["machine"]["replayed_counterexamples"]
        .as_array()
        .ok_or("no replays")?;
    assert!(replays.iter().any(|r| r["state"] == 0
        && r["word"] == json!([[16]])
        && r["observed"]["next"] == 1
        && r["observed"]["emits"] == json!(["call 0x5a"])));
    Ok(())
}

#[test]
fn finite_and_symbolic_cells_preserve_register_high_bits_and_accept_signed_offsets()
-> Result<(), String> {
    let make = |domain| {
        serde_json::from_value::<Contract>(json!({
            "initial":0, "abi":"sysv", "state":{"register":"rax","width":8},
            "inputs":[{"name":"byte","reg":"rdi","offset":"-0x10","width":8,"values":domain},
                {"name":"trigger","register":"rsi","width":1,"values":[0,1]}],
            "registers":{"rdi":"0x1010","rsi":"0x10","rax":"0xab00"}
        }))
        .map_err(|e| e.to_string())
    };
    let c = make([0, 7])?;
    let rax = wire::register("rax", c.abi)?;
    let rsi = wire::register("rsi", c.abi)?;
    let f = function(&format!(
        "%a: bv64 = read_reg[{rax}, bv64]\n %b: bv64 = read_reg[{rsi}, bv64]\n\
         %x: bv8 = read_mem[bv8, le, align=1] 0x1000:bv64\n\
         %yes: bv1 = eq %b, 17:bv64\n %high: bv1 = ule 0xab00:bv64, %a\n\
         %both: bv1 = and %yes, %high\n %n: bv8 = select %both, %x, 0:bv8\n\
         %word: bv64 = zext[bv64] %n\n write_reg[{rax}, bv64] %word\n {STACK_POP}"
    ))?;
    let p = Program {
        handlers: vec![10],
        bodies: BTreeMap::from([(10, f)]),
        ..Default::default()
    };
    let finite = Machine::new(&c, &p)?;
    assert_eq!(finite.step(c.initial, &[7, 1])?.next, State::scalar(7));
    assert_eq!(finite.step(State::scalar(7), &[7, 0])?.next, c.initial);
    let mut c = make([0, 7])?;
    c.inputs[1].values = None;
    c.inputs[1].domain = Some("full".into());
    let m = Machine::new(&c, &p)?;
    let result = symbolic_report(&m)?;
    assert_eq!(result["equivalence"], "unsat-lifted-ir");
    assert_eq!(result["machine"]["states"], json!([0, 7]));
    Ok(())
}

#[test]
fn invalid_cells_fail_before_running_handler() -> Result<(), String> {
    let p = Program {
        handlers: vec![0],
        bodies: BTreeMap::from([(0, function("ret")?)]),
        ..Default::default()
    };
    let parse = |state, input| {
        serde_json::from_value::<Contract>(json!({
            "abi":"win64", "initial":0, "state":state, "registers":{"rcx":4},
            "inputs":[input]
        }))
    };
    let input = json!({"name":"byte","address":4,"width":8,"values":[0]});
    for (state, reason) in [
        (
            json!({"address":0,"register":"rcx","width":8}),
            "exactly one",
        ),
        (json!({"reg":"rcx","offset":-5,"width":8}), "overflows"),
        (json!({"reg":"rcx","offset":0,"width":8}), "overlapping"),
        (
            json!({"reg":"rdx","offset":0,"width":8}),
            "explicit initial",
        ),
        (json!({"address":0,"width":7}), "cell width"),
    ] {
        let c = parse(state, input.clone()).map_err(|e| e.to_string())?;
        let error = Machine::new(&c, &p).err().ok_or("invalid cell admitted")?;
        assert!(error.contains(reason), "{error}");
    }
    let c = parse(
        json!({"register":"rcx","width":8}),
        json!({"name":"byte","register":"rcx","width":1,"values":[0]}),
    )
    .map_err(|e| e.to_string())?;
    assert!(
        Machine::new(&c, &p)
            .err()
            .is_some_and(|e| e.contains("overlapping register"))
    );
    assert!(
        parse(
            json!({"address":0,"width":8}),
            json!({"name":"byte","address":4,"width":8,"values":[0],"unknown":0})
        )
        .is_err()
    );
    Ok(())
}

const STACK_POP: &str = "%sp_in: bv64 = read_reg[4, bv64]\n %sp_out: bv64 = add %sp_in, 8:bv64\n write_reg[4, bv64] %sp_out\n ret";

fn contract(value: serde_json::Value) -> Result<Contract, String> {
    serde_json::from_value(value).map_err(|e| e.to_string())
}

fn proved_states(machine: &Machine<'_>) -> Result<serde_json::Value, String> {
    let result = symbolic_report(machine)?;
    assert_eq!(result["equivalence"], "unsat-lifted-ir");
    Ok(result["machine"]["states"].clone())
}

#[test]
fn symbolic_post_tick_output_partitions_a_periodic_byte() -> Result<(), String> {
    let c = contract(
        json!({"initial":0,"state":{"address":16,"width":8},"result_register":2,"link_register":31,
        "inputs":[{"name":"byte","register":3,"width":8,"domain":"full"}],
        "observe":[{"name":"ret","register":2,"width":8}]}),
    )?;
    let body = function(
        "%x:bv8 = read_reg[3, bv8]\n %y:bv8 = and %x, 7:bv8\n write_reg[2, bv8] %y\n ret",
    )?;
    let p = Program {
        handlers: vec![10],
        bodies: BTreeMap::from([(10, body)]),
        ..Default::default()
    };
    let result = report(&c, &p, Setup::default())?;
    let rows = result["machine"]["transitions"]
        .as_array()
        .ok_or("missing rows")?;
    for byte in 0u64..=255 {
        let mut active = rows.iter().filter(|row| {
            row["guard"].as_array().expect("guard").iter().all(|test| {
                let input = byte & test["mask"].as_u64().unwrap_or(u64::MAX);
                let value = test["value"].as_u64().expect("test value");
                match test["operator"].as_str() {
                    Some("==") => input == value,
                    Some("!=") => input != value,
                    Some("<") => input < value,
                    Some(">=") => input >= value,
                    _ => panic!("unexpected guard: {test}"),
                }
            })
        });
        let output = &active.next().ok_or("missing transition")?["output"];
        assert_eq!(output["next"], 0);
        assert_eq!(output["observed"], json!([byte & 7]));
        assert!(active.next().is_none());
    }
    Ok(())
}

#[test]
fn dispatcher_cannot_confuse_a_handler_with_a_return() -> Result<(), String> {
    let program = Program {
        handlers: vec![20],
        bodies: BTreeMap::from([
            (10, function("indirect_jump 0:bv32, 20:bv32")?),
            (
                20,
                function("write_mem[bv8, le, align=1] 16:bv32, 1:bv8\n ret")?,
            ),
        ]),
        ..Default::default()
    };
    for domain in ["values", "range"] {
        let base = json!({"abi":"aapcs","link_register":9,"initial":[0,20],
            "states":[{"name":"mode","address":16,"width":8},{"name":"token","register":8,"width":32}],
            "inputs":[{"name":"x","register":3,"width":8,(domain):[0,20]}]});
        for (path, value, reason) in [
            ("/states/1/register", json!(9), "return register"),
            ("/inputs/0/register", json!(9), "return register"),
            ("", json!({"9":20}), "collides"),
        ] {
            let mut spec = base.clone();
            if path.is_empty() {
                spec["registers"] = value;
            } else {
                *spec.pointer_mut(path).expect("fixture coordinate") = value;
            }
            let err = report(
                &contract(spec)?,
                &program,
                Setup {
                    entry: Some(10),
                    ..Default::default()
                },
            )
            .expect_err("ambiguous return");
            assert!(err.contains(reason), "{err}");
        }
    }
    Ok(())
}

#[test]
fn legacy_scalar_counter_requires_explicit_extension() -> Result<(), String> {
    let mut c = contract(
        json!({"initial":0,"state":{"address":16,"width":8},"result_register":2,"link_register":31}),
    )?;
    let count = |s: State, _: &[u64]| {
        Ok(tree::Observation {
            next: State::scalar((s.cells()[0] + 1) % 65),
            emits: vec![],
            observed: vec![],
        })
    };
    let err = tree::learn(basis(&c, &[]), &[], count)
        .err()
        .ok_or("unbounded legacy scalar")?;
    assert!(err.contains("max_states=64"), "{err}");
    assert_eq!(c.refinement_limit(&[Width::B8]), 64);
    c.max_states = Some(65);
    assert_eq!(
        tree::learn(basis(&c, &[]), &[], count)?.states.last(),
        Some(&State::scalar(64))
    );
    assert_eq!(c.refinement_limit(&[Width::B8]), 256);
    Ok(())
}

#[test]
fn tuple_caps_and_aliases_are_checked_by_both_learners() -> Result<(), String> {
    let program = Program {
        handlers: vec![10, 11],
        bodies: BTreeMap::from([
            (10, function("call 0:bv32, 90:bv32, done\n done: ret")?),
            (11, function("trap_exit[42]")?),
            (
                90,
                function("write_mem[bv8, le, align=1] 25:bv32, 1:bv8\n ret")?,
            ),
        ]),
        ..Default::default()
    };
    for domain in ["values", "range"] {
        let mut c = contract(
            json!({"initial":[0,0],"result_register":2,"link_register":31,
            "states":[{"name":"mode","address":16,"width":32},{"name":"rem","address":24,"width":16}],
            "inputs":[{"name":"x","register":3,"width":8,(domain):[0,1]}]}),
        )?;
        let m = Machine::new(&c, &program)?;
        assert!(matches!(m.mode[&90], Helper::Execute));
        let graph = report(&c, &program, Setup::default())?;
        assert_eq!(graph["machine"]["states"], json!([[0, 0], [0, 256]]));
        c.max_states = Some(1);
        let err = report(&c, &program, Setup::default()).expect_err("incomplete basis");
        assert!(err.contains("max_states=1"), "{err}");
    }
    Ok(())
}

#[test]
fn reject_ambiguous_or_overlapping_tuples() -> Result<(), String> {
    let p = Program {
        handlers: vec![0],
        bodies: BTreeMap::from([(0, function("ret")?)]),
        ..Default::default()
    };
    let base = json!({"initial":[0,0],"result_register":2,"link_register":31,
        "states":[{"name":"mode","address":16,"width":32},{"name":"rem","address":24,"width":16}]});
    for (field, value, reason) in [
        ("initial", json!(0), "matching initial"),
        ("initial", json!([0]), "matching initial"),
        ("state", json!({"register":1,"width":8}), "exactly one"),
        ("max_states", json!(2049), "max_states"),
        ("observe", json!([]), "1..=4"),
        (
            "observe",
            json!([{"name":"mode","register":2,"width":1}]),
            "distinct",
        ),
        (
            "memory",
            json!([{"address":25,"width":8,"value":1}]),
            "overlapping",
        ),
        (
            "inputs",
            json!([{"name":"x","address":25,"width":8,"values":[1]}]),
            "overlapping",
        ),
    ] {
        let mut spec = base.clone();
        spec[field] = value;
        let c = contract(spec)?;
        assert!(
            Machine::new(&c, &p)
                .err()
                .is_some_and(|e| e.contains(reason)),
            "{field}"
        );
    }
    let mut spec = base;
    spec["states"][1]["address"] = json!(19);
    assert!(
        Machine::new(&contract(spec)?, &p)
            .err()
            .is_some_and(|e| e.contains("overlapping"))
    );
    Ok(())
}

#[test]
fn stack_boundaries_reject_overflow_misalignment_and_bad_return_sp() -> Result<(), String> {
    let make = |registers| {
        contract(
            json!({"abi":"sysv", "initial":0, "state":{"address":16,"width":8}, "registers":registers}),
        )
    };
    let c = make(json!({"rsp":"0xfffffffffffffff8"}))?;
    let mut program = Program {
        handlers: vec![0],
        bodies: BTreeMap::from([(0, function(STACK_POP)?)]),
        ..Default::default()
    };
    assert!(
        Machine::new(&c, &program)
            .err()
            .is_some_and(|e| e.contains("wraps"))
    );
    let c = make(json!({}))?;
    program.bodies.insert(1, function(STACK_POP)?);
    for (body, reason) in [
        (
            "write_reg[4, bv64] 0:bv64\n ret".to_owned(),
            "ABI stack pointer mismatch",
        ),
        (
            format!(
                "%sp: bv64 = read_reg[4, bv64]\n %slot: bv64 = sub %sp, 8:bv64\n\
            write_mem[bv64, le, align=8] %slot, 99:bv64\n write_reg[4, bv64] %slot\n call 0:bv32, 1:bv64, next\n next:\n {STACK_POP}"
            ),
            "ABI stack entry",
        ),
        (
            format!(
                "write_mem[bv64, le, align=8] 0xfffffffffffffff8:bv64, 99:bv64\n\
            write_reg[4, bv64] 0xfffffffffffffff8:bv64\n call 0:bv32, 1:bv64, next\n next:\n {STACK_POP}"
            ),
            "ABI stack",
        ),
    ] {
        program.bodies.insert(0, function(&body)?);
        let m = Machine::with_setup(
            &c,
            &program,
            Setup {
                continuations: BTreeMap::from([((0, BlockId(0)), 99)]),
                ..Default::default()
            },
        )?;
        assert!(
            m.step(c.initial, &[])
                .err()
                .is_some_and(|e| e.contains(reason))
        );
        assert!(proved_states(&m).err().is_some_and(|e| e.contains(reason)));
    }
    Ok(())
}

#[test]
fn stack_calls_require_a_pushed_exact_continuation() -> Result<(), String> {
    let c = contract(json!({"abi":"win64", "initial":0, "state":{"address":16,"width":8}}))?;
    let mut p = Program {
        handlers: vec![0],
        bodies: BTreeMap::from([(1, function(STACK_POP)?)]),
        ..Default::default()
    };
    for (prefix, has_metadata, reason) in [
        (String::new(), false, "continuation PC provenance"),
        (String::new(), true, "pushed continuation"),
        (
            "%sp: bv64 = read_reg[4, bv64]\n %slot: bv64 = sub %sp, 16:bv64\n\
          write_mem[bv64, le, align=8] %slot, 100:bv64\n write_reg[4, bv64] %slot\n"
                .into(),
            true,
            "continuation return PC",
        ),
    ] {
        p.bodies.insert(
            0,
            function(&format!(
                "{prefix}call 0:bv32, 1:bv64, next\n next:\n {STACK_POP}"
            ))?,
        );
        let mut setup = Setup::default();
        if has_metadata {
            setup.continuations.insert((0, BlockId(0)), 99);
        }
        let m = Machine::with_setup(&c, &p, setup)?;
        assert!(
            m.step(c.initial, &[])
                .err()
                .is_some_and(|e| e.contains(reason))
        );
        assert!(proved_states(&m).err().is_some_and(|e| e.contains(reason)));
    }
    Ok(())
}

#[test]
fn private_local_writes_execute_when_the_callee_sp_can_alias_state() -> Result<(), String> {
    let helper = function(
        "%sp: bv32 = read_reg[13, bv32]\n %slot: bv32 = sub %sp, 4:bv32\n write_mem[bv8, le, align=1] %slot, 16:bv8\n ret",
    )?;
    for (state, setup_sp) in [
        (json!({"reg":"sp","offset":-4,"width":8}), ""),
        (
            json!({"address":"0xff8","width":8}),
            "write_reg[13, bv32] 0xffc:bv32\n",
        ),
    ] {
        let c = contract(
            json!({"abi":"aapcs","private_stack":true,"initial":0,"state":state,"registers":{"sp":"0x1000"}}),
        )?;
        let f = function(&format!(
            "{setup_sp}call 0:bv32, 20:bv32, next\n next:\n ret"
        ))?;
        let p = Program {
            handlers: vec![10],
            bodies: BTreeMap::from([(10, f), (20, helper.clone())]),
            ..Default::default()
        };
        let m = Machine::new(&c, &p)?;
        assert_eq!(m.step(c.initial, &[])?.next, State::scalar(16));
        assert_eq!(proved_states(&m)?, json!([0, 16]));
    }
    Ok(())
}

#[test]
fn abstract_helper_result_must_not_replace_register_state() -> Result<(), String> {
    let mut c = contract(
        json!({"abi":"aapcs","initial":7,"state":{"register":"r0","width":8},"registers":{"lr":123}}),
    )?;
    let mut p = Program {
        handlers: vec![0],
        bodies: BTreeMap::from([
            (0, function("call 0:bv32, 20:bv32, next\n next:\n ret")?),
            (20, function("ret")?),
        ]),
        ..Default::default()
    };
    let m = Machine::new(&c, &p)?;
    assert_eq!(m.step(c.initial, &[])?.next, c.initial);
    assert_eq!(proved_states(&m)?, json!([7]));
    p.bodies.remove(&20);
    c.assume_disjoint.insert(20);
    assert!(
        Machine::new(&c, &p)
            .err()
            .is_some_and(|e| e.contains("cannot overwrite the state register"))
    );
    Ok(())
}

#[test]
fn legacy_aapcs_return_keeps_exact_link_bits() -> Result<(), String> {
    let c = contract(
        json!({"abi":"aapcs","initial":0,"state":{"address":16,"width":8},"registers":{"lr":2}}),
    )?;
    let p = Program {
        handlers: vec![0],
        bodies: BTreeMap::from([(0, function("indirect_jump 0:bv32, 2:bv32")?)]),
        ..Default::default()
    };
    let m = Machine::new(&c, &p)?;
    assert_eq!(m.step(c.initial, &[])?.next, c.initial);
    assert_eq!(proved_states(&m)?, json!([0]));
    Ok(())
}

#[test]
fn standalone_assumed_helpers_preserve_exact_keys() -> Result<(), String> {
    let c = contract(
        json!({"abi":"o32","initial":0,"state":{"address":16,"width":8},"registers":{"31":123},"assume_disjoint":["0x80000401"]}),
    )?;
    let p = Program {
        handlers: vec![0],
        bodies: BTreeMap::from([(
            0,
            function("call 0:bv32, 0x80000401:bv64, next\n next:\n ret")?,
        )]),
        ..Default::default()
    };
    let m = Machine::new(&c, &p)?;
    assert_eq!(m.step(c.initial, &[0])?.emits, ["call 0x80000401"]);
    Ok(())
}

#[test]
fn o32_call_uses_same_canonical_destination_in_both_engines() -> Result<(), String> {
    let c = contract(
        json!({"abi":"o32","initial":0,"state":{"address":16,"width":8},"registers":{"31":123}}),
    )?;
    let p = Program {
        handlers: vec![0],
        bodies: BTreeMap::from([
            (
                0,
                function("call 0:bv32, 0x80000400:bv32, next\n next:\n ret")?,
            ),
            (
                0xffff_ffff_8000_0400,
                function("write_mem[bv8, le, align=1] 16:bv32, 1:bv8\n ret")?,
            ),
        ]),
        ..Default::default()
    };
    let m = Machine::new(&c, &p)?;
    assert_eq!(m.step(c.initial, &[])?.emits, ["call 0xffffffff80000400"]);
    assert_eq!(proved_states(&m)?, json!([0, 1]));
    Ok(())
}

#[test]
fn o32_call_prefers_exact_body_key_before_trying_either_alias() -> Result<(), String> {
    let c = contract(
        json!({"abi":"o32","initial":0,"state":{"address":16,"width":8},"registers":{"31":123}}),
    )?;
    let raw = 0x8000_0400u64;
    let signed = 0xffff_ffff_8000_0400u64;
    let mut p = Program {
        handlers: vec![0],
        bodies: BTreeMap::from([
            (
                0,
                function("call 0:bv32, 0x80000400:bv32, next\n next:\n ret")?,
            ),
            (
                raw,
                function("write_mem[bv8, le, align=1] 16:bv32, 1:bv8\n ret")?,
            ),
            (
                signed,
                function("write_mem[bv8, le, align=1] 16:bv32, 2:bv8\n ret")?,
            ),
        ]),
        ..Default::default()
    };
    for (target, dest, state) in [(raw, raw, 1), (signed, signed, 2), (signed, raw, 1)] {
        p.bodies.insert(
            0,
            function(&format!(
                "call 0:bv32, {target:#x}:bv64, next\n next:\n ret"
            ))?,
        );
        if dest != target {
            p.bodies.remove(&target);
        }
        let m = Machine::new(&c, &p)?;
        assert_eq!(m.step(c.initial, &[])?.emits, [format!("call {dest:#x}")]);
        assert_eq!(m.step(c.initial, &[])?.next, State::scalar(state));
        assert_eq!(proved_states(&m)?, json!([0, state]));
    }
    Ok(())
}

#[test]
fn relative_cells_validate_pointer_domain_and_serialize_offset_limits() -> Result<(), String> {
    let p = Program {
        handlers: vec![10],
        bodies: BTreeMap::from([(10, function("ret")?)]),
        ..Default::default()
    };
    for (abi, base, offset, width) in [
        ("aapcs", "0xffffffff", 1, 8),
        ("aapcs", "0xffffffff", 0, 16),
        ("aapcs", "0x100000000", -1, 8),
        ("o32", "0xffffffffffffffff", 0, 16),
        ("o32", "0x7fffffff", 0, 16),
        ("o32", "0x7fffffff", 1, 8),
        ("o32", "0x80000000", -1, 8),
        ("o32", "0xffffffff80000000", -1, 8),
        ("o32", "0x180000000", 0, 8),
        ("sysv", "0x00007fffffffffff", 0, 16),
        ("sysv", "0x00007fffffffffff", 1, 8),
        ("win64", "0x0000800000000000", -1, 8),
        ("win64", "0xffff800000000000", -1, 8),
    ] {
        let c = contract(
            json!({"abi":abi,"initial":0,"state":{"reg":1,"offset":offset,"width":width},"registers":{"1":base}}),
        )?;
        let error = Machine::new(&c, &p)
            .err()
            .ok_or("out-of-domain relative cell was accepted")?;
        assert!(
            error.contains("ABI"),
            "{abi} {base} {offset} {width}: {error}"
        );
    }
    assert!(
        contract(json!({"initial":0,"state":{"reg":1,"offset":"-0x8000000000000001","width":8}}))
            .err()
            .is_some_and(|e| e.contains("i64::MIN"))
    );
    for (offset, base, expect) in [
        ("-0x8000000000000000", "0x8000000000000005", json!(i64::MIN)),
        ("0xffffffffffffffff", "0", json!(u64::MAX)),
    ] {
        let c = contract(
            json!({"initial":0,"link_register":2,"result_register":0,"state":{"reg":1,"offset":offset,"width":8},"registers":{"1":base}}),
        )?;
        assert_eq!(json!(&c)["state"]["offset"], expect);
        assert_eq!(proved_states(&Machine::new(&c, &p)?)?, json!([0]));
    }
    Ok(())
}

#[test]
fn relative_ram_preserves_the_invalid_width_diagnostic() -> Result<(), String> {
    for offset in [0, 1] {
        let c = contract(json!({"initial":0,"state":{"reg":1,"offset":offset,"width":7}}))?;
        let regs = BTreeMap::from([(RegId(1), u64::MAX)]);
        assert_eq!(
            c.state
                .as_ref()
                .expect("state")
                .resolve(None, &regs)
                .expect_err("invalid RAM width"),
            "cell width must be 8, 16, 32 or 64"
        );
    }
    Ok(())
}

#[test]
fn x86_relative_ranges_accept_both_canonical_halves_up_to_their_last_byte() -> Result<(), String> {
    let p = Program {
        handlers: vec![0],
        bodies: BTreeMap::from([(0, function(STACK_POP)?)]),
        ..Default::default()
    };
    for (abi, base) in [("sysv", 0x0000_7fff_ffff_fffeu64), ("win64", u64::MAX - 1)] {
        let c = contract(
            json!({"abi":abi,"initial":7,"state":{"reg":"rdi","offset":0,"width":16},"registers":{"rdi":base}}),
        )?;
        assert_eq!(Machine::new(&c, &p)?.step(c.initial, &[])?.next, c.initial);
    }
    Ok(())
}

#[test]
fn large_rom_charges_only_the_window_reachable_by_a_symbolic_load() -> Result<(), String> {
    let c = contract(json!({
        "initial":0,"link_register":2,"result_register":0,"state":{"address":16,"width":8},"registers":{"2":123},
        "inputs":[{"name":"byte","register":1,"width":8,"domain":"full"}]
    }))?;
    let f = function(
        "%i: bv64 = read_reg[1, bv64]\n %good: bv64 = add %i, 0x41ff80:bv64\n \
        %x: bv8 = read_mem[bv8, le, align=1] %good\n write_mem[bv8, le, align=1] 16:bv64, %x\n ret",
    )?;
    let mut rom = vec![0; 0x2_0000];
    rom[0x1_fffd] = 1;
    let p = Program {
        handlers: vec![0],
        bodies: BTreeMap::from([(0, f)]),
        immutable: vec![(0x400000, rom)],
    };
    let m = Machine::new(&c, &p)?;
    assert_eq!(m.step(c.initial, &[0x7d])?.next, State::scalar(1));
    assert_eq!(m.step(State::scalar(1), &[0x81])?.next, c.initial);
    assert_eq!(proved_states(&m)?, json!([0, 1]));
    Ok(())
}

#[test]
fn wide_symbolic_load_admits_sparse_rom_windows_once() -> Result<(), String> {
    let c = contract(json!({
        "initial":0,"link_register":2,"result_register":0,"state":{"address":16,"width":8},"registers":{"2":123},
        "inputs":[{"name":"page","register":1,"width":6,"domain":"full"}]
    }))?;
    // Sparse words across 256 KiB leave three quarters of admission windows
    // unmaterialized even after the first byte. Per-byte admission exhausts SAT.
    let f = function(
        "%i: bv64 = read_reg[1, bv64]\n %page: bv64 = shl %i, 12:bv64\n %ptr: bv64 = add %page, 0x400000:bv64\n \
        %word: bv64 = read_mem[bv64, le, align=1] %ptr\n \
        %full: bv1 = eq %word, 0x0101010101010101:bv64\n %next: bv8 = select %full, 1:bv8, 0:bv8\n \
        write_mem[bv8, le, align=1] 16:bv64, %next\n ret",
    )?;
    let mut rom = vec![1; 0x4_0000];
    rom[0x3f007] = 0;
    let p = Program {
        handlers: vec![0],
        bodies: BTreeMap::from([(0, f)]),
        immutable: vec![(0x400000, rom)],
    };
    let m = Machine::new(&c, &p)?;
    assert_eq!(m.step(c.initial, &[62])?.next, State::scalar(1));
    assert_eq!(m.step(State::scalar(1), &[63])?.next, c.initial);
    assert_eq!(proved_states(&m)?, json!([0, 1]));
    Ok(())
}

#[test]
fn wide_symbolic_load_can_start_in_ram_and_end_in_rom() -> Result<(), String> {
    let c = contract(json!({
        "initial":0,"link_register":2,"result_register":0,"state":{"address":16,"width":8},"registers":{"2":123},
        "inputs":[{"name":"byte","register":1,"width":1,"domain":"full"}]
    }))?;
    for (endian, target) in [("le", "0x4200000000000000"), ("be", "0x42")] {
        let f = function(&format!(
            "%i: bv64 = read_reg[1, bv64]\n %ptr: bv64 = add %i, 0x3ffff8:bv64\n \
            %word: bv64 = read_mem[bv64, {endian}, align=1] %ptr\n \
            %hit: bv1 = eq %word, {target}:bv64\n %next: bv8 = select %hit, 1:bv8, 0:bv8\n \
            write_mem[bv8, le, align=1] 16:bv64, %next\n ret"
        ))?;
        let p = Program {
            handlers: vec![0],
            bodies: BTreeMap::from([(0, f)]),
            immutable: vec![(0x400000, vec![0x42; 2048])],
        };
        let m = Machine::new(&c, &p)?;
        assert_eq!(m.step(c.initial, &[0])?.next, c.initial);
        assert_eq!(m.step(c.initial, &[1])?.next, State::scalar(1));
        assert_eq!(proved_states(&m)?, json!([0, 1]));
    }
    Ok(())
}
