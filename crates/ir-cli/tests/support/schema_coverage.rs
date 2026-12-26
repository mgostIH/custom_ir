//! Inventory the public CLI (including aliases) against a real tools/list response.
use std::collections::{BTreeMap, BTreeSet};
use super::{Client, TempDir, cli_output, eval_elf, json, path_text, Value};

// File paths are bound at startup; presentation modes without an MCP tool
// are listed separately. A fixed format is an exception on that tool only.
const CLI_ONLY_ALLOWLIST: &[(&str, &str, &str)] = &[
    ("eval", "eval_function eval_snapshot eval_call_sites eval_ir", "elf pe real n64 base checkout"),
    ("eval", "eval_function", "patch"),
    ("eval", "eval_function eval_snapshot eval_call_sites", "index write-overlay format"),
    ("eval", "eval_snapshot", "snapshot"),
    ("eval", "", "seed"),
    ("inspect", "decompile_pseudo export_ir slice_function specialize_function",
        "elf pe real n64 base checkout project rom arm thumb hardware fixture"),
    ("inspect", "decompile_pseudo export_ir", "overlay allow-sha1-mismatch format patch"),
    ("inspect", "decompile_pseudo export_ir slice_function", "index"),
    ("inspect", "", "use-index-assumptions"),
    ("inspect", "decompile_pseudo", "trace receipts"),
    ("inspect", "", "export-ir"),
    ("inspect", "decompile_pseudo export_ir slice_function specialize_function", "immutable-boot-payload immutable-boot-rodata"),
    // Index construction and non-pseudo presentation have no request equivalents.
    ("inspect", "", "index-all index-out index-private-stack-values index-reusable index-exports index-import-callbacks index-sat-indirect index-seed-parameter-tables jobs link observed-vptr-stability profile-out query-index reuse-index"),
    ("inspect", "", "dossier emit-ir slice slice-only summary-only"),
    ("query", "query_index", "elf pe real n64 base checkout trace-base"),
    ("query", "query_index query_layout query_touches", "trace"),
    ("query", "query_layout", "snapshot"),
    ("query", "query_index query_function query_call_sites query_field_accesses query_field_deps query_layout query_touches index_stats find_symbols open_breakdown",
        "cache cached-query project overlay allow-sha1-mismatch"),
    ("query", "query_call_sites", "format"),
    ("query", "", "index unmodeled write-query-cache batch batch-format keep-going literals encoding scope ignore-case referenced include-local-displacements"),
    ("audit", "audit", "elf pe real n64 base checkout cache"),
    // The contract is inline on MCP. File-backed images and legacy tables
    // stay on the CLI; --scaffold selects a distinct, index-bound tool.
    ("learn", "learn_machine", "elf pe real n64 base checkout project"),
    ("learn", "scaffold_machine", "scaffold index"),
    ("check", "check_reach check_bounds check_assert check_depends_on check_sink", "elf pe real n64 base checkout project patch callee-summary emit-ir tactic-telemetry"),
    ("check", "check_reach check_bounds", "index"),
    ("check", "", "isa-safety"),
    ("compare", "compare_functions", "elf pe base gba-elf gba-rom mode symbol entry left-elf right-elf left-pe right-pe left-gba-elf right-gba-elf left-gba-rom right-gba-rom left-mode right-mode left-symbol right-symbol left-entry right-entry left-base right-base left-receipts right-receipts left-patch right-patch base-vs-patch patch check-callee-saved axioms left-axioms right-axioms ram init-reg canonical-inputs assume-default-mxcsr force-original"),
    ("concolic", "concolic_explore", "elf pe real n64 base emit-seed"),
];

// A binding is a CLI spelling or spelling:property for a renamed field. List
// shared flags on each applicable tool: a sibling tool must not mask a removal.
const BINDINGS: &[(&str, &str, &str)] = &[
    ("eval", "eval_function", "entry symbol:entry reg:regs buf:buffers buf-hex:buffers mem:memory alloc free max-steps assume-default-mxcsr include-initial-data stop-at inspect-mem smt-concretize"),
    ("eval", "eval_call_sites", "eval-call-sites:target force max-sites max-total-steps max-steps assume-default-mxcsr include-initial-data"),
    ("eval", "eval_snapshot", "snapshot-id entry symbol:entry reg:regs max-steps inspect-mem stop-at assume-default-mxcsr"),
    ("eval", "eval_ir", "ir abi arg:args entry symbol:entry input:inputs reg:regs buf:buffers buf-hex:buffers max-steps inspect-mem assume-default-mxcsr include-initial-data format"),
    ("inspect", "decompile_pseudo", "view mem2reg pseudo-strict:strict smt-prune verbose around-pc blocks radius-blocks limit-blocks"),
    ("inspect", "export_ir", "view mem2reg"),
    ("inspect", "slice_function", "function:target slice-to:seed slice-from:seed view mem2reg format radius-blocks limit-blocks"),
    ("inspect", "specialize_function", "function:target specialize:regs include-initial-data closed-image inline-leaves probe saturate pseudo-strict:strict smt-prune verbose format"),
    ("opt", "opt_ir", "specialize simplify cse saturate probe smt-prune validate format"),
    ("query", "query_index", "format limit witness-limit all-witnesses by-loss include-local max-depth open-only exact-only preview include-possible selector-breakdown reads-only writes-only offset slot vptr width evidence result-offset"),
    ("query", "index_stats", "stats:format top-globals format"),
    ("query", "open_breakdown", "open-breakdown:format by-loss limit:witness_limit witness-limit all-witnesses format"),
    ("query", "query_function", "function:selector verbose format"),
    ("query", "query_call_sites", "call-sites:target"),
    ("query", "find_symbols", "find:pattern format:json"),
    ("query", "query_field_accesses", "field-accesses:selector field-writers:writes_only reads-only writes-only offset format"),
    ("query", "query_field_deps", "field-deps:selector offset direction effect hops format"),
    ("query", "query_layout", "layout:selector format"),
    ("query", "query_touches", "touches:landmarks hops format"),
    ("audit", "audit", "function:functions min-callers min-majority exclude-pointers max-functions max-results max-oob-indices max-ticks per-function-ticks include-trap-guards divisions-only site index-range format"),
    ("learn", "learn_machine", "assume-default-mxcsr include-initial-data format"),
    ("learn", "scaffold_machine", "entry handlers handler:handlers format"),
    ("check", "check_reach", "reach:query emit-seed use-caller-ranges synthesize"),
    ("check", "check_bounds", "bounds:query use-caller-ranges synthesize"),
    ("check", "check_assert", "assert:query synthesize"),
    ("check", "check_depends_on", "depends-on:query"),
    ("check", "check_sink", "sink:query"),
    ("compare", "compare_functions", "left-ir right-ir format observe register:registers zero-extend private-stack left-table right-table max-blocks assert reach bounds"),
    ("concolic", "concolic_explore", "ir entry symbol:target sym-reg:sym_regs sym-ram reg:regs mem:memory reach sink inline-depth max-runs max-steps max-ticks max-gates indirect-targets assume-default-mxcsr include-initial-data format"),
];

// Help suggests additional candidates, not parser membership. Probe every
// candidate (including bindings and exceptions absent from help) through the
// actual command. A trailing option prevents evaluation or file creation.
fn recognized(cmd: &str, flag: &str) -> bool {
    let option = format!("--{flag}");
    let mut args = vec![cmd];
    let (dir, contract);
    match cmd {
        "learn" if matches!(flag, "index" | "handler" | "handlers" | "entry") => args.push("--scaffold"),
        "learn" if flag != "scaffold" => {
            dir = TempDir::new();
            contract = dir.join("machine.json");
            std::fs::write(&contract, r#"{"state":{"address":0,"width":8},"initial":0}"#).expect("contract");
            args.push(path_text(&contract));
        }
        "query" | "audit" | "opt" => args.push("probe-input"),
        "n64" if flag != "n64" => args.extend(["--n64", "probe-input"]),
        "inspect" if flag == "function" => args.extend(["--slice-to", "return"]),
        _ => {}
    }
    args.push(&option);
    if cmd == "compare" { args.push("1"); } // consumes a value before dispatch
    args.push("--help");
    let run = eval_elf::invoke(&args);
    let diagnostic = String::from_utf8_lossy(&run.stderr);
    let first = diagnostic.lines().next().unwrap_or_default();
    assert!(run.status.code().is_some(), "{args:?}: {diagnostic}");
    !(first.contains(&option) && (first.contains("unknown option") || first.contains("unknown audit option"))
        || cmd == "n64" && first.starts_with("custom-ir n64: custom-ir n64 "))
}

fn parser_flags(command: &str, candidates: &BTreeSet<String>) -> BTreeSet<String> {
    let mut flags = BTreeSet::new();
    for cmd in std::iter::once(command).chain((command == "inspect").then_some("n64")) {
        assert!(!recognized(cmd, "schema-probe-unknown"), "unknown {cmd} flag went undetected");
        let usage = cli_output(&["help", cmd]);
        let mut names = if cmd == "n64" { BTreeSet::new() } else { candidates.clone() };
        // Both inspectors append the offline query grammar. Probe it under query.
        let usage = usage.split_once("--query-index FILE").map_or(usage.as_str(), |(before, _)| {
            names.insert("query-index".to_owned());
            before
        });
        for item in usage.split("--").skip(1) {
            let flag = item.split(|c: char| !c.is_ascii_alphanumeric() && c != '-').next().expect("token");
            if let Some(field) = flag.strip_prefix("SIDE-") {
                names.extend([format!("left-{field}"), format!("right-{field}")]);
            } else if !flag.is_empty() && flag != "help" { names.insert(flag.to_owned()); }
        }
        flags.extend(names.into_iter().filter(|flag| recognized(cmd, flag)));
    }
    flags
}

// Feed modifiers to the offline parser directly. Only successful combinations
// are obligations for a tool, including queries available on two surfaces.
fn probe_queries(covered: &BTreeMap<&str, BTreeSet<String>>) {
    use ir_index::driver::IndexOptions;
    for (tool, query) in [
        ("index_stats", "--stats --top-globals 1"), ("open_breakdown", "--open-breakdown"),
        ("query_function", "--function target --verbose"), ("query_call_sites", "--call-sites target"),
        ("find_symbols", "--find pattern"), ("query_field_accesses", "--field-accesses 0x1000"),
        ("query_field_accesses", "--field-writers 0x1000"), ("query_field_deps", "--field-deps 0x1000"),
        ("query_layout", "--layout target"), ("query_touches", "--touches target"),
        ("query_index", "--open-breakdown"), ("query_index", "--call-sites target"),
        ("query_index", "--callees target"), ("query_index", "--indirect-sites"),
        ("query_index", "--indirect-tables"), ("query_index", "--table-entries target"),
        ("query_index", "--field-search +0x0"), ("query_index", "--who-touches 0x1000"),
        ("query_index", "--global-struct 0x1000"), ("query_index", "--xrefs 0x1000"),
        ("query_index", "--call-paths from to"), ("query_index", "--transitive-effects target"),
    ] {
        let accepts = |extra: &str| IndexOptions::peel_query("probe-input",
            query.split_whitespace().chain(extra.split_whitespace()).map(str::to_owned)).is_ok();
        assert!(accepts(""), "invalid query probe: {query}");
        for extra in ["", "--format text", "--format json", "--limit 1", "--result-offset 0", "--all-witnesses", "--witness-limit 1",
            "--offset +0x0", "--slot +0x0", "--vptr +0x0", "--width 4", "--evidence sites", "--reads-only", "--writes-only",
            "--include-possible", "--selector-breakdown", "--by-loss", "--open-only", "--exact-only", "--preview", "--include-local",
            "--max-depth 1", "--direction backward", "--hops 1", "--effect any"] {
            if !accepts(extra) { continue; }
            for flag in query.split_whitespace().chain(extra.split_whitespace()).filter_map(|s| s.strip_prefix("--")) {
                assert!(covered[tool].contains(flag), "{query}: --{flag} missing from {tool} or its exceptions");
            }
        }
    }
}

// Exercise shared options against *each* parser mode, not the command union.
// The path is deliberately missing inside a private directory: reaching the
// loader means the parser accepted this combination, without running analysis.
fn probe_modes(covered: &BTreeMap<&str, BTreeSet<String>>) {
    let dir = TempDir::new();
    let accepts = |mode: &str, extra: &str| {
        let run = super::binary().current_dir(&dir.0).args(mode.split_whitespace())
            .args(extra.split_whitespace()).output().expect("probe parser");
        let err = String::from_utf8_lossy(&run.stderr);
        assert!(run.status.code().is_some(), "{mode} {extra}: {err}");
        err.contains("probe-input:") && !err.contains("unknown option")
    };
    let eval = "--reg rdi=1;--mem 2000=00;--buf rdi=1;--buf-hex rdi=00;--inspect-mem rdi:4;--entry 0x401000;\
        --symbol target;--arg x=0;--input 0=0;--max-steps 1;--max-total-steps 1;--max-sites 1;--force;--stop-at 0x401020;\
        --alloc f;--free g --alloc f;--include-initial-data;--assume-default-mxcsr;--smt-concretize rax;--base 0x400000;\
        --index probe-input;--abi sysv;--write-overlay output;--format json";
    let inspect = "--max-functions 1;--view clean;--mem2reg;--root-only;--pseudo-strict;--assume-default-mxcsr;--smt-prune;\
        --verbose;--probe;--include-initial-data;--closed-image;--inline-leaves --closed-image;--saturate;--index probe-input;\
        --emit-ir;--trace probe-input;--overlay probe-input";
    let check = "--assume-default-mxcsr;--ram;--private-stack;--emit-ir;--emit-seed output;--use-caller-ranges --index probe-input;\
        --require-reachable;--synthesize;--max-steps 1;--max-blocks 1;--max-gates 1;--max-ops 1;--max-calls 1;--max-table-bytes 1;\
        --max-ticks 1;--format json";
    let audit = "--min-majority 0.9;--min-callers 4;--exclude-pointers;--max-results 1;--max-functions 1;--max-ticks 1;\
        --per-function-ticks 1;--include-trap-guards;--divisions-only;\
        --max-oob-indices 1;--function target;--site 0x401000;--index-range 0..=1;--format json";
    std::fs::write(dir.join("machine.json"), r#"{"state":{"address":0,"width":8},"initial":0}"#).expect("contract");
    let mut admitted: BTreeMap<_, BTreeSet<_>> = BTreeMap::new();
    let mut attempted: BTreeMap<_, BTreeSet<_>> = BTreeMap::new();
    for (tool, mode, probes) in [
        ("eval_function", "eval --elf probe-input --entry 0x401000", eval),
        ("eval_snapshot", "eval --elf probe-input --snapshot capture --snapshot-id id", eval),
        ("eval_call_sites", "eval --elf probe-input --index probe-input --eval-call-sites target", eval),
        ("eval_ir", "eval --ir probe-input", eval),
        ("eval_ir", "eval --ir probe-input --elf probe-input --entry 0x401000", eval),
        ("decompile_pseudo", "inspect --elf probe-input --symbol target --format pseudo", inspect),
        ("export_ir", "inspect --elf probe-input --symbol target --format ir-json", inspect),
        ("slice_function", "inspect --elf probe-input --function target --slice-to return", inspect),
        ("specialize_function", "inspect --elf probe-input --function target --format pseudo --specialize", inspect),
        ("check_reach", "check --elf probe-input --symbol target --reach bb0", check),
        ("check_bounds", "check --elf probe-input --symbol target --bounds bb0:rdi", check),
        ("check_assert", "check --elf probe-input --symbol target --assert bb0:rdi==0", check),
        ("check_depends_on", "check --elf probe-input --symbol target --depends-on return:rax:rdi", check),
        ("learn_machine", "learn machine.json --elf probe-input", "--assume-default-mxcsr;--include-initial-data;--format json"),
        ("scaffold_machine", "learn --scaffold --index probe-input --entry target", "--format json"),
        ("scaffold_machine", "learn --scaffold --index probe-input --handlers target,other", "--format json"),
        ("scaffold_machine", "learn --scaffold --index probe-input --handler target", "--handler other;--format json"),
        ("audit", "audit probe-input --arithmetic-anomalies", audit),
        ("audit", "audit probe-input --rom-table-targets", audit),
        ("audit", "audit probe-input --blast-radius --function target", audit),
        ("audit", "audit probe-input --outlier-callers", audit),
        ("opt_ir", "opt probe-input", "--specialize;--simplify;--cse;--saturate;--probe;--smt-prune;--validate;--format ir"),
        ("compare_functions", "compare --left-ir probe-input --right-ir probe-input",
            "--observe return;--register 0;--zero-extend 0:8;--private-stack 0:4:4;--left-table 1000:00;--right-table 1000:00;--assert bb0:r0==0;--bounds bb0:r0;--reach bb0;--max-blocks 1;--format json"),
        ("concolic_explore", "concolic --ir probe-input",
            "--sym-reg r0;--sym-ram 0x100:1;--reg r0=1;--mem 0x100=00;--reach bb0;--sink trap;--inline-depth 1;--max-runs 1;--max-steps 1;--max-ticks 1;--max-gates 1;--indirect-targets 1;--assume-default-mxcsr;--include-initial-data;--format json"),
        ("concolic_explore", "concolic --elf probe-input --entry 0x401000", "--symbol target"),
    ] {
        assert!(accepts(mode, ""), "invalid probe mode: {mode}");
        let active = admitted.entry(tool).or_default();
        active.extend(mode.split_whitespace().filter_map(|s| s.strip_prefix("--")));
        for probe in probes.split(';') {
            let flags = probe.split_whitespace().filter_map(|s| s.strip_prefix("--"));
            attempted.entry(tool).or_default().extend(flags.clone());
            // --entry and --symbol are alternatives, not additive options.
            let base = if probe.starts_with("--symbol ") {
                mode.strip_suffix(" --entry 0x401000").unwrap_or(mode)
            } else { mode };
            if accepts(base, probe) { active.extend(flags); }
        }
        if mode.starts_with("inspect ") {
            let gba = mode.replace("--elf", "--real");
            assert!(accepts(&gba, "--assume-aligned-loads"), "{gba}");
            active.insert("assume-aligned-loads");
        }
        for &flag in active.iter() {
            assert!(covered[tool].contains(flag), "{mode}: --{flag} missing from {tool} or its exceptions");
        }
    }
    for (tool, probes) in attempted {
        for flag in probes.difference(&admitted[tool]) {
            assert!(!covered[tool].contains(*flag), "stale binding or exception: {tool} --{flag}");
        }
    }
}

#[test]
fn every_cli_analysis_flag_has_a_live_schema_or_a_current_exception() {
    let mut client = Client::start(&[]);
    let list = client.request("tools/list", json!({}));
    client.finish();
    let tools: BTreeMap<_,_> = list["result"]["tools"].as_array().expect("tools").iter()
        .map(|t| (t["name"].as_str().expect("name"), &t["inputSchema"]["properties"])).collect();
    assert_eq!(tools["index_stats"]["format"]["enum"], json!(["text","json"]));
    assert_eq!(tools["index_stats"]["format"]["default"], "text");
    assert!(tools["check_reach"].get("block").is_none());
    for name in ["check_bounds", "check_assert", "check_depends_on"] {
        assert_eq!(tools[name]["block"]["type"], "string");
    }
    let memory = &tools["eval_function"]["memory"];
    assert_eq!(memory["type"], "array");
    assert_eq!(memory["items"]["type"], "string");
    assert_eq!(memory["maxItems"], 256);
    for field in ["assume_aligned_loads", "mem2reg"] {
        assert_eq!(tools["decompile_pseudo"][field]["type"], "boolean");
    }
    let mut modes = BTreeMap::new();
    for command in ["eval", "inspect", "opt", "query", "audit", "learn", "check", "compare", "concolic"] {
        let mut classified = BTreeSet::new();
        for &(_, tool, bindings) in BINDINGS.iter().filter(|(cmd, _, _)| *cmd == command) {
            let props = tools[tool];
            let mut covered = BTreeSet::new();
            let shared = match command {
                "check" => "ir entry:target symbol:target max-blocks max-gates max-calls max-ops max-table-bytes max-steps max-ticks private-stack ram inline-depth assume-default-mxcsr assume-aligned-loads require-reachable format",
                "inspect" => "symbol:target entry:target max-functions root-only assume-default-mxcsr assume-aligned-loads",
                _ => "",
            };
            for binding in bindings.split_whitespace().chain(shared.split_whitespace()) {
                let (flag, field) = binding.split_once(':').unwrap_or((binding, binding));
                let field = field.replace('-', "_");
                assert!(props.get(&field).is_some(), "{command} --{flag} missing from {tool}.{field}");
                covered.insert(flag.to_owned());
            }
            match tool {
                "query_index" => for flag in props["option"]["enum"].as_array().expect("query options") {
                    covered.insert(flag.as_str().expect("query flag").strip_prefix("--").expect("option prefix").to_owned());
                },
                "audit" => for mode in props["mode"]["enum"].as_array().expect("audit modes") {
                    covered.insert(mode.as_str().expect("mode").replace('_', "-"));
                },
                "slice_function" => for direction in ["forward", "backward"] {
                    assert!(props["direction"]["enum"].as_array().expect("directions").contains(&json!(direction)));
                },
                _ => {}
            }
            classified.extend(covered.iter().cloned());
            assert!(modes.insert(tool, covered).is_none());
        }
        for &(_, scope, exceptions) in CLI_ONLY_ALLOWLIST.iter().filter(|(cmd, _, _)| *cmd == command) {
            for flag in exceptions.split_whitespace() {
                let field = flag.replace('-', "_");
                for tool in scope.split_whitespace() {
                    assert!(tools[tool].get(&field).is_none() && modes.get_mut(tool).expect("covered tool").insert(flag.to_owned()),
                        "duplicate or now exposed: {command} --{flag} on {tool}");
                }
                if scope.is_empty() {
                    assert!(!classified.contains(flag) && !BINDINGS.iter().filter(|(cmd, _, _)| *cmd == command)
                        .any(|(_, tool, _)| tools[tool].get(&field).is_some()), "newly exposed: {command} --{flag}");
                }
                classified.insert(flag.to_owned());
            }
        }
        assert_eq!(parser_flags(command, &classified), classified, "{command}: unclassified or obsolete CLI flags");
    }
    probe_modes(&modes);
    probe_queries(&modes);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn runtime_cli_flags_are_bound_or_published_by_mode() {
    let dir = TempDir::new();
    let elf = dir.join("runtime.elf");
    let index = dir.join("runtime.index");
    std::fs::write(&elf, eval_elf::image()).expect("ELF fixture");
    eval_elf::build_index(path_text(&elf), path_text(&index));
    let mut client = Client::start(&["--elf", path_text(&elf), "--allow-live-runtime", "--index", path_text(&index)]);
    let list = client.request("tools/list", json!({}));
    client.finish();
    let definitions = list["result"]["tools"].as_array().expect("published tools");
    let usage = cli_output(&["help", "runtime"]);
    let flags: BTreeSet<_> = usage.split("--").skip(1).map(|s| s.split(|c: char| !c.is_ascii_alphanumeric() && c != '-').next().expect("flag"))
        .filter(|s| !s.is_empty()).collect();
    let mut classified = BTreeSet::new();
    for (subcommand, tool, bindings, private) in [
        ("plan", "runtime_plan_probes", "target open-only include-global-writes max-probes", "index format"),
        ("probe", "runtime_probe", "probe:probes watch:watches plan-open plan-all timeout-ms max-events", "elf index adapter format trace-out rom real save state boot-frames rtc-epoch keys keys-file max-steps gdb pe n64 patch runtime-base on-close allow-unverified"),
        ("diverge", "runtime_diverge", "probe:probes watch:watches plan-open plan-all timeout-ms max-events run-a run-b", "elf index adapter format rom real save state boot-frames rtc-epoch keys keys-file keys-a keys-b max-steps gdb gdb-b pe n64 patch runtime-base on-close allow-unverified"),
        ("diff-exec", "runtime_diff_exec", "entry symbol mem-span mem-abs stack-bytes max-steps timeout-ms chase-depth", "elf adapter format rom real save state boot-frames rtc-epoch keys keys-file force-entry arm thumb reg gdb pe n64 patch runtime-base on-close allow-unverified"),
    ] {
        let properties = &definitions.iter().find(|t| t["name"] == tool).expect("runtime schema")["inputSchema"]["properties"];
        let mut accepted = BTreeSet::new();
        for binding in bindings.split_whitespace() {
            let (flag, field) = binding.split_once(':').unwrap_or((binding, binding));
            assert!(properties.get(field.replace('-', "_")).is_some(), "{subcommand} --{flag} missing from {tool}.{field}");
            accepted.insert(flag);
        }
        for flag in private.split_whitespace() {
            assert!(properties.get(flag.replace('-', "_")).is_none(), "{subcommand} --{flag} exposed in {tool}");
            accepted.insert(flag);
        }
        for flag in flags.iter().copied().chain(["schema-unknown"]) {
            let option = format!("--{flag}");
            let mut args = vec!["runtime", subcommand];
            if flag == "run-b" && subcommand == "diverge" { args.push("--run-a"); }
            args.extend([&option, "--help"]);
            let parsed = eval_elf::invoke(&args);
            let error = String::from_utf8_lossy(&parsed.stderr);
            assert_eq!(!error.contains(&format!("unknown option {option}")), accepted.contains(flag), "{subcommand} {option}: {error}");
        }
        classified.extend(accepted);
    }
    assert_eq!(flags, classified);
    let planner = definitions.iter().find(|t| t["name"] == "runtime_plan_probes").expect("index-only plan schema");
    assert_eq!(planner["inputSchema"]["additionalProperties"], false);
    assert!(planner["inputSchema"]["properties"].get("elf").is_none());
}

#[test]
fn json_diagnostic_advertises_only_working_queries() {
    let dir = TempDir::new();
    let (elf, archive) = (dir.join("examples.elf"), dir.join("examples.index"));
    let archive = path_text(&archive);
    std::fs::write(&elf, eval_elf::image()).expect("ELF");
    eval_elf::build_index(path_text(&elf), archive);
    let mut client = Client::start(&["--index",archive]);
    for (args, request) in [
        (&["--who-touches","0x403000","--include-possible","--selector-breakdown","--reads-only","--offset","+0x0","--format","json"][..],
            json!({"option":"--who-touches","arg":"0x403000","include_possible":true,"selector_breakdown":true,
                "reads_only":true,"offset":"+0x0","format":"json"})),
        (&["--indirect-sites","--open-only","--witness-limit","1"],json!({"option":"--indirect-sites","open_only":true,"witness_limit":1})),
        (&["--call-paths","first_caller","decrypt","--max-depth","1"],json!({"option":"--call-paths","arg":"first_caller\ndecrypt","max_depth":1})),
        (&["--callees","first_caller","--include-local"],json!({"option":"--callees","arg":"first_caller","include_local":true})),
    ] {
        let cli = cli_output(&[&["query",archive],args].concat());
        super::assert_tool_bytes(&client.tool("query_index", request, false), &cli);
    }
    client.finish();
    let failures_json = eval_elf::invoke(&["query",archive,"--failures","--format","json"]);
    assert!(failures_json.status.success(), "{failures_json:?}");
    let failures_doc: serde_json::Value = serde_json::from_slice(&failures_json.stdout).expect("failures json");
    assert!(failures_doc["outcomes"].is_object() && failures_doc["buckets"].is_array(), "{failures_doc}");
    let run = eval_elf::invoke(&["query",archive,"--unknown-causes","--format","json"]);
    assert!(!run.status.success());
    let error = String::from_utf8(run.stderr).expect("diagnostic");
    let (_, list) = error.split_once("--format json requires ").expect("query list");
    for option in ["--stats", "--field-deps", "--address", "--symbol"] {
        assert!(list.split([',', ' ']).any(|f| f.trim() == option), "{error}");
    }
    for item in list.trim().split(", ") {
        let mut words = item.trim_start_matches("or ").split_whitespace();
        let flag = words.next().expect("query");
        let mut args = vec!["query", archive, flag];
        match flag {
            "--stats" | "--list-functions" | "--open-breakdown" | "--top-globals" | "--indirect-tables" | "--failures" => (),
            "--address" => args.push("0x4010c0"),
            "--field-search" => args.push("+0x0"),
            "--global-struct" | "--who-touches" | "--field-accesses" | "--field-writers" | "--layout" | "--field-deps" | "--table-entries" => args.push("0x403000"),
            _ => args.push("decrypt"),
        }
        args.extend(words.filter(|word| *word != "with"));
        args.extend(["--format", "json"]);
        let output = cli_output(&args);
        serde_json::from_str::<Value>(&output).unwrap_or_else(|e| panic!("{args:?}: {e}: {output}"));
    }
}

#[test]
fn diagnostics_name_the_missing_requirement_and_correct_cap() {
    for (args, required) in [
        (&["check","--index","absent","--reach","bb0"][..], "--index requires --use-caller-ranges"),
        (&["check","--elf","absent","--entry","1000","--reach","bb0","--use-caller-ranges"], "--use-caller-ranges requires --index"),
        (&["check","--ir","absent","--reach","bb0","--index","absent","--use-caller-ranges"], "image-backed --reach or --bounds"),
        (&["query","absent","--indirect-tables","--limit","4"], "use --witness-limit N"),
        (&["query","absent","--xrefs","x","--max-results","4"], "use --witness-limit N"),
        (&["query","absent","--stats","--witness-limit","4"], "use --top-globals N"),
        (&["query","absent","--open-breakdown","--limit","-1"], "--limit expects"),
        (&["query","absent","--open-breakdown","--limit","0","--all-witnesses"], "--all-witnesses and --limit"),
        (&["audit","absent","--outlier-callers","--limit","1"], "--max-results N"),
        (&["audit","absent","--blast-radius","--witness-limit","1"], "--max-results N"),
        (&["audit","absent","--rom-table-targets","--all-witnesses"], "--max-results N"),
    ] {
        let result = eval_elf::invoke(args);
        let message = String::from_utf8_lossy(&result.stderr);
        assert!(!result.status.success() && message.contains(required), "{args:?}: {message}");
    }
}
