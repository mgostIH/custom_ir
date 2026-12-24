use ir_core::{
    ast::*,
    provenance::{Address, Provenance, Site, SourceInst},
    text::parse,
};
use ir_eval::sandbox::*;
use std::{collections::BTreeMap, fmt::Write, sync::Arc};

const SP: RegId = RegId(10);
const LR: RegId = RegId(14);
const OUTPUT: RegId = RegId(4);
const SIZE: RegId = RegId(2);
const RESULT: RegId = RegId(5);

fn at(pc: u64) -> Address {
    Address {
        context: ContextId(3),
        pc,
    }
}

fn sites(entries: &[(Site, u64)]) -> Provenance {
    entries
        .iter()
        .map(|&(site, pc)| {
            (
                site,
                Arc::from([SourceInst {
                    address: at(pc),
                    bytes: Box::from([0; 4]),
                }]),
            )
        })
        .collect()
}

fn abi(width: u16) -> SandboxConfig {
    SandboxConfig {
        addr_bits: width,
        sp_reg: SP,
        stack_size: 256,
        link_reg: (width == 32).then_some(LR),
        encode_return_pointer: (width == 32).then_some(|a: Address| Some(a.pc | 1)),
        ..SandboxConfig::default()
    }
}

fn bits(w: u16, value: u64) -> Bits {
    Bits::from_u64(Width::new(w).expect("test width"), value)
}

fn machine_return(w: u16) -> &'static str {
    if w == 64 {
        "    %s: bv64 = read_reg[10, bv64]
    %ra: bv64 = read_mem[bv64, le, align=8] %s
    %next: bv64 = add %s, 8:bv64
    write_reg[10, bv64] %next
    indirect_jump 3:bv32, %ra"
    } else {
        "    %raw: bv32 = read_reg[14, bv32]
    %ra: bv32 = and %raw, 0xfffffffe:bv32
    indirect_jump 3:bv32, %ra"
    }
}

#[test]
fn opaque_spills_restore_without_becoming_concrete() -> Result<(), String> {
    let cfg = SandboxConfig {
        callee_saved: BTreeMap::from([(RegId(4), Width::B32)]),
        result_regs: vec![RegId(0)],
        register_name: Some(|reg| match reg.0 { 0 => Some("r0"), 4 => Some("r4"), _ => None }),
        ..abi(32)
    };
    let run = |body: &str| {
        let f = parse(&format!("fn @f() -> () {{\nentry:\n{body}\n}}"))?;
        evaluate(&f, &Provenance::new(), at(0x1000), &cfg, &mut NoCallees)
    };
    let spill = "
    %saved: bv32 = read_reg[4, bv32]
    %sp: bv32 = read_reg[10, bv32]
    %slot: bv32 = sub %sp, 4:bv32
    write_mem[bv32, le, align=4] %slot, %saved";
    let run_ok = run(&format!("{spill}
    write_reg[4, bv32] 27:bv32
    %reloaded: bv32 = read_mem[bv32, le, align=4] %slot
    write_reg[4, bv32] %reloaded
    write_reg[0, bv32] 42:bv32
    ret"))?;
    assert_eq!(run_ok.verdict, Verdict::Returned);
    assert_eq!(run_ok.state.registers[&RegId(0)], bits(32, 42));
    assert!(!run_ok.state.registers.contains_key(&RegId(4)));
    let sp = run_ok.state.registers[&SP].low_u64();
    assert!(run_ok.state.memory.read_memory(sp - 4, 4).is_some_and(<[u8]>::is_empty));

    for bad in [
        "    %r: bv32 = add 2:bv32, %saved\n    write_reg[0, bv32] %r\n    ret",
        "    %r: bv32 = read_mem[bv32, le, align=4] %saved\n    ret",
        "    write_reg[0, bv32] %saved\n    ret",
        "    indirect_jump 3:bv32, %saved",
        "    write_mem[bv8, le, align=1] %slot, 42:bv8\n    %r: bv32 = read_mem[bv32, le, align=4] %slot\n    ret",
    ] {
        let run = run(&format!("{spill}\n{bad}"))?;
        assert!(matches!(run.verdict, Verdict::UnmodeledEvent { detail, .. } if detail.contains("--reg r4=")), "{bad}");
    }
    let branch = parse("fn @f() -> () {
entry:
    %x: bv1 = read_reg[4, bv1]
    jump test(%x)
test(%y: bv1):
    br_if %y, yes, no
yes:
    ret
no:
    ret
}")?;
    let narrow = SandboxConfig { callee_saved: BTreeMap::from([(RegId(4), Width::B1)]), ..cfg };
    let run = evaluate(&branch, &Provenance::new(), at(0x1000), &narrow, &mut NoCallees)?;
    assert!(matches!(run.verdict, Verdict::UnmodeledEvent { detail, .. } if detail.contains("--reg r4=")));
    Ok(())
}

#[test]
fn win64_home_area_preserves_opaque_rbx() -> Result<(), String> {
    let rbx = RegId(3);
    let entry = at(0x1000);
    let mut cfg = SandboxConfig {
        stack_home_size: 32,
        callee_saved: BTreeMap::from([(rbx, Width::B64)]),
        register_name: Some(|reg| (reg == RegId(3)).then_some("rbx")),
        ..abi(64)
    };
    let sp = initial_state(&cfg, entry)?.registers[&SP].low_u64();
    cfg.regions.push(MemoryRegion {
        start: sp + 40,
        bytes: vec![0; 8],
        writable: true,
        name: "adjacent writable mapping".into(),
    });
    let run = |offset, align| {
        let f = parse(&format!(
            "fn @f() -> () {{
entry:
    %saved: bv64 = read_reg[3, bv64]
    %sp: bv64 = read_reg[10, bv64]
    %slot: bv64 = add %sp, {offset}:bv64
    write_mem[bv64, le, align={align}] %slot, %saved
    write_reg[3, bv64] 27:bv64
    %reloaded: bv64 = read_mem[bv64, le, align={align}] %slot
    write_reg[3, bv64] %reloaded
    ret
}}"
        ))?;
        evaluate(&f, &Provenance::new(), entry, &cfg, &mut NoCallees)
    };
    let restored = run(32, 8)?;
    assert_eq!(restored.verdict, Verdict::Returned);
    assert!(!restored.state.registers.contains_key(&rbx));
    assert_eq!(restored.state.memory.read_memory(sp + 8, 32), Some(&[0; 24][..]));
    assert_eq!(restored.state.memory.read_memory(sp + 32, 8), Some(&[][..]));
    assert_eq!(restored.state.memory.read_memory(sp + 40, 8), Some(&[0; 8][..]));
    for (offset, align, prefix) in [(36, 1, 28), (40, 8, 32)] {
        let spill = run(offset, align)?;
        assert_eq!(spill.verdict, Verdict::Returned);
        assert!(!spill.state.registers.contains_key(&rbx));
        assert_eq!(spill.state.memory.read_memory(sp + 8, 32), Some(&[0; 32][..prefix]));
        assert_eq!(spill.state.memory.read_memory(sp + offset, 8), Some(&[][..]));
    }
    Ok(())
}

fn xor_loop(w: u16, setup: &str, finish: &str) -> Result<Function, String> {
    parse(&format!(
        "fn @xor_loop() -> () {{
entry:
{setup}
    jump loop(0:bv{w})
loop(%i: bv{w}):
    %more: bv1 = ult %i, %len
    br_if %more, decode, done
decode:
    %from: bv{w} = add %src, %i
    %byte: bv8 = read_mem[bv8, le, align=1] %from
    %plain: bv8 = xor %byte, %key
    %to: bv{w} = add %dst, %i
    write_mem[bv8, le, align=1] %to, %plain
    %inc: bv{w} = add %i, 1:bv{w}
    jump loop(%inc)
done:
{finish}
}}"
    ))
}

#[test]
fn decodes_multiple_call_sites_with_stack_and_link_returns() -> Result<(), String> {
    let cases: [(&[u8], &str, u64, u8); 3] = [
        (b"first\0", "first", 0x3000, 0x8b),
        (b"second line\n\0", "second line\n", 0x3020, 0x16),
        ("third é\0".as_bytes(), "third é", 0x3050, 0xdb),
    ];
    for w in [64, 32] {
        let mut config = abi(w);
        let function = xor_loop(
            w,
            &format!(
                "
    %src: bv{w} = read_reg[1, bv{w}]
    %len: bv{w} = read_reg[2, bv{w}]
    %key: bv8 = read_reg[3, bv8]
    %dst: bv{w} = read_reg[4, bv{w}]"
            ),
            machine_return(w),
        )?;
        config.regions = cases
            .iter()
            .map(|&(plain, _, start, key)| MemoryRegion {
                start,
                bytes: plain.iter().map(|&b| b ^ key).collect(),
                writable: false,
                name: format!("data at {start:#x}"),
            })
            .collect();
        for (i, (plain, text, ptr, key)) in cases.into_iter().enumerate() {
            config.initial_regs = BTreeMap::from([
                (RegId(1), bits(w, ptr)),
                (RegId(2), bits(w, plain.len() as u64)),
                (RegId(3), bits(8, u64::from(key))),
            ]);
            config.buffers = vec![(
                OUTPUT,
                ScratchBufferSpec {
                    name: "decoded".into(),
                    initial_bytes: vec![0xff; plain.len()],
                    size: plain.len(),
                    uninitialized: false,
                },
            )];
            let run = evaluate(
                &function,
                &Provenance::new(),
                at(0x1000),
                &config,
                &mut NoCallees,
            )?;
            assert_eq!(run.verdict, Verdict::Returned);
            assert_eq!(run.state.buffer("decoded"), Some(plain));
            let output = run.state.buffers["decoded"].addr;
            assert!(output.is_multiple_of(16));
            assert_eq!(run.state.registers[&OUTPUT].low_u64(), output);
            assert_eq!(
                run.state.memory.read_c_string(output, plain.len()),
                Some(&plain[..plain.len() - 1])
            );
            assert_eq!(
                run.state.memory.read_memory(ptr, plain.len()),
                Some(config.regions[i].bytes.as_slice())
            );
            assert_eq!(BytePreview::new(plain, 64).utf8.as_deref(), Some(text));
            assert_eq!(run.state.registers[&SP].low_u64() % 16, 0);
        }
    }
    Ok(())
}

#[test]
fn stops_before_an_unknown_call_and_preserves_inline_stack_string() -> Result<(), String> {
    let plain = b"stack text\0";
    for w in [64, 32] {
        let mut setup = format!(
            "    %sp: bv{w} = read_reg[10, bv{w}]
    %dst: bv{w} = sub %sp, 32:bv{w}
    write_reg[10, bv{w}] %dst
    write_reg[4, bv{w}] %dst
    %src: bv{w} = add %dst, 0:bv{w}
    %len: bv{w} = const {}
    %key: bv8 = const 91",
            plain.len()
        );
        for (i, &byte) in plain.iter().enumerate() {
            write!(setup, "\n    %p{i}: bv{w} = add %dst, {i}:bv{w}\n    write_mem[bv8, le, align=1] %p{i}, {}:bv8", byte ^ 91).expect("write to string");
        }
        let function = xor_loop(
            w,
            &setup,
            &format!("    call 3:bv32, 0x9000:bv{w}, after\nafter:\n    ret"),
        )?;
        let source = sites(&[(Site::Term(BlockId(3)), 0x1020)]);
        let mut config = abi(w);
        config.stop_at = Some(at(0x1020));
        let run = evaluate(&function, &source, at(0x1000), &config, &mut NoCallees)?;
        assert_eq!(run.verdict, Verdict::StoppedAtPc);
        let stack = run.state.registers[&SP].low_u64();
        assert_eq!(run.state.registers[&OUTPUT].low_u64(), stack);
        assert_eq!(
            run.state.memory.read_memory(stack, plain.len()),
            Some(plain.as_slice())
        );
        assert_eq!(
            run.state.memory.read_c_string(stack, plain.len()),
            Some(&plain[..plain.len() - 1])
        );
        assert_eq!(run.state.memory.read_c_string(stack, plain.len() - 1), None);
    }
    Ok(())
}

#[test]
fn stop_snapshot_replaces_opaque_pc_copy_with_concrete_stop_address() -> Result<(), String> {
    let pc_reg = RegId(15);
    let stop = at(0x1020);
    let config = SandboxConfig {
        callee_saved: BTreeMap::from([(OUTPUT, Width::B32)]),
        observed_regs: vec![pc_reg],
        pc_reg: Some(pc_reg),
        stop_at: Some(stop),
        ..abi(32)
    };
    let function = parse("fn @copy_pc() -> () {
entry:
    %opaque: bv32 = read_reg[4, bv32]
    write_reg[15, bv32] %opaque
    ret
}")?;
    let provenance = sites(&[(Site::Term(BlockId(0)), stop.pc)]);
    let run = evaluate(&function, &provenance, at(0x1000), &config, &mut NoCallees)?;
    assert_eq!(run.verdict, Verdict::StoppedAtPc);
    assert_eq!(run.state.registers[&pc_reg], bits(32, stop.pc));
    Ok(())
}

fn call_setup(w: u16, tag: &str, resume: u64) -> String {
    if w == 64 {
        format!(
            "    %{tag}sp: bv64 = read_reg[10, bv64]
    %{tag}slot: bv64 = sub %{tag}sp, 8:bv64
    write_mem[bv64, le, align=8] %{tag}slot, {resume}:bv64
    write_reg[10, bv64] %{tag}slot"
        )
    } else {
        format!("    write_reg[14, bv32] {}:bv32", resume | 1)
    }
}

#[test]
fn dispatches_local_helpers_and_opt_in_allocator_without_double_pushing() -> Result<(), String> {
    const HEAP: u64 = 0x4000;
    for w in [64, 32] {
        let save = if w == 32 {
            "    %saved: bv32 = read_reg[14, bv32]"
        } else {
            ""
        };
        let restore = if w == 32 {
            "    write_reg[14, bv32] %saved"
        } else {
            ""
        };
        let parent = parse(&format!(
            "fn @parent() -> () {{
entry:
{save}
{}
    call 3:bv32, 0x2000:bv{w}, cont
cont:
{restore}
{}
}}",
            call_setup(w, "a", 0x1004),
            machine_return(w)
        ))?;
        let helper = parse(&format!(
            "fn @helper() -> () {{
entry:
{save}
{}
    call 3:bv32, 0x8000:bv{w}, first
first:
    %first: bv{w} = read_reg[5, bv{w}]
    write_reg[4, bv{w}] %first
    %future: bv{w} = add %first, 32:bv{w}
    write_mem[bv8, le, align=1] %first, 86:bv8
    write_mem[bv8, le, align=1] %future, 99:bv8
    write_reg[2, bv{w}] 2:bv{w}
{}
    call 3:bv32, 0x8000:bv{w}, done
done:
{restore}
{}
}}",
            call_setup(w, "a", 0x2004),
            call_setup(w, "b", 0x200c),
            machine_return(w)
        ))?;
        let helper = ResolvedFunction {
            function: Arc::new(helper),
            provenance: Arc::new(sites(&[
                (Site::Term(BlockId(0)), 0x2000),
                (Site::Term(BlockId(1)), 0x2008),
            ])),
        };
        let source = sites(&[(Site::Term(BlockId(0)), 0x1000)]);
        let mut resolve = |target| Ok((target == at(0x2000)).then(|| helper.clone()));
        let mut config = abi(w);
        config.initial_regs.insert(SIZE, bits(w, 17));
        let missing = evaluate(&parent, &source, at(0x1000), &config, &mut resolve)?;
        assert_eq!(
            missing.verdict,
            Verdict::UnmodeledCall {
                target: at(0x8000),
                pc: Some(at(0x2000))
            }
        );
        let allocator = BumpAllocatorConfig {
            alloc_entries: vec![at(0x8000)],
            free_entries: vec![at(0x8004)],
            size_arg_reg: SIZE,
            result_reg: RESULT,
            heap_base: HEAP,
            heap_size: 64,
        };
        config.allocator = Some(allocator.clone());
        let first = evaluate(&parent, &source, at(0x1000), &config, &mut resolve)?;
        let second = evaluate(&parent, &source, at(0x1000), &config, &mut resolve)?;
        for run in [&first, &second] {
            assert_eq!(run.verdict, Verdict::Returned);
            assert_eq!(run.state.registers[&OUTPUT], bits(w, HEAP));
            assert_eq!(run.state.registers[&RESULT], bits(w, HEAP + 32));
            assert_eq!(run.state.memory.read_memory(HEAP, 1), Some([86].as_slice()));
            assert_eq!(
                run.state.memory.read_memory(HEAP + 32, 1),
                Some([0].as_slice())
            );
        }
        assert_eq!(first.steps, second.steps);
        assert_eq!(first.state.registers, second.state.registers);
        config.max_call_depth = 1;
        let limited = evaluate(&parent, &source, at(0x1000), &config, &mut resolve)?;
        assert_eq!(
            limited.verdict,
            Verdict::CallDepthLimit {
                depth: 2,
                pc: Some(at(0x2000))
            }
        );
        config.max_call_depth = 64;
        config.allocator = Some(BumpAllocatorConfig {
            heap_size: 33,
            ..allocator
        });
        let oom = evaluate(&parent, &source, at(0x1000), &config, &mut resolve)?;
        assert_eq!(
            oom.verdict,
            Verdict::UnmodeledEvent {
                detail: "sandbox allocator out of memory".into(),
                pc: Some(at(0x2008))
            }
        );
        config.initial_regs.insert(SIZE, bits(w, 0));
        let zero = evaluate(&parent, &source, at(0x1000), &config, &mut resolve)?;
        assert_eq!(
            zero.verdict,
            Verdict::UnmodeledEvent {
                detail: "zero or overflowing allocator request".into(),
                pc: Some(at(0x2000))
            }
        );
    }
    Ok(())
}

#[test]
fn bump_allocation_clears_opaque_spills_only_in_the_zeroed_range() -> Result<(), String> {
    let f = parse(&format!("fn @f() -> () {{
entry:
    %saved: bv64 = read_reg[3, bv64]
    write_mem[bv64, le, align=8] 0x4000:bv64, %saved
    write_mem[bv64, le, align=8] 0x4010:bv64, %saved
{}
    call 3:bv32, 0x8000:bv64, done
done:
    %ptr: bv64 = read_reg[5, bv64]
    %zero: bv64 = read_mem[bv64, le, align=8] %ptr
    write_reg[4, bv64] %zero
{}
}}", call_setup(64, "alloc", 0x1004), machine_return(64)))?;
    let mut config = abi(64);
    config.callee_saved.insert(RegId(3), Width::B64);
    config.initial_regs.insert(SIZE, bits(64, 8));
    config.allocator = Some(BumpAllocatorConfig {
        alloc_entries: vec![at(0x8000)], free_entries: vec![], size_arg_reg: SIZE,
        result_reg: RESULT, heap_base: 0x4000, heap_size: 64,
    });
    let provenance = sites(&[(Site::Term(BlockId(0)), 0x1000)]);
    let run = evaluate(&f, &provenance, at(0x1000), &config, &mut NoCallees)?;
    assert_eq!(run.verdict, Verdict::Returned);
    assert_eq!(run.state.registers[&OUTPUT], bits(64, 0));
    assert_eq!(run.state.memory.read_memory(0x4000, 8), Some(&[0; 8][..]));
    assert_eq!(run.state.memory.read_memory(0x4010, 8), Some(&[][..]));
    Ok(())
}

#[test]
fn failed_effects_and_budget_return_exact_verdicts_at_the_site() -> Result<(), String> {
    let pc = Some(at(0x1000));
    let unknown = Verdict::UnmodeledCall {
        target: at(0x9000),
        pc,
    };
    let cases = [
        (
            "%v: bv8 = device_read[7, bv8]",
            "ret",
            Verdict::UnmodeledEvent {
                detail: "device read 7".into(),
                pc,
            },
            1,
        ),
        (
            "device_write[7, bv8] 0:bv8",
            "ret",
            Verdict::UnmodeledEvent {
                detail: "device write 7".into(),
                pc,
            },
            1,
        ),
        (
            "barrier[7]",
            "ret",
            Verdict::UnmodeledEvent {
                detail: "barrier 7".into(),
                pc,
            },
            1,
        ),
        ("barrier[fence]", "ret", Verdict::Returned, 2),
        (
            "%v: bv8 = read_input[2, bv8]",
            "ret",
            Verdict::UnmodeledEvent {
                detail: "unconfigured or wrong-width input 2".into(),
                pc,
            },
            1,
        ),
        (
            "%v: bv8 = havoc[bv8]",
            "ret",
            Verdict::UnmodeledEvent {
                detail:
                    "havoc has no execution: it stands for any value, and only analyses assume it"
                        .into(),
                pc,
            },
            1,
        ),
        ("", "call 3:bv32, 0x9000:bv32, next", unknown.clone(), 1),
        ("", "indirect_jump 3:bv32, 0x9000:bv32", unknown, 1),
        (
            "%v: bv8 = read_mem[bv8, le, align=1] 0x3000:bv32",
            "ret",
            Verdict::UnmappedRead {
                addr: 0x3000,
                size: 1,
                pc,
            },
            1,
        ),
        (
            "write_mem[bv8, le, align=1] 0x3000:bv32, 0:bv8",
            "ret",
            Verdict::UnmappedWrite {
                addr: 0x3000,
                size: 1,
                pc,
            },
            1,
        ),
        (
            "write_mem[bv8, le, align=1] 0x2000:bv32, 0:bv8",
            "ret",
            Verdict::ReadOnlyWrite {
                addr: 0x2000,
                size: 1,
                pc,
            },
            1,
        ),
        (
            "trap[17]",
            "ret",
            Verdict::Trapped {
                reason: TrapReason::Arch(17),
                pc,
            },
            1,
        ),
        (
            "",
            "trap_exit[17]",
            Verdict::Trapped {
                reason: TrapReason::Arch(17),
                pc,
            },
            1,
        ),
        ("", "jump entry", Verdict::StepLimit { pc }, 5),
    ];
    let mut config = abi(32);
    config.max_steps = 5;
    config.regions.push(MemoryRegion {
        start: 0x2000,
        bytes: vec![1],
        writable: false,
        name: "constant".into(),
    });
    let source = sites(&[
        (Site::Inst(BlockId(0), 0), 0x1000),
        (Site::Term(BlockId(0)), 0x1000),
    ]);
    for (inst, term, expected, steps) in cases {
        let next = if term.starts_with("call ") {
            "next:\n    ret\n"
        } else {
            ""
        };
        let function = parse(&format!(
            "fn @negative() -> () {{\nentry:\n    {inst}\n    {term}\n{next}}}"
        ))?;
        let run = evaluate(&function, &source, at(0x1000), &config, &mut NoCallees)?;
        assert_eq!(run.verdict, expected, "{inst} {term}");
        assert_eq!(run.steps, steps);
    }
    Ok(())
}

#[test]
fn private_writes_and_preview_never_modify_or_sanitize_input_bytes() -> Result<(), String> {
    let f = parse(
        "fn @cow() -> () {
entry:
    %v: bv16 = read_mem[bv16, be, align=1] 0x2000:bv32
    write_reg[1, bv16] %v
    write_mem[bv16, be, align=1] 0x2000:bv32, 0x5945:bv16
    ret
}",
    )?;
    let mut config = abi(32);
    config.regions.push(MemoryRegion {
        start: 0x2000,
        bytes: b"NO".to_vec(),
        writable: true,
        name: "data".into(),
    });
    let p = Provenance::new();
    let a = evaluate(&f, &p, at(0x1000), &config, &mut NoCallees)?;
    let b = evaluate(&f, &p, at(0x1000), &config, &mut NoCallees)?;
    assert_eq!(
        a.state.memory.read_memory(0x2000, 6),
        Some(b"YE".as_slice())
    );
    assert_eq!(b.state.registers[&RegId(1)], bits(16, 0x4e4f));
    assert_eq!(config.regions[0].bytes, b"NO");
    config.regions.push(MemoryRegion {
        start: 0x2001,
        bytes: vec![42],
        writable: false,
        name: "overlap".into(),
    });
    assert!(
        matches!(initial_state(&config, at(0x1000)), Err(reason) if reason.contains("overlapping memory regions"))
    );
    assert_eq!(
        BytePreview::new(b"ok\0", 8),
        BytePreview {
            hex: "6f6b00".into(),
            utf8: Some("ok".into()),
            utf16le: None
        }
    );
    assert_eq!(
        BytePreview::new(b"a\0\0\0", 8).utf16le.as_deref(),
        Some("a")
    );
    assert_eq!(BytePreview::new(b"ok\0\0", 8).utf8, None);
    assert_eq!(BytePreview::new(b"a\x1b", 8).utf8, None);
    assert_eq!(BytePreview::new(b"abc", 2).hex, "6162");
    Ok(())
}

#[test]
fn mxcsr_opt_in_seeds_control_guard_but_does_not_ignore_architectural_traps() -> Result<(), String>
{
    let f = parse(
        "fn @guard() -> () {
entry:
    %csr: bv32 = read_reg[23, bv32]
    %masked: bv32 = and %csr, 0xffff9fc0:bv32
    %safe: bv1 = eq %masked, 0x1f80:bv32
    br_if %safe, done, fault
done:
    ret
fault:
    trap[fp_control_state]
    trap_exit[fp_control_state]
}",
    )?;
    let provenance = sites(&[(Site::Inst(BlockId(2), 0), 0x1050)]);
    let mut config = abi(64);
    config.mxcsr_reg = Some(RegId(23));
    let run = evaluate(&f, &provenance, at(0x1000), &config, &mut NoCallees)?;
    assert!(matches!(run.verdict, Verdict::UnmodeledEvent { .. }));
    config.assume_default_mxcsr = true;
    let run = evaluate(&f, &provenance, at(0x1000), &config, &mut NoCallees)?;
    assert_eq!(run.verdict, Verdict::Returned);
    config.initial_regs.insert(RegId(23), bits(32, 0x1fc0));
    let run = evaluate(&f, &provenance, at(0x1000), &config, &mut NoCallees)?;
    assert_eq!(
        run.verdict,
        Verdict::Trapped {
            reason: TrapReason::FpControlState,
            pc: Some(at(0x1050))
        }
    );
    Ok(())
}

#[test]
fn rejects_a_sentinel_that_resolves_to_code() -> Result<(), String> {
    let config = abi(32);
    let entry = at(0x1000);
    let sentinel = initial_state(&config, entry)?.return_to.ok_or("missing guest sentinel")?;
    let function = parse(&format!(
        "fn @jump() -> () {{\nentry:\n indirect_jump 3:bv32, {}:bv32\n}}",
        sentinel.pc
    ))?;
    let code = ResolvedFunction {
        function: Arc::new(parse("fn @code() -> () { entry:\n trap_exit[99]\n }")?),
        provenance: Arc::default(),
    };
    let mut resolver = |target| Ok((target == sentinel).then(|| code.clone()));
    assert!(
        matches!(evaluate(&function, &Provenance::new(), entry, &config, &mut resolver), Err(e) if e.contains("sentinel collides"))
    );
    Ok(())
}

#[test]
fn o32_sign_extended_stack_survives_addiu_and_sw_lw_return() -> Result<(), String> {
    let function = parse(
        "fn @o32_frame() -> () {
entry:
    %sp: bv64 = read_reg[10, bv64]
    %sp32: bv32 = trunc[bv32] %sp
    %next32: bv32 = add %sp32, 0xfffffff0:bv32
    %next: bv64 = sext[bv64] %next32
    write_reg[10, bv64] %next
    %ra: bv64 = read_reg[14, bv64]
    %saved: bv32 = trunc[bv32] %ra
    write_mem[bv32, be, align=4] %next, %saved
    write_reg[14, bv64] 0:bv64
    %raw: bv32 = read_mem[bv32, be, align=4] %next
    %restored: bv64 = sext[bv64] %raw
    %top32: bv32 = add %next32, 16:bv32
    %top: bv64 = sext[bv64] %top32
    write_reg[10, bv64] %top
    write_reg[14, bv64] %restored
    indirect_jump 3:bv32, %restored
}",
    )?;
    let config = SandboxConfig {
        addr_bits: 64,
        endian: Endian::Big,
        sp_reg: SP,
        link_reg: Some(LR),
        sign_extended_pointers: true,
        stack_size: 256,
        ..SandboxConfig::default()
    };
    let entry = at(0xffff_ffff_8000_1000);
    let start = initial_state(&config, entry)?;
    let run = evaluate(
        &function,
        &Provenance::new(),
        entry,
        &config,
        &mut NoCallees,
    )?;
    assert_eq!(run.verdict, Verdict::Returned);
    assert_eq!(run.state.registers[&SP], start.registers[&SP]);
    let slot = start.registers[&SP].low_u64() - 16;
    let raw = (start.return_pointer.ok_or("missing guest return pointer")? as u32).to_be_bytes();
    assert_eq!(run.state.memory.read_memory(slot, 4), Some(raw.as_slice()));
    Ok(())
}

#[test]
fn implicit_call_uses_continuation_pc_instead_of_branch_fallthrough() -> Result<(), String> {
    let f = parse(
        "fn @caller() -> () {
entry:
    %saved: bv32 = read_reg[14, bv32]
    call 3:bv32, 0x2000:bv32, resume
resume:
    write_reg[14, bv32] %saved
    ret
}",
    )?;
    let child = ResolvedFunction {
        function: Arc::new(parse(
            "fn @child() -> () {
entry:
    %lr: bv32 = read_reg[14, bv32]
    %matches: bv1 = eq %lr, 0x1009:bv32
    br_if %matches, yes, no
yes:
    ret
no:
    trap_exit[1]
}",
        )?),
        provenance: Arc::default(),
    };
    let mut resolver = |target| Ok((target == at(0x2000)).then(|| child.clone()));
    let config = SandboxConfig {
        implicit_call_setup: true,
        ..abi(32)
    };
    let source = sites(&[
        (Site::Term(BlockId(0)), 0x1000),
        (Site::Inst(BlockId(1), 0), 0x1008),
    ]);
    let run = evaluate(&f, &source, at(0x1000), &config, &mut resolver)?;
    assert_eq!(run.verdict, Verdict::Returned);
    Ok(())
}

#[test]
fn implicit_call_replaces_an_opaque_link_with_the_resume_pointer() -> Result<(), String> {
    let f = parse(
        "fn @caller() -> () {
entry:
    %return: bv32 = read_reg[14, bv32]
    %opaque: bv32 = read_reg[4, bv32]
    write_reg[14, bv32] %opaque
    call 3:bv32, 0x2000:bv32, resume
resume:
    write_reg[14, bv32] %return
    ret
}",
    )?;
    let child = ResolvedFunction {
        function: Arc::new(parse("fn @callee() -> () { entry:\n ret\n }")?),
        provenance: Arc::default(),
    };
    let mut resolver = |target| Ok((target == at(0x2000)).then(|| child.clone()));
    let config = SandboxConfig {
        callee_saved: BTreeMap::from([(OUTPUT, Width::B32)]),
        implicit_call_setup: true,
        ..abi(32)
    };
    let source = sites(&[
        (Site::Term(BlockId(0)), 0x1000),
        (Site::Inst(BlockId(1), 0), 0x1008),
    ]);
    let run = evaluate(&f, &source, at(0x1000), &config, &mut resolver)?;
    assert_eq!(run.verdict, Verdict::Returned);
    assert!(!run.state.registers.contains_key(&OUTPUT));
    Ok(())
}

#[test]
fn adjacent_guest_accesses_are_contiguous_and_failed_stores_are_atomic() -> Result<(), String> {
    let f = parse(
        "fn @adjacent() -> () {
entry:
    %original: bv32 = read_mem[bv32, be, align=1] 0x2000:bv32
    write_reg[4, bv32] %original
    write_mem[bv32, le, align=1] 0x2000:bv32, 0x88776655:bv32
    ret
}",
    )?;
    let write = parse(
        "fn @store() -> () { entry:\n write_mem[bv32, le, align=1] 0x2000:bv32, 0:bv32\n ret\n }",
    )?;
    let make = |start, bytes: &[u8], writable| MemoryRegion {
        start,
        bytes: bytes.to_vec(),
        writable,
        name: format!("test {start:#x}"),
    };
    let mut config = abi(32);
    config.regions = vec![
        make(0x2000, &[1, 2], true),
        make(0x2002, &[3], true),
        make(0x2003, &[4], true),
    ];
    let p = Provenance::new();
    let run = evaluate(&f, &p, at(0x1000), &config, &mut NoCallees)?;
    assert_eq!(run.verdict, Verdict::Returned);
    assert_eq!(run.state.registers[&OUTPUT], bits(32, 0x0102_0304));
    assert_eq!(
        run.state.memory.read_memory(0x2000, 2),
        Some([0x55, 0x66].as_slice())
    );
    assert_eq!(
        run.state.memory.read_memory(0x2002, 1),
        Some([0x77].as_slice())
    );
    assert_eq!(
        run.state.memory.read_memory(0x2003, 1),
        Some([0x88].as_slice())
    );
    config.regions[1].writable = false;
    let denied = evaluate(&write, &p, at(0x1000), &config, &mut NoCallees)?;
    assert_eq!(
        denied.verdict,
        Verdict::ReadOnlyWrite {
            addr: 0x2000,
            size: 4,
            pc: None
        }
    );
    assert_eq!(
        denied.state.memory.read_memory(0x2000, 2),
        Some([1, 2].as_slice())
    );
    config.regions.pop();
    let gap = evaluate(&write, &p, at(0x1000), &config, &mut NoCallees)?;
    assert_eq!(
        gap.verdict,
        Verdict::UnmappedWrite {
            addr: 0x2000,
            size: 4,
            pc: None
        }
    );
    assert_eq!(
        gap.state.memory.read_memory(0x2000, 2),
        Some([1, 2].as_slice())
    );
    assert_eq!(
        evaluate(&f, &p, at(0x1000), &config, &mut NoCallees)?.verdict,
        Verdict::UnmappedRead {
            addr: 0x2000,
            size: 4,
            pc: None
        }
    );
    Ok(())
}

#[test]
fn prepared_bindings_reject_conflicting_initial_registers() -> Result<(), String> {
    let mut config = abi(32);
    config.buffers.push((
        OUTPUT,
        ScratchBufferSpec {
            name: "test".into(),
            initial_bytes: Vec::new(),
            size: 4,
            uninitialized: false,
        },
    ));
    let entry = at(0x1000);
    let prepared = initial_state(&config, entry)?.registers;
    for reg in [SP, LR, OUTPUT] {
        config.initial_regs.insert(reg, bits(32, 0));
        assert!(
            matches!(initial_state(&config, entry), Err(reason) if reason.contains("prepared sandbox binding"))
        );
        config.initial_regs.insert(reg, prepared[&reg].clone());
    }
    assert_eq!(initial_state(&config, entry)?.registers, prepared);
    Ok(())
}

#[test]
fn resolved_callee_cannot_contain_the_reserved_sentinel() -> Result<(), String> {
    let config = abi(32);
    let entry = at(0x1000);
    let sentinel = initial_state(&config, entry)?.return_to.ok_or("missing guest sentinel")?;
    let callee = ResolvedFunction {
        function: Arc::new(parse(&format!(
            "fn @callee() -> () {{ entry:\n indirect_jump 3:bv32, {}:bv32\n }}",
            sentinel.pc
        ))?),
        provenance: Arc::new(sites(&[(Site::Term(BlockId(0)), sentinel.pc)])),
    };
    let f = parse("fn @tail() -> () { entry:\n indirect_jump 3:bv32, 0x2000:bv32\n }")?;
    let mut resolver = |target| Ok((target == at(0x2000)).then(|| callee.clone()));
    let run = evaluate(&f, &Provenance::new(), entry, &config, &mut resolver)?;
    assert!(
        matches!(run.verdict, Verdict::UnmodeledEvent { detail, .. } if detail.contains("sentinel collides"))
    );
    assert_eq!(run.steps, 1);
    Ok(())
}

#[test]
fn implicit_call_does_not_infer_resume_from_a_later_continuation_site() -> Result<(), String> {
    let f = parse(
        "fn @caller() -> () {
entry:
    %saved: bv32 = read_reg[14, bv32]
    call 3:bv32, 0x2000:bv32, resume
resume:
    write_reg[14, bv32] %saved
    ret
}",
    )?;
    let callee = ResolvedFunction {
        function: Arc::new(parse("fn @callee() -> () { entry:\n ret\n }")?),
        provenance: Arc::default(),
    };
    let mut resolver = |target| Ok((target == at(0x2000)).then(|| callee.clone()));
    let config = SandboxConfig {
        implicit_call_setup: true,
        ..abi(32)
    };
    let source = sites(&[
        (Site::Term(BlockId(0)), 0x1000),
        (Site::Term(BlockId(1)), 0x1010),
    ]);
    let run = evaluate(&f, &source, at(0x1000), &config, &mut resolver)?;
    assert!(
        matches!(run.verdict, Verdict::UnmodeledEvent { detail, .. } if detail.contains("continuation provenance"))
    );
    Ok(())
}

#[test]
fn linked_resume_is_machine_branch_pc_not_first_delay_slot_effect() -> Result<(), String> {
    let child = ResolvedFunction {
        function: Arc::new(parse(
            "fn @callee() -> () {
entry:
    %ra: bv64 = read_reg[14, bv64]
    %expected: bv1 = eq %ra, 0x1008:bv64
    br_if %expected, good, bad
good:
    indirect_jump 3:bv32, %ra
bad:
    trap_exit[99]
}",
        )?),
        provenance: Arc::default(),
    };
    let mut resolver = |target| Ok((target == at(0x2000)).then(|| child.clone()));
    let source = sites(&[
        (Site::Term(BlockId(0)), 0x1000),
        (Site::Term(BlockId(1)), 0x1000),
        (Site::Inst(BlockId(2), 0), 0x100c),
        (Site::Term(BlockId(2)), 0x100c),
        (Site::Inst(BlockId(3), 0), 0x100c),
        (Site::Term(BlockId(3)), 0x1008),
    ]);
    for implicit_call_setup in [false, true] {
        let link = if implicit_call_setup {
            ""
        } else {
            "write_reg[14, bv64] 0x1008:bv64"
        };
        let f = parse(&format!(
            "fn @caller() -> () {{
entry:
    %saved: bv64 = read_reg[14, bv64]
    {link}
    call 3:bv32, 0x2000:bv64, resume
resume:
    jump partial_slot
partial_slot:
    write_reg[4, bv64] 42:bv64
    jump branch
branch:
    write_reg[4, bv64] 43:bv64
    indirect_jump 3:bv32, %saved
}}"
        ))?;
        let config = SandboxConfig {
            link_reg: Some(LR),
            implicit_call_setup,
            ..abi(64)
        };
        let run = evaluate(&f, &source, at(0x1000), &config, &mut resolver)?;
        assert_eq!(run.verdict, Verdict::Returned);
        assert_eq!(run.state.registers[&OUTPUT], bits(64, 43));

        let mut ambiguous = source.clone();
        ambiguous.remove(&Site::Inst(BlockId(3), 0));
        let run = evaluate(&f, &ambiguous, at(0x1000), &config, &mut resolver)?;
        assert!(
            matches!(run.verdict, Verdict::UnmodeledEvent { detail, .. } if detail.contains("ambiguous machine entry"))
        );
    }
    Ok(())
}

#[test]
fn replay_observes_only_the_selected_phi_after_an_opaque_spill() -> Result<(), String> {
    let cfg = SandboxConfig {
        replay: Some(ir_core::observation::ReplayLayout::new([], [Width::B32]).map_err(|e| e.to_string())?),
        callee_saved: BTreeMap::from([(RegId(4), Width::B32)]),
        ..abi(32)
    };
    for select in [0, 1] {
        let f = parse(&format!("fn @phi() -> () {{
            entry:
                %saved: bv32 = read_reg[4, bv32]
                %sp: bv32 = read_reg[10, bv32]
                %slot: bv32 = sub %sp, 4:bv32
                write_mem[bv32, le, align=4] %slot, %saved
                %v: bv32 = read_mem[bv32, le, align=4] %slot
                br_if {select}:bv1, join(%v), join(7:bv32)
            join(%arg: bv32):
                require_concrete[bv32] %arg
                ret
        }}"))?;
        let result = evaluate(&f, &sites(&[(Site::Inst(BlockId(1), 0), 0x1004)]), at(0x1000), &cfg, &mut NoCallees)?;
        if select == 0 { assert_eq!(result.verdict, Verdict::Returned); }
        else { assert!(matches!(result.verdict, Verdict::UnmodeledEvent { pc, .. } if pc == Some(at(0x1004)))); }
    }
    Ok(())
}
