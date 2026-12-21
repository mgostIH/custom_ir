use std::collections::{BTreeMap, BTreeSet};

use arch_common::{Lifted, Lifter, Window};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::{ARM, LR, THUMB};
use arch_gba::Gba;
use arch_common::registers::x86::LONG;
use arch_common::abi::SYSV;
use arch_x86::assume_canonical_memory_and_control_targets;
use ir_analysis::discover::{
    DiagnosticKind, Discovery, EdgeEvidence, IndirectRequest, IndirectTargets, Limits,
    ObservedTargetKind, ObservedTargets, discover, discover_with_observed,
};
use ir_core::{
    ast::{Bits, BlockId, ContextId, Op, RegId, Term, Width}, provenance::{Address, Site}, verify::verify,
};
use ir_eval::{Executable, Exit, memory::Ram};

fn at(context: ContextId, pc: u64) -> Address {
    Address { context, pc }
}

fn source(result: &Discovery, entry: Address, site: Site) -> Option<Address> {
    result.bodies[&entry].provenance().get(&site)?.last().map(|instruction| instruction.address)
}

fn exit_at(result: &Discovery, entry: Address, address: Address, test: impl Fn(&Term) -> bool) -> bool {
    result.bodies[&entry].function().blocks.iter().enumerate().any(|(i, b)| {
        test(&b.term) && source(result, entry, Site::Term(BlockId(i as u32))) == Some(address)
    })
}

const ARM_BASE: u64 = 0x0800_0000;

#[test]
fn arm_tail_requires_an_explicit_pc_write() -> Result<(), String> {
    let entry = at(ARM, ARM_BASE);
    // Both reach the same unavailable PC. Only ldr pc,[pc] transfers control.
    let literal = ((ARM_BASE + 4) as u32).to_le_bytes();
    for (word, tail) in [(0xe59f_f000u32, true), (0xe1a0_0000, false)] {
        let result = discover(&[entry], &AAPCS, &[(ARM_BASE + 8, &literal)], Limits::default(), |address| {
            if address != entry { return Ok(None); }
            Gba.lift(Window { address, bytes: &word.to_le_bytes() }).map(Some)
        }, None)?;
        assert_eq!(exit_at(&result, entry, entry, |term| matches!(term, Term::Call { .. })), tail);
    }
    Ok(())
}

#[test]
fn arm_call_and_readonly_pool_resolve_without_linear_sweeping() -> Result<(), String> {
    let entry = at(ARM, ARM_BASE);
    let callee = at(ARM, ARM_BASE + 0x20);
    let jump_target = at(ARM, ARM_BASE + 0x18);
    let literal = ((ARM_BASE + 0x18) as u32).to_le_bytes();
    let readonly = [(ARM_BASE + 0x10, literal.as_slice())];
    let mut decoded = BTreeSet::new();
    let result = discover(&[entry], &AAPCS, &readonly, Limits::default(), |address| {
        assert!(decoded.insert(address), "repeated decode of {address:?}");
        let word: u32 = match address.pc - ARM_BASE {
            0 => 0xeb00_0006,    // bl +0x20
            4 => 0xe59f_3004,    // ldr r3, [pc, #4] -> literal at +0x10
            8 => 0xe12f_ff13,    // bx r3
            0x18 | 0x20 => 0xe12f_ff1e, // bx lr
            _ => panic!("discovery tried to decode data or return fallthrough at {address:?}"),
        };
        Gba.lift(Window { address, bytes: &word.to_le_bytes() }).map(Some)
    }, None)?;
    assert_eq!(decoded, BTreeSet::from([entry, at(ARM, ARM_BASE + 4), at(ARM, ARM_BASE + 8), jump_target, callee]));
    assert_eq!(result.bodies.keys().copied().collect::<Vec<_>>(), [entry, callee]);
    let function = result.bodies[&entry].function();
    verify(function)?;
    assert!(exit_at(&result, entry, entry, |term| matches!(term, Term::Call { .. })));
    assert!(result.edges().iter().any(|edge| {
        edge.function == entry && edge.source == entry && edge.target == callee
            && edge.evidence == EdgeEvidence::Direct
            && edge.analysis_site.and_then(|site| source(&result, entry, site)) == Some(entry)
    }));
    assert!(exit_at(&result, entry, jump_target, |term| matches!(term, Term::IndirectJump { .. })));
    assert!(function.blocks.iter().enumerate().any(|(b, block)| block.insts.iter().enumerate().any(|(i, inst)| {
        matches!(inst.op, Op::ReadMem(_)) && source(&result, entry, Site::Inst(BlockId(b as u32), i)) == Some(at(ARM, ARM_BASE + 4))
    })));
    Ok(())
}

#[test]
fn thumb_bundle_calls_external_code_without_decoding_past_the_return() -> Result<(), String> {
    let entry = at(THUMB, ARM_BASE);
    let resume = at(THUMB, ARM_BASE + 4);
    let external = at(THUMB, ARM_BASE + 0x24);
    let mut decoded = Vec::new();
    let result = discover(&[entry], &AAPCS, &[], Limits::default(), |address| {
        decoded.push(address);
        let bytes: &[u8] = match address.pc - ARM_BASE {
            0 => &[0x00, 0xf0, 0x10, 0xf8], // paired BL with displacement 32
            4 => &[0x70, 0x47], // bx lr
            0x24 => return Ok(None),
            _ => panic!("unexpected Thumb decode {address:?}"),
        };
        Gba.lift(Window { address, bytes }).map(Some)
    }, None)?;
    assert_eq!(decoded, [entry, resume, external]);
    assert_eq!(result.bodies.len(), 1);
    assert!(exit_at(&result, entry, resume, |term| matches!(term, Term::IndirectJump { .. })));
    let (b, _) = result.bodies[&entry].function().blocks.iter().enumerate()
        .find(|(_, b)| matches!(b.term, Term::Call { .. })).ok_or("missing Thumb call")?;
    let bundle = &result.bodies[&entry].provenance()[&Site::Term(BlockId(b as u32))];
    assert_eq!(bundle.iter().map(|i| i.address).collect::<Vec<_>>(), [entry, at(THUMB, ARM_BASE + 2)]);
    assert!(result.graph.diagnostics.iter().any(|d| d.source == bundle[1].address && d.target == Some(external) && d.kind == DiagnosticKind::Unavailable));
    Ok(())
}

const X86: Address = Address { context: LONG, pc: 0x1000 };
const DISPATCH: Address = Address { context: LONG, pc: 0x100e };
const CASES: [u64; 3] = [0x1020, 0x1030, 0x1040];

fn decode_switch(address: Address) -> Result<Option<Lifted>, String> {
    if address.context != LONG { return Ok(None); }
    let bytes: &[u8] = match address.pc {
        0x1000 => &[0x48, 0x83, 0xff, 0x02], // cmp rdi, 2
        0x1004 => &[0x77, 0x12],             // ja 0x1018
        0x1006 => &[0x48, 0x8b, 0x04, 0xfd, 0x00, 0x20, 0x00, 0x00], // mov rax,[rdi*8+0x2000]
        0x100e => &[0xff, 0xe0],             // jmp rax
        0x1018 | 0x1025 | 0x1035 | 0x1045 => &[0xc3], // ret
        0x1020 => &[0xb8, 1, 0, 0, 0],      // mov eax, 1
        0x1030 => &[0xb8, 2, 0, 0, 0],      // mov eax, 2
        0x1040 => &[0xb8, 3, 0, 0, 0],      // mov eax, 3
        _ => return Ok(None),
    };
    assume_canonical_memory_and_control_targets().lift(Window { address, bytes }).map(Some)
}

fn residual(result: &Discovery) -> bool {
    exit_at(result, X86, DISPATCH, |term| matches!(term, Term::IndirectJump { .. }))
}

#[test]
fn full_multiblock_table_integrates_cases_not_callees() -> Result<(), String> {
    let table = CASES.into_iter().flat_map(u64::to_le_bytes).collect::<Vec<_>>();
    let mut decoded = BTreeSet::new();
    let result = discover(&[X86], &SYSV, &[(0x2000, &table)], Limits::default(), |address| {
        assert!(decoded.insert(address), "repeated decode of {address:?}");
        assert!(address.pc < 0x2000, "read-only data passed to decode");
        decode_switch(address)
    }, None)?;
    assert_eq!(result.bodies.len(), 1);
    verify(result.bodies[&X86].function())?;
    assert!(!residual(&result), "{:#?}", result.graph.diagnostics);
    assert!(exit_at(&result, X86, DISPATCH, |term| matches!(term, Term::BranchIf { .. })));
    for pc in CASES {
        assert!(decoded.contains(&at(LONG, pc)), "undecoded switch case {pc:#x}");
        assert!(exit_at(&result, X86, at(LONG, pc + 5), |term| matches!(term, Term::IndirectJump { .. })));
    }
    assert_eq!(
        result.edges().iter().filter(|edge| edge.source == DISPATCH)
            .map(|edge| (edge.target, edge.evidence)).collect::<Vec<_>>(),
        CASES.map(|pc| (at(LONG, pc), EdgeEvidence::RomStatic { exhaustive: true })),
    );
    assert!(!result.bodies[&X86].function().blocks.iter().any(|b| matches!(b.term, Term::Call { .. })));
    assert!(!result.graph.diagnostics.iter().any(|d| d.source == DISPATCH));
    Ok(())
}

#[test]
fn partial_table_and_hook_preserve_the_original_residual() -> Result<(), String> {
    let table = CASES[0].to_le_bytes();
    let mut decoded = BTreeSet::new();
    let mut calls = 0;
    let unavailable = at(LONG, 0x3000);
    let mut hook = |request: IndirectRequest<'_>| {
        if request.source != DISPATCH { return Ok(IndirectTargets::default()); }
        calls += 1;
        assert!(matches!(&request.function.blocks[request.block.0 as usize].term, Term::IndirectJump { context, target }
            if context == request.context && target == request.target));
        assert_eq!(request.readonly[0].0, 0x2000);
        Ok(IndirectTargets { targets: vec![at(LONG, CASES[1]), unavailable], ..IndirectTargets::default() })
    };
    let result = discover(&[X86], &SYSV, &[(0x2000, &table)], Limits::default(), |address| {
        assert!(decoded.insert(address), "repeated decode of {address:?}");
        decode_switch(address)
    }, Some(&mut hook))?;
    assert!(calls > 0);
    assert!(residual(&result));
    assert!(exit_at(&result, X86, DISPATCH, |term| matches!(term, Term::BranchIf { .. })));
    assert!(decoded.contains(&at(LONG, CASES[0])));
    assert!(decoded.contains(&at(LONG, CASES[1])));
    assert!(!decoded.contains(&at(LONG, CASES[2])));
    for kind in [DiagnosticKind::ReadOnlyBytesUnavailable, DiagnosticKind::ResidualIndirect] {
        assert!(result.graph.diagnostics.iter().any(|d| d.source == DISPATCH && d.kind == kind), "{:#?}", result.graph.diagnostics);
    }
    assert!(result.graph.diagnostics.iter().any(|d| d.source == DISPATCH && d.target == Some(unavailable) && d.kind == DiagnosticKind::Unavailable));
    assert!(result.edges().iter().any(|edge| {
        edge.function == X86 && edge.source == DISPATCH && edge.target == at(LONG, CASES[1])
            && edge.evidence == EdgeEvidence::ExternallyResolved { exhaustive: false }
    }));
    assert_eq!(result.bodies.len(), 1);
    verify(result.bodies[&X86].function())?;
    Ok(())
}

#[test]
fn per_site_limit_and_block_limit_keep_still_unknown_exits() -> Result<(), String> {
    let table = CASES.into_iter().flat_map(u64::to_le_bytes).collect::<Vec<_>>();
    let limits = Limits { max_indirect_targets: 1, ..Limits::default() };
    let result = discover(&[X86], &SYSV, &[(0x2000, &table)], limits, decode_switch, None)?;
    assert!(residual(&result));
    assert!(result.graph.diagnostics.iter().any(|d| d.source == DISPATCH && d.kind == DiagnosticKind::IndirectLimit));
    let limits = Limits { max_blocks_per_function: 1, ..Limits::default() };
    let mut decoded = Vec::new();
    let result = discover(&[X86], &SYSV, &[], limits, |address| {
        decoded.push(address);
        decode_switch(address)
    }, None)?;
    assert_eq!(decoded, [X86]);
    assert_eq!(result.bodies[&X86].function().blocks.len(), 1);
    assert!(result.graph.diagnostics.iter().any(|d| d.source == X86 && d.kind == DiagnosticKind::BlockLimit));
    Ok(())
}

#[test]
fn narrow_relative_table_decodes_only_its_checked_entries() -> Result<(), String> {
    let jump = at(LONG, 0x1014);
    let mut decoded = BTreeSet::new();
    let result = discover(&[X86], &SYSV, &[(0x2000, &[0x20, 0x30, 0x40])], Limits::default(), |address| {
        assert!(decoded.insert(address), "repeated decode of {address:?}");
        let bytes: &[u8] = match address.pc {
            0x1006 => &[0x0f, 0xb6, 0x04, 0x3d, 0x00, 0x20, 0x00, 0x00], // movzx eax, byte ptr [rdi+0x2000]
            0x100e => &[0x48, 0x05, 0x00, 0x10, 0x00, 0x00], // add rax, 0x1000
            0x1014 => &[0xff, 0xe0], // jmp rax
            0x1000 | 0x1004 | 0x1018 | 0x1020 | 0x1025 | 0x1030 | 0x1035 | 0x1040 | 0x1045 => {
                return decode_switch(address);
            }
            _ => panic!("decoded a target absent from the table: {address:?}"),
        };
        assume_canonical_memory_and_control_targets().lift(Window { address, bytes }).map(Some)
    }, None)?;
    for pc in CASES {
        assert!(decoded.contains(&at(LONG, pc)), "undecoded switch case {pc:#x}");
    }
    assert!(!exit_at(&result, X86, jump, |term| matches!(term, Term::IndirectJump { .. })));
    assert!(exit_at(&result, X86, jump, |term| matches!(term, Term::BranchIf { .. })));
    Ok(())
}

#[test]
fn a_new_backedge_reopens_the_initial_singleton_transfer() -> Result<(), String> {
    let entry = at(LONG, 0x2000);
    let jump = at(LONG, 0x2010);
    let final_target = at(LONG, 0x2040);
    let mut decoded = BTreeSet::new();
    let result = discover(&[entry], &SYSV, &[], Limits::default(), |address| {
        assert!(decoded.insert(address), "repeated decode of {address:?}");
        let bytes: &[u8] = match address.pc {
            0x2000 => &[0xb8, 0x30, 0x20, 0x00, 0x00], // mov eax, 0x2030
            0x2005 => &[0xeb, 0x09], // jmp 0x2010
            0x2010 => &[0xff, 0xe0], // jmp rax
            0x2030 => &[0xb8, 0x40, 0x20, 0x00, 0x00], // mov eax, 0x2040
            0x2035 => &[0xeb, 0xd9], // jmp 0x2010
            0x2040 => &[0xc3], // ret
            _ => panic!("unexpected local destination {address:?}"),
        };
        assume_canonical_memory_and_control_targets().lift(Window { address, bytes }).map(Some)
    }, None)?;
    assert!(decoded.contains(&final_target));
    assert!(exit_at(&result, entry, jump, |term| matches!(term, Term::BranchIf { .. })));
    assert!(exit_at(&result, entry, final_target, |term| matches!(term, Term::IndirectJump { .. })));
    assert!(!exit_at(&result, entry, jump, |term| matches!(term, Term::IndirectJump { .. })));
    Ok(())
}

const BX: Address = Address { context: THUMB, pc: ARM_BASE };
const LOCAL: Address = Address { context: THUMB, pc: ARM_BASE + 0x10 };
const CALLBACK: Address = Address { context: THUMB, pc: ARM_BASE + 0x20 };
const MISSING: Address = Address { context: THUMB, pc: ARM_BASE + 0x18 };
const STOP: Address = Address { context: THUMB, pc: ARM_BASE + 0x40 };

fn decode_bx(address: Address) -> Result<Option<Lifted>, String> {
    let bytes: &[u8] = match address {
        BX => &[0x00, 0x47], // bx r0
        LOCAL | CALLBACK => &[0x70, 0x47], // bx lr
        _ => return Ok(None),
    };
    Gba.lift(Window { address, bytes }).map(Some)
}

fn run_bx(result: &Discovery, raw_pc: u64) -> Result<Exit, String> {
    let bits = |v| Bits::from_u64(Width::B32, v);
    let mut ram = Ram {
        regs: BTreeMap::from([(RegId(0), bits(raw_pc)), (LR, bits(STOP.pc | 1))]),
        ..Ram::default()
    };
    Executable::new(result.bodies[&BX].function())?.start(&[])?.run(&mut ram, 32)
}

#[test]
fn witnessed_local_target_guards_both_pc_and_mode_without_closing_the_residual() -> Result<(), String> {
    let mut observed = ObservedTargets::default();
    observed.insert(BX, LOCAL, ObservedTargetKind::SameFunction);
    observed.insert(at(ARM, BX.pc), CALLBACK, ObservedTargetKind::SameFunction);
    let mut decoded = Vec::new();
    let result = discover_with_observed(&[BX], &AAPCS, &[], Limits::default(), |address| {
        decoded.push(address);
        decode_bx(address)
    }, None, &observed)?;
    assert_eq!(decoded, [BX, LOCAL]);
    assert_eq!(result.bodies.keys().copied().collect::<Vec<_>>(), [BX]);

    let edge = result.edges().iter().find(|edge| edge.evidence == EdgeEvidence::Dynamic(ObservedTargetKind::SameFunction))
        .ok_or("missing guarded edge evidence")?;
    assert_eq!((edge.function, edge.source, edge.window, edge.target), (BX, BX, BX, LOCAL));
    let site = edge.analysis_site.ok_or("missing guard site")?;
    assert_eq!(source(&result, BX, site), Some(BX));
    assert!(exit_at(&result, BX, BX, |term| matches!(term, Term::BranchIf { .. })));
    assert!(result.graph.diagnostics.iter().any(|d| d.source == BX && d.target == Some(LOCAL) && d.kind == DiagnosticKind::ObservedGuard));
    assert!(result.graph.diagnostics.iter().any(|d| d.source == BX && d.kind == DiagnosticKind::ResidualIndirect));

    assert_eq!(run_bx(&result, LOCAL.pc | 1)?, Exit::IndirectJump(STOP));
    assert_eq!(run_bx(&result, LOCAL.pc)?, Exit::IndirectJump(at(ARM, LOCAL.pc)));
    assert_eq!(run_bx(&result, MISSING.pc | 1)?, Exit::IndirectJump(MISSING));
    Ok(())
}

#[test]
fn independently_witnessed_callbacks_are_bounded_roots_not_invented_calls() -> Result<(), String> {
    let mut observed = ObservedTargets::default();
    observed.insert(BX, CALLBACK, ObservedTargetKind::ExternalEntry);
    observed.insert(BX, CALLBACK, ObservedTargetKind::SameFunction);
    let result = discover_with_observed(&[BX], &AAPCS, &[], Limits::default(), decode_bx, None, &observed)?;
    assert_eq!(result.bodies.keys().copied().collect::<Vec<_>>(), [BX, CALLBACK]);
    assert!(!result.bodies[&BX].function().blocks.iter().any(|b| matches!(b.term, Term::Call { .. } | Term::BranchIf { .. })));
    assert!(result.edges().iter().any(|edge| {
        edge.function == BX && edge.source == BX && edge.target == CALLBACK
            && edge.evidence == EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry)
    }));
    assert!(result.graph.diagnostics.iter().any(|d| d.source == BX && d.target == Some(CALLBACK) && d.kind == DiagnosticKind::ObservedExternalEntry));
    assert!(result.graph.diagnostics.iter().any(|d| d.source == BX && d.kind == DiagnosticKind::ResidualIndirect));
    assert_eq!(run_bx(&result, CALLBACK.pc | 1)?, Exit::IndirectJump(CALLBACK));

    let limits = Limits { max_functions: 1, ..Limits::default() };
    let result = discover_with_observed(&[BX], &AAPCS, &[], limits, decode_bx, None, &observed)?;
    assert_eq!(result.bodies.len(), 1);
    assert!(result.edges().iter().any(|edge| {
        edge.function == BX && edge.source == BX && edge.target == CALLBACK
            && edge.evidence == EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry)
    }));
    assert!(result.graph.diagnostics.iter().any(|d| d.source == BX && d.target == Some(CALLBACK) && d.kind == DiagnosticKind::FunctionLimit));
    Ok(())
}

#[test]
fn observed_targets_share_the_per_site_cap_and_the_decoder_can_reject_either_kind() -> Result<(), String> {
    for kind in [ObservedTargetKind::SameFunction, ObservedTargetKind::ExternalEntry] {
        let limits = Limits { max_indirect_targets: 1, ..Limits::default() };
        let mut observed = ObservedTargets::default();
        observed.insert(BX, CALLBACK, ObservedTargetKind::ExternalEntry);
        observed.insert(BX, MISSING, kind);
        let mut decoded = Vec::new();
        let result = discover_with_observed(&[BX], &AAPCS, &[], limits, |address| {
            decoded.push(address);
            decode_bx(address)
        }, None, &observed)?;
        assert_eq!(decoded, [BX, MISSING]);
        if kind == ObservedTargetKind::ExternalEntry {
            assert!(result.edges().iter().any(|edge| {
                edge.source == BX && edge.target == MISSING && edge.evidence == EdgeEvidence::Dynamic(kind)
            }));
        } else {
            assert!(result.edges().is_empty());
        }
        assert!(result.graph.diagnostics.iter().any(|d| d.source == BX && d.target == Some(MISSING) && d.kind == DiagnosticKind::Unavailable));
        for kind in [DiagnosticKind::IndirectLimit, DiagnosticKind::ResidualIndirect] {
            assert!(result.graph.diagnostics.iter().any(|d| d.source == BX && d.kind == kind));
        }
        assert_eq!(run_bx(&result, MISSING.pc | 1)?, Exit::IndirectJump(MISSING));
    }
    Ok(())
}

const COMPUTED_DISPATCH: &str = "fn @dispatch() -> () {
  entry:
    %x: bv32 = read_reg[4, bv32]
    %c: bv1 = extract[0, bv1] %x
    %t: bv32 = select %c, 0x2000:bv32, 0x3000:bv32
    call 0:bv32, %t, after
  after:
    ret
}";

fn text_unit(text: &str) -> Result<Option<Lifted>, String> {
    Ok(Some(Lifted::new(ir_core::text::parse(text)?, Default::default(), 4)))
}

#[test]
fn correlated_dispatch_only_explores_matching_context_and_pc() -> Result<(), String> {
    let entry = at(ARM, 0x1000);
    let arm = at(ARM, 0x2000);
    let thumb = at(THUMB, 0x3000);
    let selects = "fn @dispatch() -> () {
      entry:
        %x: bv32 = read_reg[4, bv32]
        %c: bv1 = extract[0, bv1] %x
        %not: bv1 = not %c
        %ctx: bv32 = select %c, 0:bv32, 1:bv32
        %pc: bv32 = select %not, 0x3000:bv32, 0x2000:bv32
        call %ctx, %pc, after
      after:
        ret
    }";
    let join = "fn @dispatch() -> () {
      entry:
        %x: bv32 = read_reg[4, bv32]
        %c: bv1 = extract[0, bv1] %x
        br_if %c, joined(0:bv32, 0x1000:bv32), joined(1:bv32, 0x2000:bv32)
      joined(%ctx: bv32, %offset: bv32):
        %pc: bv32 = add %offset, 0x1000:bv32
        call %ctx, %pc, after
      after:
        ret
    }";
    let table = "fn @dispatch() -> () {
      entry:
        %x: bv32 = read_reg[4, bv32]
        %i: bv32 = and %x, 1:bv32
        %off: bv32 = shl %i, 2:bv32
        %addr: bv32 = add %off, 0x4000:bv32
        %word: bv32 = read_mem[bv32, le, align=4] %addr
        %ctx: bv32 = and %word, 1:bv32
        %pc: bv32 = and %word, 0xfffffffe:bv32
        call %ctx, %pc, after
      after:
        ret
    }";
    let words = [0x2000u32, 0x3001].map(u32::to_le_bytes).concat();
    for (body, bytes, expected, exhaustive) in [
        (selects, &[][..], &[arm, thumb][..], true),
        (join, &[][..], &[arm, thumb][..], true),
        (table, &words[..], &[arm, thumb][..], true),
        (table, &words[..4], &[arm][..], false),
    ] {
        let mut decoded = BTreeSet::new();
        let readonly = [(0x4000, bytes)];
        let ranges = if bytes.is_empty() { &readonly[..0] } else { &readonly[..] };
        let result = discover(&[entry], &AAPCS, ranges, Limits::default(), |address| {
            decoded.insert(address);
            if address == entry { return text_unit(body); }
            assert!(expected.contains(&address), "spurious decode at {address:?} for {body}");
            text_unit("fn @leaf() -> () {\n entry:\n ret\n}")
        }, None)?;
        assert_eq!(decoded, std::iter::once(entry).chain(expected.iter().copied()).collect());
        assert_eq!(result.edges().iter().filter(|e| e.source == entry)
            .map(|e| (e.target, e.evidence)).collect::<Vec<_>>(),
            expected.iter().map(|&target| (target, EdgeEvidence::RomStatic { exhaustive })).collect::<Vec<_>>());
        for kind in [DiagnosticKind::ReadOnlyBytesUnavailable, DiagnosticKind::ResidualIndirect] {
            assert_eq!(result.graph.diagnostics.iter().any(|d| d.source == entry && d.kind == kind), !exhaustive,
                "{:#?}", result.graph.diagnostics);
        }
    }
    Ok(())
}

#[test]
fn backed_target_precedes_speculative_targets_under_the_discovery_cap() -> Result<(), String> {
    let entry = at(ARM, 0x1000);
    let backed = at(ARM, 0x9000);
    for transfer in ["indirect_jump 0:bv32, %pc", "call 0:bv32, %pc, after\n after: ret"] {
        let body = format!("fn @dispatch() -> () {{
        entry:
            %index: bv1 = read_input[0, bv1]
            %offset: bv32 = zext[bv32] %index
            %slot: bv32 = add 0x4000:bv32, %offset
            %byte: bv8 = read_mem[bv8, le, align=1] %slot
            %bit: bv1 = extract[0, bv1] %byte
            %low: bv7 = read_input[1, bv7]
            %wide: bv32 = zext[bv32] %low
            %speculative: bv32 = add 0x2000:bv32, %wide
            %pc: bv32 = select %bit, 0x9000:bv32, %speculative
            {transfer}
        }}");
        let mut decoded = BTreeSet::new();
        let limits = Limits { max_indirect_targets: 1, ..Limits::default() };
        let result = discover(&[entry], &AAPCS, &[(0x4000, &[1])], limits, |address| {
            decoded.insert(address);
            if address == entry { return text_unit(&body); }
            text_unit("fn @leaf() -> () {\n entry: ret\n}")
        }, None)?;
        assert_eq!(decoded, BTreeSet::from([entry, backed]));
        assert_eq!(
            result.edges().iter().filter(|e| e.source == entry).map(|e| (e.target, e.evidence)).collect::<Vec<_>>(),
            [(backed, EdgeEvidence::RomStatic { exhaustive: false })],
        );
        assert!(result.graph.diagnostics.iter().any(|d| d.source == entry && d.kind == DiagnosticKind::IndirectLimit));
    }
    Ok(())
}

fn computed_decode(address: Address) -> Result<Option<Lifted>, String> {
    match address.pc {
        0x1000 => text_unit(COMPUTED_DISPATCH),
        0x2000 | 0x3000 | 0x4000 => text_unit("fn @leaf() -> () {\n  entry:\n    ret\n}"),
        _ => Ok(None),
    }
}

/// Review regression: static recovery, project hints and observations at one computed
/// call share one deduplicated target budget; an excess new hint (0x1800) is skipped
/// without dropping the hint for an already counted target (0x2000).
#[test]
fn a_computed_calls_static_targets_and_hints_share_one_budget() -> Result<(), String> {
    use ir_analysis::project::{Project, TargetHint, TargetKind, TargetOrigin};
    let entry = at(ARM, 0x1000);
    let mut project = Project::load(&std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/project"))?;
    project.manifest.code.clear();
    project.targets = [0x1800, 0x2000, 0x4000].into_iter().map(|pc| TargetHint {
        source: entry, target: at(ARM, pc), origin: TargetOrigin::Human, kind: TargetKind::Call, evidence: None,
    }).collect();
    let limits = Limits { max_indirect_targets: 2, ..Limits::default() };
    let result = project.discover(&[entry], &AAPCS, &[], limits, computed_decode, None)?;
    for pc in [0x2000, 0x3000] {
        assert!(result.edges().iter().any(|e| e.target == at(ARM, pc) && e.evidence == EdgeEvidence::RomStatic { exhaustive: true }));
        assert!(result.bodies.contains_key(&at(ARM, pc)));
    }
    assert!(!result.edges().iter().any(|e| [0x1800, 0x4000].contains(&e.target.pc)), "{:?}", result.edges());
    assert!(result.edges().iter().any(|e| e.target == at(ARM, 0x2000)
        && e.evidence == EdgeEvidence::ProjectHint { origin: TargetOrigin::Human, kind: TargetKind::Call }), "{:?}", result.edges());
    assert!(result.graph.diagnostics.iter().any(|d| d.source == entry && d.kind == DiagnosticKind::IndirectLimit));
    assert!(!result.graph.diagnostics.iter().any(|d| d.source == entry && d.kind == DiagnosticKind::ResidualIndirect));
    Ok(())
}

/// Review regression: a witnessed runtime callee of a computed call the static analysis
/// cannot bound is kept as an observed external entry and explored.
#[test]
fn a_computed_calls_observed_callee_is_explored() -> Result<(), String> {
    let entry = at(ARM, 0x1000);
    let callee = at(ARM, 0x4000);
    let mut observed = ObservedTargets::default();
    observed.insert(entry, callee, ObservedTargetKind::ExternalEntry);
    let unknown = |address: Address| match address.pc {
        0x1000 => text_unit(&COMPUTED_DISPATCH.replace("select %c, 0x2000:bv32, 0x3000:bv32", "add %x, 1:bv32")),
        _ => computed_decode(address),
    };
    let result = discover_with_observed(&[entry], &AAPCS, &[], Limits::default(), unknown, None, &observed)?;
    assert!(result.bodies.contains_key(&callee));
    assert!(result.edges().iter().any(|e| e.source == entry && e.target == callee
        && e.evidence == EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry)), "{:?}", result.edges());
    assert!(result.graph.diagnostics.iter().any(|d| d.source == entry && d.kind == DiagnosticKind::ResidualIndirect));
    Ok(())
}

/// Review regression: an observation the call cannot represent (above the 32-bit PC
/// range) is rejected before it spends the computed call's target budget.
#[test]
fn an_out_of_width_observation_does_not_spend_the_budget() -> Result<(), String> {
    let entry = at(ARM, 0x1000);
    let wide = at(ARM, 0x1_0000_0000);
    let valid = at(THUMB, 0x4000);
    let mut observed = ObservedTargets::default();
    observed.insert(entry, wide, ObservedTargetKind::ExternalEntry);
    observed.insert(entry, valid, ObservedTargetKind::ExternalEntry);
    let unknown = |address: Address| match address.pc {
        0x1000 => text_unit(&COMPUTED_DISPATCH.replace("select %c, 0x2000:bv32, 0x3000:bv32", "add %x, 1:bv32")),
        _ => computed_decode(address),
    };
    let limits = Limits { max_indirect_targets: 1, ..Limits::default() };
    let result = discover_with_observed(&[entry], &AAPCS, &[], limits, unknown, None, &observed)?;
    assert!(result.edges().iter().any(|e| e.target == valid), "{:?}", result.edges());
    assert!(!result.edges().iter().any(|e| e.target == wide));
    assert!(result.graph.diagnostics.iter().any(|d| d.target == Some(wide) && d.kind == DiagnosticKind::InvalidTarget));
    Ok(())
}

/// M5 review regression: an observation wider than the computed call's own target
/// operand (here 16 bits) cannot be reached by that call and is rejected.
#[test]
fn an_observation_wider_than_the_target_operand_is_rejected() -> Result<(), String> {
    let entry = at(ARM, 0x1000);
    let wide = at(ARM, 0x1_0000);
    let mut observed = ObservedTargets::default();
    observed.insert(entry, wide, ObservedTargetKind::ExternalEntry);
    let narrow = |address: Address| match address.pc {
        0x1000 => text_unit("fn @dispatch() -> () {
  entry:
    %x: bv32 = read_reg[4, bv32]
    %t: bv16 = trunc[bv16] %x
    call 0:bv32, %t, after
  after:
    ret
}"),
        0x1_0000 => text_unit("fn @leaf() -> () {\n  entry:\n    ret\n}"),
        _ => Ok(None),
    };
    let result = discover_with_observed(&[entry], &AAPCS, &[], Limits::default(), narrow, None, &observed)?;
    assert!(!result.edges().iter().any(|e| e.target == wide), "{:?}", result.edges());
    assert!(result.graph.diagnostics.iter().any(|d| d.target == Some(wide) && d.kind == DiagnosticKind::InvalidTarget));
    Ok(())
}

/// M5 review regressions: only a call's synthesized resume (empty, labeled with the
/// call's own bundle) ignores observations; a lifted continuation jump at its own PC
/// keeps its witnessed external target. Project hints at a computed call must fit the
/// call's target operand too.
#[test]
fn lifted_continuations_keep_observations_and_hints_fit_the_operand() -> Result<(), String> {
    use ir_analysis::project::{Project, TargetHint, TargetKind, TargetOrigin};
    use ir_core::provenance::SourceInst;
    let entry = at(ARM, 0x1000);
    let bundle = |pc: u64| -> ir_core::provenance::Bundle { vec![SourceInst { address: at(ARM, pc), bytes: [0; 4].into() }].into() };
    let lifted = |address: Address| -> Result<Option<Lifted>, String> {
        match address.pc {
            0x1000 => Ok(Some(Lifted::new(ir_core::text::parse("fn @f() -> () {
  entry:
    %x: bv32 = read_reg[4, bv32]
    call 0:bv32, %x, after
  after:
    indirect_jump 0:bv32, 0x3000:bv32
}")?, ir_core::provenance::Provenance::from([(Site::Term(BlockId(0)), bundle(0x1000)), (Site::Term(BlockId(1)), bundle(0x1004))]), 8))),
            0x3000 => text_unit("fn @leaf() -> () {\n  entry:\n    ret\n}"),
            _ => Ok(None),
        }
    };
    let mut observed = ObservedTargets::default();
    observed.insert(at(ARM, 0x1004), at(ARM, 0x3000), ObservedTargetKind::ExternalEntry);
    let result = discover_with_observed(&[entry], &AAPCS, &[], Limits::default(), lifted, None, &observed)?;
    assert!(result.edges().iter().any(|e| e.source == at(ARM, 0x1004) && e.target == at(ARM, 0x3000)
        && e.evidence == EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry)), "{:?}", result.edges());
    // Round 3: without provenance every terminator shares the window address, but a
    // supplied continuation is still not a synthesized resume.
    let bare = |address: Address| match address.pc {
        0x1000 => text_unit("fn @f() -> () {
  entry:
    call 0:bv32, 0x2000:bv32, after
  after:
    indirect_jump 0:bv32, 0x3000:bv32
}"),
        0x2000 | 0x3000 => text_unit("fn @leaf() -> () {\n  entry:\n    ret\n}"),
        _ => Ok(None),
    };
    let mut observed = ObservedTargets::default();
    observed.insert(entry, at(ARM, 0x3000), ObservedTargetKind::ExternalEntry);
    let result = discover_with_observed(&[entry], &AAPCS, &[], Limits::default(), bare, None, &observed)?;
    assert!(result.edges().iter().any(|e| e.target == at(ARM, 0x3000)
        && e.evidence == EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry)), "{:?}", result.edges());

    let mut project = Project::load(&std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/project"))?;
    project.manifest.code.clear();
    project.targets = [0x1_0000, 0x4000].into_iter().map(|pc| TargetHint {
        source: entry, target: at(ARM, pc), origin: TargetOrigin::Human, kind: TargetKind::Call, evidence: None,
    }).collect();
    let narrow = |address: Address| match address.pc {
        0x1000 => text_unit("fn @dispatch() -> () {
  entry:
    %x: bv32 = read_reg[4, bv32]
    %t: bv16 = trunc[bv16] %x
    call 0:bv32, %t, after
  after:
    ret
}"),
        _ => computed_decode(address),
    };
    let limits = Limits { max_indirect_targets: 1, ..Limits::default() };
    let result = project.discover(&[entry], &AAPCS, &[], limits, narrow, None)?;
    assert!(!result.edges().iter().any(|e| e.target == at(ARM, 0x1_0000)), "{:?}", result.edges());
    assert!(result.edges().iter().any(|e| e.target == at(ARM, 0x4000)), "{:?}", result.edges());
    Ok(())
}

#[test]
fn witnessed_static_entry_stays_external_when_another_site_links_it_locally() -> Result<(), String> {
    let entry = at(THUMB, ARM_BASE);
    let local_site = at(THUMB, ARM_BASE + 2);
    let target = at(THUMB, ARM_BASE + 0x10);
    let mut observed = ObservedTargets::default();
    observed.insert(entry, target, ObservedTargetKind::ExternalEntry);
    let result = discover_with_observed(&[entry], &AAPCS, &[], Limits::default(), |address| {
        let word: u16 = match address.pc - ARM_BASE {
            0 => 0xd006, // beq target
            2 => 0xe005, // b target
            0x10 => 0x4770, // bx lr
            _ => return Ok(None),
        };
        Gba.lift(Window { address, bytes: &word.to_le_bytes() }).map(Some)
    }, None, &observed)?;
    assert!(result.bodies.contains_key(&target));
    assert!(exit_at(&result, entry, target, |term| matches!(term, Term::IndirectJump { .. })));
    assert!(!exit_at(&result, entry, local_site, |term| matches!(term, Term::IndirectJump { .. })));
    assert!(result.edges().iter().any(|e| e.source == entry && e.target == target
        && e.evidence == EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry)
        && e.analysis_site.is_some()));
    Ok(())
}

#[test]
fn computed_link_leaf_dispatches_into_its_caller_without_decoding_inline_data() -> Result<(), String> {
    use ir_analysis::discover::discover_scoped;
    const ROM: &[u8] = include_bytes!("fixtures/two-build/C.gba");
    let entry = at(THUMB, ARM_BASE + 0x848);
    let leaf = at(THUMB, ARM_BASE + 0x8d8);
    let call = at(THUMB, ARM_BASE + 0x850);
    let table = 0x854..0x85c;
    let discover = |roots: &[Address], rom: &[u8], readonly: &[(u64, &[u8])]| {
        let limits = Limits { max_functions: roots.len(), ..Limits::default() };
        let mut decoded = BTreeSet::new();
        discover_scoped(roots, &AAPCS, readonly, limits, |scope, address| {
            assert!(decoded.insert((scope, address)), "repeated decode at {address:?} in {scope:?}");
            let offset = (address.pc - ARM_BASE) as usize;
            let last = if scope == entry {
                if table.contains(&offset) { return Err("attempted to decode the switch table".into()); }
                if !(0x848..0x8a8).contains(&offset) { return Ok(None); }
                if offset < table.start { table.start } else { 0x8a8 }
            } else if scope == leaf && (0x8d8..0x8ea).contains(&offset) {
                0x8ea
            } else {
                return Ok(None);
            };
            Gba.lift(Window { address, bytes: &rom[offset..last] }).map(Some)
        }, None, ir_analysis::discover::Tails::REFUSED)
    };
    let found = discover(&[entry], ROM, &[(ARM_BASE, ROM)])?;
    let targets = [0x85c, 0x868, 0x872, 0x87a, 0x882, 0x88a, 0x894, 0x89e]
        .map(|offset| at(THUMB, ARM_BASE + offset));
    let jump = |d: &Discovery| d.indirect_jumps(entry).iter().position(|j| j.source == Some(call)).ok_or("missing contextual switch");
    let closed = &found.indirect_jumps(entry)[jump(&found)?];
    assert_eq!(closed.exhaustive_targets, Some(BTreeSet::from(targets)));
    assert_eq!(closed.residual, None);
    for roots in [[entry, leaf], [leaf, entry]] {
        let found = discover(&roots, ROM, &[(ARM_BASE, ROM)])?;
        assert!(found.bodies.contains_key(&leaf));
        assert_eq!(found.indirect_jumps(entry)[jump(&found)?].exhaustive_targets, closed.exhaustive_targets);
    }
    assert!(!found.graph.diagnostics.iter().any(|d| matches!(&d.kind, DiagnosticKind::DecodeFailed(_))));
    let body = found.bodies[&entry].function();
    assert!(!body.blocks.iter().any(|b| matches!(b.term, Term::Call { .. })));
    for (offset, allowed) in [(0x8d8, true), (0x8e0, false), (0x8e6, false)] {
        assert!(body.blocks.iter().enumerate().any(|(b, block)| block.insts.iter().enumerate().any(|(i, inst)| {
            (if allowed { matches!(inst.op, Op::WriteMem(_)) } else { matches!(inst.op, Op::ReadMem(_)) })
                && source(&found, entry, Site::Inst(BlockId(b as u32), i)) == Some(at(THUMB, ARM_BASE + offset))
        })), "removed a leaf memory event at {offset:#x}");
    }

    // Missing immutable cells never authorize closure, even when the leaf shape is known.
    let partial = discover(&[entry], ROM, &[(ARM_BASE + table.start as u64, &ROM[table.start..table.start + 4])])?;
    let open = &partial.indirect_jumps(entry)[jump(&partial)?];
    assert_eq!(open.exhaustive_targets, None);
    assert!(open.residual.is_some());

    // Same computed transfer, but replacing the pop with a nop leaves SP changed.
    let mut unbalanced = ROM.to_vec();
    unbalanced[0x8e6..0x8e8].copy_from_slice(&0x46c0u16.to_le_bytes());
    let unbalanced = discover(&[entry], &unbalanced, &[(ARM_BASE, &unbalanced)])?;
    assert!(unbalanced.bodies[&entry].function().blocks.iter().any(|b| matches!(b.term, Term::Call { .. })));
    assert!(jump(&unbalanced).is_err());
    Ok(())
}

/// The same caller and leaf, but the project declares a body for the leaf:
/// whatever analyzes the leaf analyzes the declared body, so its bytes are
/// never expanded into the caller and the call stays a call.
#[test]
fn a_declared_leaf_is_never_expanded_into_its_caller() -> Result<(), String> {
    use ir_analysis::project::Project;
    const ROM: &[u8] = include_bytes!("fixtures/two-build/C.gba");
    let entry = at(THUMB, ARM_BASE + 0x848);
    let leaf = at(THUMB, ARM_BASE + 0x8d8);
    let scratch = std::env::temp_dir().join(format!("ir-declared-leaf-{}", std::process::id()));
    std::fs::create_dir_all(scratch.join("facts")).map_err(|e| e.to_string())?;
    let manifest = serde_json::json!({"version": 1, "sha1": "ab".repeat(20), "isa": "gba", "abi": "aapcs",
        "contracts": ["declared-callee-contracts"]});
    let contract = serde_json::json!({"address": [THUMB.0, leaf.pc], "evidence": "test", "reads": [], "writes": [],
        "memory_reads": "none", "memory_writes": "none"});
    let written = std::fs::write(scratch.join("manifest.json"), manifest.to_string())
        .and_then(|()| std::fs::write(scratch.join("facts/contracts.jsonl"), contract.to_string()));
    let project = written.map_err(|e| e.to_string()).and_then(|()| Project::load(&scratch));
    let _ = std::fs::remove_dir_all(&scratch);
    let project = project?;
    let found = project.discover_scoped(&[entry], &AAPCS, &[(ARM_BASE, ROM)], Limits { max_functions: 1, ..Limits::default() },
        |scope, address| {
            let offset = (address.pc - ARM_BASE) as usize;
            let last = if scope == entry && (0x848..0x854).contains(&offset) { 0x854 }
                else if scope == entry && (0x85c..0x8a8).contains(&offset) { 0x8a8 }
                else if scope == leaf && (0x8d8..0x8ea).contains(&offset) { 0x8ea }
                else { return Ok(None) };
            Gba.lift(Window { address, bytes: &ROM[offset..last] }).map(Some)
        }, None, ir_analysis::discover::Tails::REFUSED)?;
    let body = found.bodies[&entry].function();
    assert!(body.blocks.iter().any(|b| matches!(b.term, Term::Call { .. })), "the call to the declared leaf stays a call");
    assert!(!body.blocks.iter().enumerate().any(|(b, block)| block.insts.iter().enumerate().any(|(i, _)| {
        source(&found, entry, Site::Inst(BlockId(b as u32), i)).is_some_and(|at| (0x8d8..0x8ea).contains(&(at.pc - ARM_BASE)))
    })), "no instruction of the declared leaf is in its caller");
    Ok(())
}
