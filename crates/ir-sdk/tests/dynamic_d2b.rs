//! Synthetic SysV code only. Neither the producer nor its output runs on the host.

#[path = "verify_support/leaf.rs"]
#[allow(
    dead_code,
    reason = "only the in-memory ELF builder and leaf spec are needed"
)]
mod fixture;

use fixture::{TEXT_BASE, build_elf, leaf_interface};
use ir_core::{
    ast::{Bits, ContextId, Width},
    provenance::{Address, Site},
};
use ir_sdk::{
    ByteLen, Elf64, FrozenCode, GuestSpan, Program, Register, X86Reg,
    emit::{EmittedLeaf, EmitterOutcome},
    frozen::{
        BindingError, Byte, ExactLimits, FramePreservation, Incomplete, IncompleteInitialization,
        MaterializedTransfer, PreservationBuilder, PreservationEvidence, PreservationOutcome,
        PreservationReport, Region, RegionKind, SnapshotLiftPolicy, SnapshotOriginView,
        TemporalExclusion, TransferError, Verdict, WordInit, materialize,
    },
};

type Test = Result<(), Box<dyn std::error::Error>>;
const BASE: u64 = 0x500000;
const DATA: u64 = 0x600000;
const STACK: u64 = 0x7ff8;
const STORE: [u8; 4] = [0xc6, 0x07, 0x55, 0xc3]; // mov byte [rdi], 0x55; ret
const ADD: [u8; 4] = [0x8d, 0x47, 7, 0xc3]; // lea eax, [rdi + 7]; ret

fn word(value: u64) -> Bits {
    Bits::from_u64(Width::B64, value)
}

fn check(
    code: &FrozenCode<Elf64>,
    pointer: WordInit,
) -> Result<PreservationBuilder<'_>, Box<dyn std::error::Error>> {
    Ok(code
        .entry_function()?
        .preservation()
        .assume_coherent_fetch()
        .register(X86Reg::RSP, WordInit::Fixed(word(STACK)))?
        .register(X86Reg::RDI, pointer)?)
}

fn ram(base: u64, len: usize) -> Result<Region, String> {
    Region::absolute(base, vec![Byte::ANY; len], RegionKind::Ram)
}

fn assert_preserved(evidence: &PreservationEvidence) {
    assert_eq!(evidence.outcome(), PreservationOutcome::Preserved);
    assert!(matches!(
        evidence.report(),
        PreservationReport::Checked {
            frame: FramePreservation::Proved,
            temporal: TemporalExclusion::Proved,
        }
    ));
    assert!(evidence.replay().is_err());
}

fn assert_u8_violation(evidence: &PreservationEvidence, pc: u64, address: u64, value: u8) -> Test {
    assert!(
        matches!(evidence.outcome(), PreservationOutcome::Violated(_)),
        "{:?}",
        evidence.report()
    );
    let bad = evidence.replay()?;
    let store = &bad.effect;
    assert!(matches!(store.at.site, Site::Inst(_, _)));
    assert!(store.at.step > 0);
    assert_eq!(
        store.at.pc,
        Some(Address {
            pc,
            ..evidence.entry()
        })
    );
    assert_eq!(store.address, address);
    assert_eq!(store.physical().start(), address);
    assert_eq!(store.footprint().access().width, Width::B8);
    assert_eq!(store.value(), &Bits::from_u64(Width::B8, u64::from(value)));
    assert_eq!(bad.overlap, std::slice::from_ref(&(address..=address)));
    assert!(matches!(
        EmittedLeaf::from_preserved(evidence),
        Err(BindingError::NotPreserved)
    ));
    Ok(())
}

#[test]
fn disjoint_symbolic_buffer_preserves_the_writable_window_only_under_publication() -> Test {
    let code = FrozenCode::<Elf64>::from_bytes(BASE, STORE)?;
    let evidence = check(&code, WordInit::range(word(DATA), word(DATA + 7))?)?
        .mapping(DATA, ram(DATA, 8)?)?
        .run()?;
    assert_preserved(&evidence);
    assert_eq!(evidence.premise().digest(), code.key());
    assert_eq!(evidence.premise().base(), BASE);
    assert_eq!(evidence.premise().len(), STORE.len());
    assert!(evidence.fetch().permissions().writable);
    assert!(!evidence.fetch().permissions().immutable);
    assert!(evidence.origin().is_detached());
    Ok(())
}

#[test]
fn interior_byte_replays_the_overwriting_instruction_not_the_previous_store() -> Test {
    // mov byte [rsi], 0xaa; mov byte [rdi], 0x55; ret
    let code = FrozenCode::<Elf64>::from_bytes(BASE, [0xc6, 6, 0xaa, 0xc6, 7, 0x55, 0xc3])?;
    let target = BASE + 1;
    let evidence = check(&code, WordInit::Fixed(word(target)))?
        .register(X86Reg::RSI, WordInit::Fixed(word(DATA)))?
        .mapping(DATA, ram(DATA, 1)?)?
        .run()?;
    assert!(matches!(evidence.report(), PreservationReport::Checked {
        frame: FramePreservation::Changed { address }, ..
    } if *address == target));
    assert_u8_violation(&evidence, BASE + 3, target, 0x55)
}

#[test]
fn wrapping_effective_address_commits_at_zero_but_a_faulting_straddle_does_not() -> Test {
    // x86 address arithmetic is modular. The resulting single byte at zero
    // is a complete store, unlike an access that would itself cross the end.
    let code = FrozenCode::<Elf64>::from_bytes(0, [0xc6, 0x47, 1, 0x55, 0xc3])?;
    let evidence = check(&code, WordInit::Fixed(word(u64::MAX)))?.run()?;
    assert_u8_violation(&evidence, 0, 0, 0x55)?;
    let word_store = FrozenCode::<Elf64>::from_bytes(0, [0x66, 0xc7, 7, 0x44, 0x33, 0xc3])?;
    let incomplete = check(&word_store, WordInit::Fixed(word(u64::MAX)))?
        .mapping(u64::MAX, ram(u64::MAX, 1)?)?
        .run()?;
    assert!(matches!(
        incomplete.outcome(),
        PreservationOutcome::Unknown(_)
    ));
    assert!(incomplete.replay().is_err());
    Ok(())
}

#[test]
fn writable_alias_is_shared_but_conflicting_or_unmodeled_mappings_are_refused() -> Test {
    // mov dword [rdi], 0x44332211; ret. Only the last lane hits the code.
    let code = FrozenCode::<Elf64>::from_bytes(BASE, [0xc7, 7, 0x11, 0x22, 0x33, 0x44, 0xc3])?;
    let start = BASE - 3;
    let query = || check(&code, WordInit::Fixed(word(start)));
    let evidence = query()?.mapping(start, ram(start, 4)?)?.run()?;
    let bad = evidence.replay()?;
    assert_eq!(bad.effect.at.pc, Some(evidence.entry()));
    assert_eq!(bad.effect.address, start);
    assert_eq!(bad.effect.value(), &Bits::from_u64(Width::B32, 0x44332211));
    assert_eq!(bad.overlap, std::slice::from_ref(&(BASE..=BASE)));
    assert!(matches!(
        query()?.mapping(DATA, ram(BASE, 1)?),
        Err(BindingError::AmbiguousAlias)
    ));
    let readonly = Region::absolute(BASE, vec![Byte::ANY], RegionKind::ReadOnly)?;
    assert!(matches!(
        query()?.mapping(BASE, readonly),
        Err(BindingError::AmbiguousAlias)
    ));
    Ok(())
}

#[test]
fn write_and_restore_proves_the_frame_but_replays_the_first_not() -> Test {
    // Both NOTs operate on the first instruction's ModRM byte, via the same
    // data alias. The second reads the first result and restores the original.
    let code = FrozenCode::<Elf64>::from_bytes(BASE, [0xf6, 0x17, 0xf6, 0x17, 0xc3])?;
    let evidence = check(&code, WordInit::Fixed(word(BASE + 1)))?
        .mapping(BASE, ram(BASE, code.bytes().len())?)?
        .run()?;
    let PreservationReport::Checked {
        frame: FramePreservation::Proved,
        temporal: TemporalExclusion::Violated(witness),
    } = evidence.report()
    else {
        panic!(
            "expected a true final frame and a violated prefix: {:?}",
            evidence.report()
        );
    };
    assert_eq!(witness.inputs.memory[0], code.bytes());
    assert_u8_violation(&evidence, BASE, BASE + 1, !0x17)
}

#[test]
fn missing_publication_device_effect_and_incomplete_memory_access_fail_closed() -> Test {
    let code = FrozenCode::<Elf64>::from_bytes(BASE, STORE)?;
    assert!(matches!(
        code.entry_function()?.preservation().run(),
        Err(BindingError::MissingPublication)
    ));
    let query = || check(&code, WordInit::Fixed(word(DATA)));
    let device = Region::absolute(DATA, vec![Byte::fixed(0)], RegionKind::MmioWrite)?;
    assert!(matches!(
        query()?.mapping(DATA, device),
        Err(BindingError::PartialEffect)
    ));
    let unmapped = query()?.run()?;
    assert!(matches!(
        unmapped.report(),
        PreservationReport::Checked {
            temporal: TemporalExclusion::Unknown(Incomplete::Execution),
            ..
        }
    ));
    assert!(unmapped.replay().is_err());
    Ok(())
}

#[test]
fn unknown_callee_is_not_a_proof_and_does_not_hide_an_earlier_overlap() -> Test {
    // call outside the snapshot; ret. The resume PC and push slot are mapped.
    let call = [0xe8, 0x20, 0, 0, 0, 0xc3];
    let run = |bytes| -> Result<_, Box<dyn std::error::Error>> {
        let code = FrozenCode::<Elf64>::from_bytes(BASE, bytes)?;
        Ok(check(&code, WordInit::Fixed(word(BASE + 1)))?
            .mapping(STACK - 8, ram(STACK - 8, 8)?)?
            .run()?)
    };
    let open = run(call.to_vec())?;
    assert!(
        matches!(
            open.report(),
            PreservationReport::Checked {
                temporal: TemporalExclusion::Unknown(Incomplete::UnknownCallee),
                ..
            }
        ),
        "{:?}",
        open.report()
    );
    assert!(matches!(open.outcome(), PreservationOutcome::Unknown(_)));
    let overlap = run([&STORE[..3], &call].concat())?;
    assert_u8_violation(&overlap, BASE, BASE + 1, 0x55)
}

#[test]
fn byte_and_control_budgets_are_unknown_and_certification_is_refused() -> Test {
    let code = FrozenCode::<Elf64>::from_bytes(BASE, ADD)?;
    let entry = code.entry_function()?;
    let query = || entry.preservation().assume_coherent_fetch();
    for limits in [
        ExactLimits {
            max_bytes: ADD.len(),
            ..Default::default()
        },
        ExactLimits {
            max_blocks: 0,
            ..Default::default()
        },
        ExactLimits {
            max_states: 0,
            ..Default::default()
        },
    ] {
        let evidence = query().limits(limits).run()?;
        assert!(matches!(
            evidence.report(),
            PreservationReport::Checked {
                temporal: TemporalExclusion::Unknown(Incomplete::Budget(_)),
                ..
            }
        ));
        assert!(matches!(
            evidence.outcome(),
            PreservationOutcome::Unknown(_)
        ));
    }
    let drat = query()
        .limits(ExactLimits {
            drat: true,
            ..Default::default()
        })
        .run()?;
    assert!(matches!(drat.outcome(), PreservationOutcome::Refused(_)));
    Ok(())
}

// Four-byte fixed-key XOR, followed by an actual indirect tail transfer.
const XOR: [u8; 11] = [
    0x8b, 6, // mov eax,[rsi]
    0x35, 0xa5, 0xa5, 0xa5, 0xa5, // xor eax,0xa5a5a5a5
    0x89, 7, // mov [rdi],eax
    0xff, 0xe7, // jmp rdi
];

fn transfer(
    loader: &[u8],
    cipher: [u8; 4],
    state: &[u8],
    steps: usize,
) -> Result<MaterializedTransfer, TransferError> {
    let program = Program::<Elf64>::from_elf_bytes(build_elf(&[(TEXT_BASE, "loader", loader)]))?;
    let mut producer = materialize(&program, program.function_by_name("loader")?)?
        .output_span(GuestSpan::new(BASE, ByteLen::new(cipher.len())))
        .reg_u64(X86Reg::RDI, BASE)?
        .buffer_bytes(X86Reg::RSI, cipher)?
        .max_steps(steps)?;
    if !state.is_empty() {
        producer = producer.buffer_bytes(X86Reg::RDX, state)?;
    }
    producer.run_to_transfer()
}

fn verify_loader(exit: MaterializedTransfer, loader_len: usize) -> Test {
    let f = exit.entry();
    assert_eq!(exit.site().pc, TEXT_BASE + loader_len as u64 - 2);
    assert_eq!(f.pc(), BASE);
    assert_eq!(f.code().bytes(), ADD);
    let expected = FrozenCode::<Elf64>::from_bytes(BASE, ADD)?;
    let evidence = exit
        .bind(expected.snapshot(), expected.entry_function()?.address())?
        .assume_coherent_fetch()
        .run()?;
    assert_preserved(&evidence);
    assert_eq!(
        evidence.registers()[&X86Reg::RDI.id()],
        WordInit::Fixed(word(BASE))
    );
    assert_eq!(evidence.entry(), f.address());
    assert_eq!(evidence.origin(), f.code().origin());
    assert!(
        matches!(evidence.origin().view(), SnapshotOriginView::SandboxEvaluated {
        output_key, producer_entry, stop_reason: "transfer", ..
    } if output_key == expected.key() && producer_entry.1 == TEXT_BASE)
    );
    let (spec, _) = leaf_interface();
    let result = EmittedLeaf::from_preserved(&evidence)?.exact(&spec)?;
    assert!(matches!(
        result.outcome(),
        EmitterOutcome::Conditional { .. }
    ));
    assert_eq!(result.premise(), evidence.premise());
    assert_eq!(result.origin(), evidence.origin());
    Ok(())
}

#[test]
fn xor_loader_materializes_transfers_preserves_and_verifies() -> Test {
    verify_loader(transfer(&XOR, ADD.map(|b| b ^ 0xa5), &[], 512)?, XOR.len())
}

#[test]
fn chacha20_loader_materializes_transfers_preserves_and_verifies() -> Test {
    // RFC 8439 §2.3.2. The guest computes all ten double rounds on the
    // standard test state, then feeds forward only the one output word used.
    let state: Vec<_> = [
        0x61707865u32,
        0x3320646e,
        0x79622d32,
        0x6b206574,
        0x03020100,
        0x07060504,
        0x0b0a0908,
        0x0f0e0d0c,
        0x13121110,
        0x17161514,
        0x1b1a1918,
        0x1f1e1d1c,
        1,
        0x09000000,
        0x4a000000,
        0,
    ]
    .into_iter()
    .flat_map(u32::to_le_bytes)
    .collect();
    let mut loader = vec![0x41, 0xbb, 10, 0, 0, 0]; // mov r11d,10
    let top = loader.len();
    for [a, b, c, d] in [
        [0, 4, 8, 12],
        [1, 5, 9, 13],
        [2, 6, 10, 14],
        [3, 7, 11, 15],
        [0, 5, 10, 15],
        [1, 6, 11, 12],
        [2, 7, 8, 13],
        [3, 4, 9, 14],
    ] {
        // Load a,b,c,d into eax,ecx,r8d,r9d from the working block at RDX.
        loader.extend([
            0x8b,
            0x42,
            4 * a,
            0x8b,
            0x4a,
            4 * b,
            0x44,
            0x8b,
            0x42,
            4 * c,
            0x44,
            0x8b,
            0x4a,
            4 * d,
        ]);
        for (x, y) in [(16, 12), (8, 7)] {
            loader.extend([
                0x01, 0xc8, 0x41, 0x31, 0xc1, 0x41, 0xc1, 0xc1, x, // a+=b; d=rol(d^a,x)
                0x45, 0x01, 0xc8, 0x44, 0x31, 0xc1, 0xc1, 0xc1, y, // c+=d; b=rol(b^c,y)
            ]);
        }
        loader.extend([
            0x89,
            0x42,
            4 * a,
            0x89,
            0x4a,
            4 * b,
            0x44,
            0x89,
            0x42,
            4 * c,
            0x44,
            0x89,
            0x4a,
            4 * d,
        ]);
    }
    loader.extend([0x41, 0x83, 0xeb, 1, 0x0f, 0x85]); // sub r11d,1; jnz top
    loader.extend((top as i32 - loader.len() as i32 - 4).to_le_bytes());
    loader.extend([
        0x8b, 2, 0x05, 0x65, 0x78, 0x70, 0x61, // eax = working[0] + initial[0]
        0x33, 6, 0x89, 7, 0xff, 0xe7, // xor eax,[rsi]; mov [rdi],eax; jmp rdi
    ]);
    let cipher = (u32::from_le_bytes(ADD) ^ 0xe4e7f110).to_le_bytes();
    verify_loader(transfer(&loader, cipher, &state, 50_000)?, loader.len())
}

#[test]
fn transfer_rejects_replaced_bytes_relocation_context_policy_and_wrong_entry() -> Test {
    let exit = transfer(&XOR, ADD.map(|b| b ^ 0xa5), &[], 512)?;
    let entry = exit.entry().address();
    let code = exit.entry().code();
    let changed = FrozenCode::<Elf64>::from_bytes(BASE, [0x8d, 0x47, 8, 0xc3])?;
    let moved = FrozenCode::<Elf64>::from_bytes(BASE + 8, ADD)?;
    let policy =
        SnapshotLiftPolicy::default_for(code.placement().target()).with_default_mxcsr(true);
    let specialized = FrozenCode::<Elf64>::from_bytes_with_policy(BASE, ADD, policy)?;
    for (candidate, at, error) in [
        (&changed, entry, BindingError::BytesMismatch),
        (
            &moved,
            moved.entry_function()?.address(),
            BindingError::PlacementMismatch,
        ),
        (
            code,
            Address {
                context: ContextId(1),
                ..entry
            },
            BindingError::ContextMismatch,
        ),
        (&specialized, entry, BindingError::PolicyMismatch),
        (
            code,
            code.function(BASE + 3)?.address(),
            BindingError::EntryMismatch,
        ),
    ] {
        assert_eq!(exit.bind(candidate.snapshot(), at).err(), Some(error));
    }
    assert!(matches!(
        exit.bind(code.snapshot(), entry)?.run(),
        Err(BindingError::MissingPublication)
    ));
    Ok(())
}

#[test]
fn materialized_self_write_uses_the_real_exit_registers() -> Test {
    let exit = transfer(&XOR, STORE.map(|b| b ^ 0xa5), &[], 512)?;
    let f = exit.entry();
    let bound = || exit.bind(f.code().snapshot(), f.address());
    assert!(matches!(
        bound()?.register(X86Reg::RDI, WordInit::Fixed(word(DATA))),
        Err(BindingError::InvalidInput(_))
    ));
    let evidence = bound()?.assume_coherent_fetch().run()?;
    assert_u8_violation(&evidence, BASE, BASE, 0x55)
}

#[test]
fn interior_handoff_never_verifies_a_different_leaf_at_byte_zero() -> Test {
    let mut loader = XOR[..9].to_vec();
    loader.extend([0x48, 0x8d, 0x4f, 1, 0xff, 0xe1]); // lea rcx,[rdi+1]; jmp rcx
    let bytes = [0xcc, 0x31, 0xc0, 0xc3]; // int3; xor eax,eax; ret
    let exit = transfer(&loader, bytes.map(|b| b ^ 0xa5), &[], 512)?;
    let f = exit.entry();
    assert_eq!(f.pc(), BASE + 1);
    let code = f.code();
    assert!(matches!(
        exit.bind(code.snapshot(), code.placement().start_address()),
        Err(BindingError::EntryMismatch)
    ));
    let evidence = exit
        .bind(code.snapshot(), f.address())?
        .assume_coherent_fetch()
        .run()?;
    assert_preserved(&evidence);
    assert!(matches!(
        EmittedLeaf::from_preserved(&evidence),
        Err(BindingError::EntryMismatch)
    ));
    Ok(())
}

#[test]
fn invalidated_exit_flags_are_not_pinned_to_stale_sandbox_carriers() -> Test {
    let mut loader = XOR[..9].to_vec(); // XOR sets OF=0
    loader.extend([0xc1, 0xc0, 2, 0xff, 0xe7]); // rol eax,2 invalidates OF; jmp rdi
    let bytes = [0x71, 1, 0xcc, 0xc3]; // jno ret; int3; ret
    let exit = transfer(&loader, bytes.map(|b| b ^ 0xa5), &[], 512)?;
    let f = exit.entry();
    let evidence = exit
        .bind(f.code().snapshot(), f.address())?
        .assume_coherent_fetch()
        .run()?;
    assert_eq!(
        evidence.registers()[&X86Reg::OF.id()],
        WordInit::Full(Width::B1)
    );
    assert!(matches!(
        evidence.outcome(),
        PreservationOutcome::Unknown(_)
    ));
    Ok(())
}

#[test]
fn opaque_sp_and_a_corrupted_return_are_not_valid_handoffs() {
    let cipher = ADD.map(|b| b ^ 0xa5);
    let mut opaque = XOR[..9].to_vec();
    opaque.extend([0x48, 0x89, 0xdc, 0xff, 0xe7]); // mov rsp,rbx (opaque); jmp rdi
    assert!(matches!(
        transfer(&opaque, cipher, &[], 512),
        Err(TransferError::OpaqueStackPointer)
    ));
    let mut ret = XOR[..9].to_vec();
    ret.extend([0x57, 0xc3]); // push rdi; ret
    assert!(matches!(
        transfer(&ret, cipher, &[], 512),
        Err(TransferError::UnexpectedStop(Verdict::UnmodeledCall { .. }))
    ));
}

#[test]
fn native_call_hands_off_with_its_live_return_slot() -> Test {
    let mut loader = XOR[..9].to_vec();
    loader.extend([0x48, 0x83, 0xec, 8, 0xff, 0xd7]); // sub rsp,8; call rdi
    verify_loader(
        transfer(&loader, ADD.map(|b| b ^ 0xa5), &[], 512)?,
        loader.len(),
    )
}

#[test]
fn adjacent_output_requires_a_taken_edge_not_fallthrough_or_call_resume() -> Test {
    let output = TEXT_BASE + 0x400; // first byte after the fixture's executable segment
    let adjacent = |exit: &[u8]| -> Result<_, TransferError> {
        let mut loader = vec![0xc7, 7]; // mov dword [rdi], ADD
        loader.extend(ADD);
        loader.extend([0x31, 0xc0]); // xor eax,eax; ZF=1
        loader.extend(exit);
        let program = Program::<Elf64>::from_elf_bytes(build_elf(&[
            (TEXT_BASE, "helper", &[0xc3]),
            (output - loader.len() as u64, "loader", &loader),
        ]))?;
        materialize(&program, program.function_by_name("loader")?)?
            .output_span(GuestSpan::new(output, ByteLen::new(ADD.len())))
            .reg_u64(X86Reg::RDI, output)?
            .run_to_transfer()
    };
    for exit in [
        &[0x75, 0xfe][..],            // jne self (not taken)
        &[0x75, 0],                   // jne next: even equal destinations have distinct roles
        &[0xe8, 0, 0xfc, 0xff, 0xff], // call helper; resume at output
    ] {
        let result = adjacent(exit);
        assert!(
            matches!(
                result,
                Err(TransferError::UnexpectedStop(Verdict::UnmodeledCall { target, pc: Some(site) }))
                    if target.pc == output && site.pc == output - exit.len() as u64
            ),
            "{result:?}"
        );
    }
    let taken = adjacent(&[0x74, 0])?; // je next (taken)
    assert_eq!(taken.entry().pc(), output);
    assert_eq!(taken.entry().code().bytes(), ADD);
    Ok(())
}

#[test]
fn read_only_and_unmapped_return_slots_cannot_become_writable_ram() {
    // The target's first store would fault on .rodata. It must not be
    // replayed as a successful prefix leading to the second, overlapping store.
    let payload = [0xc6, 4, 0x24, 0x55, 0xc6, 7, 0x55, 0xc3];
    let with_slot = |sp: u32| -> Result<_, TransferError> {
        let mut loader = vec![0x48, 0xb8]; // movabs rax, payload
        loader.extend(payload);
        loader.extend([0x48, 0x89, 7, 0xbc]); // mov [rdi],rax; mov esp,sp
        loader.extend(sp.to_le_bytes());
        loader.extend([0xff, 0xe7]); // jmp rdi
        let mut elf = build_elf(&[(TEXT_BASE, "loader", &loader)]);
        elf[0x2008..0x2010].copy_from_slice(&TEXT_BASE.to_le_bytes()); // .rodata + 8
        let program = Program::<Elf64>::from_elf_bytes(elf)?;
        materialize(&program, program.function_by_name("loader")?)?
            .output_span(GuestSpan::new(BASE, ByteLen::new(payload.len())))
            .reg_u64(X86Reg::RDI, BASE)?
            .run_to_transfer()
    };
    assert!(matches!(
        with_slot(0x402008),
        Err(TransferError::ReadOnlyReturnSlot { address: 0x402008 })
    ));
    assert!(matches!(
        with_slot(0x600008),
        Err(TransferError::InvalidReturnSlot(
            IncompleteInitialization::Unmapped {
                addr: 0x600008,
                len: 8,
                ..
            }
        ))
    ));
}

#[test]
fn producer_return_unresolved_target_partial_output_and_step_limit_are_not_transfers() {
    let cipher = ADD.map(|b| b ^ 0xa5);
    let mut loader = XOR.to_vec();
    loader[10] = 0xe6; // jmp rsi, not the output
    assert!(matches!(
        transfer(&loader, cipher, &[], 512),
        Err(TransferError::UnexpectedStop(Verdict::UnmodeledCall { .. }))
    ));
    loader.truncate(9);
    loader.push(0xc3); // complete bytes, but RET is not a handoff
    assert!(matches!(
        transfer(&loader, cipher, &[], 512),
        Err(TransferError::UnexpectedStop(Verdict::Returned))
    ));
    let partial = [0xc6, 7, 0xc3, 0xff, 0xe7]; // write byte zero only; jmp rdi
    assert!(
        matches!(transfer(&partial, cipher, &[], 512), Err(TransferError::IncompleteOutput(
        IncompleteInitialization::UninitializedByte { first_uninitialized, .. }
    )) if first_uninitialized == BASE + 1)
    );
    assert!(matches!(
        transfer(&XOR, cipher, &[], 1),
        Err(TransferError::UnexpectedStop(Verdict::StepLimit { .. }))
    ));
}
