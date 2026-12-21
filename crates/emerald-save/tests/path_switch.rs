use std::collections::BTreeSet;

use arch_common::{Abi, Lifted, Lifter, Window};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::THUMB;
use arch_gba::Gba;
use arch_common::registers::mips::MIPS;
use arch_common::abi::O32;
use arch_mips::Vr4300;
use arch_common::registers::x86::LONG;
use arch_common::abi::SYSV;
use arch_x86::assume_canonical_memory_and_control_targets;
use ir_analysis::discover::{
    DiagnosticKind, Discovery, IndirectRequest, IndirectTargets, Limits, discover,
};
use ir_core::{
    ast::Term,
    provenance::{Address, Site},
    verify::verify,
};
use ir_sat::{
    path,
    resolve::{PathSatResolver, Resolution},
};

const DEFAULT: u64 = 0x40;
const CASES: [u64; 2] = [0x50, 0x60];
const TABLE: u64 = 0x100;

// All programs mask the selector to 0..3, branch away when its low bit is set,
// and load one of two immutable targets. There are deliberately no bytes for
// indices 1 and 3. A spilled selector is stored before the guard and reloaded
// after it; the guard says nothing about the reload under a generic host.
struct Switch<'a> {
    entry: Address,
    dispatch: u64,
    code: &'a [u8],
    epilogue: &'a [u8],
    table: [&'a [u8]; 2],
}

struct Observation {
    discovery: Discovery,
    decoded: BTreeSet<Address>,
    replies: Vec<Result<usize, Resolution>>,
}

impl Switch<'_> {
    fn at(&self, offset: u64) -> Address {
        Address {
            pc: self.entry.pc + offset,
            ..self.entry
        }
    }

    fn run(
        &self,
        abi: &Abi<'_>,
        lifter: &impl Lifter,
        resolver: &PathSatResolver<'_>,
        omit_case_two: bool,
    ) -> Result<Observation, String> {
        let rom = [
            (self.at(TABLE).pc, self.table[0]),
            (self.at(TABLE + 2 * self.table[0].len() as u64).pc, self.table[1]),
        ];
        let readonly = if omit_case_two { &rom[..1] } else { &rom };
        let dispatch = self.at(self.dispatch);
        let cases = CASES.map(|offset| self.at(offset));
        let mut replies = Vec::new();
        let mut hook = |request: IndirectRequest<'_>| {
            if request.source != dispatch {
                return Ok(IndirectTargets::default());
            }
            match resolver.resolve_with_status(request)? {
                Resolution::Complete(targets) => {
                    assert!(targets.iter().all(|target| cases.contains(target)));
                    replies.push(Ok(targets.len()));
                    Ok(IndirectTargets {
                        targets,
                        exhaustive: true,
                        stopped: None,
                    })
                }
                reason @ (Resolution::Unsupported
                | Resolution::BudgetExhausted
                | Resolution::TargetLimit) => {
                    replies.push(Err(reason));
                    Ok(IndirectTargets::default())
                }
            }
        };
        let mut decoded = BTreeSet::new();
        let mut decode = |address: Address| -> Result<Option<Lifted>, String> {
            assert_eq!(address.context, self.entry.context);
            assert!(address.pc < self.at(TABLE).pc, "attempted to execute table data");
            let offset = address
                .pc
                .checked_sub(self.entry.pc)
                .ok_or("target precedes code")?;
            let bytes = [DEFAULT, CASES[0], CASES[1]]
                .into_iter()
                .find_map(|start| {
                    let offset = usize::try_from(offset.checked_sub(start)?).ok()?;
                    self.epilogue.get(offset..).filter(|bytes| !bytes.is_empty())
                })
                .or_else(|| {
                    self.code.get(offset as usize..).filter(|bytes| !bytes.is_empty())
                });
            let bytes = bytes.ok_or_else(|| format!("unexpected target {address:?}"))?;
            assert!(decoded.insert(address), "repeated decode at {address:?}");
            lifter.lift(Window { address, bytes }).map(Some)
        };
        let discovery = discover(
            &[self.entry],
            abi,
            readonly,
            Limits::default(),
            &mut decode,
            Some(&mut hook),
        )?;
        assert_eq!(discovery.bodies.len(), 1);
        verify(discovery.bodies[&self.entry].function())?;
        Ok(Observation {
            discovery,
            decoded,
            replies,
        })
    }

    /// Every target decoded and no residual: by a SAT-proved projection, or
    /// without `sat`, by the value analysis alone (no request made).
    fn assert_complete(&self, result: &Observation, sat: bool) {
        for target in [DEFAULT, CASES[0], CASES[1]] {
            assert!(
                result.decoded.contains(&self.at(target)),
                "missing target {target:#x}; SAT replies: {:?}; diagnostics: {:#?}",
                result.replies,
                result.discovery.graph.diagnostics
            );
        }
        if sat {
            assert!(
                result.replies.contains(&Ok(CASES.len())),
                "SAT did not prove a complete projection: {:?}", result.replies,
            );
        } else {
            assert!(result.replies.is_empty(), "the value analysis left a request: {:?}", result.replies);
        }
        let source = self.at(self.dispatch);
        assert!(!self.has_residual(result), "{:#?}", result.discovery.graph.diagnostics);
        assert!(
            result.discovery.bodies[&self.entry].provenance()
                .values()
                .any(|bundle| bundle.iter().any(|item| item.address == source))
        );
    }

    fn assert_unknown(&self, result: &Observation, reasons: &[Resolution]) {
        assert!(self.has_residual(result), "{:#?}", result.discovery.graph.diagnostics);
        assert!(!result.replies.is_empty(), "the resolver was not invoked");
        assert!(
            result
                .replies
                .iter()
                .all(|reply| reply.as_ref().is_err_and(|reason| reasons.contains(reason))),
            "{:?}",
            result.replies
        );
    }

    fn has_residual(&self, result: &Observation) -> bool {
        let source = self.at(self.dispatch);
        let discovery = &result.discovery;
        let term = discovery.bodies[&self.entry].provenance().iter().any(|(&site, bundle)| {
            let Site::Term(block) = site else {
                return false;
            };
            bundle.iter().any(|item| item.address == source)
                && matches!(
                    discovery.bodies[&self.entry].function().blocks[block.0 as usize].term,
                    Term::IndirectJump { .. }
                )
        });
        let diagnostic = discovery.graph.diagnostics.iter().any(|entry| {
            entry.source == source && entry.kind == DiagnosticKind::ResidualIndirect
        });
        assert_eq!(term, diagnostic, "dispatch diagnostics and IR disagree");
        term
    }
}

#[derive(Clone, Copy)]
enum X86Prefix {
    Plain,
    Spill,
    Loop,
}

fn x86_switch(prefix: X86Prefix) -> Result<(), String> {
    const ENTRY: Address = Address {
        context: LONG,
        pc: 0x1000,
    };
    let (begin, spill, reload, epilogue): (_, _, _, &[u8]) = match prefix {
        X86Prefix::Plain => ([0x90; 4], [0x90; 4], [0x90; 4], &[0xc3]),
        X86Prefix::Spill => (
            [0x48, 0x83, 0xec, 0x08], // sub rsp,8
            [0x48, 0x89, 0x3c, 0x24], // mov [rsp],rdi
            [0x48, 0x8b, 0x3c, 0x24], // mov rdi,[rsp]
            &[0x48, 0x8d, 0x64, 0x24, 0x08, 0xc3], // lea rsp,[rsp+8]; ret
        ),
        X86Prefix::Loop => (
            [0x85, 0xf6, 0x75, 0xf9], // test esi,esi; jne entry
            [0x90; 4], [0x90; 4], &[0xc3],
        ),
    };
    let code = [
        &[0x83, 0xe7, 0x03][..], // and edi,3
        &begin,
        &spill,
        &[0xf7, 0xc7, 0x01, 0x00, 0x00, 0x00], // test edi,1
        &[0x75, 0x2d], // jne default
        &reload,
        &[0x48, 0x8b, 0x04, 0xfd, 0x00, 0x11, 0x00, 0x00], // mov rax,[rdi*8+0x1100]
        &[0xff, 0xe0], // jmp rax
    ].concat();
    let table = CASES.map(|offset| (ENTRY.pc + offset).to_le_bytes());
    let fixture = Switch {
        entry: ENTRY, dispatch: 0x1f, code: &code, epilogue,
        table: [&table[0], &table[1]],
    };
    let lifter = assume_canonical_memory_and_control_targets();
    let generic = PathSatResolver::default();
    match prefix {
        X86Prefix::Plain => {
            fixture.assert_complete(&fixture.run(&SYSV, &lifter, &generic, false)?, true);
            let depth = PathSatResolver::new(path::Limits {
                max_blocks: 1,
                ..path::Limits::default()
            });
            fixture.assert_unknown(
                &fixture.run(&SYSV, &lifter, &depth, false)?,
                &[Resolution::BudgetExhausted],
            );
        }
        X86Prefix::Spill => {
            assert_spill(&fixture, &SYSV, &lifter)?;
            let plain_stack = generic.with_plain_stack(SYSV);
            let missing = fixture.run(&SYSV, &lifter, &plain_stack, true)?;
            fixture.assert_unknown(&missing, &[Resolution::Unsupported]);
            assert!(!missing.decoded.contains(&fixture.at(CASES[1])));
        }
        X86Prefix::Loop => fixture.assert_unknown(
            &fixture.run(&SYSV, &lifter, &generic, false)?,
            &[Resolution::Unsupported],
        ),
    }
    Ok(())
}

fn assert_spill(fixture: &Switch<'_>, abi: &Abi<'_>, lifter: &impl Lifter) -> Result<(), String> {
    let generic = PathSatResolver::default();
    let unknown = fixture.run(abi, lifter, &generic, false)?;
    fixture.assert_unknown(
        &unknown,
        &[Resolution::Unsupported, Resolution::BudgetExhausted],
    );
    for case in CASES {
        assert!(!unknown.decoded.contains(&fixture.at(case)));
    }
    let plain_stack = generic.with_plain_stack(*abi);
    fixture.assert_complete(&fixture.run(abi, lifter, &plain_stack, false)?, true);
    Ok(())
}

#[test]
fn x86_guards_and_spills() -> Result<(), String> {
    for prefix in [X86Prefix::Plain, X86Prefix::Spill, X86Prefix::Loop] {
        x86_switch(prefix)?;
    }
    Ok(())
}

#[test]
fn thumb_guards_and_spills() -> Result<(), String> {
    const ENTRY: Address = Address {
        context: THUMB,
        pc: 0x0800_0000,
    };
    let table = CASES.map(|offset| ((ENTRY.pc + offset) as u32 | 1).to_le_bytes());
    let generic = PathSatResolver::default();
    for spilled in [false, true] {
        let (sub, store, load, epilogue) = if spilled {
            // sub sp,#8; str/ldr r0,[sp]; add sp,#8; bx lr
            (0xb082, 0x9000, 0x9800, [0xb002, 0x4770])
        } else {
            // mov r8,r8 (nop); bx lr
            (0x46c0, 0x46c0, 0x46c0, [0x4770, 0x46c0])
        };
        let code = [
            0x2103u16, // movs r1,#3
            0x4008,    // ands r0,r1
            sub, store,
            0x2101,    // movs r1,#1
            0x4208,    // tst r0,r1
            0xd118,    // bne default
            load,
            0x0080,    // lsls r0,r0,#2
            0xa13b,    // adr r1,table
            0x5809,    // ldr r1,[r1,r0]
            0x4708,    // bx r1
        ]
        .into_iter()
        .flat_map(u16::to_le_bytes)
        .collect::<Vec<_>>();
        let epilogue = epilogue
            .into_iter()
            .flat_map(u16::to_le_bytes)
            .collect::<Vec<_>>();
        let fixture = Switch {
            entry: ENTRY,
            dispatch: 0x16,
            code: &code,
            epilogue: &epilogue,
            table: [&table[0], &table[1]],
        };
        if spilled {
            assert_spill(&fixture, &AAPCS, &Gba)?;
        } else {
            fixture.assert_complete(&fixture.run(&AAPCS, &Gba, &generic, false)?, true);
        }
    }
    Ok(())
}

#[test]
fn mips_guards_and_spills() -> Result<(), String> {
    const ENTRY: Address = Address {
        context: MIPS,
        pc: 0xffff_ffff_8000_3000,
    };
    let table = CASES.map(|offset| ((ENTRY.pc + offset) as u32).to_be_bytes());
    let generic = PathSatResolver::default();
    for spilled in [false, true] {
        let (sub, store, load, restore) = if spilled {
            // addiu sp,-24; sw/lw a0,16(sp); addiu sp,24
            (0x27bd_ffe8, 0xafa4_0010, 0x8fa4_0010, 0x27bd_0018)
        } else {
            (0, 0, 0, 0)
        };
        let code = [
            0x3084_0003u32, // andi a0,a0,3
            sub, store,
            0x3088_0001, // andi t0,a0,1
            0x1500_000b, // bne t0,zero,default
            0, // branch delay slot
            load,
            0x0004_40b8, // dsll t0,a0,2
            0x3c09_8000, // lui t1,0x8000
            0x0109_402d, // daddu t0,t0,t1
            0x8d19_3100, // lw t9,0x3100(t0)
            0x0320_0008, // jr t9
            0, // jump delay slot
        ]
        .into_iter()
        .flat_map(u32::to_be_bytes)
        .collect::<Vec<_>>();
        let epilogue = [0x03e0_0008, restore] // jr ra; restore in the slot
            .into_iter().flat_map(u32::to_be_bytes).collect::<Vec<_>>();
        let fixture = Switch {
            entry: ENTRY,
            dispatch: 0x2c,
            code: &code,
            epilogue: &epilogue,
            table: [&table[0], &table[1]],
        };
        if spilled {
            assert_spill(&fixture, &O32, &Vr4300)?;
        } else {
            // The guard's tested low bit reaches the unspilled index on the
            // fall-through edge: the table is exhaustive without SAT.
            fixture.assert_complete(&fixture.run(&O32, &Vr4300, &generic, false)?, false);
        }
    }
    Ok(())
}
