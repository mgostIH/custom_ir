use arch_common::registers::mips::{MIPS, MIPS_FR1};
use arch_common::abi::O32;
use arch_mips::Vr4300;
use ir_core::{
    ast::{Bits, Endian, RegId, Width},
    provenance::Address,
    text::parse,
};
use ir_sat::{
    receipt::{
        self, Answer, ByteSpan, ExactMethod, InitialState, MachineKind, OriginalBodies, Probe,
        Program, ReplayClaim, Request, Witness,
    },
    spec::{BinaryExit, Byte, Contract, MemoryWord, Output, Region, RegionKind, WordInit},
};
use std::{
    error::Error,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;
const SP: u64 = 0xffff_ffff_803f_f000;
const STOP: u64 = 0xffff_ffff_8024_7000;
const KIND: MachineKind = MachineKind::MipsO32N64;
fn at(pc: u64) -> Address {
    Address { pc, context: MIPS }
}
fn word(x: u64) -> Bits {
    Bits::from_u64(Width::B64, x)
}
fn ram(base: u64, n: usize) -> Region {
    Region::absolute(base, vec![Byte::ANY; n], RegionKind::Ram).expect("valid region")
}
fn cell(address: u64, width: Width) -> Output {
    Output::Memory(MemoryWord::absolute(address, width, Endian::Big).expect("valid word"))
}
fn contract(regs: &[(u16, u64)], regions: Vec<Region>, out: Output, token: u64) -> Contract {
    Contract {
        binary_exit: BinaryExit::Indirect(at(token)),
        registers: regs
            .iter()
            .map(|&(id, v)| (RegId(id), WordInit::Fixed(word(v))))
            .collect(),
        regions,
        outputs: vec![(out, Output::Return(0))],
        ..Default::default()
    }
}
fn witness(b: &OriginalBodies, regs: &[(u16, u64)]) -> Witness {
    Witness {
        subject: b.subject(),
        initial: InitialState {
            registers: regs.iter().map(|&(id, v)| (RegId(id), word(v))).collect(),
            ..Default::default()
        },
        replies: Box::default(),
    }
}
struct Package(PathBuf);
impl Package {
    fn publish(name: &str, requests: &[Request]) -> Result<Self> {
        let dir = std::env::temp_dir().join(format!("o32-{name}-{}", std::process::id()));
        fs::create_dir(&dir)?;
        let p = Self(dir);
        receipt::publish(&p.0, requests)?;
        Ok(p)
    }
}
impl Drop for Package {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn lift(
    file: &[u8],
    offset: usize,
    base: u64,
    entry: Address,
    starts: &[u64],
) -> Result<Program, String> {
    let windows = starts
        .iter()
        .map(|d| Address {
            pc: entry.pc + d,
            ..entry
        })
        .collect::<Vec<_>>();
    let image = &file[offset..file.len().min(offset + 0x100000)];
    Program::mapped(KIND, &O32, &Vr4300, base, (file, base, image), entry, &windows)
}
#[test]
fn o32_big_endian_delay_slots_and_replayed_swapped_model() -> Result<()> {
    const BASE: u64 = 0xffff_ffff_8000_1000;
    const PTR: u64 = 0xffff_ffff_8033_b060;
    // Save incoming RA, jal helper, complete A0 in its delay slot, then LBU
    // the most significant byte. The JR slot supplies the helper's store.
    let words = [
        0x03e08025u32,
        0x0c000408,
        0x34845678,
        0x90a20004,
        0x0200f825,
        0x03e00008,
        0,
        0,
        0x03e00008,
        0xaca40004,
    ];
    let bytes = words
        .into_iter()
        .flat_map(u32::to_be_bytes)
        .collect::<Vec<_>>();
    let root = lift(&bytes, 0, BASE, at(BASE), &[0, 4, 12, 16, 20])?;
    let leaf = lift(&bytes, 0, BASE, at(BASE + 32), &[0])?;
    let input = [(4, 0x1234_0000), (5, PTR), (29, SP), (31, STOP)];
    let entry = [(4, 0x1234_5678), (5, PTR), (29, SP), (31, BASE + 12)];
    let child = Request::verification(
        leaf.clone(),
        parse("fn @word() -> bv32 { entry: ret 0x12345678:bv32 }")?,
        contract(
            &entry,
            vec![ram(PTR + 4, 4)],
            cell(PTR + 4, Width::B32),
            BASE + 12,
        ),
        ExactMethod::ExactSmtUnsat,
    )?;
    let caller = Request::verification(
        root.clone(),
        parse("fn @first() -> bv64 { entry: ret 18:bv64 }")?,
        contract(
            &input,
            vec![ram(PTR + 4, 4)],
            Output::Register(RegId(2)),
            STOP,
        ),
        ExactMethod::ExactSmtUnsat,
    )?;
    let package = Package::publish("be", &[child, caller])?;
    let plan = receipt::session(&package.0, |addr| {
        Ok(if addr == root.entry() {
            root.clone()
        } else {
            leaf.clone()
        })
    })?;
    let b = plan.originals(root.entry())?;
    let answer = b.refute(
        witness(&b, &input),
        &ReplayClaim::Equals {
            point: None,
            probe: Probe::Register(RegId(2)),
            expected: word(0x78),
        },
        &word(0x12),
        Default::default(),
    );
    let Answer::Refuted(ce) = answer else {
        panic!("{answer:?}")
    };
    assert_eq!(ce.runs().0.observation().target, Some(at(STOP)));
    // Recheck pointer arithmetic in the actual O32 host, not flat-u64 arithmetic.
    use receipt::{
        AddressRule, Base, EventPolicy, ExitObservation, FaultPolicy, HostContract, ImmutableWrite,
        MemoryObservation, Observation, Precondition, Requirement, StackPolicy, Transition,
        VERSION, wire::Domain,
    };
    for (p, valid) in [(PTR, true), (0x7fff_fffc, false)] {
        let mut regs = entry.to_vec();
        regs[1].1 = p;
        regs.push((arch_common::registers::mips::PC.0, BASE + 32));
        let d = Domain {
            registers: regs
                .iter()
                .map(|&(r, v)| receipt::wire::RegisterDomain {
                    reg: RegId(r),
                    width: Width::B64,
                    init: receipt::wire::RegisterInit::Fixed {
                        bytes: receipt::wire::encode_bits_le(&Bits::from_u64(Width::B64, v)),
                    },
                })
                .collect(),
            regions: vec![receipt::wire::Region {
                span: ByteSpan::absolute(PTR + 4, 4)?,
                bytes: vec![(0, 255); 4],
                kind: receipt::wire::RegionKind::Ram,
            }],
            target: Some(at(BASE + 12).into()),
            gba: false,
            requires: None,
        };
        let obs = Observation {
            registers: Box::default(),
            words: Box::new([ByteSpan::absolute(PTR + 4, 4)?]),
            returned: Box::default(),
            exits: ExitObservation::AllFinite,
            host: HostContract {
                address: AddressRule::MipsSignExtended32,
                immutable_write: ImmutableWrite::IgnoreCoveredBytes,
                fault: FaultPolicy::NormalExecutions,
                stack: StackPolicy::Flat,
                events: EventPolicy::HiddenHost,
                memory: MemoryObservation::Selected,
                mapping: d.key(),
                policy_version: VERSION.memory,
            },
        };
        let span = ByteSpan {
            base: Base::EntryReg(RegId(5)),
            displacement: 4,
            ..ByteSpan::absolute(0, 4)?
        };
        let guarded = OriginalBodies::new(
            leaf.entry(),
            [leaf.clone()],
            obs,
            d,
            Precondition {
                conjuncts: Box::new([Requirement::NonWrapping(span)]),
            },
        )?;
        assert_eq!(
            guarded
                .replay(witness(&guarded, &regs), None, Default::default())
                .is_ok(),
            valid
        );
        let checked = Transition::new(&guarded).check();
        assert_eq!(checked.is_ok(), valid, "{checked:?}");
    }
    Ok(())
}
#[test]
fn admitted_live_boot_pair_and_memory_dependence() -> Result<()> {
    use ir_image::n64::{BOOT_START, Image};
    let Some(rom) = std::env::var_os("CUSTOM_IR_SM64_ROM") else {
        return Ok(());
    };
    let rom = Path::new(&rom);
    if !rom.try_exists()? {
        return Ok(());
    }
    let image = Image::parse(fs::read(rom)?)?;
    assert_eq!(image.entry, at(0xffff_ffff_8024_6000));
    const ROOT: u64 = 0xffff_ffff_8029_2a20;
    const CHILD: u64 = 0xffff_ffff_8029_ab94;
    const DEST: u64 = 0xffff_ffff_8033_c5a0;
    let root_starts = [0, 4, 8, 12, 20, 28, 32, 36];
    let starts = |pc| {
        if pc == ROOT {
            &root_starts[..]
        } else {
            &[0, 4, 8, 12][..]
        }
    };
    let body = |addr: Address| {
        lift(
            &image.normalized,
            BOOT_START,
            image.entry.pc,
            addr,
            starts(addr.pc),
        )
    };
    let root = body(at(ROOT))?;
    let leaf = body(at(CHILD))?;
    let input = [(4, 0x1234), (29, SP), (31, STOP)];
    let data = || ram(DEST, 1);
    let spec = || parse("fn @stored() -> bv8 { entry: ret 9:bv8 }");
    let child = Request::verification(
        leaf.clone(),
        spec()?,
        contract(
            &[(4, 9), (29, SP - 24), (31, ROOT + 20)],
            vec![data()],
            cell(DEST, Width::B8),
            ROOT + 20,
        ),
        ExactMethod::ExactSmtUnsat,
    )?;
    let caller = Request::verification(
        root,
        spec()?,
        contract(
            &input,
            vec![data(), ram(SP - 24, 28)],
            cell(DEST, Width::B8),
            STOP,
        ),
        ExactMethod::ExactSmtUnsat,
    )?;
    let package = Package::publish("live", &[child, caller])?;
    let plan = receipt::session(&package.0, |addr| Ok(body(addr)?))?;
    let b = plan.originals(at(ROOT))?;
    assert!(b.original(at(CHILD)).is_some());
    let run = b.replay(witness(&b, &input), None, Default::default())?;
    assert_eq!(run.observation().memory[&DEST], 9);
    assert_eq!(run.observation().target, Some(at(STOP)));
    println!(
        "N64 SHA1={:02x?} context={} root={ROOT:#x}+44 child={CHILD:#x}+20",
        image.sha1, MIPS.0
    );
    assert!(
        receipt::session(&package.0, |addr| Ok(body(Address {
            context: MIPS_FR1,
            ..addr
        })?))
        .is_err()
    );
    assert!(
        receipt::session(&package.0, |addr| Ok(lift(
            &image.normalized,
            BOOT_START,
            image.entry.pc + 4,
            at(addr.pc + 4),
            starts(addr.pc)
        )?))
        .is_err()
    );
    let mut stale = image.normalized;
    stale[BOOT_START + (CHILD - image.entry.pc) as usize + 3] ^= 1;
    assert!(
        receipt::session(&package.0, |addr| Ok(lift(
            &stale,
            BOOT_START,
            image.entry.pc,
            addr,
            starts(addr.pc)
        )?))
        .is_err()
    );
    for address in ["0x8033b06c", "0xffffffff8033b06c"] {
        let out = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
            .args(["check", "--n64"])
            .arg(rom)
            .args([
                "--entry",
                "0x802471a4",
                "--ram",
                "--depends-on",
                &format!("bb0:%8:mem:{address}:4"),
            ])
            .output()?;
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stdout).contains("VALUE DEPENDENT"),
            "{out:?}"
        );
    }
    Ok(())
}
