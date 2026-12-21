//! Execute the exact factory, forwarding wrappers, cleanup and receiver
//! loads used by the prover. Only the allocator and external calls are host
//! events. A non-null nomination must match an actual final dispatch.
use super::*;

const FACTORY: u64 = 0x200;
const OUTER: u64 = 0x300;
const INNER: u64 = 0x400;
const INIT: u64 = 0x500;
const IMPORT: u64 = 0x600;
const CELL: u64 = 0x800;

#[cfg(feature = "checked-frames")]
#[path = "../../../../../../tests/support/frame_crossing.rs"]
mod machine;

// Two page-aligned sections, independently file aligned. No directory slots.
#[cfg(feature = "checked-frames")]
fn frame_image(f: &machine::Fixture, flags: u32, extent: u32) -> Vec<u8> {
    let mut file = vec![0; 0x600];
    file[..2].copy_from_slice(b"MZ");
    file[60] = 0x80;
    file[0x80..0x84].copy_from_slice(b"PE\0\0");
    for (offset, value) in [(0x84,0x8664u16),(0x86,2),(0x94,0xf0),(0x96,2),(0x98,0x20b)] {
        file[offset..offset+2].copy_from_slice(&value.to_le_bytes());
    }
    file[0xb0..0xb8].copy_from_slice(&machine::IMAGE.to_le_bytes());
    for (offset, value) in [(0xb8,4096u32),(0xbc,512),(0xd0,0x4000),(0xd4,512)] {
        file[offset..offset+4].copy_from_slice(&value.to_le_bytes());
    }
    for (at,rva,size,raw,access) in [(0x188,0x1000u32,512,512u32,0x60000020),(0x1b0,0x3000,extent,1024,flags)] {
        for (off, value) in [(8,size),(12,rva),(16,512),(20,raw),(36,access)] {
            file[at+off..at+off+4].copy_from_slice(&value.to_le_bytes());
        }
    }
    file[512..1024].copy_from_slice(&f.text);
    file
}

#[cfg(feature = "checked-frames")]
#[test]
fn checked_installed_return_matrix() -> Result<(),Box<dyn std::error::Error>> {
    use machine::{Variant, Fixture, HELPER, METHOD, OWNER, TABLE, at};
    use crate::whole::{FrameDestination, LeafVtables, resolve_frames};
    use ir_sat::receipt::{Refusal,frame::PreservationRefusal as Reject};
    let plain = Variant::default();
    let cases = [
        ("disjoint",plain,None),
        ("one byte overlap",Variant {earlier:true,..plain},Some(Reject::Overlap)),
        ("symbolic offset",Variant {symbolic:true,..plain},Some(Reject::UnknownActual)),
        ("unknown generation",Variant {unknown:true,..plain},Some(Reject::UnknownGeneration)),
        ("provider sp",Variant {bad_provider_sp:true,..plain},Some(Reject::UnknownGeneration)),
        ("factory sp",Variant {bad_factory_sp:true,..plain},Some(Reject::UnknownGeneration)),
        ("stack overlaps code",Variant {stack_in_image:true,..plain},Some(Reject::Stack)),
        ("short section",plain,Some(Reject::Extent)),
        ("read only",plain,Some(Reject::Extent)),
        ("executable data",plain,Some(Reject::Extent)),
        ("wrong actual",Variant {other_arg:true,..plain},Some(Reject::UnknownActual)),
        ("overwrite and restore",Variant {restore:true,..plain},Some(Reject::Overlap)),
        ("publication",Variant {publish:true,..plain},Some(Reject::Capture)),
        ("retirement",Variant {retire:true,..plain},Some(Reject::Retirement)),
        ("second call",Variant {second:true,..plain},Some(Reject::UnavailableProof)),
        ("wrong subject",plain,Some(Reject::UnavailableProof)),
        ("missing prefix",Variant {missing_prefix:true,..plain},None),
        ("conditional",Variant {conditional:true,..plain},Some(Reject::UnavailableProof)),
    ];
    for (name,v,rejection) in cases {
        let f = Fixture::new(v);
        let flags = match name { "read only" => 0x40000040, "executable data" => 0xe0000040, _ => 0xc0000040 };
        let mut file = frame_image(&f,flags,if name == "short section" { 8 } else { 16 });
        let mut programs = f.programs(&file,512)?;
        let dir = tempfile::tempdir()?;
        let plan = f.plan(dir.path(),&programs[&at(HELPER)])?;
        if name == "wrong subject" {
            file[512+(HELPER-OWNER) as usize+20] = 44;
            programs = f.programs(&file,512)?;
        }
        if v.restore {
            // Final equality does not license a smaller trace footprint.
            let narrow = Fixture::new(plain).bound();
            assert_eq!(plan.byte_frame(at(HELPER),narrow).expect_err("temporary overwrite"),Refusal::Overlap);
        }
        let issue = plan.checked_frames(programs.values().cloned(),[(at(HELPER),f.bound())]);
        let frames = if name == "wrong subject" || v.conditional {
            assert_eq!(issue.err(),Some(if v.conditional {Refusal::UnavailableProof} else {Refusal::ImageMismatch}));
            plan.checked_frames(programs.values().cloned(),[])?
        } else { issue? };
        drop(dir); // Neither collection nor the read recheck can consult the package.
        let word = |pc:u64| {
            let n = usize::try_from(pc.checked_sub(TABLE)?).ok()?;
            Some(at(u64::from_le_bytes(*f.table.get(n..)?.first_chunk()?)))
        };
        let loader = LeafVtables {word:&word,leaf_end:&|_| None};
        let retired = if v.retire {BTreeSet::from([at(HELPER)])} else {BTreeSet::new()};
        let basis = frames.pe_basis(&file)?;
        if name == "disjoint" {
            let forged = frame_image(&f,flags,32);
            assert_eq!(frames.pe_basis(&forged).err(),Some(Refusal::ImageMismatch));
        }
        let resolve = |mode| resolve_frames(&basis,&[(TABLE,&f.table)],Some(loader),&retired,mode);
        assert!(resolve(FrameDestination::Persist).expect_err("unsupported persistence").contains("cannot represent checked crossing evidence"));
        let rows = resolve(FrameDestination::Transient)?;
        let row = rows.iter().find(|r| r.owner == at(OWNER) && r.site == Some(at(f.dispatch).into()))
            .unwrap_or_else(|| panic!("{name}: no paired dispatch: {rows:?}"));
        eprintln!("{name}: {:?} -> {:?}; {:?}",row.initial.blocker,row.remaining.as_ref().map(|l| l.blocker),row.metrics);
        if v.bad_factory_sp {
            // Recovery itself refuses this factory. Bypass nomination and
            // propose its exact coordinates to the kernel independently.
            use ir_sat::receipt::frame::{ActualBindings,ObjectIdentity,PreservationRequest,PreservationResult,ProtectedCell};
            assert_eq!(row.initial.blocker,Blocker::UnresolvedReceiver);
            assert_eq!(row.metrics.examined,0);
            let calls = |pc| {
                let p = &programs[&at(pc)];
                flow::collect(p.original().function(), &arch_common::abi::WIN64, FrameContract::AbiPrivateLocals,
                    &p.machine_body().expect("mapped").provenance, &|_,_|None).expect("machine flow")
            };
            let call = |body:&flow::Body, target| BlockId(body.blocks.iter().position(|b| b.callee == Some(at(target)))
                .expect("direct call") as u32);
            let owner = calls(OWNER);
            let factory = calls(machine::FACTORY);
            let generation = call(&factory,machine::ALLOC);
            let root = ObjectIdentity { owner:at(OWNER),definition:call(&owner,machine::FACTORY),register:RegId(0),
                factory:at(machine::FACTORY),generation,source:factory.blocks[generation.0 as usize].call_source.expect("provider call") };
            let site = call(&owner,HELPER);
            let helper = &owner.blocks[site.0 as usize];
            let result = frames.preserves(PreservationRequest { basis:&basis,
                protected:&[ProtectedCell { root,displacement:0,bytes:std::num::NonZeroU64::new(8).expect("word") }],
                bindings:ActualBindings { site,source:helper.call_source.expect("helper call"),target:at(HELPER),arguments:&helper.arguments } });
            assert!(matches!(result,PreservationResult::Refused(Reject::UnknownGeneration)),"{result:?}");
        } else {
            assert_eq!(row.initial.blocker,Blocker::InterveningCallClobber,"{name}: {row:?}");
        }
        if v.bad_factory_sp {
            assert_eq!(row.remaining.as_ref().map(|l| l.blocker),Some(Blocker::UnresolvedReceiver));
        } else if let Some(reason) = rejection {
            assert_eq!(row.metrics.rejected,BTreeMap::from([(reason,1)]),"{name}: {row:?}");
            assert_eq!(row.metrics.examined,1+usize::from(v.second));
            assert_eq!(row.metrics.discharged,usize::from(v.second));
            assert_eq!(row.remaining.as_ref().map(|l| l.blocker),Some(row.initial.blocker));
        } else {
            assert_eq!((row.metrics.examined,row.metrics.discharged),(1,1),"{name}: {row:?}");
        }
        if name == "disjoint" {
            assert_eq!(row.metrics.unlocked,1,"{row:?}");
            assert_eq!(row.completeness,Completeness::Corroborated);
            let actual = f.execute(&programs)?;
            assert_eq!(actual,at(METHOD));
            assert!(row.targets.contains(&actual.into()));
            assert!(!row.provider.as_ref().expect("installed provider").conditions.observed_vptr_stability);
            assert!(row.remaining.is_none());
        } else {
            assert_eq!(row.metrics.unlocked,0);
            assert!(row.targets.is_empty() && row.provider.is_none());
            assert_eq!(row.completeness,Completeness::Open);
            if v.missing_prefix { assert_eq!(row.remaining.as_ref().map(|l| l.blocker),Some(Blocker::UnvalidatedTablePrefix)); }
        }
    }
    Ok(())
}

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
enum Shape { Forward, SecondaryBase, Singleton, Overwrite, Import, Virtual, Delete, CleanupMethod, Replace, Unknown, NullOnly, Short }
use Shape::*;

struct WorldCase {
    shape: Shape,
    code: BTreeMap<Address,Function>,
}

impl WorldCase {
    fn new(shape: Shape, abi:&Abi<'_>) -> Result<Self,String> {
        let this = abi.args[0].0;
        let mut code = BTreeMap::new();
        if shape == Virtual { code.insert(at(FIRST_2),function("ret")?); }
        // The retiring method knows the allocator's one fixed cell. Its
        // replacement is not an Entry(this) write: the slot veto itself
        // must prevent the old generation from being consumed.
        code.insert(at(REUSE),function(&format!("write_mem[bv64, le, align=1] {OBJECT}:bv64, {OTHER_TABLE}:bv64
            ret"))?);
        code.insert(at(CTOR),function(&format!("%p: bv64 = read_reg[{this}, bv64]
            write_mem[bv64, le, align=1] %p, {TABLE}:bv64
            %sub: bv64 = add %p, 320:bv64
            write_mem[bv64, le, align=1] %sub, {OTHER_TABLE}:bv64
            write_reg[0, bv64] %p
            ret"))?);
        code.insert(at(INIT),function("%success: bv1 = read_reg[19, bv1]
            %bool: bv64 = zext[bv64] %success
            write_reg[0, bv64] %bool
            ret")?);
        let make = format!("call 0:bv32, {ALLOC}:bv64, born
          born:
            %p: bv64 = read_reg[0, bv64]
            write_reg[{this}, bv64] %p
            call 0:bv32, {CTOR}:bv64, built
          built:");
        let cleanup = if shape == CleanupMethod {16} else {0};
        let text = match shape {
            Singleton | Overwrite => {
                let overwrite = if shape == Overwrite {format!("write_mem[bv64, le, align=1] {CELL}:bv64, {SIBLING}:bv64")} else {String::new()};
                format!("%old: bv64 = read_mem[bv64, le, align=1] {CELL}:bv64
                    %empty: bv1 = eq %old, 0:bv64
                    br_if %empty, cold, hot
                  cold:
                    {make}
                    write_mem[bv64, le, align=1] %p, {OTHER_TABLE}:bv64
                    write_mem[bv64, le, align=1] {CELL}:bv64, %p
                    {overwrite}
                    %again: bv64 = read_mem[bv64, le, align=1] {CELL}:bv64
                    jump exit(%again)
                  hot: jump exit(%old)
                  exit(%chosen: bv64):
                    write_reg[0, bv64] %chosen
                    ret")
            }
            Forward | SecondaryBase | Import | Virtual | Delete | CleanupMethod | Replace | Unknown | NullOnly | Short => format!("{make}
                %obj: bv64 = read_reg[0, bv64]
                write_reg[{this}, bv64] %obj
                call 0:bv32, {INIT}:bv64, test
              test:
                %b: bv64 = read_reg[0, bv64]
                %failed: bv1 = eq %b, 0:bv64
                br_if %failed, cleanup, success
              cleanup:
                %table0: bv64 = read_mem[bv64, le, align=1] %obj
                %delete_slot: bv64 = add %table0, {cleanup}:bv64
                %del: bv64 = read_mem[bv64, le, align=1] %delete_slot
                write_reg[{this}, bv64] %obj
                call 0:bv32, %del, failure
              failure: jump exit(0:bv64)
              success: jump exit(%obj)
              exit(%result: bv64):
                write_reg[0, bv64] %result
                ret"),
        };
        code.insert(at(FACTORY),function(&text)?);
        for (wrapper,inner) in [(INNER,FACTORY),(OUTER,INNER)] {
            code.insert(at(wrapper),function(&format!("call 0:bv32, {inner}:bv64, end\nend: ret"))?);
        }
        let gap = match shape {
            Import | Replace => {
                let store = if shape == Replace {
                    "%byte: bv64 = add %obj, 1:bv64\nwrite_mem[bv8, le, align=1] %byte, 65:bv8"
                } else {""};
                format!("write_reg[{this}, bv64] %obj\ncall 0:bv32, {IMPORT}:bv64, changed\nchanged: {store}")
            }
            Virtual | Delete | CleanupMethod => format!("%vt: bv64 = read_mem[bv64, le, align=1] %obj
                %where: bv64 = add %vt, {}:bv64
                %method: bv64 = read_mem[bv64, le, align=1] %where
                write_reg[{this}, bv64] %obj
                call 0:bv32, %method, later
              later:",if shape == Delete {0} else {16}),
            Unknown => format!("%dynamic: bv64 = read_reg[10, bv64]\nwrite_reg[{this}, bv64] %obj\ncall 0:bv32, %dynamic, later\nlater:"),
            Forward | SecondaryBase | Singleton | Overwrite | NullOnly | Short => String::new(),
        };
        let off = if shape == SecondaryBase {320} else {0};
        let on_null = if shape == NullOnly {"live, end"} else {"end, live"};
        code.insert(at(OWNER),function(&format!("call 0:bv32, {OUTER}:bv64, check
          check:
            %obj: bv64 = read_reg[0, bv64]
            %null: bv1 = eq %obj, 0:bv64
            br_if %null, {on_null}
          live:
            {gap}
            %base: bv64 = add %obj, {off}:bv64
            %v: bv64 = read_mem[bv64, le, align=1] %base
            %slot: bv64 = add %v, 8:bv64
            %target: bv64 = read_mem[bv64, le, align=1] %slot
            write_reg[{this}, bv64] %base
            call 0:bv32, %target, end
          end: ret"))?);
        Ok(Self {shape,code})
    }

    // Cross the ordinary interprocedural walk's depth bound. This ensures
    // the conditional case cannot pass on an independent legacy field proof.
    fn forwarded(&mut self) -> Result<(),String> {
        for (outer,inner) in [(OUTER,0x700),(0x700,0x710),(0x710,0x720),(0x720,INNER)] {
            self.code.insert(at(outer),function(&format!("call 0:bv32, {inner}:bv64, end\nend: ret"))?);
        }
        Ok(())
    }

    fn execute(&self, abi:&Abi<'_>, success:bool, hot:bool) -> Result<Option<Address>,String> {
        fn run(code:&BTreeMap<Address,Function>, entry:Address, ram:&mut Ram, abi:&Abi<'_>) -> Result<Option<Address>,String> {
            let mut machine = Executable::new(&code[&entry])?.start(&[])?;
            for _ in 0..96 {
                let Step::Exit(exit) = machine.step(ram)? else { continue };
                match exit {
                    Exit::Return(_) => return Ok(None),
                    Exit::Call(callee) => match callee.pc {
                        ALLOC => { ram.regs.insert(abi.results[0],Bits::from_u64(Width::B64,OBJECT)); }
                        IMPORT if !code.contains_key(&callee) => {}
                        FIRST_1 | SECOND_1 if !code.contains_key(&callee) => return Ok(Some(callee)),
                        _ => { assert_eq!(run(code,callee,ram,abi)?,None); }
                    },
                    other @ (Exit::IndirectJump(_) | Exit::Trap(_)) => panic!("unexpected exit: {other:?}"),
                }
            }
            Err("factory execution bound".into())
        }
        let mut ram = Ram {bytes:vec![0;0x4200],..Default::default()};
        ram.regs.insert(RegId(19),Bits::from_u64(Width::B1,success.into()));
        ram.regs.insert(RegId(10),Bits::from_u64(Width::B64,REUSE));
        ram.regs.insert(RegId(3),Bits::from_u64(Width::B64,SIBLING));
        ram.regs.insert(abi.stack_pointer,Bits::from_u64(Width::B64,STACK));
        // Model a mapped page zero to make the failing edge observable.
        let method = if self.shape == CleanupMethod {REUSE} else {FIRST_2};
        for (addr,v) in [(0,OTHER_TABLE),(SIBLING,TABLE),(TABLE,REUSE),(TABLE+8,FIRST_1),(TABLE+16,method),(OTHER_TABLE,REUSE),(OTHER_TABLE+8,SECOND_1)] {
            put(&mut ram,addr,v);
        }
        if hot { assert!(run(&self.code,at(FACTORY),&mut ram,abi)?.is_none()); }
        let target = run(&self.code,at(OWNER),&mut ram,abi)?;
        if !success && !matches!(self.shape,Singleton|Overwrite|NullOnly) { assert_eq!(get(&ram,OBJECT),OTHER_TABLE); }
        Ok(target)
    }

    fn prove(&self,abi:&Abi<'_>,opt_in:bool) -> Result<IndirectRecord,String> {
        self.prove_initial(abi,opt_in,None)
    }

    fn prove_initial(&self,abi:&Abi<'_>,opt_in:bool,initial:Option<&ReadOnlyImage<'_>>) -> Result<IndirectRecord,String> {
        self.prove_linked(abi,opt_in,initial,None)
    }

    fn prove_linked(&self,abi:&Abi<'_>,opt_in:bool,initial:Option<&ReadOnlyImage<'_>>,
        summary:Option<ir_analysis::effects::ExportSummary>) -> Result<IndirectRecord,String> {
        let mut catalog = Vec::new();
        let mut items = BTreeMap::new();
        let mut final_call = None;
        for (&owner,f) in &self.code {
            let item = local_function(owner,f,abi);
            let body = item.flow.as_ref().expect("flow");
            let mut evidence = collected();
            for (i,b) in body.blocks.iter().enumerate() {
                let id = BlockId(i as u32);
                for store in &b.stores {
                    if let (Some(a),Some(v)) = (store.address,store.value) && let Base::Static(t @ (TABLE|OTHER_TABLE)) = v.base {
                        let site = Site::Inst(id,store.index);
                        if let Some(source) = store.source { evidence.writer_sources.insert(site,source.into()); }
                        evidence.facts.table_stores.push((site,t));
                        evidence.facts.table_store_offsets.push((site,a.offset));
                    }
                }
                if b.indirect_call {
                    if owner == at(OWNER) { final_call = Some(id.0); }
                    evidence.sources.insert(id,crate::Pc(0,owner.pc+i as u64));
                    // Expose an independent entry-receiver slot to the ordinary
                    // table join. Result receivers must still prove their epoch.
                    let origin = body.dispatches.get(&id).and_then(|d| {
                        let (p,_) = body.reads.get(&d.table)?;
                        matches!(p.base,Base::Entry(_)).then_some(Origin::Slot {
                            offset:d.offset,access:d.access,vptr:Some(p.offset),linked_table:None,
                        })
                    });
                    evidence.facts.sites.push(IndirectSite { forwarded: false, block:id,transfer:Some(Transfer::Context(owner.context)),
                        conditions:Default::default(),extension:None,origin });
                }
            }
            items.insert(owner,evidence);
            catalog.push(item);
        }
        for target in [REUSE,FIRST_1,FIRST_2,SECOND_1] { items.insert(at(target),collected()); }
        // Unrelocated file data is not the initialized word seen by the guest.
        let method = if self.shape == CleanupMethod {REUSE} else {FIRST_2};
        let first = [REUSE,if self.shape == Short {SECOND_1} else {FIRST_1},method].map(u64::to_le_bytes).concat();
        let second = [REUSE,SECOND_1].map(u64::to_le_bytes).concat();
        let spans = [(TABLE,first.as_slice()),(OTHER_TABLE,second.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let word = |pc| match pc {
            TABLE | OTHER_TABLE => Some(at(REUSE)),
            n if n == TABLE+8 && self.shape != Short => Some(at(FIRST_1)),
            n if n == TABLE+16 => Some(at(method)),
            n if n == OTHER_TABLE+8 => Some(at(SECOND_1)),
            _ => None,
        };
        let loader = leaf::LeafVtables {word:&word,leaf_end:&|_| None};
        let mut joined = super::super::super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
            &|a| items.contains_key(&a),&|_| false,Some(&image),&|_| Default::default(),&BTreeMap::new(),Some(loader),None);
        let imports = BTreeSet::from([at(IMPORT)]);
        let effects = summary.map(|s| BTreeMap::from([(at(IMPORT),(s,Vec::new()))]));
        let mut transport = Transport {observed_vptr_stability:opt_in.then_some(&imports),imports:effects.as_ref(),..Default::default()};
        transport.links = transport.bind(abi);
        resolve(&catalog,&items,&mut joined,abi,&image,initial,Some(loader),&|_| Default::default(),transport);
        Ok(joined.records.remove(&at(OWNER)).expect("owner").into_iter().find(|r| r.block == final_call).expect("dispatch"))
    }
}

#[test]
fn exact_return_arms_and_live_dispatch_epochs() -> Result<(),String> {
    for abi in [&arch_common::abi::WIN64,&arch_common::abi::SYSV] {
        for shape in [Forward,SecondaryBase,Singleton,Overwrite,Import,Virtual,Delete,CleanupMethod,Replace,Unknown,NullOnly,Short] {
            let mut case = WorldCase::new(shape,abi)?;
            if matches!(shape,Import|Virtual) {
                for opt in [false,true] {
                    let prior = case.prove(abi,opt)?;
                    if opt {
                        assert_eq!(prior.targets,[case.execute(abi,true,false)?.expect("live return").into()]);
                        assert!(prior.evidence.installed.is_some() && prior.evidence.conditions.observed_vptr_stability);
                    } else { assert_eq!(prior.completeness,Completeness::Open); }
                }
                case.forwarded()?;
            }
            let success = case.execute(abi,true,false)?;
            if shape == Singleton {
                assert_eq!(success,Some(at(SECOND_1)));
                assert_eq!(success,case.execute(abi,true,true)?);
            } else if shape == NullOnly {
                assert_eq!(success,None);
                assert_eq!(case.execute(abi,false,false)?,Some(at(SECOND_1)));
            } else if shape != Overwrite { assert_eq!(case.execute(abi,false,false)?,None); }
            for opt in [false,true] {
                let row = case.prove(abi,opt)?;
                let conditional = matches!(shape,Import|Virtual);
                if matches!(shape,Forward|SecondaryBase|Singleton) || conditional && opt {
                    assert_eq!(row.completeness,Completeness::Corroborated,"{shape:?}: {row:?}");
                    assert_eq!(row.targets,[success.expect("returning arm").into()]);
                    assert!(row.evidence.installed.is_some() && row.evidence.fresh.is_none());
                    assert_eq!(row.evidence.conditions.observed_vptr_stability,conditional);
                    assert_eq!(row.evidence.slot.expect("slot").vptr,Some(if shape == SecondaryBase {320} else {0}));
                } else { assert_eq!(row.completeness,Completeness::Open,"{shape:?}: {row:?}"); }
            }
        }
    }
    Ok(())
}

#[test]
fn return_aliases_and_null_edge_order() -> Result<(),String> {
    for abi in [&arch_common::abi::WIN64,&arch_common::abi::SYSV] {
        let (this,other) = (abi.args[0].0,abi.args[1].0);
        let mut case = WorldCase::new(Forward,abi)?;
        for (op,edges) in [("eq","live, end"),("ne","end, live")] {
            for operands in ["%obj, 0:bv64","0:bv64, %obj"] {
                case.code.insert(at(OWNER),function(&format!("call 0:bv32, {OUTER}:bv64, check
                  check:
                    %obj: bv64 = read_reg[0, bv64]
                    %null: bv1 = {op} {operands}
                    br_if %null, {edges}
                  live:
                    %v: bv64 = read_mem[bv64, le, align=1] %obj
                    %slot: bv64 = add %v, 8:bv64
                    %target: bv64 = read_mem[bv64, le, align=1] %slot
                    write_reg[{this}, bv64] %obj
                    call 0:bv32, %target, end
                  end: ret"))?);
                assert_eq!(case.execute(abi,false,false)?,Some(at(SECOND_1)));
                assert_eq!(case.prove(abi,true)?.completeness,Completeness::Open,"{op} {operands}");
            }
        }
        let mut case = WorldCase::new(Forward,abi)?;
        case.forwarded()?;
        case.code.insert(at(FACTORY),function(&format!("call 0:bv32, {ALLOC}:bv64, born
          born:
            %p: bv64 = read_reg[0, bv64]
            write_reg[{this}, bv64] %p
            write_reg[{other}, bv64] %p
            call 0:bv32, {CTOR}:bv64, built
          built: ret"))?);
        case.code.insert(at(CTOR),function(&format!("%p: bv64 = read_reg[{this}, bv64]
            %alias: bv64 = read_reg[{other}, bv64]
            write_mem[bv64, le, align=1] %p, {TABLE}:bv64
            write_mem[bv64, le, align=1] %alias, {OTHER_TABLE}:bv64
            write_reg[0, bv64] %p
            ret"))?);
        assert_eq!(case.execute(abi,true,false)?,Some(at(SECOND_1)));
        assert_eq!(case.prove(abi,true)?.completeness,Completeness::Open);

        let mut case = WorldCase::new(Virtual,abi)?;
        case.code.insert(at(FIRST_1),function(&format!("%alias: bv64 = read_reg[{other}, bv64]
            write_mem[bv64, le, align=1] %alias, {OTHER_TABLE}:bv64
            ret"))?);
        case.code.insert(at(OWNER),function(&format!("call 0:bv32, {OUTER}:bv64, live
          live:
            %obj: bv64 = read_reg[0, bv64]
            %vt: bv64 = read_mem[bv64, le, align=1] %obj
            %where: bv64 = add %vt, 8:bv64
            %method: bv64 = read_mem[bv64, le, align=1] %where
            write_reg[{this}, bv64] %obj
            write_reg[{other}, bv64] %obj
            call 0:bv32, %method, later
          later:
            %v: bv64 = read_mem[bv64, le, align=1] %obj
            %slot: bv64 = add %v, 8:bv64
            %target: bv64 = read_mem[bv64, le, align=1] %slot
            write_reg[{this}, bv64] %obj
            call 0:bv32, %target, end
          end: ret"))?);
        assert_eq!(case.execute(abi,true,false)?,Some(at(SECOND_1)));
        assert_eq!(case.prove(abi,true)?.completeness,Completeness::Open);
    }
    Ok(())
}

#[test]
fn wrapper_cleanup_hidden_retirement_and_later_constructor() -> Result<(),String> {
    let abi = &arch_common::abi::WIN64;
    let this = abi.args[0].0;
    let mut wrapper = WorldCase::new(CleanupMethod,abi)?;
    wrapper.code.insert(at(OWNER),WorldCase::new(Forward,abi)?.code.remove(&at(OWNER)).expect("caller"));
    wrapper.code.insert(at(INNER),function(&format!("call 0:bv32, {FACTORY}:bv64, live
      live:
        %obj: bv64 = read_reg[0, bv64]
        %vt: bv64 = read_mem[bv64, le, align=1] %obj
        %slot: bv64 = add %vt, 16:bv64
        %cleanup: bv64 = read_mem[bv64, le, align=1] %slot
        write_reg[{this}, bv64] %obj
        call 0:bv32, %cleanup, done
      done:
        write_reg[0, bv64] %obj
        ret"))?);
    for long in [false,true] {
        if long { wrapper.forwarded()?; }
        assert_eq!(wrapper.execute(abi,true,false)?,Some(at(SECOND_1)));
        for opt in [false,true] {
            assert_eq!(wrapper.prove(abi,opt)?.completeness,Completeness::Open);
        }
    }

    let mut case = WorldCase::new(Forward,abi)?;
    for (store,expected) in [(format!("{CELL}:bv64, 1:bv64"),None),(format!("%obj, {OTHER_TABLE}:bv64"),Some(at(SECOND_1)))] {
        case.code.insert(at(OWNER),function(&format!("call 0:bv32, {OUTER}:bv64, live
          live:
            %obj: bv64 = read_reg[0, bv64]
            %vt: bv64 = read_mem[bv64, le, align=1] %obj
            %delete: bv64 = read_mem[bv64, le, align=1] %vt
            write_reg[{this}, bv64] %obj
            call 0:bv32, %delete, later
          later:
            write_mem[bv64, le, align=1] {store}
            %v: bv64 = read_mem[bv64, le, align=1] %obj
            %slot: bv64 = add %v, 8:bv64
            %target: bv64 = read_mem[bv64, le, align=1] %slot
            write_reg[{this}, bv64] %obj
            call 0:bv32, %target, end
          end: ret"))?);
        assert_eq!(case.execute(abi,true,false)?,Some(at(SECOND_1)));
        for opt in [false,true] {
            let row = case.prove(abi,opt)?;
            assert_eq!(row.targets,expected.into_iter().map(crate::Pc::from).collect::<Vec<_>>());
            assert!(row.evidence.installed.is_none());
        }
    }

    let mut later = WorldCase::new(Forward,abi)?;
    later.code.insert(at(HELPER),function(&format!("%p: bv64 = read_reg[{this}, bv64]
        write_mem[bv64, le, align=1] %p, {OTHER_TABLE}:bv64
        ret"))?);
    later.code.insert(at(INNER),function(&format!("call 0:bv32, {FACTORY}:bv64, live
      live:
        %obj: bv64 = read_reg[0, bv64]
        write_reg[{this}, bv64] %obj
        call 0:bv32, {HELPER}:bv64, done
      done:
        write_reg[0, bv64] %obj
        ret"))?);
    let row = later.prove(abi,false)?;
    assert_eq!(row.targets,[later.execute(abi,true,false)?.expect("constructed").into()]);
    assert!(row.evidence.installed.is_some());
    assert_eq!(row.evidence.writers[0].function,at(HELPER).into());
    Ok(())
}

#[test]
fn guarded_initializers_and_ordinary_crossing_vetoes() -> Result<(),String> {
    let abi = &arch_common::abi::WIN64;
    let (this,other) = (abi.args[0].0,abi.args[1].0);
    let make = format!("call 0:bv32, {ALLOC}:bv64, born
      born:
        %p: bv64 = read_reg[0, bv64]
        write_reg[{this}, bv64] %p
        call 0:bv32, {CTOR}:bv64, built
      built:");
    let method = format!("%obj: bv64 = read_reg[0, bv64]
        %vt: bv64 = read_mem[bv64, le, align=1] %obj
        %where: bv64 = add %vt, 16:bv64
        %method: bv64 = read_mem[bv64, le, align=1] %where
        write_reg[{this}, bv64] %obj
        write_reg[{other}, bv64] %obj
        call 0:bv32, %method, check");
    let mut factory = WorldCase::new(Forward,abi)?;
    factory.code.insert(at(OUTER),function(&format!("{make}
        {method}
      check:
        %status: bv64 = read_reg[0, bv64]
        %failed: bv1 = eq %status, 0:bv64
        br_if %failed, failure, success
      failure: jump exit(0:bv64)
      success: jump exit(%obj)
      exit(%result: bv64):
        write_reg[0, bv64] %result
        ret"))?);
    for overwrite in [false,true] {
        let write = if overwrite { format!("%alias: bv64 = read_reg[{other}, bv64]
            write_mem[bv64, le, align=1] %alias, {OTHER_TABLE}:bv64") } else { String::new() };
        factory.code.insert(at(FIRST_2),function(&format!("{write}
            %success: bv1 = read_reg[19, bv1]
            %bool: bv64 = zext[bv64] %success
            write_reg[0, bv64] %bool
            ret"))?);
        let target = factory.execute(abi,true,false)?.expect("constructed");
        for opt in [false,true] {
            let row = factory.prove(abi,opt)?;
            if overwrite {
                assert_eq!(target,at(SECOND_1));
                assert_eq!(row.completeness,Completeness::Open);
            } else {
                assert_eq!(row.targets,[target.into()]);
                assert!(row.evidence.installed.is_some_and(|p| p.crossings.is_empty()));
            }
        }
    }

    // One ordinary, non-nullable return coordinate, with no wrappers
    // or depth cap to prevent the legacy walk from seeing the writer.
    for shape in [Import,Delete,Virtual] {
        let mut case = WorldCase::new(shape,abi)?;
        case.code.insert(at(OUTER),function(&format!("{make} ret"))?);
        if shape == Virtual {
            case.code.insert(at(FIRST_2),function("%dynamic: bv64 = read_reg[10, bv64]
                call 0:bv32, %dynamic, done
              done: ret")?);
        }
        let target = case.execute(abi,true,false)?.expect("dispatch");
        assert_eq!(case.prove(abi,false)?.completeness,Completeness::Open);
        let row = case.prove(abi,true)?;
        if shape == Import {
            assert_eq!(row.targets,[target.into()]);
            assert!(row.evidence.conditions.observed_vptr_stability);
        } else {
            assert_eq!(target,at(SECOND_1));
            assert_eq!(row.completeness,Completeness::Open);
        }
    }
    Ok(())
}

#[test]
fn initializer_uses_the_table_at_capture_not_at_transfer() -> Result<(),String> {
    let abi = &arch_common::abi::WIN64;
    let this = abi.args[0].0;
    let mut case = WorldCase::new(SecondaryBase,abi)?;
    case.code.insert(at(SECOND_1),function(&format!("%p: bv64 = read_reg[{this}, bv64]
        %sub: bv64 = add %p, 320:bv64
        write_mem[bv64, le, align=1] %sub, {TABLE}:bv64
        write_reg[0, bv64] 1:bv64
        ret"))?);
    case.code.insert(at(OUTER),function(&format!("call 0:bv32, {ALLOC}:bv64, born
      born:
        %p: bv64 = read_reg[0, bv64]
        %sub: bv64 = add %p, 320:bv64
        write_mem[bv64, le, align=1] %sub, {OTHER_TABLE}:bv64
        write_mem[bv64, le, align=1] %p, {OTHER_TABLE}:bv64
        %captured: bv64 = read_mem[bv64, le, align=1] %p
        write_mem[bv64, le, align=1] %p, {TABLE}:bv64
        %slot: bv64 = add %captured, 8:bv64
        %method: bv64 = read_mem[bv64, le, align=1] %slot
        write_reg[{this}, bv64] %p
        call 0:bv32, %method, check
      check:
        %status: bv64 = read_reg[0, bv64]
        %failed: bv1 = eq %status, 0:bv64
        br_if %failed, failure, success
      failure: jump exit(0:bv64)
      success: jump exit(%p)
      exit(%result: bv64):
        write_reg[0, bv64] %result
        ret"))?);
    assert_eq!(case.execute(abi,true,false)?,Some(at(FIRST_1)));
    for opt in [false,true] { assert_eq!(case.prove(abi,opt)?.completeness,Completeness::Open); }
    Ok(())
}

#[test]
fn linked_writes_invalidate_factory_and_singleton_generations() -> Result<(),String> {
    use ir_analysis::effects::{Effects,ExportSummary,OutWrite};
    let abi = &arch_common::abi::WIN64;
    let other = abi.args[1];
    let (_,scheme) = ExportSummary::opaque_declared(abi).import(&[])?;
    let mut effects = Effects::default();
    effects.out_writes.push(OutWrite {register:other,offset:0,return_min_bytes:None,
        access:Access {width:Width::B64,endian:Endian::Little,align:1},value:None,origins:Vec::new(),dispatch_table:None});
    let summary = ExportSummary::new(&effects,&scheme);
    for shape in [Forward,Singleton] {
        let mut case = WorldCase::new(shape,abi)?;
        let value = if shape == Singleton { SIBLING } else { OTHER_TABLE };
        case.code.insert(at(IMPORT),function(&format!("%dst: bv64 = read_reg[{}, bv64]
            write_mem[bv64, le, align=1] %dst, {value}:bv64
            ret",other.0))?);
        if shape == Singleton {
            case.code.insert(at(OWNER),function(&format!("write_reg[{}, bv64] {CELL}:bv64
                call 0:bv32, {IMPORT}:bv64, populated
              populated:
                call 0:bv32, {OUTER}:bv64, live
              live:
                %p: bv64 = read_reg[0, bv64]
                %table: bv64 = read_mem[bv64, le, align=1] %p
                %slot: bv64 = add %table, 8:bv64
                %target: bv64 = read_mem[bv64, le, align=1] %slot
                write_reg[{}, bv64] %p
                call 0:bv32, %target, end
              end: ret",other.0,abi.args[0].0))?);
        } else {
            case.code.insert(at(OUTER),function(&format!("call 0:bv32, {ALLOC}:bv64, born
              born:
                %p: bv64 = read_reg[0, bv64]
                write_mem[bv64, le, align=1] %p, {TABLE}:bv64
                write_reg[{}, bv64] %p
                call 0:bv32, {IMPORT}:bv64, done
              done:
                write_reg[0, bv64] %p
                ret",other.0))?);
        }
        let expected = if shape == Singleton { FIRST_1 } else { SECOND_1 };
        assert_eq!(case.execute(abi,true,false)?,Some(at(expected)));
        case.code.remove(&at(IMPORT));
        for opt in [false,true] {
            let row = case.prove_linked(abi,opt,None,Some(summary.clone()))?;
            assert_eq!(row.completeness,Completeness::Open,"{shape:?}: {row:?}");
        }
    }
    Ok(())
}

#[test]
fn unrelated_import_retirement_is_not_a_singleton_cell_write() -> Result<(),String> {
    use ir_analysis::effects::{Effects,ExportSummary,OutWrite};
    let abi = &arch_common::abi::WIN64;
    let arg = abi.args[0];
    let (_,scheme) = ExportSummary::opaque_declared(abi).import(&[])?;
    let mut case = WorldCase::new(Singleton,abi)?;
    case.code.insert(at(HELPER),function(&format!("write_reg[{}, bv64] {}:bv64
        call 0:bv32, {IMPORT}:bv64, end
      end: ret",arg.0,CELL+32))?);
    let mut effects = Effects {may_retire:true,..Default::default()};
    for offset in [0,-32] {
        effects.out_writes = vec![OutWrite {register:arg,offset,return_min_bytes:None,
            access:Access {width:Width::B64,endian:Endian::Little,align:1},value:None,origins:Vec::new(),dispatch_table:None}];
        let row = case.prove_linked(abi,false,None,Some(ExportSummary::new(&effects,&scheme)))?;
        if offset == 0 {
            assert_eq!(row.targets,[case.execute(abi,true,true)?.expect("hot singleton").into()]);
            assert!(row.evidence.installed.is_some());
        } else { assert_eq!(row.completeness,Completeness::Open); }
    }
    Ok(())
}

#[test]
fn opaque_returning_constructor_needs_its_own_final_installation() -> Result<(),String> {
    let abi = &arch_common::abi::WIN64;
    let this = abi.args[0].0;
    let mut case = WorldCase::new(Forward,abi)?;
    case.code.insert(at(OWNER),function(&format!("call 0:bv32, {ALLOC}:bv64, born
      born:
        %p: bv64 = read_reg[0, bv64]
        write_mem[bv64, le, align=1] %p, {TABLE}:bv64
        write_reg[{this}, bv64] %p
        call 0:bv32, {CTOR}:bv64, built
      built:
        %obj: bv64 = read_reg[0, bv64]
        %v: bv64 = read_mem[bv64, le, align=1] %obj
        %slot: bv64 = add %v, 8:bv64
        %target: bv64 = read_mem[bv64, le, align=1] %slot
        write_reg[{this}, bv64] %obj
        call 0:bv32, %target, end
      end: ret"))?);
    for offset in [0,320] {
        case.code.insert(at(CTOR),function(&format!("%p: bv64 = read_reg[{this}, bv64]
            write_reg[{this}, bv64] %p
            call 0:bv32, {IMPORT}:bv64, done
          done:
            %sub: bv64 = add %p, {offset}:bv64
            write_mem[bv64, le, align=1] %sub, {OTHER_TABLE}:bv64
            write_reg[0, bv64] %p
            ret"))?);
        case.code.insert(at(IMPORT),function(&format!("%p: bv64 = read_reg[{this}, bv64]
            write_mem[bv64, le, align=1] %p, {OTHER_TABLE}:bv64
            ret"))?);
        let target = case.execute(abi,true,false)?.expect("constructed dispatch");
        assert_eq!(target,at(SECOND_1));
        case.code.remove(&at(IMPORT));
        for opt in [false,true] {
            let row = case.prove(abi,opt)?;
            if offset == 0 { assert_eq!(row.targets,[target.into()]); }
            else { assert_eq!(row.completeness,Completeness::Open); }
        }
    }
    Ok(())
}

#[test]
fn opaque_secondary_constructor_cannot_preserve_a_direct_primary() -> Result<(),String> {
    let abi = &arch_common::abi::WIN64;
    let this = abi.args[0].0;
    let mut case = WorldCase::new(Forward,abi)?;
    case.code.insert(at(FACTORY),function(&format!("call 0:bv32, {ALLOC}:bv64, born
      born:
        %p: bv64 = read_reg[0, bv64]
        write_mem[bv64, le, align=1] %p, {TABLE}:bv64
        write_reg[{this}, bv64] %p
        call 0:bv32, {CTOR}:bv64, done
      done:
        write_reg[0, bv64] %p
        ret"))?);
    // The branch variant has no uniform secondary stamp, so constructor()
    // cannot supply a witness. Its opaque effect is just as real.
    for branch in ["", "%flag: bv1 = read_reg[19, bv1]\nbr_if %flag, install, helper\ninstall:"] {
        case.code.insert(at(CTOR),function(&format!("%p: bv64 = read_reg[{this}, bv64]
            {branch}
            %sub: bv64 = add %p, 320:bv64
            write_mem[bv64, le, align=1] %sub, {OTHER_TABLE}:bv64
            jump helper
          helper:
            write_reg[{this}, bv64] %p
            call 0:bv32, {IMPORT}:bv64, done
          done: ret"))?);
        for forwarded in [false,true] {
            if forwarded {
                let body = case.code.remove(&at(CTOR)).expect("constructor");
                case.code.insert(at(HELPER),body);
                case.code.insert(at(CTOR),function(&format!("%p: bv64 = read_reg[{this}, bv64]
                    write_reg[{this}, bv64] %p
                    call 0:bv32, {HELPER}:bv64, end
                  end: ret"))?);
            }
            case.code.insert(at(IMPORT),function(&format!("%p: bv64 = read_reg[{this}, bv64]
                write_mem[bv64, le, align=1] %p, {OTHER_TABLE}:bv64
                ret"))?);
            assert_eq!(case.execute(abi,true,false)?,Some(at(SECOND_1)));
            case.code.remove(&at(IMPORT));
            for opt in [false,true] { assert_eq!(case.prove(abi,opt)?.completeness,Completeness::Open); }
        }
    }
    Ok(())
}

#[test]
fn secondary_constructor_preserves_only_untouched_primary_stores() -> Result<(),String> {
    let abi = &arch_common::abi::WIN64;
    let this = abi.args[0].0;
    for shape in [Forward,SecondaryBase] {
        let mut case = WorldCase::new(shape,abi)?;
        case.code.insert(at(FACTORY),function(&format!("call 0:bv32, {ALLOC}:bv64, born
          born:
            %p: bv64 = read_reg[0, bv64]
            write_mem[bv64, le, align=1] %p, {TABLE}:bv64
            write_reg[{this}, bv64] %p
            call 0:bv32, {CTOR}:bv64, done
          done:
            write_reg[0, bv64] %p
            ret"))?);
        for overwrite in [false,true] {
            let kill = if overwrite { "%byte: bv64 = add %p, 1:bv64\nwrite_mem[bv8, le, align=1] %byte, 65:bv8" } else { "" };
            case.code.insert(at(CTOR),function(&format!("%p: bv64 = read_reg[{this}, bv64]
                %sub: bv64 = add %p, 320:bv64
                write_mem[bv64, le, align=1] %sub, {OTHER_TABLE}:bv64
                {kill}
                ret"))?);
            let target = case.execute(abi,true,false)?.expect("constructed");
            let row = case.prove(abi,false)?;
            if overwrite {
                assert_eq!(target,at(SECOND_1));
                assert!(!row.targets.contains(&at(FIRST_1).into()));
                if shape == Forward { assert_eq!(row.completeness,Completeness::Open); }
            } else {
                assert_eq!(row.targets,[target.into()]);
                assert!(row.evidence.installed.is_some());
                assert_eq!(row.evidence.writers[0].function,at(if shape == Forward {FACTORY} else {CTOR}).into());
            }
        }
    }
    Ok(())
}

#[test]
fn mixed_installations_and_singleton_initializers() -> Result<(),String> {
    let abi = &arch_common::abi::WIN64;
    let this = abi.args[0].0;
    for (shape,offset,expected) in [(Forward,320,FIRST_1),(SecondaryBase,0,SECOND_1)] {
        let mut case = WorldCase::new(shape,abi)?;
        case.code.insert(at(FACTORY),function(&format!("call 0:bv32, {ALLOC}:bv64, born
          born:
            %p: bv64 = read_reg[0, bv64]
            write_reg[{this}, bv64] %p
            call 0:bv32, {CTOR}:bv64, built
          built:
            %field: bv64 = add %p, {offset}:bv64
            write_mem[bv64, le, align=1] %field, {}:bv64
            write_reg[0, bv64] %p
            ret",if offset == 0 {OTHER_TABLE} else {TABLE}))?);
        assert_eq!(case.execute(abi,true,false)?,Some(at(expected)));
        let row = case.prove(abi,false)?;
        assert_eq!(row.targets,[at(expected).into()]);
        assert!(row.evidence.installed.is_some());
        assert_eq!(row.evidence.writers[0].function,at(CTOR).into());
    }
    let mut case = WorldCase::new(Singleton,abi)?;
    case.forwarded()?;
    let init = SIBLING.to_le_bytes();
    let spans = [(CELL,init.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    assert_eq!(case.prove_initial(abi,true,Some(&image))?.completeness,Completeness::Open);
    case.code.insert(at(HELPER),function(&format!("write_mem[bv8, le, align=1] {}:bv64, 24:bv8\nret",CELL+1))?);
    assert_eq!(case.prove(abi,true)?.completeness,Completeness::Open);
    Ok(())
}

#[test]
fn primary_secondary_and_other_receiver_live_epochs() -> Result<(),String> {
    let abi = &arch_common::abi::WIN64;
    let (this,alias) = (abi.args[0].0,abi.args[1].0);
    for (shape,offset,slot,open) in [
        (CleanupMethod,0,0,false), (CleanupMethod,320,0,false), (Forward,320,0,false),
        (Virtual,0,16,false), (Virtual,0,16,true),
    ] {
        let other = shape == Virtual;
        let mut case = WorldCase::new(shape,abi)?;
        case.forwarded()?;
        let (prepare,receiver) = if open {
            ("",format!("{SIBLING}:bv64"))
        } else if other {
            ("%sibling: bv64 = read_reg[3, bv64]","%sibling".into())
        } else { ("","%sub".into()) };
        case.code.insert(at(OWNER),function(&format!("{prepare}
            call 0:bv32, {OUTER}:bv64, live
          live:
            %obj: bv64 = read_reg[0, bv64]
            %sub: bv64 = add %obj, {offset}:bv64
            %vt: bv64 = read_mem[bv64, le, align=1] {receiver}
            %where: bv64 = add %vt, {slot}:bv64
            %method: bv64 = read_mem[bv64, le, align=1] %where
            write_reg[{this}, bv64] {receiver}
            write_reg[{alias}, bv64] %obj
            call 0:bv32, %method, later
          later:
            %v: bv64 = read_mem[bv64, le, align=1] %obj
            %slot: bv64 = add %v, 8:bv64
            %target: bv64 = read_mem[bv64, le, align=1] %slot
            write_reg[{this}, bv64] %obj
            call 0:bv32, %target, end
          end: ret"))?);
        for conflict in [false,true] {
            let target = if other {FIRST_2} else {REUSE};
            let method = if conflict {format!("%p: bv64 = read_reg[{alias}, bv64]
                write_mem[bv64, le, align=1] %p, {OTHER_TABLE}:bv64
                ret")} else {String::from("ret")};
            case.code.insert(at(target),function(&method)?);
            let actual = case.execute(abi,true,false)?.expect("final dispatch");
            assert_eq!(actual,at(if conflict {SECOND_1} else {FIRST_1}));
            assert_eq!(case.prove(abi,false)?.completeness,Completeness::Open);
            let row = case.prove(abi,true)?;
            let crosses = !open && (other || offset > 0 && shape == CleanupMethod);
            if crosses && !conflict {
                assert_eq!(row.completeness,Completeness::Corroborated,"{shape:?} {row:?}");
                assert_eq!(row.targets,[actual.into()]);
                assert!(row.evidence.conditions.observed_vptr_stability);
                let table = if other {TABLE} else {OTHER_TABLE};
                assert_eq!(row.evidence.installed.expect("epoch").crossings,
                    [crate::LiveCall::Virtual {block:1,slot,table,target:at(target).into()}]);
            } else {
                assert_eq!(row.completeness,Completeness::Open,"{shape:?} {row:?}");
                if crosses {
                    MUTANT.set(Some(Mutant::VirtualConflict));
                    let changed = case.prove(abi,true);
                    MUTANT.set(None);
                    assert_eq!(changed?.targets,[at(FIRST_1).into()]);
                }
            }
        }
        // Retirement through a local method wrapper, even with no
        // formal-relative writes in the linked summary.
        if !open && (other || offset > 0 && shape == CleanupMethod) {
            use ir_analysis::effects::{ExportSummary,Effects};
            let method = if other {FIRST_2} else {REUSE};
            case.code.insert(at(method),function(&format!("call 0:bv32, {IMPORT}:bv64, end\nend: ret"))?);
            case.code.insert(at(IMPORT),function(&format!(
                "write_mem[bv64, le, align=1] {OBJECT}:bv64, {OTHER_TABLE}:bv64\nret"))?);
            assert_eq!(case.execute(abi,true,false)?,Some(at(SECOND_1)));
            case.code.remove(&at(IMPORT));
            let (_,scheme) = ExportSummary::opaque_declared(abi).import(&[])?;
            let summary = ExportSummary::new(&Effects {may_retire:true,..Default::default()},&scheme);
            assert_eq!(case.prove_linked(abi,true,None,Some(summary.clone()))?.completeness,Completeness::Open);
            MUTANT.set(Some(Mutant::VirtualConflict));
            let changed = case.prove_linked(abi,true,None,Some(summary));
            MUTANT.set(None);
            assert_eq!(changed?.targets,[at(FIRST_1).into()]);
        }
    }
    Ok(())
}

#[test]
fn remapped_constructor_and_linked_writes_invalidate_the_primary_stamp() -> Result<(),String> {
    use ir_analysis::effects::{Effects,ExportSummary,MemoryRegion,RegionBase};
    let abi = &arch_common::abi::WIN64;
    let (this,other) = (abi.args[0].0,abi.args[1].0);
    let mut case = WorldCase::new(Forward,abi)?;
    case.forwarded()?;
    case.code.insert(at(FACTORY),function(&format!("call 0:bv32, {ALLOC}:bv64, born
      born:
        %p: bv64 = read_reg[0, bv64]
        write_mem[bv64, le, align=1] %p, {TABLE}:bv64
        write_reg[{this}, bv64] 0:bv64
        write_reg[{other}, bv64] %p
        call 0:bv32, {CTOR}:bv64, done
      done:
        write_reg[0, bv64] %p
        ret"))?);
    case.code.insert(at(CTOR),function(&format!("%p: bv64 = read_reg[{other}, bv64]
        write_reg[{this}, bv64] %p
        call 0:bv32, {HELPER}:bv64, end
      end: ret"))?);
    for linked in [false,true] {
        let installation = if linked {String::new()} else {format!("%sub: bv64 = add %p, 320:bv64
            write_mem[bv64, le, align=1] %sub, {OTHER_TABLE}:bv64")};
        case.code.insert(at(HELPER),function(&format!("%p: bv64 = read_reg[{this}, bv64]
            {installation}
            write_reg[{this}, bv64] %p
            call 0:bv32, {IMPORT}:bv64, done
          done: ret"))?);
        case.code.insert(at(IMPORT),function(&format!("%p: bv64 = read_reg[{this}, bv64]
            write_mem[bv64, le, align=1] %p, {OTHER_TABLE}:bv64
            ret"))?);
        assert_eq!(case.execute(abi,true,false)?,Some(at(SECOND_1)));
        case.code.remove(&at(IMPORT));
        let (_,scheme) = ExportSummary::opaque_declared(abi).import(&[])?;
        let mut effects = Effects::default();
        effects.memory_writes.insert(MemoryRegion {base:RegionBase::Register(abi.args[0]),offset:0,
            arithmetic:ir_analysis::stride::AddressArithmetic::Native,address_width:Width::B64,width:Width::B64,stride:None});
        let summary = linked.then(|| ExportSummary::new(&effects,&scheme));
        for opt in [false,true] {
            let row = case.prove_linked(abi,opt,None,summary.clone())?;
            assert_eq!(row.completeness,Completeness::Open,"linked={linked}: {row:?}");
        }
        MUTANT.set(Some(if linked {Mutant::LinkedProjection} else {Mutant::ConstructorFormal}));
        let changed = case.prove_linked(abi,true,None,summary);
        MUTANT.set(None);
        assert_eq!(changed?.targets,[at(FIRST_1).into()],"linked={linked}");
    }
    Ok(())
}

#[test]
fn concrete_dispatch_kills_return_prover_mutants() -> Result<(),String> {
    let abi = &arch_common::abi::WIN64;
    for (shape,mutant) in [(Delete,Mutant::Retirement),(CleanupMethod,Mutant::Retirement),
        (Replace,Mutant::Replacement),(SecondaryBase,Mutant::SecondaryBase),
        (Short,Mutant::Prefix),(NullOnly,Mutant::NullReturn)] {
        let mut case = WorldCase::new(shape,abi)?;
        case.forwarded()?;
        let traces = [case.execute(abi,false,false)?,case.execute(abi,true,false)?];
        let witnessed = |r:&IndirectRecord| r.targets.iter().all(|&pc| traces.contains(&Some(pc.into())));
        assert!(witnessed(&case.prove(abi,true)?));
        MUTANT.set(Some(mutant));
        let changed = case.prove(abi,true);
        MUTANT.set(None);
        let row = changed?;
        assert_eq!(row.completeness,Completeness::Corroborated,"inactive {shape:?}: {row:?}");
        assert!(row.evidence.installed.is_some(), "unrelated prover for {shape:?}");
        assert!(!witnessed(&row),"surviving {shape:?}: {row:?} vs {traces:?}");
    }
    Ok(())
}
