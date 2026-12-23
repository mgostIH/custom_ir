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
                assert!(row.evidence.installed.is_some_and(|p| p.live_crossings().is_empty()));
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
                assert_eq!(row.evidence.installed.expect("epoch").live_crossings(),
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

#[test]
fn captured_target_resolves_without_optin_and_rejects_unsound_cases() -> Result<(), String> {
    const HELPER: u64 = 0x700;
    for abi in [&arch_common::abi::WIN64, &arch_common::abi::SYSV] {
        let this = abi.args[0].0;
        let run = |owner_body: &str, helper_body: &str, opt_in: bool, helper_unmodeled: bool, helper_retire: bool|
            -> Result<(IndirectRecord, BTreeMap<Address, Vec<IndirectRecord>>), String> {
            let mut case = WorldCase::new(Forward, abi)?;
            case.code.insert(at(HELPER), function(helper_body)?);
            case.code.insert(at(OWNER), function(owner_body)?);
            let mut items = BTreeMap::new();
            let mut catalog = Vec::new();
            let mut spans_buf = Vec::new();
            for &(addr, word) in &[
                (TABLE, REUSE), (TABLE + 8, FIRST_1), (TABLE + 16, FIRST_2),
                (OTHER_TABLE, REUSE), (OTHER_TABLE + 8, SECOND_1),
            ] {
                spans_buf.push((addr, word.to_le_bytes()));
            }
            let spans: Vec<_> = spans_buf.iter().map(|(a, b)| (*a, b.as_slice())).collect();
            let image = ReadOnlyImage::new(&spans)?;
            let word = |pc| match pc {
                TABLE | OTHER_TABLE => Some(at(REUSE)),
                n if n == TABLE + 8 => Some(at(FIRST_1)),
                n if n == TABLE + 16 => Some(at(FIRST_2)),
                n if n == OTHER_TABLE + 8 => Some(at(SECOND_1)),
                _ => None,
            };
            let loader = leaf::LeafVtables { word: &word, leaf_end: &|_| None };
            for (&owner, f) in &case.code {
                let mut item = local_function(owner, f, abi);
                let body = item.flow.as_ref().expect("flow");
                let mut evidence = collected();
                for (i, b) in body.blocks.iter().enumerate() {
                    let id = BlockId(i as u32);
                    for store in &b.stores {
                        if let (Some(a), Some(v)) = (store.address, store.value)
                            && let Base::Static(t @ (TABLE | OTHER_TABLE)) = v.base
                        {
                            let site = Site::Inst(id, store.index);
                            if let Some(source) = store.source { evidence.writer_sources.insert(site, source.into()); }
                            evidence.facts.table_stores.push((site, t));
                            evidence.facts.table_store_offsets.push((site, a.offset));
                        }
                    }
                    if b.indirect_call {
                        evidence.sources.insert(id, crate::Pc(0, owner.pc + i as u64));
                        evidence.facts.sites.push(IndirectSite {
                            forwarded: false, block: id, transfer: Some(Transfer::Context(owner.context)),
                            conditions: Default::default(), extension: None, origin: None,
                        });
                    }
                }
                item.analysis.edit_identity().blocks = f.blocks.len() as u32;
                item.analysis.edit_identity().ops = f.blocks.iter().map(|b| b.insts.len() as u32).sum();
                if owner == at(HELPER) {
                    if helper_unmodeled {
                        item.analysis.edit_local().unmodeled_here = true;
                        item.analysis.edit_local().unmodeled = true;
                    }
                    if helper_retire {
                        item.analysis.edit_machine().effects.may_retire = true;
                    }
                }
                for (bi, b) in f.blocks.iter().enumerate() {
                    if let ir_core::ast::Term::Call { target: ir_core::ast::Operand::Imm(ref t), .. } = b.term {
                        item.analysis.edit_call_facts().direct.push((
                            bi as u32,
                            at(t.low_u64()).into(),
                            Some(crate::Pc(0, owner.pc + bi as u64)),
                        ));
                    }
                }
                items.insert(owner, evidence);
                catalog.push(item);
            }
            for target in [REUSE, FIRST_1, FIRST_2, SECOND_1] { items.insert(at(target), collected()); }
            let mut joined = super::super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
                &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), Some(loader), None);
            let imports = BTreeSet::from([at(IMPORT)]);
            let mut transport = Transport { observed_vptr_stability: opt_in.then_some(&imports), ..Default::default() };
            transport.links = transport.bind(abi);
            resolve(&catalog, &items, &mut joined, abi, &image, None, Some(loader), &|_| Default::default(), transport);
            let rec = joined.records[&at(OWNER)].last().cloned().expect("dispatch record");
            Ok((rec, joined.records.clone()))
        };
        // Helper clobbers `obj->vptr` AFTER `vptr` was already captured into %vptr!
        let mutating_helper = format!(
            "%q: bv64 = read_reg[{this}, bv64]
             write_mem[bv64, le, align=1] %q, {OTHER_TABLE}:bv64
             ret"
        );
        // Pattern A: vptr loaded in capture block, slot loaded AFTER helper call.
        let captured_then_call = format!(
            "call 0:bv32, {OUTER}:bv64, cap
           cap:
             %obj: bv64 = read_reg[0, bv64]
             %vptr: bv64 = read_mem[bv64, le, align=1] %obj
             write_reg[{this}, bv64] %obj
             call 0:bv32, {HELPER}:bv64, use_it
           use_it:
             %slot: bv64 = add %vptr, 8:bv64
             %fn: bv64 = read_mem[bv64, le, align=1] %slot
             write_reg[{this}, bv64] %obj
             call 0:bv32, %fn, done
           done: ret"
        );
        // Positive: resolves WITHOUT observed_vptr_stability opt-in!
        let (row, _) = run(&captured_then_call, &mutating_helper, false, false, false)?;
        assert_eq!(row.completeness, Completeness::Corroborated, "{row:?}");
        assert_eq!(row.reason, Some(IndirectReason::InstalledTargetCaptured));
        assert!(!row.evidence.conditions.observed_vptr_stability);
        assert_eq!(row.targets, [at(FIRST_1).into()]);
        let load = row.evidence.installed.as_ref().expect("captured load");
        assert!(load.is_captured());
        assert_eq!(load.captured_crossings(), [crate::CapturedCrossing::Direct { block: 1, target: at(HELPER).into() }]);

        // Pattern B: both vptr and slot loaded BEFORE helper call terminating capture block.
        let slot_then_call = format!(
            "call 0:bv32, {OUTER}:bv64, cap
           cap:
             %obj: bv64 = read_reg[0, bv64]
             %vptr: bv64 = read_mem[bv64, le, align=1] %obj
             %slot: bv64 = add %vptr, 8:bv64
             %fn: bv64 = read_mem[bv64, le, align=1] %slot
             write_reg[{this}, bv64] %obj
             call 0:bv32, {HELPER}:bv64, use_it
           use_it:
             write_reg[{this}, bv64] %obj
             call 0:bv32, %fn, done
           done: ret"
        );
        let (row_b, _) = run(&slot_then_call, &mutating_helper, false, false, false)?;
        assert_eq!(row_b.completeness, Completeness::Corroborated, "{row_b:?}");
        assert_eq!(row_b.reason, Some(IndirectReason::InstalledTargetCaptured));
        assert!(!row_b.evidence.conditions.observed_vptr_stability);
        assert_eq!(row_b.targets, [at(FIRST_1).into()]);

        // Negative 1: unmodeled helper MUST stay Open.
        let (neg_unmod, _) = run(&captured_then_call, &mutating_helper, false, true, false)?;
        assert_eq!(neg_unmod.completeness, Completeness::Open, "{neg_unmod:?}");

        // Negative 2: retiring helper MUST stay Open.
        let (neg_retire, _) = run(&captured_then_call, &mutating_helper, false, false, true)?;
        assert_eq!(neg_retire.completeness, Completeness::Open, "{neg_retire:?}");

        // Negative 3: reload-after-call MUST stay Open (vptr read after mutating helper).
        let reload_after_call = format!(
            "call 0:bv32, {OUTER}:bv64, cap
           cap:
             %obj: bv64 = read_reg[0, bv64]
             write_reg[{this}, bv64] %obj
             call 0:bv32, {HELPER}:bv64, use_it
           use_it:
             %vptr: bv64 = read_mem[bv64, le, align=1] %obj
             %slot: bv64 = add %vptr, 8:bv64
             %fn: bv64 = read_mem[bv64, le, align=1] %slot
             write_reg[{this}, bv64] %obj
             call 0:bv32, %fn, done
           done: ret"
        );
        let (neg_reload, _) = run(&reload_after_call, &mutating_helper, false, false, false)?;
        assert_eq!(neg_reload.completeness, Completeness::Open, "{neg_reload:?}");

        // Negative 4a: pre-capture replacement with another vtable resolves via
        // LocalStampAssumingFieldsUnchanged to SECOND_1, never InstalledTargetCaptured.
        let pre_capture_replace = format!(
            "call 0:bv32, {OUTER}:bv64, cap
           cap:
             %obj: bv64 = read_reg[0, bv64]
             write_mem[bv64, le, align=1] %obj, {OTHER_TABLE}:bv64
             %vptr: bv64 = read_mem[bv64, le, align=1] %obj
             %slot: bv64 = add %vptr, 8:bv64
             %fn: bv64 = read_mem[bv64, le, align=1] %slot
             write_reg[{this}, bv64] %obj
             call 0:bv32, %fn, done
           done: ret"
        );
        let (neg_pre, _) = run(&pre_capture_replace, &mutating_helper, false, false, false)?;
        assert!(neg_pre.evidence.installed.is_none(), "{neg_pre:?}");
        assert_eq!(neg_pre.targets, [at(SECOND_1).into()], "{neg_pre:?}");

        // Negative 4b: pre-capture clobber with non-vtable MUST stay Open.
        let pre_capture_clobber = format!(
            "call 0:bv32, {OUTER}:bv64, cap
           cap:
             %obj: bv64 = read_reg[0, bv64]
             write_mem[bv64, le, align=1] %obj, 0:bv64
             %vptr: bv64 = read_mem[bv64, le, align=1] %obj
             %slot: bv64 = add %vptr, 8:bv64
             %fn: bv64 = read_mem[bv64, le, align=1] %slot
             write_reg[{this}, bv64] %obj
             call 0:bv32, %fn, done
           done: ret"
        );
        let (neg_pre_clobber, _) = run(&pre_capture_clobber, &mutating_helper, false, false, false)?;
        assert_eq!(neg_pre_clobber.completeness, Completeness::Open, "{neg_pre_clobber:?}");

        // Negative 5: post-capture unknown-address store MUST stay Open.
        let unknown_post_store = format!(
            "call 0:bv32, {OUTER}:bv64, cap
           cap:
             %obj: bv64 = read_reg[0, bv64]
             %vptr: bv64 = read_mem[bv64, le, align=1] %obj
             %slot: bv64 = add %vptr, 8:bv64
             %fn: bv64 = read_mem[bv64, le, align=1] %slot
             %ext: bv64 = read_reg[{this}, bv64]
             write_mem[bv64, le, align=1] %ext, 0:bv64
             write_reg[{this}, bv64] %obj
             call 0:bv32, %fn, done
           done: ret"
        );
        let (neg_store, _) = run(&unknown_post_store, &mutating_helper, false, false, false)?;
        assert_eq!(neg_store.completeness, Completeness::Open, "{neg_store:?}");

        // Negative 6: post-capture external import call MUST stay Open.
        let post_import = format!(
            "call 0:bv32, {OUTER}:bv64, cap
           cap:
             %obj: bv64 = read_reg[0, bv64]
             %vptr: bv64 = read_mem[bv64, le, align=1] %obj
             write_reg[{this}, bv64] %obj
             call 0:bv32, {IMPORT}:bv64, use_it
           use_it:
             %slot: bv64 = add %vptr, 8:bv64
             %fn: bv64 = read_mem[bv64, le, align=1] %slot
             write_reg[{this}, bv64] %obj
             call 0:bv32, %fn, done
           done: ret"
        );
        let (neg_imp, _) = run(&post_import, &mutating_helper, false, false, false)?;
        assert_eq!(neg_imp.completeness, Completeness::Open, "{neg_imp:?}");
    }
    Ok(())
}

#[test]
fn captured_target_linked_import_crossing_and_rejections() -> Result<(), String> {
    use ir_analysis::effects::{Effects, ExportSummary, MemoryRegion, Placement, RegionBase, Stride};
    use ir_analysis::stride::AddressArithmetic;
    let abi = &arch_common::abi::WIN64;
    let this = abi.args[0].0;
    let sp = abi.stack_pointer.0;
    let placed_entry = at(0x7e00_0000_0040);
    let placement = Placement { start: 0, end: 0x1000, window: 0x7e00_0000_0000 };
    let clean_scheme = {
        let mut wire = serde_json::to_value(ExportSummary::opaque_declared(abi)).map_err(|e| e.to_string())?;
        wire["interface"]["opaque"] = false.into();
        wire["interface"]["unmodeled"] = false.into();
        wire["interface"]["sp_exit"] = 8i64.into();
        wire["interface"]["declared_noreturn"] = false.into();
        serde_json::from_value::<ExportSummary>(wire).map_err(|e| e.to_string())?.import(&[])?.1
    };
    let run = |owner_body: &str, summary: Option<ExportSummary>, bind_source: bool| -> Result<IndirectRecord, String> {
        let mut case = WorldCase::new(Forward, abi)?;
        case.code.insert(at(OWNER), function(owner_body)?);
        let mut items = BTreeMap::new();
        let mut catalog = Vec::new();
        let mut spans_buf = Vec::new();
        for &(addr, word) in &[
            (TABLE, REUSE), (TABLE + 8, FIRST_1), (TABLE + 16, FIRST_2),
            (OTHER_TABLE, REUSE), (OTHER_TABLE + 8, SECOND_1),
        ] {
            spans_buf.push((addr, word.to_le_bytes()));
        }
        let spans: Vec<_> = spans_buf.iter().map(|(a, b)| (*a, b.as_slice())).collect();
        let image = ReadOnlyImage::new(&spans)?;
        let word = |pc| match pc {
            TABLE | OTHER_TABLE => Some(at(REUSE)),
            n if n == TABLE + 8 => Some(at(FIRST_1)),
            n if n == TABLE + 16 => Some(at(FIRST_2)),
            n if n == OTHER_TABLE + 8 => Some(at(SECOND_1)),
            _ => None,
        };
        let loader = leaf::LeafVtables { word: &word, leaf_end: &|_| None };
        for (&owner, f) in &case.code {
            let mut item = local_function(owner, f, abi);
            let body = item.flow.as_ref().expect("flow");
            let mut evidence = collected();
            for (i, b) in body.blocks.iter().enumerate() {
                let id = BlockId(i as u32);
                for store in &b.stores {
                    if let (Some(a), Some(v)) = (store.address, store.value)
                        && let Base::Static(t @ (TABLE | OTHER_TABLE)) = v.base
                    {
                        let site = Site::Inst(id, store.index);
                        if let Some(source) = store.source { evidence.writer_sources.insert(site, source.into()); }
                        evidence.facts.table_stores.push((site, t));
                        evidence.facts.table_store_offsets.push((site, a.offset));
                    }
                }
                if b.indirect_call {
                    evidence.sources.insert(id, crate::Pc(0, owner.pc + i as u64));
                    evidence.facts.sites.push(IndirectSite {
                        forwarded: false, block: id, transfer: Some(Transfer::Context(owner.context)),
                        conditions: Default::default(), extension: None, origin: None,
                    });
                }
            }
            item.analysis.edit_identity().blocks = f.blocks.len() as u32;
            item.analysis.edit_identity().ops = f.blocks.iter().map(|b| b.insts.len() as u32).sum();
            for (bi, b) in f.blocks.iter().enumerate() {
                if let ir_core::ast::Term::Call { target: ir_core::ast::Operand::Imm(ref t), .. } = b.term {
                    item.analysis.edit_call_facts().direct.push((
                        bi as u32,
                        at(t.low_u64()).into(),
                        Some(crate::Pc(0, owner.pc + bi as u64)),
                    ));
                }
            }
            items.insert(owner, evidence);
            catalog.push(item);
        }
        for target in [REUSE, FIRST_1, FIRST_2, SECOND_1] { items.insert(at(target), collected()); }
        let mut joined = super::super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), Some(loader), None);
        let imports = summary.as_ref().map(|s| BTreeMap::from([(at(IMPORT), (s.clone(), vec![placement]))]));
        let sources = bind_source.then(|| BTreeMap::from([(at(IMPORT), "lib.dll!helper".to_owned())]));
        let entries = BTreeMap::from([(at(IMPORT), at(0x40))]);
        let mut transport = Transport {
            imports: imports.as_ref(),
            sources: sources.as_ref(),
            entries: Some(&entries),
            ..Default::default()
        };
        transport.links = transport.bind(abi);
        if summary.is_some() && bind_source {
            assert_eq!(
                transport.links.captured_helpers.contains_key(&at(IMPORT)),
                summary.as_ref().is_some_and(|s| s.captured_helper_eligible(abi, &[placement]))
            );
            assert!(transport.links.methods.contains_key(&placed_entry));
        }
        resolve(&catalog, &items, &mut joined, abi, &image, None, Some(loader), &|_| Default::default(), transport);
        Ok(joined.records[&at(OWNER)].last().cloned().expect("dispatch record"))
    };
    let owner_body = format!(
        "call 0:bv32, {OUTER}:bv64, cap
       cap:
         %obj: bv64 = read_reg[0, bv64]
         %vptr: bv64 = read_mem[bv64, le, align=1] %obj
         %sp: bv64 = read_reg[{sp}, bv64]
         %tmp: bv64 = sub %sp, 16:bv64
         write_reg[{this}, bv64] %tmp
         call 0:bv32, {IMPORT}:bv64, use_it
       use_it:
         %slot: bv64 = add %vptr, 8:bv64
         %fn: bv64 = read_mem[bv64, le, align=1] %slot
         write_reg[{this}, bv64] %obj
         call 0:bv32, %fn, done
       done: ret"
    );
    // Positive: modeled clean import writing a scalar field through its stack-temp arg.
    let mut clean_eff = Effects::default();
    clean_eff.memory_writes.insert(MemoryRegion {
        base: RegionBase::Register(abi.args[0]), offset: 0,
        arithmetic: AddressArithmetic::Native, address_width: Width::B64, width: Width::B32, stride: None,
    });
    let row = run(&owner_body, Some(ExportSummary::new(&clean_eff, &clean_scheme)), true)?;
    assert_eq!(row.completeness, Completeness::Corroborated, "{row:?}");
    assert_eq!(row.reason, Some(IndirectReason::InstalledTargetCaptured));
    assert!(!row.evidence.conditions.observed_vptr_stability);
    assert!(row.evidence.conditions.linked_library);
    assert!(row.evidence.conditions.open_call_preservation);
    assert!(row.evidence.conditions.stack_frame);
    let load = row.evidence.installed.as_ref().expect("captured load");
    assert_eq!(load.captured_crossings(), [crate::CapturedCrossing::LinkedImport { block: 1, target: at(IMPORT).into(), entry: placed_entry.into() }]);

    // Positive: in-range global write stays wholly inside placement [0, 0x1000).
    let mut in_range_global = clean_eff.clone();
    in_range_global.memory_writes.insert(MemoryRegion {
        base: RegionBase::Global(0x800), offset: 0,
        arithmetic: AddressArithmetic::Native, address_width: Width::B64, width: Width::B32, stride: None,
    });
    assert_eq!(run(&owner_body, Some(ExportSummary::new(&in_range_global, &clean_scheme)), true)?.completeness, Completeness::Corroborated);

    // Negative cases: missing source binding, retiring, device_read, unknown_call, out-of-frame stack write, indexed arg write,
    // relocation-straddling global write, non-native stack address width.
    assert_eq!(run(&owner_body, Some(ExportSummary::new(&clean_eff, &clean_scheme)), false)?.completeness, Completeness::Open);
    let retiring = ExportSummary::new(&Effects { may_retire: true, ..clean_eff.clone() }, &clean_scheme);
    let dev_read = ExportSummary::new(&Effects { device_read: true, ..clean_eff.clone() }, &clean_scheme);
    let proved_rcpt = ExportSummary::new(&Effects { proved_receipt: true, ..clean_eff.clone() }, &clean_scheme);
    let unk_call = ExportSummary::new(&Effects { unknown_call: true, ..clean_eff.clone() }, &clean_scheme);
    let mut oob_stack = clean_eff.clone();
    oob_stack.memory_writes.insert(MemoryRegion {
        base: RegionBase::Stack, offset: 64,
        arithmetic: AddressArithmetic::Native, address_width: Width::B64, width: Width::B64, stride: None,
    });
    let mut straddle_stack = clean_eff.clone();
    straddle_stack.memory_writes.insert(MemoryRegion {
        base: RegionBase::Stack, offset: -4,
        arithmetic: AddressArithmetic::Native, address_width: Width::B64, width: Width::B64, stride: None,
    });
    let mut ret_slot_stack = clean_eff.clone();
    ret_slot_stack.memory_writes.insert(MemoryRegion {
        base: RegionBase::Stack, offset: 0,
        arithmetic: AddressArithmetic::Native, address_width: Width::B64, width: Width::B64, stride: None,
    });
    let mut narrow_stack_addr = clean_eff.clone();
    narrow_stack_addr.memory_writes.insert(MemoryRegion {
        base: RegionBase::Stack, offset: 8,
        arithmetic: AddressArithmetic::Native, address_width: Width::B32, width: Width::B32, stride: None,
    });
    let mut straddle_global = clean_eff.clone();
    straddle_global.memory_writes.insert(MemoryRegion {
        base: RegionBase::Global(0xffc), offset: 0,
        arithmetic: AddressArithmetic::Native, address_width: Width::B64, width: Width::B64, stride: None,
    });
    let never_returns = {
        let mut wire = serde_json::to_value(ExportSummary::new(&clean_eff, &clean_scheme)).map_err(|e| e.to_string())?;
        wire["returns"]["never"] = true.into();
        serde_json::from_value::<ExportSummary>(wire).map_err(|e| e.to_string())?
    };
    let bad_sp_exit = {
        let mut wire = serde_json::to_value(ExportSummary::new(&clean_eff, &clean_scheme)).map_err(|e| e.to_string())?;
        wire["interface"]["sp_exit"] = 16i64.into();
        serde_json::from_value::<ExportSummary>(wire).map_err(|e| e.to_string())?
    };
    let mut indexed = Effects::default();
    indexed.memory_writes.insert(MemoryRegion {
        base: RegionBase::Register(abi.args[0]), offset: 0,
        arithmetic: AddressArithmetic::Native, address_width: Width::B64, width: Width::B32,
        stride: Some(Stride { step: 4, index_bounds: Some((0, 4)) }),
    });
    for (label, bad) in [
        ("retiring", retiring),
        ("device_read", dev_read),
        ("proved_receipt", proved_rcpt),
        ("unknown_call", unk_call),
        ("oob_stack", ExportSummary::new(&oob_stack, &clean_scheme)),
        ("straddle_stack", ExportSummary::new(&straddle_stack, &clean_scheme)),
        ("ret_slot_stack", ExportSummary::new(&ret_slot_stack, &clean_scheme)),
        ("narrow_stack_addr", ExportSummary::new(&narrow_stack_addr, &clean_scheme)),
        ("straddle_global", ExportSummary::new(&straddle_global, &clean_scheme)),
        ("never_returns", never_returns),
        ("bad_sp_exit", bad_sp_exit),
        ("indexed", ExportSummary::new(&indexed, &clean_scheme)),
    ] {
        let res = run(&owner_body, Some(bad), true)?;
        assert_eq!(res.completeness, Completeness::Open, "{label}: {res:?}");
    }
    Ok(())
}
