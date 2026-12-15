//! Differential checks over verified L1. The concrete side has no access to
//! slices, recovered coordinates, call summaries, or inferred target sets.
use super::*;
use ir_analysis::project::Allocation;
use ir_core::ast::{Bits, Function, Operand, Term};
use ir_eval::{Executable, Exit, Step, memory::Ram};

const OWNER: u64 = 0x100;
const ALLOC: u64 = 1;
const CTOR: u64 = 2;
const HELPER: u64 = 3;
const REUSE: u64 = 6;
const FIRST_1: u64 = 0x1_0000_0200;
const FIRST_2: u64 = 0x1_0000_0210;
const FIRST_3: u64 = 0x1_0000_0220;
const SECOND_1: u64 = 0x2_0000_0300;
const SECOND_2: u64 = 0x2_0000_0310;
const SECOND_3: u64 = 0x2_0000_0320;
const TARGETS: [u64; 6] = [FIRST_1, FIRST_2, FIRST_3, SECOND_1, SECOND_2, SECOND_3];
const TABLE: u64 = 0x4000;
const OTHER_TABLE: u64 = 0x4100;
const HIGH_TABLE: u64 = u64::MAX - 7;
const OBJECT: u64 = 0x1000;
const SIBLING: u64 = 0x1800;
const STACK: u64 = 0x3008;

fn function(text: &str) -> Result<Function, String> {
    parse(&format!("fn @local() -> () {{ entry: {text} }}"))
}

fn allocator(abi: &Abi<'_>) -> Allocation {
    Allocation::Allocate { bytes: abi.args[0].0, count: None, result: abi.results[0].0,
        nullable: false, zeroed: false, exclusive: true }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Handle { This, Other, Stack, Literal, Birth, Opaque, Load }
use Handle::*;

// Method walks protect each matching formal separately. The non-frame
// load is captured before allocation, and before publication of the local.
// The opaque call can return any forwarded pointer, including the local.
fn worlds() -> Vec<[u64; 7]> {
    let mut worlds = Vec::new();
    for this in [OBJECT, TABLE] {
        for other in [SIBLING, OBJECT, TABLE] {
            for loaded in [0x800, TABLE, 0x900] {
                if loaded == this || loaded == other { continue; }
                let birth = 0x2000;
                for opaque in [this, other, STACK, STACK - 16, TABLE, birth, loaded] {
                    worlds.push([this, other, STACK, TABLE, birth, opaque, loaded]);
                }
            }
        }
    }
    worlds
}

// Precision is a separate obligation. For instance, a literal write is
// conservative even when its address never equals SP in any of our worlds.
fn precision(writer: Handle, receiver: Handle, exact: bool, ctor: bool) -> Option<bool> {
    if !exact {
        return (receiver == Birth && matches!(writer, This | Other | Stack | Literal)).then_some(false);
    }
    if writer == receiver { return Some(true); }
    match (writer, receiver) {
        (This, Other) | (Other, This) if ctor => None,
        (Opaque, _) | (_, Opaque) | (Birth, Load) | (Load, Birth) => None,
        (Literal, Birth) | (Stack | Birth, Literal) => Some(false),
        (Literal, _) | (_, Literal) => None,
        _ => Some(false),
    }
}

#[test]
fn cartesian_aliases_and_writer_identities() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    let f = function("%loaded: bv64 = read_mem[bv64, le, align=1] 0x800:bv64
        %entry: bv64 = read_reg[4, bv64]
        %pushed: bv64 = sub %entry, 8:bv64
        write_reg[4, bv64] %pushed
        %a: bv64 = read_reg[1, bv64]
        %b: bv64 = read_reg[2, bv64]
        %condition: bv1 = read_reg[19, bv1]
        %either: bv64 = select %condition, %a, %b
        write_reg[1, bv64] 512:bv64
        call 0:bv32, 1:bv64, next
      next:
        %result: bv64 = read_reg[0, bv64]
        %sp: bv64 = read_reg[4, bv64]
        write_reg[1, bv64] %result
        write_reg[2, bv64] %loaded
        %cell: bv64 = sub %sp, 16:bv64
        write_reg[8, bv64] %cell
        write_reg[9, bv64] %either
        write_mem[bv64, le, align=1] %cell, 1:bv64
        call 0:bv32, 3:bv64, exit
      exit:
        %late: bv64 = read_mem[bv64, le, align=1] 0x808:bv64
        write_reg[0, bv64] %late
        ret")?;
    let owner = at(OWNER);
    let mut item = local_function(owner, &f, abi);
    let body = item.flow.as_mut().expect("collected flow body");
    let facts = flow::fresh::analyze(owner, &f, body, abi, FrameContract::AbiPrivateLocals,
        &flow::fresh::Environment { regions: &[], method: &|_, _| None, buffer: &|_| false, preservation: &|_, _| None },
        |a| (a == at(ALLOC)).then(|| flow::fresh::Source::Declared(allocator(abi))), |_, _| false, |_| Err("no_body"));
    for (id, proof) in facts.exclusive_results { body.blocks[id.0 as usize].exclusive_result = Some(proof); }
    let caller = local_abi(at(4), "call 0:bv32, 256:bv64, exit\nexit: ret", abi)?.flow.expect("caller flow body");
    let catalog = [item];
    let image = ReadOnlyImage::new(&[])?;
    let prefixes = BTreeMap::new();
    let world = test_world(&catalog, &image, &prefixes);
    let body = world.bodies[&owner].0;
    let store = &body.blocks[1].stores[0];
    let interval = store.local.expect("local interval");
    assert_eq!((interval.start(), interval.end()), (-16, -8));
    let local = STACK - 16..STACK - 8;
    let before = Base::Load(At { block: BlockId(0), index: 0 });
    let after = Base::Load(At { block: BlockId(2), index: 0 });
    let handles = [(This, Base::Entry(abi.args[0])), (Other, Base::Entry(abi.args[1])),
        (Stack, Base::Entry(abi.stack_pointer)), (Literal, Base::Static(TABLE)),
        (Birth, Base::Result(BlockId(0), abi.results[0])), (Opaque, Base::Result(BlockId(1), abi.results[0])),
        (Load, before)];
    let worlds = worlds();
    for (writer, a) in handles {
        if writer != Stack {
            let disjoint = worlds.iter().all(|w| !local.contains(&w[writer as usize]));
            assert_eq!(body.disjoint_local(store, a), disjoint, "{writer:?}");
        }
        for (receiver, b) in handles {
            for offset in [0, 8, 24] {
                let p = Path::new(a).shift(offset, abi.pointer_width).expect("writer field");
                let q = Path::new(b).shift(offset, abi.pointer_width).expect("receiver field");
                let same = writers::oracle_same_cell(&world, (owner, p), (owner, q));
                assert_eq!(same, writer == receiver, "{writer:?} -> {receiver:?} +{offset}");
                for exact in [true, false] {
                    for ctor in [true, false] {
                        let actual = immutable::oracle_relation(body, ctor.then_some((&caller, &caller.blocks[0])), abi, p, exact, q);
                        if let Some(equal) = actual {
                            for w in &worlds {
                                if !ctor && w[This as usize] == w[Other as usize] { continue; }
                                let dest = w[receiver as usize].wrapping_add_signed(offset);
                                let src = w[writer as usize].wrapping_add_signed(offset);
                                assert_eq!(src == dest, equal, "{writer:?} -> {receiver:?} +{offset} {w:?}");
                                if !exact {
                                    assert_eq!(offset as u64 == dest, equal, "null +{offset} -> {receiver:?} {w:?}");
                                }
                            }
                        }
                        assert_eq!(actual, precision(writer, receiver, exact, ctor),
                            "{writer:?} -> {receiver:?} +{offset} exact={exact} ctor={ctor}");
                    }
                }
            }
        }
    }
    // A real displaced null arm can reach the literal exactly.
    let shifted = Path::new(Base::Entry(abi.args[0])).shift(TABLE as i64, abi.pointer_width).expect("literal displacement");
    assert_eq!(immutable::oracle_relation(body, None, abi, shifted, false, Path::new(Base::Static(TABLE))), None);

    // Publish the exact interval through the third actual. The helper is
    // free to put its address into the cell observed by the second load.
    let mut ram = Ram { bytes: vec![0; STACK as usize + 8], ..Default::default() };
    put(&mut ram, 0x800, SIBLING);
    for (reg, value) in [(4, STACK), (1, OBJECT), (2, SIBLING)] {
        ram.regs.insert(RegId(reg), Bits::from_u64(Width::B64, value));
    }
    ram.regs.insert(RegId(19), Bits::from_u64(Width::B1, 1));
    let mut run = Executable::new(&f)?.start(&[])?;
    loop {
        match run.step(&mut ram)? {
            Step::Advanced(_) => {}
            Step::Exit(Exit::Call(pc)) => {
                if pc == at(ALLOC) {
                    ram.regs.insert(RegId(0), Bits::from_u64(Width::B64, 0x2000));
                } else {
                    assert_eq!(pc, at(HELPER));
                    let published = ram.regs[&abi.args[2]].low_u64();
                    assert_eq!(published, local.start);
                    assert_eq!(get(&ram, published), 1);
                    assert_eq!(ram.regs[&abi.args[1]].low_u64(), get(&ram, 0x800));
                    put(&mut ram, 0x808, published);
                }
                let sp = ram.regs[&abi.stack_pointer].low_u64();
                ram.regs.insert(abi.stack_pointer, Bits::from_u64(Width::B64, sp + 8));
            }
            Step::Exit(Exit::Return(_)) => break,
            other => panic!("unexpected alias trace: {other:?}"),
        }
    }
    let late = ram.regs[&abi.results[0]].low_u64();
    assert!(local.contains(&late));
    assert!(!body.disjoint_local(store, after));
    Ok(())
}

#[test]
fn writer_coordinates_follow_actuals_and_displacements() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    let catalog = [
        local_abi(at(OWNER), "%x: bv64 = read_reg[1, bv64]
            %y: bv64 = read_reg[2, bv64]
            %field: bv64 = add %x, 8:bv64
            write_reg[1, bv64] %y
            write_reg[2, bv64] %field
            call 0:bv32, 3:bv64, done
          done: ret", abi)?,
        local_abi(at(HELPER), "ret", abi)?,
    ];
    let image = ReadOnlyImage::new(&[])?;
    let prefixes = BTreeMap::new();
    let world = test_world(&catalog, &image, &prefixes);
    let cell = |owner, reg, offset| (at(owner), Path { offset, ..Path::new(Base::Entry(RegId(reg))) });
    for (formal, actual, bias) in [(1, 2, 0), (2, 1, 8)] {
        for reg in [1, 2] {
            for offset in [8, 16, 24] {
                assert_eq!(writers::oracle_same_cell(&world, cell(HELPER, formal, 16), cell(OWNER, reg, offset)),
                    reg == actual && offset == 16 + bias, "formal={formal} reg={reg} offset={offset}");
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Case {
    Secondary, Merge, Retry, Partial, Rebind, Allocate, FreshPartial, External,
    Setter, Swapped, Constructor, Alias, Retire, Rsp, Rbp, Reassigned, Clobbered,
    FpEscape, FpAlias, FpSibling, FpJoin, FpConflict, FpRealign, Home, SharedHome, Narrow, Overflow,
}
use Case::*;

struct Program {
    case: Case,
    offset: u64,
    slot: u64,
    bodies: BTreeMap<Address, Function>,
}

impl Program {
    fn generate(case: Case, abi: &Abi<'_>, seed: u64) -> Result<Self, String> {
        let [field, depth, home, slot, ..] = seed.to_le_bytes();
        let offset = [8, 24, 320][usize::from(field % 3)];
        let depth = 16 + 8 * (depth % 4);
        let home = 8 + 8 * (home % if case == SharedHome { 3 } else { 4 });
        let slot = if case == Overflow { 8 } else { 8 * (1 + u64::from(slot % 3)) };
        let (a, b) = (abi.args[0].0, abi.args[1].0);
        let mut bodies = BTreeMap::new();
        let mut text = if matches!(case, Allocate | FreshPartial | External) {
            format!("write_reg[{a}, bv64] 512:bv64
                call 0:bv32, {ALLOC}:bv64, born
              born:
                %p: bv64 = read_reg[0, bv64]")
        } else {
            format!("%p: bv64 = read_reg[{a}, bv64]\n%q: bv64 = read_reg[{b}, bv64]")
        };
        let field = format!("%field: bv64 = add %p, {offset}:bv64");
        let stamp = format!("write_mem[bv64, le, align=1] %field, {TABLE}:bv64");
        let replace = format!("write_mem[bv64, le, align=1] %field, {OTHER_TABLE}:bv64");
        let mut receiver = "%field";
        let mut callback = false;
        match case {
            Setter | Swapped => {
                let (dst, payload) = if case == Swapped { (b, a) } else { (a, b) };
                bodies.insert(at(HELPER), function(&format!("%base: bv64 = read_reg[{dst}, bv64]
                    %value: bv64 = read_reg[{payload}, bv64]
                    %cell: bv64 = add %base, {offset}:bv64
                    write_mem[bv64, le, align=1] %cell, %value
                    ret"))?);
                // The displacement is identical in the two invocations.
                text.push_str(&format!("
                    write_reg[{dst}, bv64] %p
                    write_reg[{payload}, bv64] {FIRST_1}:bv64
                    call 0:bv32, {HELPER}:bv64, next
                  next:
                    write_reg[{dst}, bv64] %q
                    write_reg[{payload}, bv64] {SECOND_1}:bv64
                    call 0:bv32, {HELPER}:bv64, read
                  read:
                    %cell: bv64 = add %p, {offset}:bv64"));
                callback = true;
            }
            Constructor | Alias | Retire => {
                bodies.insert(at(CTOR), function(&format!("%p: bv64 = read_reg[{a}, bv64]
                    {field}
                    {stamp}
                    ret"))?);
                // Alias passes the same object in two different lanes.
                let actual = if case == Alias { "%p" } else { "%q" };
                let mut this = "%p";
                let helper = if case == Alias {
                    format!("%p: bv64 = read_reg[{b}, bv64]\n{field}\n{replace}\nret")
                } else if case == Retire {
                    // The subobject's reserved slot ends its lifetime. Its
                    // implementation installs a new table in the same bytes.
                    this = "%subobject";
                    bodies.insert(at(REUSE), function(&format!("%this: bv64 = read_reg[{a}, bv64]
                        write_mem[bv64, le, align=1] %this, {OTHER_TABLE}:bv64
                        ret"))?);
                    format!("%this: bv64 = read_reg[{a}, bv64]
                        %table: bv64 = read_mem[bv64, le, align=1] %this
                        %retire: bv64 = read_mem[bv64, le, align=1] %table
                        call 0:bv32, %retire, done
                      done: ret")
                } else { "ret".to_owned() };
                bodies.insert(at(HELPER), function(&helper)?);
                text.push_str(&format!("
                    call 0:bv32, {CTOR}:bv64, initialized
                  initialized:
                    %subobject: bv64 = add %p, {offset}:bv64
                    write_reg[{a}, bv64] {this}
                    write_reg[{b}, bv64] {actual}
                    call 0:bv32, {HELPER}:bv64, project
                  project:
                    %flag: bv1 = read_reg[19, bv1]
                    br_if %flag, merge(%p), merge(0:bv64)
                  merge(%chosen: bv64):
                    %null: bv1 = eq %chosen, 0:bv64
                    br_if %null, done, read
                  read:
                    %field: bv64 = add %chosen, {offset}:bv64"));
            }
            Rsp | Rbp | Reassigned | Clobbered | Home | SharedHome
            | FpEscape | FpAlias | FpSibling | FpJoin | FpConflict | FpRealign => {
                let incoming = matches!(case, Home | SharedHome);
                let (op, displacement) = if incoming { ("add", home) } else { ("sub", depth) };
                let fp = !incoming && case != Rsp;
                let setup = if fp { "write_reg[5, bv64] %sp" } else { "" };
                let anchor = if fp { "%fp" } else { "%sp" };
                let change = if case == Reassigned {
                    "%shift: bv64 = sub %sp, 64:bv64\nwrite_reg[5, bv64] %shift"
                } else if case == Clobbered {
                    "write_reg[5, bv64] 0x2800:bv64"
                } else if case == FpRealign {
                    "%aligned: bv64 = and %sp, 0xffffffffffffffe0:bv64\nwrite_reg[5, bv64] %aligned"
                } else { "" };
                let join = if matches!(case, FpJoin | FpConflict) {
                    let sub = if case == FpConflict { 64 } else { 0 };
                    format!("%test: bv1 = read_reg[19, bv1]
                        br_if %test, save, shift
                      shift:
                        %biased: bv64 = sub %sp, {sub}:bv64
                        write_reg[5, bv64] %biased
                        jump save
                      save:")
                } else { String::new() };
                let update = if case == FpEscape {
                    format!("write_mem[bv64, le, align=1] 0x800:bv64, %fp
                        %alias: bv64 = read_mem[bv64, le, align=1] 0x800:bv64
                        %addr: bv64 = sub %alias, {depth}:bv64
                        write_mem[bv64, le, align=1] %addr, %q")
                } else if matches!(case, FpSibling | FpAlias) {
                    let shift = if case == FpSibling { 8 } else { 0 };
                    format!("%addr: bv64 = sub %slot, {shift}:bv64\nwrite_mem[bv64, le, align=1] %addr, %q")
                } else { String::new() };
                let next = if case == SharedHome {
                    "%push: bv64 = sub %sp, 8:bv64\nwrite_reg[4, bv64] %push\ncall 0:bv32, 4:bv64, read"
                } else { "jump read" };
                text.push_str(&format!("
                    {field}
                    {stamp}
                    %sp: bv64 = read_reg[4, bv64]
                    %spill: bv64 = {op} %sp, {displacement}:bv64
                    {setup}
                    {join}
                    write_mem[bv64, le, align=1] %spill, %p
                    {change}
                    {next}
                  read:
                    %fp: bv64 = read_reg[5, bv64]
                    %slot: bv64 = {op} {anchor}, {displacement}:bv64
                    {update}
                    %copy: bv64 = read_mem[bv64, le, align=1] %slot
                    %via: bv64 = add %copy, {offset}:bv64"));
                receiver = "%via";
            }
            Merge | Retry => {
                text.push_str(&format!("\n{field}\n%cond: bv1 = read_reg[19, bv1]"));
                if case == Merge {
                    text.push_str(&format!("
                        br_if %cond, left, right
                      left: {stamp}
                        jump read
                      right: {replace}
                        jump read
                      read:"));
                } else {
                    text.push_str(&format!("
                        {stamp}
                        jump retry(%cond)
                      retry(%again: bv1): br_if %again, update, read
                      update: {replace}
                        jump retry(0:bv1)
                      read:"));
                }
            }
            Secondary | Partial | Rebind | Allocate | FreshPartial | External | Narrow | Overflow => {
                text.push_str(&format!("\n{field}"));
                if case == Secondary {
                    text.push_str(&format!("\nwrite_mem[bv64, le, align=1] %p, {OTHER_TABLE}:bv64"));
                }
                if case == Overflow {
                    text.push_str(&format!("\nwrite_mem[bv64, le, align=1] %field, {HIGH_TABLE}:bv64"));
                } else { text.push_str(&format!("\n{stamp}")); }
                if matches!(case, Partial | FreshPartial) {
                    text.push_str("
                        %byte: bv64 = add %field, 1:bv64
                        write_mem[bv8, le, align=1] %byte, 65:bv8");
                } else if case == Rebind {
                    text.push_str(&format!("\n{replace}"));
                }
                if case == External {
                    text.push_str(&format!("\nwrite_reg[{a}, bv64] %p\ncall 0:bv32, 5:bv64, read\nread:"));
                } else { text.push_str("\njump read\nread:"); }
            }
        }
        if !callback {
            text.push_str(&format!("
                %table: bv64 = read_mem[bv64, le, align=1] {receiver}
                %cell: bv64 = add %table, {slot}:bv64"));
        }
        if case == Narrow {
            text.push_str("\n%small: bv32 = read_mem[bv32, le, align=1] %cell\n%target: bv64 = zext[bv64] %small");
        } else {
            text.push_str("\n%target: bv64 = read_mem[bv64, le, align=1] %cell");
        }
        text.push_str("\ncall 0:bv32, %target, done\ndone: ret");
        bodies.insert(at(OWNER), function(&text)?);
        Ok(Self { case, offset, slot, bodies })
    }

    fn tables(&self) -> [[u64; 4]; 2] {
        let reserved = if self.case == Retire { REUSE } else { OWNER };
        [[reserved, FIRST_1, FIRST_2, FIRST_3], [OWNER, SECOND_1, SECOND_2, SECOND_3]]
    }

    fn helper(&self, callee: Address, ram: &mut Ram, abi: &Abi<'_>) -> Result<(), String> {
        let mut call = Executable::new(&self.bodies[&callee])?.start(&[])?;
        loop {
            match call.step(ram)? {
                Step::Advanced(_) => {}
                Step::Exit(Exit::Return(_)) => return Ok(()),
                Step::Exit(Exit::Call(target)) if callee == at(HELPER) && target == at(REUSE) => {
                    self.helper(target, ram, abi)?;
                    let sp = ram.regs[&abi.stack_pointer].low_u64();
                    ram.regs.insert(abi.stack_pointer, Bits::from_u64(Width::B64, sp + 8));
                }
                other => panic!("unexpected helper exit: {other:?}"),
            }
        }
    }

    fn execute(&self, abi: &Abi<'_>, branch: bool) -> Result<Trace, String> {
        let mut ram = Ram { bytes: vec![0; 0x4200], ..Ram::default() };
        for (reg, value) in [(abi.args[0], OBJECT), (abi.args[1], SIBLING),
            (abi.stack_pointer, STACK), (RegId(5), 0x2800)] {
            ram.regs.insert(reg, Bits::from_u64(Width::B64, value));
        }
        ram.regs.insert(RegId(19), Bits::from_u64(Width::B1, branch.into()));
        for (base, words) in [TABLE, OTHER_TABLE].into_iter().zip(self.tables()) {
            for (i, word) in words.into_iter().enumerate() { put(&mut ram, base + 8 * i as u64, word); }
        }
        put(&mut ram, 0, SECOND_1); // wrapped slot in the overflow case
        put(&mut ram, SIBLING + self.offset, OTHER_TABLE);
        // Both candidate non-frame coordinates contain a different receiver.
        for anchor in [STACK - 64, 0x2800, STACK & !31] {
            for depth in [16, 24, 32, 40] { put(&mut ram, anchor - depth, SIBLING); }
        }
        let mut machine = Executable::new(&self.bodies[&at(OWNER)])?.start(&[])?;
        for _ in 0..96 {
            let site = machine.site();
            let Step::Exit(exit) = machine.step(&mut ram)? else { continue };
            let Exit::Call(callee) = exit else {
                assert!(matches!(exit, Exit::Return(_)));
                return Ok(Trace { target: None, object: get(&ram, OBJECT + self.offset),
                    sibling: get(&ram, SIBLING + self.offset) });
            };
            let Some(Site::Term(block)) = site else { unreachable!() };
            if matches!(self.bodies[&at(OWNER)].blocks[block.0 as usize].term,
                Term::Call { target: Operand::Value(_), .. }) {
                return Ok(Trace { target: Some(callee), object: get(&ram, OBJECT + self.offset),
                    sibling: get(&ram, SIBLING + self.offset) });
            }
            let argument = ram.regs[&abi.args[0]].low_u64();
            match callee.pc {
                ALLOC => {
                    assert!(argument >= self.offset + 8);
                    ram.regs.insert(abi.results[0], Bits::from_u64(Width::B64, OBJECT));
                }
                CTOR | HELPER => self.helper(callee, &mut ram, abi)?,
                4 => {
                    let start = ram.regs[&abi.stack_pointer].low_u64() + 8;
                    for off in (0..abi.call_stack_home).step_by(8) {
                        put(&mut ram, start + u64::from(off), SIBLING);
                    }
                }
                5 => put(&mut ram, argument + self.offset, OTHER_TABLE),
                _ => panic!("unknown direct call: {callee:?}"),
            }
            let sp = ram.regs[&abi.stack_pointer].low_u64();
            ram.regs.insert(abi.stack_pointer, Bits::from_u64(Width::B64, sp + 8));
        }
        Err("object oracle exhausted its step bound".into())
    }

    fn analyze(&self, abi: &Abi<'_>, reverse: bool) -> Result<IndirectRecord, String> {
        let owner = at(OWNER);
        let mut catalog = Vec::new();
        let mut items = BTreeMap::new();
        let allocating = matches!(self.case, Allocate | FreshPartial | External);
        for (&entry, f) in &self.bodies {
            // The one-word extent still owns the incoming +8 spill, but
            // incorrectly excludes it from the outgoing home at entry SP.
            let mut stack_abi = *abi;
            if ignoring(Mutant::HomeExtent) { stack_abi.call_stack_home = 8; }
            let mut item = local_function(entry, f, &stack_abi);
            let body = item.flow.as_ref().expect("collected program");
            let mut observations = collected();
            item.wire.declared = allocating && entry == owner;
            for (n, block) in f.blocks.iter().enumerate() {
                let id = BlockId(n as u32);
                if let Term::Call { target, .. } = &block.term {
                    if let Operand::Imm(pc) = target { item.direct.push((id, at(pc.low_u64()))); }
                    else {
                        observations.sources.insert(id, entry.into());
                        let extension = (self.case == Narrow).then_some(ir_analysis::codeptr::Extension {
                            from: Width::B32, to: Width::B64, signed: false,
                        });
                        if entry == owner && !matches!(self.case, Setter | Swapped | Narrow) {
                            assert_eq!(body.dispatches[&id].offset, self.slot as i64, "{:?}", self.case);
                        }
                        if self.case == SharedHome && !ignoring(Mutant::HomeExtent) {
                            assert!(matches!(body.blocks[n].target_loss, Some((SliceFailure::Blocked(Blocker::StackEscapeVeto), _))));
                        }
                        if self.case == FpEscape {
                            assert!(matches!(body.blocks[n].target_loss, Some((SliceFailure::Blocked(Blocker::UnknownStackExtent), _))));
                        }
                        observations.facts.sites.push(IndirectSite { block: id, transfer: Some(Transfer::Context(entry.context)),
                            conditions: Default::default(), extension, origin: None });
                    }
                }
                for (i, inst) in block.insts.iter().enumerate() {
                    if let Op::WriteMem(access) = inst.op && access.width == Width::B64
                        && let Operand::Imm(k) = &inst.args[1] && matches!(k.low_u64(), TABLE | OTHER_TABLE | HIGH_TABLE) {
                        let site = Site::Inst(id, i);
                        let destination = body.blocks[n].stores.iter().find(|store| store.index == i)
                            .and_then(|store| store.address).expect("table destination");
                        observations.facts.table_stores.push((site, k.low_u64()));
                        observations.facts.table_store_offsets.push((site, destination.offset));
                    }
                }
            }
            if entry == at(CTOR) {
                item.wire.inputs.push(abi.args[0].0);
                item.wire.input_types.insert(abi.args[0].0, "ptr -> S0".into());
                item.wire.blocks = 1;
                item.wire.ops = f.blocks[0].insts.len() as u32;
            }
            items.insert(entry, observations);
            catalog.push(item);
        }
        for target in TARGETS.map(at) {
            items.insert(target, collected());
            catalog.push(CatalogEntry::new(target, String::new()));
        }
        if reverse { catalog.reverse(); }
        let indices: BTreeMap<_, _> = catalog.iter().enumerate().map(|(i,f)| (Address::from(f.wire.entry),i)).collect();
        let bytes = self.tables().map(|words| words.map(u64::to_le_bytes).concat());
        let high = OWNER.to_le_bytes();
        let wrapped = SECOND_1.to_le_bytes();
        let spans = [(0, wrapped.as_slice()), (TABLE, &bytes[0]), (OTHER_TABLE, &bytes[1]), (HIGH_TABLE, &high)];
        let image = ReadOnlyImage::new(&spans)?;
        let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
        let tables = [TABLE, OTHER_TABLE];
        let mut transport = Transport { all_image_roots: true, ..Default::default() };
        if allocating {
            let declared = BTreeMap::from([(at(ALLOC), function("ret")?)]);
            let allocators = BTreeMap::from([(at(ALLOC), allocator(abi))]);
            let options = crate::whole::BuildOptions { declared: Some(&declared), declared_allocators: Some(&allocators),
                immutable_vtables: &tables, frame_contract: FrameContract::AbiPrivateLocals, ..Default::default() };
            let groups = TARGETS.into_iter().chain([OWNER]).map(|pc| vec![indices[&at(pc)]]).collect::<Vec<_>>();
            transport.certify(options, abi, &joined, &items, &catalog, &groups, &indices, |a| self.bodies.get(&a).cloned());
            transport.facts.record_checks(&mut catalog, &indices);
        }
        if indices.contains_key(&at(CTOR)) {
            record_layouts(&mut catalog, &mut joined, abi, &image, &Default::default(), &indices);
        }
        resolve(&catalog, &items, &mut joined, abi, &image, None, None, &|_| Default::default(), transport);
        immutable::apply(&catalog, &indices, &tables, &mut joined, &items, abi, &Default::default(), &BTreeMap::new());
        Ok(joined.records.remove(&owner).expect("owner record").remove(0))
    }
}

#[test]
fn slot_geometry_rejects_modular_wrap_before_image_lookup() {
    let access = Access { width: Width::B64, endian: Endian::Little, align: 1 };
    for table in [HIGH_TABLE - 8, HIGH_TABLE] {
        let modular = table.wrapping_add(8);
        let representable = u128::from(table) + 8 + 8 <= 1u128 << 64;
        assert_eq!(flow::dispatch_word(table, 8, access, (64, false)), representable.then_some(modular));
    }
}

fn put(ram: &mut Ram, addr: u64, value: u64) {
    ram.bytes[addr as usize..addr as usize + 8].copy_from_slice(&value.to_le_bytes());
}

fn get(ram: &Ram, addr: u64) -> u64 {
    u64::from_le_bytes(ram.bytes[addr as usize..addr as usize + 8].try_into().expect("8-byte word"))
}

#[derive(Debug)]
struct Trace { target: Option<Address>, object: u64, sibling: u64 }

fn witnessed(row: &IndirectRecord, paths: &[Trace]) -> bool {
    row.targets.iter().all(|target| paths.iter().any(|trace| trace.target == Some(Address::from(*target))))
}

fn check(case: Case, abi: &Abi<'_>, seed: u64) -> Result<(), String> {
    let program = Program::generate(case, abi, seed)?;
    let paths = [program.execute(abi, false)?, program.execute(abi, true)?];
    let row = program.analyze(abi, false)?;
    assert_eq!(row, program.analyze(abi, true)?, "{case:?} seed={seed:x}");
    assert_ne!(row.completeness, Completeness::Exhaustive, "{case:?}");
    assert!(witnessed(&row, &paths), "{case:?} seed={seed:x} {paths:?} {row:?}");
    assert_eq!(row.completeness == Completeness::Corroborated, !row.targets.is_empty());
    let targets: BTreeSet<_> = paths.iter().filter_map(|trace| trace.target.map(Into::into)).collect();
    assert!(!targets.is_empty(), "{case:?}");
    let index = (program.slot / 8 - 1) as usize;
    for (branch, path) in paths.iter().enumerate() {
        let null = branch == 0 && matches!(case, Constructor | Alias | Retire);
        assert_eq!(path.target.is_none(), null, "{case:?} {path:?}");
        if matches!(case, Setter | Swapped) {
            assert_eq!((path.object, path.sibling, path.target), (FIRST_1, SECOND_1, Some(at(FIRST_1))));
            continue;
        }
        if matches!(case, Alias | Partial | FreshPartial | Retire | Rebind | External) {
            assert_eq!(path.object, OTHER_TABLE);
        }
        if null { continue; }
        let target = match case {
            Narrow => {
                let narrow = TARGETS[index] & u64::from(u32::MAX);
                assert_ne!(narrow, TARGETS[index]);
                narrow
            }
            Overflow => SECOND_1,
            Reassigned | Clobbered | SharedHome | Alias | Partial | FreshPartial | Retire | Rebind | External
            | FpAlias | FpEscape | FpRealign => TARGETS[index + 3],
            FpConflict if branch == 0 => TARGETS[index + 3],
            Merge if branch == 0 => TARGETS[index + 3],
            Retry if branch == 1 => TARGETS[index + 3],
            Secondary | Merge | Retry | Allocate | Constructor | Rsp | Rbp | Home | FpJoin | FpSibling | FpConflict => TARGETS[index],
            Setter | Swapped => unreachable!(),
        };
        assert_eq!(path.target, Some(at(target)), "{case:?} {path:?}");
    }
    // A plain flow witness reports the absolute slot in its writer;
    // constructor and fresh proofs additionally report a relative slot.
    if let Some(slot) = row.evidence.slot { assert_eq!(slot.offset, program.slot as i64); }
    if !matches!(case, Setter | Swapped) {
        for target in &row.targets {
            let table = if Address::from(*target).pc == TARGETS[index] { TABLE } else { OTHER_TABLE };
            assert!(row.evidence.writers.iter().any(|w| w.target == *target && w.base == table + program.slot),
                "{case:?} {row:?}");
        }
    }
    match case {
        Allocate => {
            assert!(row.evidence.fresh.is_some() && row.evidence.conditions.fresh_unaliased, "{row:?}");
            assert_eq!(row.evidence.slot.expect("dispatch slot").vptr, Some(program.offset as i64));
        }
        Constructor => {
            let proof = row.evidence.vptr_immutable_post_ctor.as_ref().unwrap_or_else(|| panic!("{row:?}"));
            assert_eq!(proof.installation.offset, program.offset as i64);
            assert_eq!(row.evidence.slot.expect("constructor slot").offset, program.slot as i64);
        }
        Setter | Swapped => assert!(row.evidence.writer_accounting.is_some(), "{case:?} {row:?}"),
        Rsp | Home | Rbp | FpJoin | FpSibling => assert!(row.evidence.conditions.stack_frame, "{case:?} {row:?}"),
        Merge | Retry | FpConflict => assert_eq!(targets.len(), 2),
        Secondary | Partial | Rebind | FreshPartial | External | Alias | Retire
        | FpAlias | FpEscape | FpRealign | Reassigned | Clobbered | SharedHome | Narrow | Overflow => {}
    }
    match case {
        Secondary | Merge | Rebind | Allocate | Setter | Swapped | Constructor | Rsp | Home | Rbp | FpJoin | FpSibling =>
            assert_eq!(row.targets.iter().copied().collect::<BTreeSet<_>>(), targets, "{case:?} {row:?}"),
        FpEscape | FpAlias | FpConflict | FpRealign | Reassigned | Clobbered | SharedHome | Narrow | Overflow
        | Partial | FreshPartial | External | Alias | Retire =>
            assert_eq!(row.completeness, Completeness::Open, "{case:?} {row:?}"),
        Retry => {} // A cyclic definition may also force abstention.
    }
    Ok(())
}

#[test]
fn concrete_heap_against_flow_catalog() -> Result<(), String> {
    let mut seed = 0xc28b_6493_12fd_e5a7u64;
    for abi in [&arch_x86::WIN64, &arch_x86::SYSV] {
        for case in [Secondary, Merge, Retry, Partial, Rebind, Allocate, FreshPartial, External,
            Setter, Swapped, Constructor, Alias, Retire, Rsp, Rbp, Reassigned, Clobbered, Home, SharedHome, Narrow, Overflow,
            FpEscape, FpAlias, FpSibling, FpJoin, FpConflict, FpRealign] {
            if matches!(case, Home | SharedHome) && abi.call_stack_home == 0 { continue; }
            for n in 0..9 {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                // Cross every field with every slot; vary the frame independently.
                check(case, abi, (seed & 0x00ff_ff00) | ((n / 3) << 24) | (n % 3))?;
            }
        }
    }
    Ok(())
}

#[test]
fn callback_can_publish_a_live_frame_register() -> Result<(), String> {
    use ir_eval::{Event, MachineEnv};

    #[derive(Default)]
    struct Host { ram: Ram, captured: Option<u64> }
    impl MachineEnv for Host {
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
            if matches!(event, Event::Barrier(_) | Event::Trap(_)) {
                self.captured = Some(self.ram.regs[&RegId(5)].low_u64());
                self.ram.regs.remove(&RegId(5));
                return Ok(None);
            }
            self.ram.event(event)
        }
    }

    let abi = &arch_x86::WIN64;
    for callback in ["", "barrier[fence]", "trap[1]"] {
        // The callback precedes the reaching store. A backwards reload
        // walk stops at that store and cannot by itself see the escape.
        let f = function(&format!("%sp: bv64 = read_reg[4, bv64]
            %cell: bv64 = sub %sp, 16:bv64
            write_reg[5, bv64] %cell
            {callback}
            %push: bv64 = sub %sp, 104:bv64
            write_reg[4, bv64] %push
            write_mem[bv64, le, align=1] %cell, {FIRST_1}:bv64
            call 0:bv32, {HELPER}:bv64, reload
          reload:
            %target: bv64 = read_mem[bv64, le, align=1] %cell
            call 0:bv32, %target, done
          done: ret"))?;
        let mut host = Host::default();
        host.ram.bytes.resize(STACK as usize, 0);
        host.ram.regs.insert(abi.stack_pointer, Bits::from_u64(Width::B64, STACK));
        let mut run = Executable::new(&f)?.start(&[])?;
        let target = loop {
            match run.step(&mut host)? {
                Step::Advanced(_) => {}
                Step::Exit(Exit::Call(pc)) if pc == at(HELPER) => {
                    if let Some(cell) = host.captured { put(&mut host.ram, cell, SECOND_1); }
                    host.ram.regs.insert(abi.stack_pointer, Bits::from_u64(Width::B64, STACK - 96));
                }
                Step::Exit(Exit::Call(pc)) => break pc,
                other => panic!("unexpected exit: {other:?}"),
            }
        };
        let body = local_function(at(OWNER), &f, abi).flow.expect("retained body");
        let reload = &body.blocks[1];
        if callback.is_empty() {
            assert_eq!(target, at(FIRST_1));
            assert_eq!(reload.target.expect("private reload").base, Base::Static(FIRST_1));
        } else {
            assert_eq!(target, at(SECOND_1));
            assert!(reload.target.is_none(), "{callback}: stale reload");
            assert!(body.stack_rejections.values().any(|r| r.reason == "exposed"));
        }
    }
    Ok(())
}

#[test]
fn exhausted_store_is_a_clobber_not_a_body_failure() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    for clobber in [false, true] {
        // The slow address is the same cell as the fast one. Only the
        // ordering of the two writes determines the concrete target.
        let fast = format!("write_mem[bv64, le, align=1] %p, {TABLE}:bv64");
        let slow = "write_mem[bv64, le, align=1] %alias, %other";
        let (first, last) = if clobber { (fast.as_str(), slow) } else { (slow, fast.as_str()) };
        let mut f = function(&format!("%p: bv64 = read_reg[1, bv64]
            write_reg[3, bv64] 0:bv64
            %alias: bv64 = read_reg[1, bv64]
            %other: bv64 = read_reg[2, bv64]
            {first}
            {last}
            %v: bv64 = read_mem[bv64, le, align=1] %p
            %cell: bv64 = add %v, 8:bv64
            %target: bv64 = read_mem[bv64, le, align=1] %cell
            call 0:bv32, %target, done
          done: ret"))?;
        let ops = &mut f.blocks[0].insts;
        let padding = ops[1].clone();
        ops.splice(1..1, std::iter::repeat_n(padding, 1 << 15));
        let mut ram = Ram { bytes: vec![0; 0x4200], ..Ram::default() };
        for (reg, value) in [(1, OBJECT), (2, OTHER_TABLE)] {
            ram.regs.insert(RegId(reg), Bits::from_u64(Width::B64, value));
        }
        put(&mut ram, TABLE + 8, FIRST_1);
        put(&mut ram, OTHER_TABLE + 8, SECOND_1);
        let mut run = Executable::new(&f)?.start(&[])?;
        let observed = loop {
            match run.step(&mut ram)? {
                Step::Advanced(_) => {}
                Step::Exit(Exit::Call(pc)) => break pc,
                other => panic!("unexpected exit: {other:?}"),
            }
        };
        assert_eq!(observed, at(if clobber { SECOND_1 } else { FIRST_1 }));
        let body = local_function(at(OWNER), &f, abi).flow.expect("retained body");
        let block = &body.blocks[0];
        let unknown = &block.stores[usize::from(clobber)];
        let site = At { block: BlockId(0), index: unknown.index };
        assert!(matches!(unknown.address_loss, Some((SliceFailure::Budget("slice_fuel"), pos)) if pos == site));
        assert!(unknown.address.is_none() && unknown.local.is_none());
        assert!(!body.conditional.contains_key(&site) && !body.store_bases.contains_key(&site));
        assert!(block.target.is_some() && block.stores[usize::from(!clobber)].address.is_some());
        let program = Program { case: Secondary, offset: 0, slot: 8, bodies: BTreeMap::from([(at(OWNER), f)]) };
        let row = program.analyze(abi, false)?;
        if clobber {
            assert_eq!(row.completeness, Completeness::Open, "{row:?}");
        } else {
            assert_eq!(row.targets, [observed.into()], "{row:?}");
        }
    }
    Ok(())
}

#[test]
fn counterexamples_kill_object_flow_mutants() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    for (case, mutant) in [(Alias, Mutant::Argument), (Secondary, Mutant::Field), (Swapped, Mutant::Invocation),
        (Rebind, Mutant::StrongUpdate), (Retire, Mutant::Retirement), (External, Mutant::Freshness),
        (Partial, Mutant::PartialStore), (SharedHome, Mutant::HomeExtent)] {
        let original = Program::generate(case, abi, 1)?;
        let paths = [original.execute(abi, false)?, original.execute(abi, true)?];
        assert!(witnessed(&original.analyze(abi, false)?, &paths), "{case:?}");
        MUTANT.set(Some(mutant));
        let result = original.analyze(abi, false);
        MUTANT.set(None);
        let weakened = result?;
        assert_eq!(weakened.completeness, Completeness::Corroborated, "inactive mutant {case:?}: {weakened:?}");
        assert!(!witnessed(&weakened, &paths), "surviving mutant {case:?}: {paths:?} {weakened:?}");
        let wrong = at(if matches!(case, Secondary | Swapped) { SECOND_1 } else { FIRST_1 });
        assert!(weakened.targets.contains(&wrong.into()), "{case:?} {weakened:?}");
        assert!(paths.iter().all(|path| path.target != Some(wrong)));
    }
    Ok(())
}
