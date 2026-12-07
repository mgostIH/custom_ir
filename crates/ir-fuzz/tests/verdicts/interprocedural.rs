//! Sampled falsification of the interprocedural summaries: generated call
//! graphs are executed concretely across their calls, and every activation is
//! held against what the module analysis exported for its function: return
//! values, register facts at each executed terminator, and the memory
//! footprint including everything its callees touched.

use std::collections::BTreeMap;

use arch_common::Abi;
use arch_gba::AAPCS;
use arch_mips::O32;
use ir_analysis::{
    Analysis,
    effects::{self, Effects, MemoryRegion, RegionBase},
    stride::AddressArithmetic,
    value::AbsVal,
};
use ir_core::{
    ast::{Bits, BlockId, ContextId, Function, RegId, Width},
    provenance::{Address, Site},
    text::parse,
};
use ir_eval::{Executable, Exit, Step, trace::Request};
use ir_fuzz::Rng;

use super::{DEEP_SEED, EVAL_FUEL, Effect, Entry, Host, Tally, covers, env_number};

const LEAF_A: u64 = 0x1000;
const LEAF_B: u64 = 0x2000;
const MID: u64 = 0x3000;
const TOP: u64 = 0x4000;
const MAX_DEPTH: usize = 16;

/// The machine a module is generated for: its registers and the objects its
/// pointers refer to.
struct Target {
    abi: &'static Abi<'static>,
    /// Register and address width.
    bits: u16,
    endian: &'static str,
    /// Pointer argument, scalar argument, index argument, result, a
    /// callee-saved register and the recursion counter.
    arg: u16,
    scalar: u16,
    index: u16,
    result: u16,
    saved: u16,
    counter: u16,
    registers: std::ops::RangeInclusive<u16>,
    /// Scalar globals.
    globals: u64,
    /// A global holding a pointer word.
    cell: u64,
    /// Rows addressed by a bounded index.
    rows: u64,
    /// Objects the generated pointers refer to.
    heap: u64,
    /// Words indexed by a value a callee returned.
    table: u64,
    stack: u64,
    /// Pointers are sign-extended 32-bit words, and pointer moves may add in the word.
    words: bool,
}

const GBA: Target = Target {
    abi: &AAPCS, bits: 32, endian: "le", arg: 0, scalar: 1, index: 2, result: 0, saved: 4, counter: 5, registers: 0..=12,
    globals: 0x0300_0000, cell: 0x0300_0100, rows: 0x0200_1000, heap: 0x0200_0040, table: 0x0800_0000, stack: 0x0300_7f00, words: false,
};

const N64: Target = Target {
    abi: &O32, bits: 64, endian: "be", arg: 4, scalar: 5, index: 6, result: 2, saved: 16, counter: 17, registers: 1..=25,
    globals: 0xffff_ffff_8034_0000, cell: 0xffff_ffff_8036_1160, rows: 0xffff_ffff_8033_0000, heap: 0xffff_ffff_8020_0040,
    table: 0xffff_ffff_8038_0000, stack: 0xffff_ffff_8040_0000, words: true,
};

fn at(pc: u64) -> Address {
    Address { context: ContextId(0), pc }
}

type Module = BTreeMap<Address, Function>;

fn module(sources: &[(u64, String)]) -> Result<Module, String> {
    sources.iter().map(|(pc, text)| Ok((at(*pc), parse(text).map_err(|e| format!("{e}\n{text}"))?))).collect()
}

struct Facts {
    analysis: Analysis,
    effects: BTreeMap<Address, Effects>,
}

fn facts(code: &Module, abi: &Abi<'_>) -> Result<Facts, String> {
    let analysis = ir_analysis::analyze(code, abi)?;
    let effects = effects::summarize(code, &analysis, abi)?;
    Ok(Facts { analysis, effects })
}

impl Target {
    fn read(&self, value: &str, width: u16, address: &str) -> String {
        format!("    {value}: bv{width} = read_mem[bv{width}, {}, align=1] {address}\n", self.endian)
    }

    fn write(&self, width: u16, address: &str, constant: usize) -> String {
        format!("    write_mem[bv{width}, {}, align=1] {address}, {constant}:bv{width}\n", self.endian)
    }

    fn set(&self, reg: u16, value: &str) -> String {
        format!("    write_reg[{reg}, bv{}] {value}\n", self.bits)
    }

    fn get(&self, value: &str, reg: u16) -> String {
        format!("    {value}: bv{0} = read_reg[{reg}, bv{0}]\n", self.bits)
    }

    fn immediate(&self, value: u64) -> String {
        format!("{value}:bv{}", self.bits)
    }

    fn call(&self, target: u64, next: &str) -> String {
        format!("    call 0:bv32, {}, {next}\n{next}:\n", self.immediate(target))
    }

    /// `to = from + by`, in the address width or, on a word-pointer machine,
    /// sometimes in the 32-bit word and sign-extended back.
    fn offset(&self, rng: &mut Rng, to: &str, from: &str, by: usize) -> String {
        let bits = self.bits;
        if self.words && rng.chance(50) {
            format!("    {to}l: bv32 = trunc[bv32] {from}\n    {to}s: bv32 = add {to}l, {by}:bv32\n    {to}: bv{bits} = sext[bv{bits}] {to}s\n")
        } else {
            format!("    {to}: bv{bits} = add {from}, {by}:bv{bits}\n")
        }
    }

    /// The pointer stored in the cell.
    fn load(&self, to: &str) -> String {
        if self.words {
            self.read(&format!("{to}w"), 32, &self.immediate(self.cell)) + &format!("    {to}: bv{} = sext[bv{}] {to}w\n", self.bits, self.bits)
        } else {
            self.read(to, self.bits, &self.immediate(self.cell))
        }
    }

    /// A leaf over a pointer and a scalar argument: field, global, strided and
    /// untracked accesses, then one of several ways to leave the result
    /// register and to exit.
    fn leaf(&self, rng: &mut Rng, name: &str) -> String {
        let bits = self.bits;
        let mut body = self.get("%p", self.arg) + &self.get("%k", self.scalar);
        for n in 0..rng.below(4) {
            let width = rng.pick(&[8, 16, 32]);
            let field = 4 * rng.below(6);
            let global = self.immediate(self.globals + 4 * rng.below(12) as u64);
            let constant = rng.below(200);
            let a = format!("%a{n}");
            body += &match rng.below(8) {
                0 | 1 => self.offset(rng, &a, "%p", field) + &self.read(&format!("%v{n}"), width, &a),
                2 | 3 => self.offset(rng, &a, "%p", field) + &self.write(width, &a, constant),
                4 => self.read(&format!("%v{n}"), width, &global),
                5 => self.write(width, &global, constant),
                6 => format!("    %i{n}: bv{bits} = and %k, {}:bv{bits}\n    %o{n}: bv{bits} = shl %i{n}, {}:bv{bits}\n    {a}: bv{bits} = add {}, %o{n}\n",
                    rng.pick(&[1, 3, 7]), rng.pick(&[1, 2, 3]), self.immediate(self.rows)) + &self.read(&format!("%v{n}"), width, &a),
                // A pointer loaded through the argument: no region names its target.
                _ => {
                    let loaded = if self.words {
                        self.read(&format!("%w{n}"), 32, &a) + &format!("    %q{n}: bv{bits} = sext[bv{bits}] %w{n}\n")
                    } else {
                        self.read(&format!("%q{n}"), bits, &a)
                    };
                    self.offset(rng, &a, "%p", field) + &loaded + &format!("    %b{n}: bv{bits} = add %q{n}, 8:bv{bits}\n") + &self.write(8, &format!("%b{n}"), 1)
                }
            };
        }
        if rng.chance(12) {
            body += &self.set(self.saved, &self.immediate(77));
        }
        let mask = rng.pick(&[1, 3, 7, 15, 255]);
        let constant = rng.below(40) as u64;
        body += &match rng.below(6) {
            0 | 1 => format!("    %r: bv{bits} = and %k, {mask}:bv{bits}\n") + &self.set(self.result, "%r"),
            2 => format!("    %low: bv{bits} = and %k, {mask}:bv{bits}\n    %r: bv{bits} = add %low, {constant}:bv{bits}\n") + &self.set(self.result, "%r"),
            3 => self.set(self.result, &self.immediate(constant)),
            4 => self.set(self.result, "%k"),
            _ => String::new(),
        };
        let threshold = self.immediate(rng.below(5) as u64);
        let (small, large) = (self.set(self.result, &self.immediate(rng.below(9) as u64)), self.set(self.result, &self.immediate(16 + rng.below(9) as u64)));
        let exit = match rng.below(10) {
            0..=4 => "    ret\n".into(),
            5 | 6 => format!("    %c: bv1 = ult %k, {threshold}\n    br_if %c, small, large\nsmall:\n{small}    ret\nlarge:\n{large}    ret\n"),
            7 => format!("    %c: bv1 = ult %k, {threshold}\n    br_if %c, small, large\nsmall:\n{small}    ret\nlarge:\n    ret\n"),
            8 => format!("    %c: bv1 = ult %k, {threshold}\n    br_if %c, bad, good\nbad:\n{}    trap_exit[1]\ngood:\n    ret\n", self.set(self.result, &self.immediate(57005))),
            _ => format!("    %c: bv1 = ult %k, {threshold}\n    br_if %c, out, good\nout:\n{}    indirect_jump 0:bv32, %t\ngood:\n    ret\n", self.get("%t", self.index)),
        };
        format!("fn @{name}() -> () {{\nentry:\n{body}{exit}}}")
    }

    /// What a caller puts in the pointer argument before its call: its own
    /// argument, a global's address, the loaded pointer, or an element of a
    /// row sequence in a global or in the pointee.
    fn pointer(&self, rng: &mut Rng, tag: &str) -> String {
        let bits = self.bits;
        let offset = 4 * rng.below(4);
        let (mask, stride) = (rng.pick(&[1, 3, 7]), rng.pick(&[4, 8, 12]));
        let (p, q, e) = (format!("%p{tag}"), format!("%q{tag}"), format!("%e{tag}"));
        let index = self.get(&format!("%raw{tag}"), self.index)
            + &format!("    %i{tag}: bv{bits} = and %raw{tag}, {mask}:bv{bits}\n    %o{tag}: bv{bits} = mul %i{tag}, {stride}:bv{bits}\n");
        match rng.below(7) {
            0 => String::new(),
            1 => self.get(&p, self.arg) + &self.offset(rng, &q, &p, offset) + &self.set(self.arg, &q),
            2 => self.set(self.arg, &self.immediate(self.globals + offset as u64)),
            3 | 4 => self.load(&p) + &self.offset(rng, &q, &p, offset) + &self.set(self.arg, &q),
            5 => index + &format!("    {e}: bv{bits} = add {}, %o{tag}\n", self.immediate(self.rows)) + &self.set(self.arg, &e),
            _ => self.load(&p) + &index + &format!("    {e}: bv{bits} = add {p}, %o{tag}\n") + &self.set(self.arg, &e),
        }
    }

    /// A wrapper that calls the first leaf, uses what it returned, and may call
    /// the second; or a counted self-recursion.
    fn mid(&self, rng: &mut Rng) -> String {
        let bits = self.bits;
        if rng.chance(12) {
            return format!("fn @mid() -> () {{\nentry:\n{}    %low: bv{bits} = and %n, 3:bv{bits}\n    %stop: bv1 = eq %low, 0:bv{bits}\n    \
                br_if %stop, base, again\nbase:\n{}    ret\nagain:\n    %less: bv{bits} = sub %low, 1:bv{bits}\n{}{}{}    %m: bv{bits} = and %r, 7:bv{bits}\n{}{}    ret\n}}",
                self.get("%n", self.counter), self.set(self.result, &self.immediate(rng.below(8) as u64)), self.set(self.counter, "%less"),
                self.call(MID, "after"), self.get("%r", self.result), self.set(self.result, "%m"), self.call(LEAF_A, "done"));
        }
        let mut body = self.pointer(rng, "a");
        if rng.chance(40) {
            body += &self.set(self.scalar, &self.immediate(rng.below(6) as u64));
        }
        let kept = rng.chance(35);
        if kept {
            body += &self.set(self.saved, &self.immediate(5));
        }
        body += &(self.call(LEAF_A, "after") + &self.get("%r", self.result));
        body += &match rng.below(4) {
            0 => format!("    %m: bv{bits} = and %r, {}:bv{bits}\n", rng.pick(&[3, 7, 31])) + &self.set(self.result, "%m"),
            1 => format!("    %m: bv{bits} = add %r, 1:bv{bits}\n") + &self.set(self.result, "%m"),
            2 if kept => self.get("%s", self.saved) + &format!("    %m: bv{bits} = add %r, %s\n") + &self.set(self.result, "%m"),
            _ => String::new(),
        };
        if rng.chance(40) {
            body += &(self.get("%held", self.result) + &self.pointer(rng, "b") + &self.call(LEAF_B, "last"));
            if rng.chance(50) {
                body += &self.set(self.result, "%held");
            }
        }
        format!("fn @mid() -> () {{\nentry:\n{body}    ret\n}}")
    }

    /// The root: calls the wrapper, indexes a word table with its result, and
    /// may call the second leaf.
    fn top(&self, rng: &mut Rng) -> String {
        let bits = self.bits;
        let mut body = self.pointer(rng, "a");
        if rng.chance(30) {
            body += &self.set(self.scalar, &self.immediate(rng.below(6) as u64));
        }
        body += &(self.call(MID, "back") + &self.get("%i", self.result)
            + &format!("    %o: bv{bits} = shl %i, 2:bv{bits}\n    %t: bv{bits} = add {}, %o\n", self.immediate(self.table))
            + &self.read("%w", 32, "%t"));
        if rng.chance(50) {
            body += &(self.pointer(rng, "b") + &self.call(LEAF_B, "done"));
        }
        format!("fn @top() -> () {{\nentry:\n{body}    ret\n}}")
    }

    fn generate(&self, seed: u64, index: usize) -> Vec<(u64, String)> {
        let mut rng = Rng::new(seed ^ (index as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x1c9a_11ed);
        vec![(LEAF_A, self.leaf(&mut rng, "leaf_a")), (LEAF_B, self.leaf(&mut rng, "leaf_b")), (MID, self.mid(&mut rng)), (TOP, self.top(&mut rng))]
    }

    /// Entry registers from small scalars and the generated objects; the
    /// pointer cell and the objects hold arbitrary bytes. On a word-pointer
    /// machine every register is a sign-extended word, some of them one small
    /// displacement below the word's sign boundary.
    fn entry(&self, rng: &mut Rng) -> Entry {
        let width = Width::new(self.bits).expect("register width");
        let canonical = |value: u64| if self.words { value as u32 as i32 as i64 as u64 } else { value & 0xffff_ffff };
        let mut state = Entry::default();
        for reg in self.registers.clone() {
            let value = match rng.below(8) {
                0 | 1 => rng.below(8) as u64,
                2 => rng.below(300) as u64,
                3 => self.heap + 8 * rng.below(16) as u64,
                4 => self.globals + rng.below(48) as u64,
                5 => self.rows + 4 * rng.below(32) as u64,
                6 if self.words => 0x7fff_ffe0 + 4 * rng.below(8) as u64,
                _ => rng.next_u64(),
            };
            state.regs.insert(RegId(reg), Bits::from_u64(width, canonical(value)));
        }
        state.regs.insert(self.abi.stack_pointer, Bits::from_u64(width, self.stack));
        for (base, len) in [(self.globals, 64), (self.rows, 160), (self.heap, 256), (self.table, 128)] {
            for i in 0..len {
                state.ram.insert(base + i, rng.next_u64() as u8);
            }
        }
        let target = (self.heap + 4 * rng.below(24) as u64) as u32;
        let bytes = if self.endian == "be" { target.to_be_bytes() } else { target.to_le_bytes() };
        for (i, byte) in bytes.into_iter().enumerate() {
            state.ram.insert(self.cell + i as u64, byte);
        }
        state
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Leave {
    Return,
    Trap,
    /// A transfer out of the module: nothing returns to any caller.
    Open,
}

fn kind(region: &MemoryRegion) -> &'static str {
    match (region.base, region.stride.is_some()) {
        (RegionBase::Loaded(_), false) => "a loaded word",
        (RegionBase::Loaded(_), true) => "an element of a loaded word",
        (RegionBase::Global(_), false) => "a global",
        (RegionBase::Global(_), true) => "a global element",
        (RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack, false) => "an entry register",
        (RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack, true) => "an entry register element",
    }
}

fn bounded(value: AbsVal) -> bool {
    value != AbsVal::top(value.width())
}

/// Executes `code` while checking each activation against `facts`. The two
/// differ only in the mutant controls.
struct Runner<'a> {
    facts: &'a Facts,
    code: &'a Module,
    host: Host<'static>,
    /// The function that executed each recorded event.
    owners: Vec<Address>,
    active: Vec<Address>,
    steps: usize,
    /// The target's result register.
    result: u16,
    tally: &'a mut Tally,
}

impl Runner<'_> {
    /// The register's concrete value, if the entry state set it at this width.
    fn register(&self, reg: RegId, width: Width) -> Option<u64> {
        self.host.state.regs.get(&reg).filter(|bits| bits.width() == width).map(Bits::low_u64)
    }

    fn call(&mut self, function: Address) -> Result<Leave, String> {
        if self.active.len() >= MAX_DEPTH {
            return Err("generated module recursed past its counter".into());
        }
        let (code, facts) = (self.code, self.facts);
        let f = code.get(&function).ok_or_else(|| format!("call leaves the module at {function:?}"))?;
        let exe = Executable::new(f)?;
        let mut machine = exe.start(&[])?;
        let entry = self.host.state.clone();
        let first = self.host.effects.len();
        self.active.push(function);
        let leave = loop {
            self.steps += 1;
            if self.steps > EVAL_FUEL {
                return Err("generated module exhausted execution fuel".into());
            }
            let site = machine.site().ok_or("unexpected stopped machine")?;
            self.host.site = site;
            if let Site::Term(block) = site {
                self.terminator(function, block)?;
            }
            let step = machine.step(&mut self.host).map_err(|error| format!("{function:?} faulted at {site:?}: {error}"))?;
            self.owners.resize(self.host.effects.len(), function);
            match step {
                Step::Advanced(_) => {}
                Step::Exit(Exit::Call(target)) => {
                    let Site::Term(block) = site else { unreachable!("call outside a terminator") };
                    for &caller in &self.active {
                        let effects = &facts.effects[&caller];
                        let direct = caller != function || effects.direct_callees.contains(&target);
                        if !(direct && effects.transitive_callees.contains(&target)) && !effects.unknown_call {
                            return Err(format!("{caller:?} omits the executed call to {target:?}"));
                        }
                    }
                    if facts.analysis.returns_at(function, block).is_some_and(|values| values.iter().any(|(_, value)| bounded(value))) {
                        self.tally.add("continuation", "seeded by the callee's return values");
                    }
                    let nested = self.call(target)?;
                    if nested != Leave::Return {
                        break nested;
                    }
                }
                Step::Exit(Exit::Return(_)) => {
                    self.returned(function)?;
                    break Leave::Return;
                }
                Step::Exit(Exit::Trap(_)) => break Leave::Trap,
                Step::Exit(Exit::IndirectJump(_)) => break Leave::Open,
            }
        };
        self.active.pop();
        self.footprint(function, &entry, first, leave)?;
        Ok(leave)
    }

    /// Every register fact of the value analysis at an executed terminator.
    fn terminator(&mut self, function: Address, block: BlockId) -> Result<(), String> {
        let facts = self.facts;
        let ranges = &facts.analysis.ranges[&function];
        if !ranges.reachable(block) {
            return Err(format!("{function:?} executed {block:?}, which the value analysis calls unreachable"));
        }
        for (reg, value) in ranges.registers(block) {
            let Some(concrete) = self.register(reg, value.width()) else { continue };
            if !value.contains(concrete) {
                return Err(format!("{function:?} reached {block:?} with {reg:?}={concrete:#x} outside {value:?}"));
            }
            if bounded(value) {
                self.tally.add("register fact", "held");
            }
        }
        Ok(())
    }

    fn returned(&mut self, function: Address) -> Result<(), String> {
        let facts = self.facts;
        let Some(values) = facts.analysis.return_values.get(&function) else {
            self.tally.add("return values", "none exported");
            return Ok(());
        };
        if values.mode().is_some() {
            return Err(format!("{function:?} returns plainly but its summary is fixed to a link mode"));
        }
        for (reg, value) in values.iter() {
            let Some(concrete) = self.register(reg, value.width()) else { continue };
            if !value.contains(concrete) {
                return Err(format!("{function:?} returned {reg:?}={concrete:#x} outside its exported {value:?}"));
            }
        }
        self.tally.add("return values", if values.iter().any(|(reg, _)| reg.0 == self.result) { "result bounded and held" } else { "held" });
        Ok(())
    }

    /// Every memory access of the activation, its callees' included, against
    /// the function's own summary resolved at the activation's entry state.
    fn footprint(&mut self, function: Address, entry: &Entry, first: usize, leave: Leave) -> Result<(), String> {
        let facts = self.facts;
        let effects = &facts.effects[&function];
        let mut loads = Vec::new();
        for (n, (site, effect)) in self.host.effects.iter().enumerate().skip(first) {
            let (regions, unknown, address, width, direction) = match effect {
                Effect::Loaded(address, width, value) => {
                    loads.push((*address, *width, *value));
                    continue;
                }
                Effect::Request(Request::ReadMem(address, access)) => (&effects.memory_reads, effects.unknown_memory_read, *address, access.width, "read"),
                Effect::Request(Request::WriteMem(address, access, _)) => (&effects.memory_writes, effects.unknown_memory_write, *address, access.width, "write"),
                Effect::Request(_) | Effect::Call(_) => continue,
            };
            let nested = self.owners[n] != function;
            let covering = regions.iter().find(|region| covers(region, entry, &loads, address, width));
            let Some(region) = covering else {
                if unknown {
                    self.tally.add(if nested { "callee access" } else { "own access" }, "flagged unknown");
                    continue;
                }
                return Err(format!("{function:?} omits the {direction} of {address:#x} executed by {:?} at {site:?}\nentry: {:?}\nsummary: {effects:?}",
                    self.owners[n], entry.regs));
            };
            self.tally.add(if nested { "callee access covered by" } else { "own access covered by" }, kind(region));
            if nested && matches!(region.arithmetic, AddressArithmetic::SignExtended { .. }) {
                self.tally.add("callee access covered by", "a sign-extended word sum");
            }
        }
        match leave {
            Leave::Trap if !effects.trap => Err(format!("{function:?} omits the executed trap")),
            Leave::Open if !effects.unresolved_indirect => Err(format!("{function:?} omits the executed open transfer")),
            Leave::Return if !effects.can_return => Err(format!("{function:?} returned, which its summary excludes")),
            Leave::Return | Leave::Trap | Leave::Open => Ok(()),
        }
    }
}

/// Run every function of `code` as a root from `state`, checking `facts`.
fn check(target: &Target, facts: &Facts, code: &Module, state: &Entry, tally: &mut Tally) -> Result<(), String> {
    for &root in code.keys() {
        let host = Host { state: state.clone(), replies: None, site: Site::Term(BlockId(0)), input_index: 0, peripheral_index: 0, effects: Vec::new() };
        let mut runner = Runner { facts, code, host, owners: Vec::new(), active: Vec::new(), steps: 0, result: target.result, tally: &mut *tally };
        match runner.call(root)? {
            Leave::Return => tally.add("run", "returned"),
            Leave::Trap => tally.add("run", "trapped"),
            Leave::Open => tally.add("run", "left the module"),
        }
    }
    Ok(())
}

#[test]
fn interprocedural_summaries_fuzz() {
    let seed = env_number("IR_FUZZ_SEED", DEEP_SEED);
    let count = usize::try_from(env_number("IR_FUZZ_CASES", 32)).expect("case count fits usize");
    assert!(count > 0);
    let mut tally = Tally::default();
    for index in 0..count {
        let target = if index.is_multiple_of(2) { &GBA } else { &N64 };
        let sources = target.generate(seed, index);
        let describe = || sources.iter().map(|(pc, text)| format!("@{pc:#x}:\n{text}\n")).collect::<String>();
        let mut run = || -> Result<(), String> {
            let code = module(&sources)?;
            let facts = facts(&code, target.abi)?;
            let mut rng = Rng::new(seed ^ index as u64 ^ 0x7e57_ab1e);
            for _ in 0..8 {
                check(target, &facts, &code, &target.entry(&mut rng), &mut tally)?;
            }
            Ok(())
        };
        run().unwrap_or_else(|error| panic!("seed={seed:#x} case={index}: {error}\n{}", describe()));
    }
    eprintln!("interprocedural seed={seed:#x} cases={count}: {:?}", tally.0);
    // Every family of fact must have been exercised, the rarer ones in a deep run.
    let common = [
        ("return values", "result bounded and held"), ("return values", "none exported"), ("continuation", "seeded by the callee's return values"),
        ("callee access covered by", "a loaded word"), ("callee access covered by", "a global"), ("callee access covered by", "a global element"),
        ("callee access covered by", "an entry register"), ("callee access covered by", "a sign-extended word sum"),
        ("callee access", "flagged unknown"), ("run", "returned"),
    ];
    let rare = [("callee access covered by", "an element of a loaded word"), ("run", "trapped"), ("run", "left the module")];
    for needed in common.iter().take(if count >= 32 { common.len() } else { 0 }).chain(rare.iter().take(if count >= 256 { rare.len() } else { 0 })) {
        assert!(tally.0.contains_key(needed), "no check of kind {needed:?}");
    }
}

const CONTROL_LEAF: &str = "fn @leaf() -> () {
entry:
    %p: bv32 = read_reg[0, bv32]
    %k: bv32 = read_reg[1, bv32]
    %a: bv32 = add %p, 8:bv32
    write_mem[bv16, le, align=1] %a, 9:bv16
    %r: bv32 = and %k, 3:bv32
    write_reg[0, bv32] %r
    ret
}";

/// Loads the cell's pointer, keeps r4 across the call, and returns the leaf's
/// result plus r4.
const CONTROL_MID: &str = "fn @mid() -> () {
entry:
    %p: bv32 = read_mem[bv32, le, align=1] 50331904:bv32
    write_reg[0, bv32] %p
    write_reg[4, bv32] 5:bv32
    call 0:bv32, 4096:bv32, after
after:
    %r: bv32 = read_reg[0, bv32]
    %s: bv32 = read_reg[4, bv32]
    %m: bv32 = add %r, %s
    write_reg[0, bv32] %m
    ret
}";

const CONTROL_TOP: &str = "fn @top() -> () {
entry:
    call 0:bv32, 12288:bv32, back
back:
    %i: bv32 = read_reg[0, bv32]
    %o: bv32 = shl %i, 2:bv32
    %t: bv32 = add 134217728:bv32, %o
    %w: bv32 = read_mem[bv32, le, align=1] %t
    write_reg[1, bv32] %w
    ret
}";

fn control(leaf: &str, mid: &str) -> Result<Module, String> {
    module(&[(LEAF_A, leaf.into()), (LEAF_B, CONTROL_LEAF.into()), (MID, mid.into()), (TOP, CONTROL_TOP.into())])
}

/// The first violation over a fixed batch of entry states.
fn violation(facts: &Facts, code: &Module) -> Option<String> {
    let mut rng = Rng::new(DEEP_SEED);
    (0..16).find_map(|_| check(&GBA, facts, code, &GBA.entry(&mut rng), &mut Tally::default()).err())
}

/// Each mutant executes code the summaries were not computed for; the checker
/// must notice through the named fact. The unmutated module passes.
#[test]
fn interprocedural_mutant_controls() -> Result<(), String> {
    let original = control(CONTROL_LEAF, CONTROL_MID)?;
    let proved = facts(&original, &AAPCS)?;
    assert_eq!(violation(&proved, &original), None);
    // What the controls rest on: the leaf's bound reaches the root's table index.
    let returned = |facts: &Facts, pc: u64| facts.analysis.return_values.get(&at(pc)).and_then(|values| values.get(RegId(0))).and_then(AbsVal::unsigned);
    assert_eq!(returned(&proved, LEAF_A), Some((0, 3)));
    assert_eq!(returned(&proved, MID), Some((5, 8)));
    let table = |facts: &Facts| facts.effects[&at(TOP)].memory_reads.iter()
        .find(|region| region.base == RegionBase::Global(GBA.table)).and_then(|region| region.stride?.index_bounds);
    assert_eq!(table(&proved), Some((5, 8)));
    assert!(!proved.effects[&at(TOP)].unknown_memory_read && !proved.effects[&at(TOP)].unknown_memory_write);

    for (mutant, fact) in [
        // The leaf returns its argument unmasked.
        (control(&CONTROL_LEAF.replace("write_reg[0, bv32] %r", "write_reg[0, bv32] %k"), CONTROL_MID)?, "outside"),
        // The leaf also writes a global no summary lists.
        (control(&CONTROL_LEAF.replace("    ret", "    write_mem[bv8, le, align=1] 50331700:bv32, 1:bv8\n    ret"), CONTROL_MID)?, "omits the write of 0x3000034"),
        // The leaf's field moves: every caller's rebased region misses it.
        (control(&CONTROL_LEAF.replace("add %p, 8:bv32", "add %p, 24:bv32"), CONTROL_MID)?, "omits the write of"),
        // The wrapper passes a different pointer than the loaded one.
        (control(CONTROL_LEAF, &CONTROL_MID.replace("write_reg[0, bv32] %p", "write_reg[0, bv32] 33554944:bv32"))?, "omits the write of 0x2000208"),
        // The leaf clobbers the register its caller relies on across the call.
        (control(&CONTROL_LEAF.replace("    ret", "    write_reg[4, bv32] 77:bv32\n    ret"), CONTROL_MID)?, "outside"),
        // The leaf traps where its summary has no trap.
        (control(&CONTROL_LEAF.replace("    ret", "    trap_exit[1]"), CONTROL_MID)?, "omits the executed trap"),
    ] {
        let error = violation(&proved, &mutant).ok_or_else(|| format!("mutant for {fact:?} survived"))?;
        assert!(error.contains(fact), "expected {fact:?}; got {error}");
    }

    // Wrong summaries of the unmutated code: the wrapper credited with the leaf's
    // return bound, and the root's summary without the write its callees make.
    let mut swapped = facts(&original, &AAPCS)?;
    swapped.analysis.return_values.insert(at(MID), proved.analysis.return_values[&at(LEAF_A)].clone());
    let error = violation(&swapped, &original).ok_or("a wrong return summary survived")?;
    assert!(error.contains("returned RegId(0)") && error.contains("outside its exported"), "{error}");
    let mut dropped = facts(&original, &AAPCS)?;
    let root = dropped.effects.get_mut(&at(TOP)).expect("root summary");
    assert!(root.memory_writes.iter().all(|region| matches!(region.base, RegionBase::Loaded(_))), "{:?}", root.memory_writes);
    root.memory_writes.clear();
    let error = violation(&dropped, &original).ok_or("a summary without the callee's write survived")?;
    assert!(error.contains("pc: 16384") && error.contains("omits the write of"), "{error}");

    // An exit the analysis cannot follow exports nothing, and the caller's index is unbounded.
    let open = control(&CONTROL_LEAF.replace("    ret", "    %c: bv1 = eq %k, 9:bv32\n    br_if %c, out, good\nout:\n    %t: bv32 = read_reg[2, bv32]\n    \
        indirect_jump 0:bv32, %t\ngood:\n    ret"), CONTROL_MID)?;
    let facts_open = facts(&open, &AAPCS)?;
    assert_eq!(violation(&facts_open, &open), None);
    assert!(!facts_open.analysis.return_values.contains_key(&at(LEAF_A)));
    assert_eq!(returned(&facts_open, MID), None);
    assert_eq!(table(&facts_open), None);
    assert!(facts_open.effects[&at(TOP)].unresolved_indirect);

    // A trapping path is no return: the bound survives, and the trap is reported upward.
    let trapping = control(&CONTROL_LEAF.replace("    ret", "    %c: bv1 = eq %k, 9:bv32\n    br_if %c, bad, good\nbad:\n    write_reg[0, bv32] 57005:bv32\n    \
        trap_exit[1]\ngood:\n    ret"), CONTROL_MID)?;
    let facts_trapping = facts(&trapping, &AAPCS)?;
    assert_eq!(violation(&facts_trapping, &trapping), None);
    assert_eq!(returned(&facts_trapping, LEAF_A), Some((0, 3)));
    assert!(facts_trapping.effects[&at(TOP)].trap);

    // A store through a pointer loaded from the argument has no region anywhere up the chain.
    let untracked = control(&CONTROL_LEAF.replace("    write_mem[bv16, le, align=1] %a, 9:bv16",
        "    %q: bv32 = read_mem[bv32, le, align=1] %a\n    write_mem[bv16, le, align=1] %q, 9:bv16"), CONTROL_MID)?;
    let facts_untracked = facts(&untracked, &AAPCS)?;
    assert_eq!(violation(&facts_untracked, &untracked), None);
    for function in [LEAF_A, MID, TOP] {
        assert!(facts_untracked.effects[&at(function)].unknown_memory_write, "{function:#x}");
    }
    // The summaries of the original must not survive that store either.
    let error = violation(&proved, &untracked).ok_or("untracked store survived the original summaries")?;
    assert!(error.contains("omits the"), "{error}");
    Ok(())
}
