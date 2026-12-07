//! Sampled falsification of the interprocedural summaries: generated call
//! graphs are executed concretely across their calls, and every activation is
//! held against what the module analysis exported for its function: return
//! values, register facts at each executed terminator, and the memory
//! footprint including everything its callees touched. The same runs are held
//! against the rows the whole-image indexer publishes for the module: return
//! facts, and the argument evidence of every executed call site; and against
//! the effect summaries those rows are recorded from, which use a callee
//! summary restricted to an entry constant wherever a call site proves one.

use std::collections::BTreeMap;

use arch_common::{Abi, Lifted};
use arch_gba::AAPCS;
use arch_mips::O32;
use ir_analysis::{
    Analysis,
    discover::{Limits, discover},
    effects::{self, Effects, MemoryRegion, RegionBase, Stride},
    globals::CellKey,
    stride::AddressArithmetic,
    value::AbsVal,
};
use ir_core::{
    ast::{Bits, BlockId, ContextId, Function, RegId, TrapReason, Width},
    provenance::{Address, Site},
    text::parse,
};
use ir_eval::{Executable, Exit, Step, trace::Request};
use ir_fuzz::Rng;
use ir_index::{ArgumentOrigin, FunctionSummary, Header, Index, OriginKind, RegisterFact, whole};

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
    /// Holds the return address at entry.
    link: u16,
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
    abi: &AAPCS, bits: 32, endian: "le", arg: 0, scalar: 1, index: 2, result: 0, saved: 4, counter: 5, link: 14, registers: 0..=12,
    globals: 0x0300_0000, cell: 0x0300_0100, rows: 0x0200_1000, heap: 0x0200_0040, table: 0x0800_0000, stack: 0x0300_7f00, words: false,
};

const N64: Target = Target {
    abi: &O32, bits: 64, endian: "be", arg: 4, scalar: 5, index: 6, result: 2, saved: 16, counter: 17, link: 31, registers: 1..=25,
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

/// What the whole-image indexer makes of the module.
#[derive(Clone)]
struct Published {
    rows: BTreeMap<Address, FunctionSummary>,
    /// The effect summary each row was recorded from.
    effects: BTreeMap<Address, Effects>,
    /// Callee effect summaries built for entry constants.
    footprints: usize,
}

impl std::ops::Index<&Address> for Published {
    type Output = FunctionSummary;

    fn index(&self, function: &Address) -> &FunctionSummary {
        &self.rows[function]
    }
}

fn publish(code: &Module, abi: &Abi<'_>) -> Result<Published, String> {
    publish_with(code, abi, false)
}

/// The module's rows as the whole-image indexer builds them from one root per
/// function, after a round trip through the index's own bytes, with or
/// without the opt-in private-stack value contract.
fn publish_with(code: &Module, abi: &Abi<'_>, private_stack_values: bool) -> Result<Published, String> {
    let entries: BTreeMap<_, _> = code.keys().map(|&entry| (entry, format!("f{:x}", entry.pc))).collect();
    let limits = Limits { max_functions: 1, ..Limits::default() };
    let options = whole::BuildOptions { private_stack_values, ..Default::default() };
    let mut effects = BTreeMap::new();
    let (mut functions, profile) = whole::build_audited(&entries, abi, &[], Limits::default(), options,
        &mut |function, summary: &Effects| { effects.insert(function, summary.clone()); },
        |entry| discover(&[entry], abi, &[], limits, |a| Ok(code.get(&a).map(|f| Lifted::new(f.clone(), BTreeMap::new(), 4))), None))?;
    functions.sort_unstable_by_key(|f| f.entry);
    let contracts = if private_stack_values { vec![whole::PRIVATE_STACK_VALUE_CONTRACT.to_owned()] } else { vec![] };
    let header = Header { sha1: "ab".repeat(20), isa: "gba".into(), abi: "aapcs".into(), view: "canonical".into(), contracts };
    let index = Index { header, functions, ..Index::default() };
    let mut bytes = Vec::new();
    index.write(&mut bytes)?;
    let read = Index::read(bytes.as_slice())?;
    if read.functions != index.functions {
        return Err("the published rows changed in a round trip through their index".into());
    }
    let rows = read.functions.into_iter().map(|f| (f.entry.into(), f)).collect();
    Ok(Published { rows, effects, footprints: profile.specialization_footprints })
}

/// Whether the register's concrete content satisfies every bound of the fact.
fn admits(fact: &RegisterFact, bits: &Bits) -> Result<bool, String> {
    if bits.width().bits() != fact.bits {
        return Err(format!("a bv{} fact about register {}, which holds {}", fact.bits, fact.register, bits.width()));
    }
    let value = bits.low_u64();
    let shift = 64 - fact.bits;
    let signed = ((value << shift) as i64) >> shift;
    Ok((fact.unsigned.0..=fact.unsigned.1).contains(&value) && (fact.signed.0..=fact.signed.1).contains(&signed)
        && value & fact.known_zero == 0 && value & fact.known_one == fact.known_one)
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

    /// A call that, on the interworking machine, sometimes sets the link
    /// register first: to a word-aligned address, the mode a mode-fixed
    /// return of the callee comes back in, or now and then to the other mode.
    fn linked(&self, rng: &mut Rng, target: u64, next: &str) -> String {
        if self.words || !rng.chance(45) {
            return self.call(target, next);
        }
        let address = self.table - 0x200 + 4 * rng.below(8) as u64 + u64::from(rng.chance(15));
        self.set(self.link, &self.immediate(address)) + &self.call(target, next)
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
    /// One access over the pointer `%p` and the scalar `%k`: a field, a
    /// global, a row element or a store through a pointer loaded from a
    /// field. `n` names its values.
    fn access(&self, rng: &mut Rng, n: &str) -> String {
        let bits = self.bits;
        let width = rng.pick(&[8, 16, 32]);
        let field = 4 * rng.below(6);
        let global = self.immediate(self.globals + 4 * rng.below(12) as u64);
        // No stored byte can complete a stack address: see `entry`.
        let constant = 4 + rng.below(59);
        let a = format!("%a{n}");
        match rng.below(8) {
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
        }
    }

    /// A leaf that walks a pointer held in its argument register: one or two
    /// counted loops, each advancing the register by its own constant, from
    /// the argument as passed, a row or the loaded pointer. The register is
    /// first read inside the loop. Some loops use it as a wrapping cursor
    /// into the rows instead.
    fn walker(&self, rng: &mut Rng, name: &str) -> String {
        let bits = self.bits;
        let mut body = self.get("%k", self.scalar) + &format!("    %trips: bv{bits} = and %k, {}:bv{bits}\n", rng.pick(&[1, 3, 7]))
            + &self.set(self.scalar, "%trips");
        body += &match rng.below(4) {
            0 | 1 => String::new(),
            2 => self.set(self.arg, &self.immediate(self.rows + 4 * rng.below(4) as u64)),
            _ => self.load("%from") + &self.set(self.arg, "%from"),
        };
        body += "    jump first\n";
        let stages = 1 + rng.below(2);
        for (stage, label) in ["first", "second"].into_iter().take(stages).enumerate() {
            let next = if stage + 1 == stages { "done" } else { "between" };
            let (p, a, q) = (format!("%p{stage}"), format!("%a{stage}"), format!("%q{stage}"));
            body += &(format!("{label}:\n") + &self.get(&p, self.arg));
            body += &if rng.chance(25) {
                format!("    %w{stage}: bv{bits} = and {p}, {}:bv{bits}\n    %o{stage}: bv{bits} = shl %w{stage}, {}:bv{bits}\n    {a}: bv{bits} = add {}, %o{stage}\n",
                    rng.pick(&[3, 7, 15]), rng.pick(&[1, 2, 3]), self.immediate(self.rows))
            } else {
                let field = 4 * rng.below(3);
                self.offset(rng, &a, &p, field)
            };
            let width = rng.pick(&[8, 16, 32]);
            body += &if rng.chance(50) { self.read(&format!("%v{stage}"), width, &a) } else { self.write(width, &a, 4 + rng.below(59)) };
            let step = rng.pick(&[1, 2, 4, 8, 12]);
            body += &(self.offset(rng, &q, &p, step) + &self.set(self.arg, &q) + &self.get(&format!("%n{stage}"), self.scalar));
            body += &(format!("    %m{stage}: bv{bits} = sub %n{stage}, 1:bv{bits}\n") + &self.set(self.scalar, &format!("%m{stage}")));
            body += &format!("    %stop{stage}: bv1 = eq %n{stage}, 0:bv{bits}\n    br_if %stop{stage}, {next}, {label}\n");
            if next == "between" {
                body += &format!("between:\n{}    jump second\n", self.set(self.scalar, &self.immediate(1 + rng.below(3) as u64)));
            }
        }
        body += "done:\n";
        if rng.chance(50) {
            body += &self.set(self.result, &self.immediate(rng.below(9) as u64));
        }
        format!("fn @{name}() -> () {{\nentry:\n{body}    ret\n}}")
    }

    /// A leaf that selects one of three arms by its scalar argument: directly,
    /// or after a range check and a round trip through a private frame slot,
    /// which only the opt-in private-stack value contract follows.
    fn selector(&self, rng: &mut Rng, name: &str) -> String {
        let bits = self.bits;
        let sp = self.abi.stack_pointer.0;
        let (zero, one) = (rng.below(3), 3 + rng.below(3));
        let mut body = self.get("%p", self.arg) + &self.get("%k", self.scalar);
        let chosen = if rng.chance(50) {
            body += &format!("    %inside: bv1 = ule %k, 7:bv{bits}\n    br_if %inside, body, bail\nbail:\n    ret\nbody:\n");
            body += &(self.get("%sp", sp) + &format!("    %slot: bv{bits} = sub %sp, 32:bv{bits}\n") + &self.set(sp, "%slot"));
            body += &if self.words {
                format!("    %kw: bv32 = trunc[bv32] %k\n    write_mem[bv32, {}, align=1] %slot, %kw\n", self.endian)
                    + &self.read("%sw", 32, "%slot") + &format!("    %s: bv{bits} = sext[bv{bits}] %sw\n")
            } else {
                format!("    write_mem[bv{bits}, {}, align=1] %slot, %k\n", self.endian) + &self.read("%s", bits, "%slot")
            };
            body += &self.set(sp, "%sp");
            "%s"
        } else {
            "%k"
        };
        body += &format!("    %is0: bv1 = eq {chosen}, {zero}:bv{bits}\n    br_if %is0, zero, other\nother:\n    \
            %is1: bv1 = eq {chosen}, {one}:bv{bits}\n    br_if %is1, one, rest\n");
        // Every arm may return its own element of a sequence in the pointee.
        let (elements, first, size) = (rng.chance(40), 4 * rng.below(3), rng.pick(&[4, 12]));
        for (arm, (label, tag)) in [("zero", "z"), ("one", "o"), ("rest", "r")].into_iter().enumerate() {
            body += &format!("{label}:\n");
            for n in 0..1 + rng.below(2) {
                body += &self.access(rng, &format!("{tag}{n}"));
            }
            if elements {
                body += &(self.offset(rng, &format!("%e{tag}"), "%p", first + size * arm) + &self.set(self.result, &format!("%e{tag}")));
            } else if rng.chance(40) {
                body += &self.set(self.result, &self.immediate(rng.below(9) as u64));
            }
            body += if label == "rest" && rng.chance(15) { "    trap_exit[1]\n" } else { "    ret\n" };
        }
        format!("fn @{name}() -> () {{\nentry:\n{body}}}")
    }

    /// One of the three kinds of leaf.
    fn any_leaf(&self, rng: &mut Rng, name: &str) -> String {
        match rng.below(10) {
            0 | 1 => self.walker(rng, name),
            2..=4 => self.selector(rng, name),
            _ => self.leaf(rng, name),
        }
    }

    fn leaf(&self, rng: &mut Rng, name: &str) -> String {
        let bits = self.bits;
        let mut body = self.get("%p", self.arg) + &self.get("%k", self.scalar);
        for n in 0..rng.below(4) {
            body += &self.access(rng, &n.to_string());
        }
        if rng.chance(12) {
            body += &self.set(self.saved, &self.immediate(77));
        }
        let mask = rng.pick(&[1, 3, 7, 15, 255]);
        let constant = rng.below(40) as u64;
        body += &match rng.below(7) {
            // The address of one of the pointee's fields.
            6 => {
                let field = 4 * rng.below(4);
                self.offset(rng, "%r", "%p", field) + &self.set(self.result, "%r")
            }
            0 | 1 => format!("    %r: bv{bits} = and %k, {mask}:bv{bits}\n") + &self.set(self.result, "%r"),
            2 => format!("    %low: bv{bits} = and %k, {mask}:bv{bits}\n    %r: bv{bits} = add %low, {constant}:bv{bits}\n") + &self.set(self.result, "%r"),
            3 => self.set(self.result, &self.immediate(constant)),
            4 => self.set(self.result, "%k"),
            _ => String::new(),
        };
        let threshold = self.immediate(rng.below(5) as u64);
        let (small, large) = (self.set(self.result, &self.immediate(rng.below(9) as u64)), self.set(self.result, &self.immediate(16 + rng.below(9) as u64)));
        let exit = match rng.below(13) {
            // A return fixed to one mode: the link value with its mode bits cleared.
            12 if !self.words => self.get("%lr", self.link) + "    %back: bv32 = and %lr, 4294967292:bv32\n    indirect_jump 0:bv32, %back\n",
            12 => "    ret\n".into(),
            // An instruction the lifter has no model for: the IR stops, the machine does not.
            11 => format!("    %c: bv1 = ult %k, {threshold}\n    br_if %c, alien, good\nalien:\n    trap_exit[unimplemented]\ngood:\n    ret\n"),
            0..=3 => "    ret\n".into(),
            // The machine's own return: a jump to the unchanged entry link value.
            4 => self.get("%lr", self.link) + "    indirect_jump 0:bv32, %lr\n",
            5 | 6 => format!("    %c: bv1 = ult %k, {threshold}\n    br_if %c, small, large\nsmall:\n{small}    ret\nlarge:\n{large}    ret\n"),
            7 => format!("    %c: bv1 = ult %k, {threshold}\n    br_if %c, small, large\nsmall:\n{small}    ret\nlarge:\n    ret\n"),
            8 => format!("    %c: bv1 = ult %k, {threshold}\n    br_if %c, bad, good\nbad:\n{}    trap_exit[1]\ngood:\n    ret\n", self.set(self.result, &self.immediate(57005))),
            _ => format!("    %c: bv1 = ult %k, {threshold}\n    br_if %c, out, good\nout:\n{}    indirect_jump 0:bv32, %t\ngood:\n    ret\n", self.get("%t", self.index)),
        };
        format!("fn @{name}() -> () {{\nentry:\n{body}{exit}}}")
    }

    /// What a caller puts in the pointer argument before its call: its own
    /// argument, a global's address, the loaded pointer, an element of a row
    /// sequence in a global or in the pointee, or the address of a fresh frame
    /// object. The second text undoes the setup after the call returns.
    fn pointer(&self, rng: &mut Rng, tag: &str) -> (String, String) {
        let bits = self.bits;
        let offset = 4 * rng.below(4);
        let (mask, stride) = (rng.pick(&[1, 3, 7]), rng.pick(&[4, 8, 12]));
        let (p, q, e) = (format!("%p{tag}"), format!("%q{tag}"), format!("%e{tag}"));
        let index = self.get(&format!("%raw{tag}"), self.index)
            + &format!("    %i{tag}: bv{bits} = and %raw{tag}, {mask}:bv{bits}\n    %o{tag}: bv{bits} = mul %i{tag}, {stride}:bv{bits}\n");
        let sp = self.abi.stack_pointer.0;
        let before = match rng.below(8) {
            0 => String::new(),
            1 => self.get(&p, self.arg) + &self.offset(rng, &q, &p, offset) + &self.set(self.arg, &q),
            2 => self.set(self.arg, &self.immediate(self.globals + offset as u64)),
            3 | 4 => self.load(&p) + &self.offset(rng, &q, &p, offset) + &self.set(self.arg, &q),
            5 => index + &format!("    {e}: bv{bits} = add {}, %o{tag}\n", self.immediate(self.rows)) + &self.set(self.arg, &e),
            6 => self.load(&p) + &index + &format!("    {e}: bv{bits} = add {p}, %o{tag}\n") + &self.set(self.arg, &e),
            // Every leaf field lies inside the 64-byte object at frame offset 16.
            _ => {
                let frame = self.get(&format!("%sp{tag}"), sp) + &format!("    %fp{tag}: bv{bits} = sub %sp{tag}, 96:bv{bits}\n")
                    + &self.set(sp, &format!("%fp{tag}")) + &format!("    {e}: bv{bits} = add %fp{tag}, 16:bv{bits}\n") + &self.set(self.arg, &e);
                return (frame, self.set(sp, &format!("%sp{tag}")));
            }
        };
        (before, String::new())
    }

    /// Save the callee-saved register in a fresh frame slot; the second text
    /// reloads it and releases the frame.
    fn spill(&self) -> (String, String) {
        let bits = self.bits;
        let sp = self.abi.stack_pointer.0;
        let frame = self.get("%old", self.saved) + &self.get("%spill", sp) + &format!("    %slot: bv{bits} = sub %spill, 32:bv{bits}\n")
            + &self.set(sp, "%slot");
        if self.words {
            // A word store and a sign-extending reload, as the machine's spills are.
            (frame + &format!("    %oldw: bv32 = trunc[bv32] %old\n    write_mem[bv32, {}, align=1] %slot, %oldw\n", self.endian),
                self.read("%backw", 32, "%slot") + &format!("    %back: bv{bits} = sext[bv{bits}] %backw\n")
                    + &self.set(self.saved, "%back") + &self.set(sp, "%spill"))
        } else {
            (frame + &format!("    write_mem[bv{bits}, {}, align=1] %slot, %old\n", self.endian),
                self.read("%back", bits, "%slot") + &self.set(self.saved, "%back") + &self.set(sp, "%spill"))
        }
    }

    /// A second leaf that only bounces back into the wrapper: with the counted
    /// wrapper it forms a two-function cycle.
    fn bounce(&self) -> String {
        format!("fn @leaf_b() -> () {{\nentry:\n{}{}    %m: bv{bits} = and %r, 7:bv{bits}\n{}    ret\n}}",
            self.call(MID, "after"), self.get("%r", self.result), self.set(self.result, "%m"), bits = self.bits)
    }

    /// A wrapper that calls the first leaf, uses what it returned, and may call
    /// the second; or a counted recursion through itself or through `partner`.
    fn mid(&self, rng: &mut Rng, partner: Option<u64>) -> String {
        let bits = self.bits;
        if partner.is_some() || rng.chance(12) {
            return format!("fn @mid() -> () {{\nentry:\n{}    %low: bv{bits} = and %n, 3:bv{bits}\n    %stop: bv1 = eq %low, 0:bv{bits}\n    \
                br_if %stop, base, again\nbase:\n{}    ret\nagain:\n    %less: bv{bits} = sub %low, 1:bv{bits}\n{}{}{}    %m: bv{bits} = and %r, 7:bv{bits}\n{}{}    ret\n}}",
                self.get("%n", self.counter), self.set(self.result, &self.immediate(rng.below(8) as u64)), self.set(self.counter, "%less"),
                self.call(partner.unwrap_or(MID), "after"), self.get("%r", self.result), self.set(self.result, "%m"), self.call(LEAF_A, "done"));
        }
        let (mut body, restore) = if rng.chance(25) { self.spill() } else { Default::default() };
        let (before, after) = self.pointer(rng, "a");
        body += &before;
        if rng.chance(40) {
            body += &self.set(self.scalar, &self.immediate(rng.below(6) as u64));
        }
        let kept = rng.chance(35);
        if kept {
            body += &self.set(self.saved, &self.immediate(5));
        }
        body += &(self.linked(rng, LEAF_A, "after") + &after + &self.get("%r", self.result));
        // What the leaf returned may be an address: use it as one.
        if rng.chance(30) {
            let (field, width) = (4 * rng.below(3), rng.pick(&[8, 16, 32]));
            body += &self.offset(rng, "%through", "%r", field);
            body += &if rng.chance(50) { self.read("%got", width, "%through") } else { self.write(width, "%through", 4 + rng.below(59)) };
        }
        body += &match rng.below(4) {
            0 => format!("    %m: bv{bits} = and %r, {}:bv{bits}\n", rng.pick(&[3, 7, 31])) + &self.set(self.result, "%m"),
            1 => format!("    %m: bv{bits} = add %r, 1:bv{bits}\n") + &self.set(self.result, "%m"),
            2 if kept => self.get("%s", self.saved) + &format!("    %m: bv{bits} = add %r, %s\n") + &self.set(self.result, "%m"),
            _ => String::new(),
        };
        if rng.chance(40) {
            let (before, after) = self.pointer(rng, "b");
            body += &(self.get("%held", self.result) + &before + &self.linked(rng, LEAF_B, "last") + &after);
            if rng.chance(50) {
                body += &self.set(self.result, "%held");
            }
        }
        format!("fn @mid() -> () {{\nentry:\n{body}{restore}    ret\n}}")
    }

    /// The root: calls the wrapper, indexes a word table with its result, and
    /// may call the second leaf.
    fn top(&self, rng: &mut Rng) -> String {
        let bits = self.bits;
        let (mut body, after) = self.pointer(rng, "a");
        if rng.chance(30) {
            body += &self.set(self.scalar, &self.immediate(rng.below(6) as u64));
        }
        body += &(self.call(MID, "back") + &after + &self.get("%i", self.result)
            + &format!("    %o: bv{bits} = shl %i, 2:bv{bits}\n    %t: bv{bits} = add {}, %o\n", self.immediate(self.table))
            + &self.read("%w", 32, "%t"));
        if rng.chance(50) {
            let (before, after) = self.pointer(rng, "b");
            body += &(before + &self.linked(rng, LEAF_B, "done") + &after);
        }
        format!("fn @top() -> () {{\nentry:\n{body}    ret\n}}")
    }

    fn generate(&self, seed: u64, index: usize) -> Vec<(u64, String)> {
        let mut rng = Rng::new(seed ^ (index as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x1c9a_11ed);
        let first = self.any_leaf(&mut rng, "leaf_a");
        let (second, wrapper) = if rng.chance(8) {
            (self.bounce(), self.mid(&mut rng, Some(LEAF_B)))
        } else {
            (self.any_leaf(&mut rng, "leaf_b"), self.mid(&mut rng, None))
        };
        vec![(LEAF_A, first), (LEAF_B, second), (MID, wrapper), (TOP, self.top(&mut rng))]
    }

    /// Entry registers from small scalars and the generated objects; the
    /// pointer cell and the objects hold arbitrary bytes. On a word-pointer
    /// machine every register is a sign-extended word, some of them one small
    /// displacement below the word's sign boundary. No register but the stack
    /// pointer refers to the stack, none but the link register holds the
    /// return address, and no bytes in memory spell a stack address: the frame
    /// contract the analysis works under holds for every generated store.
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
            let value = canonical(value);
            let reserved = value == self.return_address() || (self.stack - 4096..self.stack + 4096).contains(&value);
            state.regs.insert(RegId(reg), Bits::from_u64(width, if reserved { 0 } else { value }));
        }
        state.regs.insert(self.abi.stack_pointer, Bits::from_u64(width, self.stack));
        state.regs.insert(RegId(self.link), Bits::from_u64(width, self.return_address()));
        for (base, len) in [(self.globals, 64), (self.rows, 160), (self.heap, 256), (self.table, 128)] {
            for i in 0..len {
                // Neither target's stack addresses can be read without one of these bytes.
                let byte = rng.next_u64() as u8;
                state.ram.insert(base + i, if matches!(byte, 0x03 | 0x80) { 0 } else { byte });
            }
        }
        let target = (self.heap + 4 * rng.below(24) as u64) as u32;
        let bytes = if self.endian == "be" { target.to_be_bytes() } else { target.to_le_bytes() };
        for (i, byte) in bytes.into_iter().enumerate() {
            state.ram.insert(self.cell + i as u64, byte);
        }
        state
    }

    /// The link value of every root activation: inside the code table, where
    /// no generated pointer or scalar lies.
    fn return_address(&self) -> u64 {
        self.table - 0x100
    }

    /// An arbitrary register content that keeps the entry state's promises.
    fn scrambled(&self, rng: &mut Rng) -> Bits {
        let raw = rng.next_u64();
        let value = if self.words { raw as u32 as i32 as i64 as u64 } else { raw & 0xffff_ffff };
        let reserved = value == self.return_address() || (self.stack - 4096..self.stack + 4096).contains(&value);
        Bits::from_u64(Width::new(self.bits).expect("register width"), if reserved { 0 } else { value })
    }

    /// The address form a published origin names, as a region whose "accesses"
    /// are the values it explains.
    fn place(&self, origin: &ArgumentOrigin) -> Option<MemoryRegion> {
        let cell = CellKey { address: origin.base, width: Width::B32 };
        let base = match origin.kind {
            OriginKind::LoadedWord | OriginKind::CellElement => RegionBase::Loaded(cell),
            OriginKind::GlobalElement => RegionBase::Global(origin.base),
            OriginKind::CallerParameter => RegionBase::Register(RegId(origin.register)),
            OriginKind::CallerFrame => return None,
        };
        let arithmetic = match origin.word {
            0 => AddressArithmetic::Native,
            word => AddressArithmetic::SignExtended { word: Width::new(word)?, outer_offset: 0 },
        };
        let stride = (origin.stride != 0).then_some(Stride { step: origin.stride, index_bounds: origin.bounds });
        Some(MemoryRegion { base, offset: origin.offset, arithmetic, address_width: Width::new(self.bits)?, width: Width::B8, stride })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Leave {
    Return,
    Trap,
    /// A transfer out of the module: nothing returns to any caller.
    Open,
    /// The root itself executed an instruction the lifter has no model for.
    Unmodeled,
}

fn kind(region: &MemoryRegion) -> &'static str {
    match (region.base, region.stride.is_some()) {
        (RegionBase::Loaded(_), false) => "a loaded word",
        (RegionBase::Loaded(_), true) => "an element of a loaded word",
        (RegionBase::LoadedFrom(_), false) => "a word loaded through a pointer",
        (RegionBase::LoadedFrom(_), true) => "an element of a word loaded through a pointer",
        (RegionBase::Global(_), false) => "a global",
        (RegionBase::Global(_), true) => "a global element",
        (RegionBase::Stack, _) => "the frame",
        (RegionBase::Register(_) | RegionBase::Parameter(_), false) => "an entry register",
        (RegionBase::Register(_) | RegionBase::Parameter(_), true) => "an entry register element",
    }
}

fn bounded(value: AbsVal) -> bool {
    value != AbsVal::top(value.width())
}

/// Executes `code` while checking each activation against `facts`. The two
/// differ only in the mutant controls.
struct Runner<'a> {
    facts: &'a Facts,
    /// The indexer's rows for the same code, when they are under test too.
    published: Option<&'a Published>,
    code: &'a Module,
    host: Host<'static>,
    /// The function that executed each recorded event.
    owners: Vec<Address>,
    active: Vec<Address>,
    steps: usize,
    /// Returns made through a jump to the link value rather than a `ret`.
    machine_returns: usize,
    /// Those of them the function's summary recognizes for one link mode
    /// only, and counts as no returning path of the function: by the module
    /// analysis's summaries, and by those the indexer recorded.
    fixed_returns: (usize, usize),
    target: &'a Target,
    tally: &'a mut Tally,
}

impl Runner<'_> {
    /// The register's concrete value, or none if the run never set it. A fact
    /// of another width than the register holds is a wrong fact, not a skipped one.
    fn register(&self, reg: RegId, width: Width) -> Result<Option<u64>, String> {
        match self.host.state.regs.get(&reg) {
            Some(bits) if bits.width() != width => Err(format!("a {width} fact about {reg:?}, which holds {}", bits.width())),
            Some(bits) => Ok(Some(bits.low_u64())),
            None => Ok(None),
        }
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
        let link = entry.regs.get(&RegId(self.target.link)).map(Bits::low_u64);
        let first = self.host.effects.len();
        let returns_before = (self.machine_returns, self.fixed_returns);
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
                    self.passed(function, target, &entry, first)?;
                    let nested = self.call(target)?;
                    if nested != Leave::Return {
                        break nested;
                    }
                }
                Step::Exit(Exit::Return(_)) => {
                    self.returned(function, link)?;
                    break Leave::Return;
                }
                Step::Exit(Exit::Trap(TrapReason::Unimplemented)) => break self.unmodeled()?,
                Step::Exit(Exit::Trap(_)) => break Leave::Trap,
                // A jump to the address the activation was entered with returns to its caller.
                Step::Exit(Exit::IndirectJump(to)) if Some(to.pc) == link => {
                    self.returned(function, link)?;
                    self.machine_returns += 1;
                    self.tally.add("run", "machine return");
                    // Only a function whose summary has no returning path of its
                    // own was left through a return the summary does not count:
                    // each set of summaries says so for itself.
                    let uncounted = |effects: &Effects| effects.fixed_return.is_some() && !effects.can_return;
                    if facts.effects[&function].fixed_return.is_some() {
                        self.tally.add("run", "mode-fixed return");
                    }
                    self.fixed_returns.0 += usize::from(uncounted(&facts.effects[&function]));
                    self.fixed_returns.1 += usize::from(self.published.and_then(|published| published.effects.get(&function)).is_some_and(uncounted));
                    break Leave::Return;
                }
                Step::Exit(Exit::IndirectJump(_)) => break Leave::Open,
            }
        };
        self.active.pop();
        let fixed = (self.fixed_returns.0 != returns_before.1.0, self.fixed_returns.1 != returns_before.1.1);
        self.footprint(function, &entry, first, leave, (self.machine_returns != returns_before.0, fixed))?;
        Ok(leave)
    }

    /// The innermost activation executed an instruction the lifter has no
    /// model for. Every summary on the stack must carry the mark. In a callee
    /// the machine is taken to come back to the caller the way a host call
    /// does, with every data register rewritten, some bytes of the generated
    /// objects changed and the stack pointer two pages lower: no summary
    /// describes what such an instruction touches, so none may rely on
    /// anything it could have changed.
    fn unmodeled(&mut self) -> Result<Leave, String> {
        for function in &self.active {
            if !self.facts.analysis.unmodeled.contains(function) {
                return Err(format!("{function:?} reached an unmodeled instruction its analysis does not mark"));
            }
            if self.facts.analysis.return_values.contains_key(function) {
                return Err(format!("{function:?} exports return values past an unmodeled instruction"));
            }
            if self.published.is_some_and(|published| !published[function].unmodeled && published[function].failure.is_none()) {
                return Err(format!("{function:?} reached an unmodeled instruction its published row does not mark"));
            }
        }
        if self.active.len() == 1 {
            return Ok(Leave::Unmodeled);
        }
        let mut rng = Rng::new(self.steps as u64 ^ 0xa11e_17e5);
        for reg in self.target.registers.clone() {
            self.host.state.regs.insert(RegId(reg), self.target.scrambled(&mut rng));
        }
        for _ in 0..8 {
            let (base, len) = rng.pick(&[(self.target.globals, 64), (self.target.rows, 160), (self.target.heap, 256)]);
            let byte = rng.next_u64() as u8;
            // As in `entry`: no stored byte completes a stack address.
            self.host.state.ram.insert(base + rng.below(len) as u64, if matches!(byte, 0x03 | 0x80) { 0 } else { byte });
        }
        let width = Width::new(self.target.bits).expect("register width");
        let moved = self.target.stack - 0x2000 - 16 * rng.below(8) as u64;
        self.host.state.regs.insert(self.target.abi.stack_pointer, Bits::from_u64(width, moved));
        self.tally.add("run", "came back from an unmodeled instruction");
        Ok(Leave::Return)
    }

    /// The published argument evidence of `callee` against this executed call
    /// from `caller`: a known direct site of an analyzed function. `entry` and
    /// `first` are the calling activation's entry state and first event.
    fn passed(&mut self, caller: Address, callee: Address, entry: &Entry, first: usize) -> Result<(), String> {
        let Some(published) = self.published else { return Ok(()) };
        if published[&caller].failure.is_some() {
            self.tally.add("published", "call from a failed row");
            return Ok(());
        }
        let loads: Vec<_> = self.host.effects[first..].iter().filter_map(|(_, effect)| match effect {
            Effect::Loaded(address, width, value) => Some((*address, *width, *value)),
            Effect::Request(_) | Effect::Call(_) => None,
        }).collect();
        let stack = self.target.abi.stack_pointer;
        for argument in &published[&callee].caller_arguments {
            let Some(bits) = self.host.state.regs.get(&RegId(argument.register)) else { continue };
            let value = bits.low_u64();
            let wrong = |what: &str| format!("{callee:?} was called by {caller:?} with register {}={value:#x}, {what} of its published evidence {argument:?}",
                argument.register);
            if let Some(fact) = &argument.value {
                if !admits(fact, bits)? {
                    return Err(wrong("outside the joined bound"));
                }
                self.tally.add("published", "argument bound held");
            }
            // With no list cut and every non-constant site traced, the value is
            // one of the constants or has one of the origins.
            let traced: u32 = argument.origins.iter().map(|origin| origin.sites).sum();
            if argument.constants_truncated || argument.origins_truncated || traced != argument.nonconstant_sites {
                self.tally.add("published", "argument only partly described");
                continue;
            }
            // A frame origin is a constant distance from the caller's entry stack
            // pointer; the generated frames stay within a page of it.
            let frame = entry.regs.get(&stack).map_or(0, Bits::low_u64);
            let explained = argument.origins.iter().any(|origin| match self.target.place(origin) {
                Some(place) => covers(&place, entry, stack, &loads, value, Width::B8),
                None => value.wrapping_sub(frame).wrapping_add(4096) < 8192,
            });
            if argument.constants.contains(&value) {
                self.tally.add("published", "constant argument held");
            } else if explained {
                self.tally.add("published", "argument origin held");
            } else {
                return Err(wrong("neither a constant nor at an origin"));
            }
        }
        Ok(())
    }

    /// Every register fact of the value analysis at an executed terminator.
    fn terminator(&mut self, function: Address, block: BlockId) -> Result<(), String> {
        let facts = self.facts;
        let ranges = &facts.analysis.ranges[&function];
        if !ranges.reachable(block) {
            return Err(format!("{function:?} executed {block:?}, which the value analysis calls unreachable"));
        }
        for (reg, value) in ranges.registers(block) {
            let Some(concrete) = self.register(reg, value.width()).map_err(|e| format!("{function:?} at {block:?}: {e}"))? else { continue };
            if !value.contains(concrete) {
                return Err(format!("{function:?} reached {block:?} with {reg:?}={concrete:#x} outside {value:?}"));
            }
            if bounded(value) {
                self.tally.add("register fact", "held");
            }
        }
        Ok(())
    }

    /// A return of `function`, entered with `link` in the link register. Facts
    /// fixed to a link mode describe only an activation entered in that mode.
    fn returned(&mut self, function: Address, link: Option<u64>) -> Result<(), String> {
        let facts = self.facts;
        let entered = |bit: bool| link.is_some_and(|value| if bit { value & 1 == 1 } else { value & 3 == 0 });
        if let Some(row) = self.published.map(|published| &published[&function]) {
            if row.returns_mode.is_some_and(|bit| !entered(bit)) {
                self.tally.add("published", "return facts of another link mode");
            } else {
                for fact in &row.returns {
                    let Some(bits) = self.host.state.regs.get(&RegId(fact.register)) else { continue };
                    if !admits(fact, bits)? {
                        return Err(format!("{function:?} returned register {}={:#x} outside its published {fact:?}", fact.register, bits.low_u64()));
                    }
                    self.tally.add("published", if row.returns_mode.is_some() { "mode-fixed return fact held" } else { "return fact held" });
                }
            }
        }
        let Some(values) = facts.analysis.return_values.get(&function) else {
            self.tally.add("return values", "none exported");
            return Ok(());
        };
        if values.mode().is_some_and(|bit| !entered(bit)) {
            self.tally.add("return values", "of another link mode");
            return Ok(());
        }
        if values.mode().is_some() {
            self.tally.add("return values", "mode-fixed and entered in that mode");
        }
        let mut result = false;
        for (reg, value) in values.iter() {
            let Some(concrete) = self.register(reg, value.width()).map_err(|e| format!("{function:?} return values: {e}"))? else { continue };
            if !value.contains(concrete) {
                return Err(format!("{function:?} returned {reg:?}={concrete:#x} outside its exported {value:?}"));
            }
            result |= reg.0 == self.target.result;
        }
        self.tally.add("return values", if result { "result bounded and held" } else { "held" });
        Ok(())
    }

    /// Every memory access of the activation, its callees' included, against
    /// the function's own summary resolved at the activation's entry state:
    /// the module analysis's, and the one the indexer recorded its row from.
    /// `returns` tells whether the activation, or one below it, returned by a
    /// jump to its link value, and whether by one fixed to a link mode that
    /// the analysis's summaries, and the indexer's, count as no return.
    fn footprint(&mut self, function: Address, entry: &Entry, first: usize, leave: Leave, (machine, fixed): (bool, (bool, bool))) -> Result<(), String> {
        let facts = self.facts;
        self.covered(function, &facts.effects[&function], false, facts.analysis.unmodeled.contains(&function), (entry, first), leave, (machine, fixed.0))?;
        let Some(published) = self.published else { return Ok(()) };
        let row = &published[&function];
        // No generated module is beyond the indexer: a failed row would skip the check below.
        if let Some(failure) = &row.failure {
            return Err(format!("{function:?} failed indexing: {failure}"));
        }
        // Every analyzed row was recorded from a summary: one that is missing is not a pass.
        let effects = published.effects.get(&function).ok_or_else(|| format!("{function:?} has an analyzed row and no audited summary"))?;
        if row.effects.guarded {
            self.tally.add("index", "activation of a guarded row");
        }
        self.covered(function, effects, true, row.unmodeled, (entry, first), leave, (machine, fixed.1))
    }

    /// [`Self::footprint`] against one summary of the function, the indexer's if `indexed`.
    #[allow(clippy::too_many_arguments)]
    fn covered(
        &mut self, function: Address, effects: &Effects, indexed: bool, unmodeled: bool,
        (entry, first): (&Entry, usize), leave: Leave, (machine, fixed): (bool, bool),
    ) -> Result<(), String> {
        let which = if indexed { "index" } else { "analysis" };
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
            let covering = regions.iter().find(|region| covers(region, entry, self.target.abi.stack_pointer, &loads, address, width));
            let Some(region) = covering else {
                if unknown {
                    self.tally.add(match (indexed, nested) {
                        (true, _) => "indexed access",
                        (false, true) => "callee access",
                        (false, false) => "own access",
                    }, "flagged unknown");
                    continue;
                }
                return Err(format!("{function:?} omits the {direction} of {address:#x} executed by {:?} at {site:?} ({which} summary)\nentry: {:?}\nsummary: {effects:?}",
                    self.owners[n], entry.regs));
            };
            if indexed {
                self.tally.add("indexed access", if effects.guarded { "covered under a guarded summary" } else { "covered" });
                if nested && region.stride.is_some_and(|stride| stride.index_bounds.is_none()) {
                    self.tally.add("indexed access", "of a callee, covered by an unbounded element");
                }
                continue;
            }
            self.tally.add(if nested { "callee access covered by" } else { "own access covered by" }, kind(region));
            if nested && matches!(region.arithmetic, AddressArithmetic::SignExtended { .. }) {
                self.tally.add("callee access covered by", "a sign-extended word sum");
            }
        }
        match leave {
            Leave::Trap if !effects.trap => Err(format!("{function:?} omits the executed trap ({which} summary)")),
            Leave::Open if !effects.unresolved_indirect => Err(format!("{function:?} omits the executed open transfer ({which} summary)")),
            // A machine return the frame analysis did not recognize is an open
            // transfer to it: only a run that made one, here or below, may
            // return from a function whose summary has no return. Coming back
            // from an unmodeled instruction is likewise outside the summary,
            // and so is a return fixed to a link mode: the summary proves a
            // returning path for no mode, also above a call that matches it.
            Leave::Return if !effects.can_return && !(machine && effects.unresolved_indirect) && !fixed && !unmodeled => {
                Err(format!("{function:?} returned, which its {which} summary excludes"))
            }
            Leave::Unmodeled if !effects.trap => Err(format!("{function:?} omits the placeholder trap of its unmodeled instruction")),
            Leave::Return | Leave::Trap | Leave::Open | Leave::Unmodeled => Ok(()),
        }
    }
}

/// Run every function of `code` as a root from `state`, checking `facts`.
fn check(target: &Target, (facts, published): (&Facts, Option<&Published>), code: &Module, state: &Entry, tally: &mut Tally) -> Result<(), String> {
    for &root in code.keys() {
        let host = Host { state: state.clone(), replies: None, site: Site::Term(BlockId(0)), input_index: 0, peripheral_index: 0, effects: Vec::new() };
        let mut runner = Runner { facts, published, code, host, owners: Vec::new(), active: Vec::new(), steps: 0, machine_returns: 0, fixed_returns: (0, 0), target, tally: &mut *tally };
        match runner.call(root)? {
            Leave::Return => tally.add("run", "returned"),
            Leave::Trap => tally.add("run", "trapped"),
            Leave::Open => tally.add("run", "left the module"),
            Leave::Unmodeled => tally.add("run", "stopped at an unmodeled instruction"),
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
            // Both targets are indexed with and without the private-stack value contract.
            let published = publish_with(&code, target.abi, index % 4 >= 2)?;
            if published.footprints != 0 {
                tally.add("index", "callee summaries for entry constants");
            }
            let mut rng = Rng::new(seed ^ index as u64 ^ 0x7e57_ab1e);
            for _ in 0..8 {
                check(target, (&facts, Some(&published)), &code, &target.entry(&mut rng), &mut tally)?;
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
        ("published", "return fact held"), ("published", "constant argument held"), ("published", "argument bound held"),
        ("published", "argument origin held"),
        // A pointer walked by a loop, the indexer's own summaries, and those it prunes by a proved constant.
        ("own access covered by", "an entry register element"), ("indexed access", "covered"), ("indexed access", "flagged unknown"),
        ("indexed access", "of a callee, covered by an unbounded element"), ("index", "callee summaries for entry constants"),
    ];
    let rare = [("callee access covered by", "an element of a loaded word"), ("callee access covered by", "the frame"),
        ("run", "trapped"), ("run", "left the module"), ("run", "machine return"),
        ("run", "came back from an unmodeled instruction"), ("run", "stopped at an unmodeled instruction"),
        ("callee access covered by", "an entry register element"),
        ("index", "activation of a guarded row"), ("indexed access", "covered under a guarded summary"),
        ("run", "mode-fixed return"), ("published", "mode-fixed return fact held"), ("return values", "mode-fixed and entered in that mode")];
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
    violation_of((facts, None), code)
}

fn violation_of(summaries: (&Facts, Option<&Published>), code: &Module) -> Option<String> {
    let mut rng = Rng::new(DEEP_SEED);
    (0..16).find_map(|_| check(&GBA, summaries, code, &GBA.entry(&mut rng), &mut Tally::default()).err())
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

    // A summary that denies the wrapper a returning path is caught by its
    // return, also below a leaf that came back through a return fixed to a
    // link mode: that leaf has a plain return too, so its summary has one.
    // The wrapper's scalar sends every run of the second module down the
    // mode-fixed arm.
    let mut denied = facts(&original, &AAPCS)?;
    denied.effects.get_mut(&at(MID)).expect("wrapper summary").can_return = false;
    let error = violation(&denied, &original).ok_or("a summary without a returning path survived")?;
    assert!(error.contains("pc: 12288") && error.contains("returned, which its analysis summary excludes"), "{error}");
    let either = control(&CONTROL_LEAF.replace("    ret", "    %c: bv1 = ult %k, 4:bv32\n    br_if %c, plain, fixed\nplain:\n    ret\nfixed:\n    \
        %lr: bv32 = read_reg[14, bv32]\n    %back: bv32 = and %lr, 4294967292:bv32\n    indirect_jump 0:bv32, %back"),
        &CONTROL_MID.replace("    call 0:bv32, 4096:bv32, after", "    write_reg[1, bv32] 9:bv32\n    write_reg[14, bv32] 134217216:bv32\n    call 0:bv32, 4096:bv32, after"))?;
    let mut facts_either = facts(&either, &AAPCS)?;
    assert_eq!(violation(&facts_either, &either), None);
    let leaf = &facts_either.effects[&at(LEAF_A)];
    assert!(leaf.fixed_return.is_some() && leaf.can_return && facts_either.effects[&at(MID)].can_return);
    facts_either.effects.get_mut(&at(MID)).expect("wrapper summary").can_return = false;
    let error = violation(&facts_either, &either).ok_or("a denied return above a mode-fixed return survived")?;
    assert!(error.contains("pc: 12288") && error.contains("returned, which its analysis summary excludes"), "{error}");

    // The indexer's rows for the unmutated code hold; a mutant violates them
    // through the row alone, and so does a row that claims too much.
    let published = publish(&original, &AAPCS)?;
    assert_eq!(violation_of((&proved, Some(&published)), &original), None);
    let leaf = &published[&at(LEAF_A)];
    assert_eq!(leaf.returns.iter().find(|fact| fact.register == 0).map(|fact| fact.unsigned), Some((0, 3)));
    // The wrapper is the leaf's only known caller and always passes the loaded word.
    let pointer = leaf.caller_arguments.iter().find(|a| a.register == 0).expect("leaf argument evidence");
    assert_eq!((pointer.sites, pointer.nonconstant_sites, pointer.origins.len()), (1, 1, 1));
    let unmasked = control(&CONTROL_LEAF.replace("write_reg[0, bv32] %r", "write_reg[0, bv32] %k"), CONTROL_MID)?;
    let rows_only = facts(&unmasked, &AAPCS)?;
    let error = violation_of((&rows_only, Some(&published)), &unmasked).ok_or("a mutant survived the published rows")?;
    assert!(error.contains("outside its published"), "{error}");
    let mut narrowed = published.clone();
    narrowed.rows.get_mut(&at(MID)).expect("wrapper row").returns.iter_mut().for_each(|fact| (fact.unsigned, fact.signed) = ((5, 5), (5, 5)));
    let error = violation_of((&proved, Some(&narrowed)), &original).ok_or("a narrowed published return survived")?;
    assert!(error.contains("pc: 12288") && error.contains("outside its published"), "{error}");
    // The root is the wrapper's only known caller; a wrapper that sets a
    // constant scalar gives the leaf constant evidence the mutant breaks.
    let constant = control(CONTROL_LEAF, &CONTROL_MID.replace("    write_reg[4, bv32] 5:bv32", "    write_reg[4, bv32] 5:bv32\n    write_reg[1, bv32] 2:bv32"))?;
    let rows = publish(&constant, &AAPCS)?;
    let scalar = rows[&at(LEAF_A)].caller_arguments.iter().find(|a| a.register == 1).expect("scalar evidence");
    assert_eq!((scalar.constants.as_slice(), scalar.nonconstant_sites), ([2].as_slice(), 0));
    assert_eq!(violation_of((&facts(&constant, &AAPCS)?, Some(&rows)), &constant), None);
    let other = control(CONTROL_LEAF, &CONTROL_MID.replace("    write_reg[4, bv32] 5:bv32", "    write_reg[4, bv32] 5:bv32\n    write_reg[1, bv32] 3:bv32"))?;
    let error = violation_of((&facts(&other, &AAPCS)?, Some(&rows)), &other).ok_or("a changed constant argument survived")?;
    assert!(error.contains("its published evidence"), "{error}");

    // An exit the analysis cannot follow exports nothing, and the caller's index is unbounded.
    let open = control(&CONTROL_LEAF.replace("    ret", "    %c: bv1 = eq %k, 9:bv32\n    br_if %c, out, good\nout:\n    %t: bv32 = read_reg[2, bv32]\n    \
        indirect_jump 0:bv32, %t\ngood:\n    ret"), CONTROL_MID)?;
    let facts_open = facts(&open, &AAPCS)?;
    assert_eq!(violation(&facts_open, &open), None);
    assert!(!facts_open.analysis.return_values.contains_key(&at(LEAF_A)));
    assert_eq!(returned(&facts_open, MID), None);
    assert_eq!(table(&facts_open), None);
    assert!(facts_open.effects[&at(TOP)].unresolved_indirect);

    // An arm the lifter has no model for is no trap: the mark goes up the call
    // chain, nothing is exported, and no register is proved kept across the
    // call. Summaries computed as if the arm trapped claim all of that.
    let arm = |exit: &str| CONTROL_LEAF.replace("    ret", &format!("    %c: bv1 = ult %k, 300:bv32\n    br_if %c, alien, good\nalien:\n    {exit}\ngood:\n    ret"));
    let alien = control(&arm("trap_exit[unimplemented]"), CONTROL_MID)?;
    let facts_alien = facts(&alien, &AAPCS)?;
    assert_eq!(violation(&facts_alien, &alien), None);
    for function in [LEAF_A, MID, TOP] {
        assert!(facts_alien.analysis.unmodeled.contains(&at(function)), "{function:#x}");
        assert_eq!(returned(&facts_alien, function), None);
    }
    assert!(!facts_alien.analysis.unmodeled.contains(&at(LEAF_B)));
    assert_eq!(table(&facts_alien), None);
    let rows = publish(&alien, &AAPCS)?;
    assert!(rows[&at(TOP)].unmodeled && rows[&at(TOP)].returns.is_empty() && !rows[&at(LEAF_B)].unmodeled);
    assert_eq!(violation_of((&facts_alien, Some(&rows)), &alien), None);
    let mut facts_trap = facts(&control(&arm("trap_exit[1]"), CONTROL_MID)?, &AAPCS)?;
    assert_eq!(returned(&facts_trap, MID), Some((5, 8)));
    let error = violation(&facts_trap, &alien).ok_or("summaries that take an unmodeled arm for a trap survived")?;
    assert!(error.contains("reached an unmodeled instruction its analysis does not mark"), "{error}");
    // The mark is not the whole oracle: with it in place, the wrapper's register
    // facts from the trapping model fail on what the machine brings back.
    let mut stale = facts(&alien, &AAPCS)?;
    stale.analysis.ranges.insert(at(MID), facts_trap.analysis.ranges.remove(&at(MID)).expect("wrapper ranges"));
    let error = violation(&stale, &alien).ok_or("register facts kept across an unmodeled call survived")?;
    assert!(error.contains("pc: 12288") && error.contains("outside"), "{error}");

    // The machine comes back from that arm with another stack pointer. A wrapper
    // that stores below the pointer it reads back has no region for the store;
    // the trapping model's frame region for it fails on the moved pointer.
    let storing = CONTROL_MID.replace("after:\n", "after:\n    %sp: bv32 = read_reg[13, bv32]\n    %below: bv32 = sub %sp, 8:bv32\n    \
        write_mem[bv32, le, align=1] %below, 7:bv32\n");
    let moved = control(&arm("trap_exit[unimplemented]"), &storing)?;
    let mut facts_moved = facts(&moved, &AAPCS)?;
    assert_eq!(violation(&facts_moved, &moved), None);
    assert!(facts_moved.effects[&at(MID)].unknown_memory_write);
    let mut kept = facts(&control(&arm("trap_exit[1]"), &storing)?, &AAPCS)?;
    let framed = kept.effects.remove(&at(MID)).expect("wrapper summary");
    assert!(!framed.unknown_memory_write && framed.memory_writes.iter().any(|region| region.base == RegionBase::Stack), "{framed:?}");
    facts_moved.effects.insert(at(MID), framed);
    let error = violation(&facts_moved, &moved).ok_or("a frame region kept across an unmodeled call survived")?;
    assert!(error.contains("pc: 12288") && error.contains("omits the write of"), "{error}");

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

/// Reads a field for selector 0 and writes another for any other selector.
const SELECT_LEAF: &str = "fn @leaf() -> () {
entry:
    %p: bv32 = read_reg[0, bv32]
    %k: bv32 = read_reg[1, bv32]
    %first: bv1 = eq %k, 0:bv32
    br_if %first, zero, one
zero:
    %a: bv32 = add %p, 4:bv32
    %v: bv32 = read_mem[bv32, le, align=1] %a
    ret
one:
    %b: bv32 = add %p, 8:bv32
    write_mem[bv16, le, align=1] %b, 9:bv16
    ret
}";

/// The same arms, selected after a range check by a selector that went
/// through a private frame slot.
const SPILL_LEAF: &str = "fn @leaf() -> () {
entry:
    %p: bv32 = read_reg[0, bv32]
    %k: bv32 = read_reg[1, bv32]
    %inside: bv1 = ule %k, 7:bv32
    br_if %inside, body, bail
bail:
    ret
body:
    %sp: bv32 = read_reg[13, bv32]
    %slot: bv32 = sub %sp, 32:bv32
    write_reg[13, bv32] %slot
    write_mem[bv32, le, align=1] %slot, %k
    %s: bv32 = read_mem[bv32, le, align=1] %slot
    write_reg[13, bv32] %sp
    %first: bv1 = eq %s, 0:bv32
    br_if %first, zero, one
zero:
    %a: bv32 = add %p, 4:bv32
    %v: bv32 = read_mem[bv32, le, align=1] %a
    ret
one:
    %b: bv32 = add %p, 8:bv32
    write_mem[bv16, le, align=1] %b, 9:bv16
    ret
}";

/// Passes one object and the selector the text sets.
fn selecting(selector: &str) -> String {
    format!("fn @mid() -> () {{\nentry:\n    write_reg[0, bv32] 33554496:bv32\n{selector}    call 0:bv32, 4096:bv32, after\nafter:\n    ret\n}}")
}

/// A caller's summary may leave out what its callee does on another selector
/// only where the call site proves the selector: the checker must notice a
/// pruned summary held against a run that takes the other arm, and an
/// unproved selector must keep both arms.
#[test]
fn call_site_constant_controls() -> Result<(), String> {
    const OBJECT: u64 = 0x0200_0040;
    let zero = selecting("    write_reg[1, bv32] 0:bv32\n");
    let one = selecting("    write_reg[1, bv32] 1:bv32\n");
    let either = selecting("    %x: bv32 = read_reg[5, bv32]\n    %low: bv32 = and %x, 1:bv32\n    write_reg[1, bv32] %low\n");
    let lists = |regions: &std::collections::BTreeSet<MemoryRegion>, address: u64, width: Width| regions.iter()
        .any(|region| matches!(region.base, RegionBase::Global(_)) && covers(region, &Entry::default(), AAPCS.stack_pointer, &[], address, width));
    let writes = |published: &Published, pc: u64| {
        let effects = &published.effects[&at(pc)];
        (lists(&effects.memory_writes, OBJECT + 8, Width::B16), effects.unknown_memory_write)
    };
    let reads = |published: &Published, pc: u64| lists(&published.effects[&at(pc)].memory_reads, OBJECT + 4, Width::B32);
    let outcome = |summaries: &Published, code: &Module| -> Result<Option<String>, String> {
        Ok(violation_of((&facts(code, &AAPCS)?, Some(summaries)), code))
    };

    for (leaf, private, pruned) in [(SELECT_LEAF, false, true), (SELECT_LEAF, true, true), (SPILL_LEAF, false, false), (SPILL_LEAF, true, true)] {
        let build = |mid: &str| -> Result<(Module, Published), String> {
            let code = control(leaf, mid)?;
            let published = publish_with(&code, &AAPCS, private)?;
            Ok((code, published))
        };
        let (proved, mut summaries) = build(&zero)?;
        assert_eq!(outcome(&summaries, &proved)?, None);
        // The leaf's argument evidence and the wrapper's return facts name the
        // constant too, and would catch the runs below first: here the effect
        // summaries alone are on trial.
        summaries.rows.values_mut().for_each(|row| (row.caller_arguments.clear(), row.returns.clear()).0);
        // The generic callee and the root above the wrapper list both arms' accesses.
        assert_eq!((reads(&summaries, MID), writes(&summaries, LEAF_A).1), (true, false));
        // Only a selector the analysis follows to its branch prunes the write
        // away; a pruned summary through the frame slot says what it rests on.
        assert_eq!(writes(&summaries, MID), (!pruned, false), "{leaf} private={private}");
        assert_eq!(writes(&summaries, TOP), (!pruned, false), "{leaf} private={private}");
        let guarded = leaf == SPILL_LEAF && private;
        for function in [MID, TOP] {
            assert_eq!((summaries[&at(function)].effects.guarded, summaries.effects[&at(function)].guarded), (guarded, guarded));
        }
        assert!(!summaries[&at(LEAF_A)].effects.guarded && !summaries[&at(LEAF_B)].effects.guarded);
        assert_eq!(summaries.footprints != 0, pruned || leaf == SPILL_LEAF);

        // The other selector takes the arm a pruned summary left out. Held
        // against its own summaries the run passes; against the pruned ones
        // of the first module, the checker notices the write.
        let (other, own) = build(&one)?;
        assert_eq!(outcome(&own, &other)?, None);
        assert_eq!((reads(&own, MID), writes(&own, MID)), (!pruned, (true, false)));
        let error = outcome(&summaries, &other)?;
        if pruned {
            let error = error.ok_or("a run of the other arm survived a pruned summary")?;
            assert!(error.contains("omits the write of 0x2000048") && error.contains("(index summary)"), "{error}");
        } else {
            assert_eq!(error, None);
        }

        // A selector that is one of two values proves nothing: both arms stay,
        // every run passes, and the pruned summaries again do not cover it.
        let (open, unproved) = build(&either)?;
        assert_eq!((reads(&unproved, MID), writes(&unproved, MID)), (true, (true, false)));
        assert!(!unproved[&at(MID)].effects.guarded);
        assert_eq!(outcome(&unproved, &open)?, None);
        assert_eq!(outcome(&summaries, &open)?.is_some(), pruned);
    }
    Ok(())
}

/// Stores a byte at its pointer and every eighth byte after it, as often as
/// the low bits of its scalar say. The pointer is first read inside the loop.
const WALK_LEAF: &str = "fn @leaf() -> () {
entry:
    %k: bv32 = read_reg[1, bv32]
    %trips: bv32 = and %k, 3:bv32
    write_reg[1, bv32] %trips
    jump walk
walk:
    %p: bv32 = read_reg[0, bv32]
    write_mem[bv8, le, align=1] %p, 9:bv8
    %q: bv32 = add %p, 8:bv32
    write_reg[0, bv32] %q
    %n: bv32 = read_reg[1, bv32]
    %m: bv32 = sub %n, 1:bv32
    write_reg[1, bv32] %m
    %stop: bv1 = eq %n, 0:bv32
    br_if %stop, done, walk
done:
    ret
}";

/// A pointer advanced around a loop is an element sequence of its entry
/// value, in the module analysis and in the indexer's promoted code alike;
/// a walk by another step, or a second stage the summary never saw, is caught.
#[test]
fn walked_pointer_controls() -> Result<(), String> {
    let original = control(WALK_LEAF, CONTROL_MID)?;
    let proved = facts(&original, &AAPCS)?;
    let summaries = publish(&original, &AAPCS)?;
    assert_eq!(violation_of((&proved, Some(&summaries)), &original), None);
    let walked = |effects: &Effects, base: fn(&RegionBase) -> bool| {
        let steps: Vec<_> = effects.memory_writes.iter().filter(|region| base(&region.base) && region.width == Width::B8)
            .map(|region| region.stride.map(|stride| (stride.step, stride.index_bounds))).collect();
        (steps, effects.unknown_memory_write)
    };
    for effects in [&proved.effects, &summaries.effects] {
        // The leaf walks its entry register; the wrapper and the root, the word the wrapper loads.
        assert_eq!(walked(&effects[&at(LEAF_A)], |base| *base == RegionBase::Register(RegId(0))), (vec![Some((8, None))], false));
        for function in [MID, TOP] {
            assert_eq!(walked(&effects[&at(function)], |base| matches!(base, RegionBase::Loaded(_))), (vec![Some((8, None))], false), "{function:#x}");
        }
    }
    for (mutant, what) in [
        // Every fourth byte instead of every eighth.
        (WALK_LEAF.replace("add %p, 8:bv32", "add %p, 4:bv32"), "a walk by another step"),
        // A second store, one byte into each element.
        (WALK_LEAF.replace("    %q: bv32", "    %odd: bv32 = add %p, 1:bv32\n    write_mem[bv8, le, align=1] %odd, 9:bv8\n    %q: bv32"), "a second store per element"),
        // A second stage that goes on bytewise from where the first stopped.
        (WALK_LEAF.replace("done:\n    ret", "done:\n    %r: bv32 = read_reg[0, bv32]\n    %last: bv32 = add %r, 1:bv32\n    \
            write_mem[bv8, le, align=1] %last, 9:bv8\n    ret"), "a second stage"),
    ] {
        let mutant = control(&mutant, CONTROL_MID)?;
        // Against the module analysis of the original, and against the indexer's summaries alone.
        let error = violation(&proved, &mutant).ok_or_else(|| format!("{what} survived the analysis summaries"))?;
        assert!(error.contains("omits the write of") && error.contains("(analysis summary)"), "{what}: {error}");
        let error = violation_of((&facts(&mutant, &AAPCS)?, Some(&summaries)), &mutant).ok_or_else(|| format!("{what} survived the index summaries"))?;
        assert!(error.contains("omits the write of") && error.contains("(index summary)"), "{what}: {error}");
    }
    Ok(())
}

/// Returns the address of the field at offset 8 of its pointee.
const FIELD_LEAF: &str = "fn @leaf() -> () {
entry:
    %p: bv32 = read_reg[0, bv32]
    %f: bv32 = add %p, 8:bv32
    write_reg[0, bv32] %f
    ret
}";

/// Passes the cell's pointer and stores through what the leaf returns.
const THROUGH_MID: &str = "fn @mid() -> () {
entry:
    %p: bv32 = read_mem[bv32, le, align=1] 50331904:bv32
    write_reg[0, bv32] %p
    call 0:bv32, 4096:bv32, after
after:
    %r: bv32 = read_reg[0, bv32]
    write_mem[bv16, le, align=1] %r, 9:bv16
    ret
}";

/// The indexer places an access through a returned pointer where the callee
/// proves every return leaves it; a callee that returns something else on one
/// path proves nothing, and a run of one is caught by the other's summaries.
#[test]
fn returned_pointer_controls() -> Result<(), String> {
    let original = control(FIELD_LEAF, THROUGH_MID)?;
    let summaries = publish(&original, &AAPCS)?;
    assert_eq!(violation_of((&facts(&original, &AAPCS)?, Some(&summaries)), &original), None);
    let stored = |published: &Published, pc: u64| {
        let effects = &published.effects[&at(pc)];
        let through: Vec<_> = effects.memory_writes.iter().filter(|region| matches!(region.base, RegionBase::Loaded(_)))
            .map(|region| (region.offset, region.width, region.stride)).collect();
        (through, effects.unknown_memory_write)
    };
    for function in [MID, TOP] {
        assert_eq!(stored(&summaries, function), (vec![(8, Width::B16, None)], false), "{function:#x}");
    }
    // The module analysis summarizes all four functions at once and places nothing.
    assert!(facts(&original, &AAPCS)?.effects[&at(MID)].unknown_memory_write);

    // Another field than the summaries say.
    let moved = control(&FIELD_LEAF.replace("add %p, 8:bv32", "add %p, 12:bv32"), THROUGH_MID)?;
    let error = violation_of((&facts(&moved, &AAPCS)?, Some(&summaries)), &moved).ok_or("a moved return survived")?;
    assert!(error.contains("omits the write of") && error.contains("(index summary)"), "{error}");
    // A leaf that returns a global instead for some scalars: its own summaries
    // place nothing, and those of the original do not cover its run.
    let sometimes = control(&FIELD_LEAF.replace("    write_reg[0, bv32] %f\n    ret", "    %k: bv32 = read_reg[1, bv32]\n    %odd: bv32 = and %k, 1:bv32\n    \
        %c: bv1 = eq %odd, 0:bv32\n    br_if %c, field, other\nfield:\n    write_reg[0, bv32] %f\n    ret\nother:\n    write_reg[0, bv32] 50331680:bv32\n    ret"), THROUGH_MID)?;
    let own = publish(&sometimes, &AAPCS)?;
    assert_eq!(stored(&own, MID), (vec![], true));
    assert_eq!(violation_of((&facts(&sometimes, &AAPCS)?, Some(&own)), &sometimes), None);
    let error = violation_of((&facts(&sometimes, &AAPCS)?, Some(&summaries)), &sometimes).ok_or("a second return value survived")?;
    assert!(error.contains("omits the write of 0x3000020") && error.contains("(index summary)"), "{error}");
    Ok(())
}
