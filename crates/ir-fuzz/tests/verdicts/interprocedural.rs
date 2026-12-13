//! Sampled falsification of the interprocedural summaries: generated call
//! graphs are executed concretely across their calls, and every activation is
//! held against what the module analysis exported for its function: return
//! values, register facts at each executed terminator, and the memory
//! footprint including everything its callees touched. The same runs are held
//! against the rows the whole-image indexer publishes for the module: return
//! facts, the places returned addresses point at, remainder returns, and the
//! argument evidence of every executed call site; and against the effect
//! summaries those rows are recorded from, which use a callee summary
//! restricted to an entry interval wherever a call site proves it. Some
//! modules hold a host call the lifter cannot model, which the indexer
//! analyzes as the body a generated contract declares: the code that runs
//! keeps that contract, so every row resting on it must hold too.

use std::collections::{BTreeMap, BTreeSet};

use arch_common::{Abi, Lifted};
use arch_gba::AAPCS;
use arch_mips::O32;
use ir_analysis::{
    Analysis, Pc,
    discover::{Limits, discover_scoped},
    effects::{self, Effects, ExportSummary, Link, MemoryRegion, Placement, RegionBase, Slot, SlotBase, Stride},
    globals::CellKey,
    project::{
        ByteRange, RelativeRange,
        contracts::{CalleeContract, DeclaredMemory, DeclaredRange, DeclaredReturn, DeclaredWalk},
    },
    stride::AddressArithmetic,
    value::AbsVal,
};
use ir_core::{
    ast::{Access, Binary, Bits, BlockId, ContextId, Endian, Function, Inst, Op, Operand, RegId, TrapReason, ValueId, Width},
    provenance::{Address, Site},
    text::parse,
};
use ir_eval::{Executable, Exit, Machine, Step, trace::Request};
use ir_fuzz::Rng;
use ir_index::{ArgumentOrigin, FunctionSummary, Header, Index, OriginKind, PlaceRoot, RegisterFact, ReturnPlace, whole};

use super::{DEEP_SEED, EVAL_FUEL, Effect, Entry, Host, Load, Tally, covers, covers_bytes, env_number};

const LEAF_A: u64 = 0x1000;
const LEAF_B: u64 = 0x2000;
const MID: u64 = 0x3000;
const TOP: u64 = 0x4000;
const PROBE_LEAF: u64 = 0x5000;
const PROBE_CALLER: u64 = 0x6000;
const PROBE_DATA: u64 = 0x0202_0000;
const CALLER_DISPLACEMENT: u64 = 0x20;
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

/// Add a focused leaf and caller without changing the existing graph's RNG.
#[derive(Clone, Copy, Debug)]
enum Probe {
    Chain { constant: bool, depth: usize, fields: [u8; 5] },
    Bytes { constant: bool, subtract: bool, shift: u8, max: u8 },
    Rotated { low: u8 },
}

impl Probe {
    fn generate(seed: u64, index: usize) -> Self {
        let mut rng = Rng::new(seed ^ (index as u64).wrapping_mul(0x517c_c1b7_2722_0a95));
        match index % 8 {
            0 => Self::Rotated { low: rng.pick(&[1, 2, 3]) },
            6 | 7 => Self::Bytes {
                constant: index.is_multiple_of(2) == (index / 16).is_multiple_of(2), subtract: !(index / 8).is_multiple_of(2),
                shift: rng.pick(&[1, 2, 3]), max: rng.pick(&[3, 7, 15]),
            },
            kind => {
                // This probe tests the acyclic depth cap: adjacent equal
                // fields belong to the separate regular-path controls.
                let mut field = rng.pick(&[4, 8, 12, 16]);
                let fields = std::array::from_fn(|_| {
                    field = (field - 4 + rng.pick(&[4, 8, 12])) % 16 + 4;
                    field
                });
                Self::Chain { constant: matches!(kind, 3 | 4) || kind == 5 && rng.chance(50),
                    depth: match kind { 5 => effects::MAX_LOAD_DEPTH + 1, 4 => effects::MAX_LOAD_DEPTH, _ => 3 }, fields }
            }
        }
    }

    fn sources(self, target: &Target) -> [(u64, String); 2] {
        let bits = target.bits;
        let mut body = String::new();
        let result = match self {
            Self::Chain { constant, depth, fields } => {
                let mut ptr = "%root".to_owned();
                if !constant { body += &target.get(&ptr, target.arg); }
                for (i, field) in fields.into_iter().take(depth).enumerate() {
                    let address = if i == 0 && constant {
                        target.immediate(PROBE_DATA)
                    } else {
                        body += &format!("    %cell{i}: bv{bits} = add {ptr}, {field}:bv{bits}\n");
                        format!("%cell{i}")
                    };
                    ptr = format!("%ptr{i}");
                    body += &target.read_pointer(&ptr, &address);
                }
                ptr
            }
            Self::Bytes { constant, subtract, shift, max } => {
                let base = if constant { target.immediate(PROBE_DATA) }
                    else { body += &target.get("%base", target.arg); "%base".into() };
                body += &target.get("%k", target.scalar);
                let (mask, op) = (u64::from(max) << shift, if subtract { "sub" } else { "add" });
                body += &format!("    %masked: bv{bits} = and %k, {mask}:bv{bits}\n    %i: bv{bits} = lshr %masked, {shift}:bv{bits}\n    %ptr: bv{bits} = {op} {base}, %i\n");
                "%ptr".into()
            }
            Self::Rotated { .. } => {
                body += &target.get("%a", target.arg);
                body += &target.read("%raw", 32, "%a");
                body += "    %low: bv32 = and %a, 3:bv32\n    %n: bv32 = shl %low, 3:bv32\n    %ptr: bv32 = ror %raw, %n\n";
                "%ptr".into()
            }
        };
        body += &target.write(8, &result, 9);
        body += &target.set(target.result, &result);
        let mut caller = String::new();
        if matches!(self, Self::Chain { constant: false, .. }) {
            caller += &target.get("%base", target.arg);
            caller += &format!("    %shifted: bv{bits} = add %base, {CALLER_DISPLACEMENT}:bv{bits}\n");
            caller += &target.set(target.arg, "%shifted");
        }
        caller += &(target.call(PROBE_LEAF, "after") + &target.get("%ptr", target.result));
        caller += &target.read("%loaded", 8, "%ptr");
        [(PROBE_LEAF, format!("fn @probe() -> () {{\nentry:\n{body}    ret\n}}")),
            (PROBE_CALLER, format!("fn @probe_caller() -> () {{\nentry:\n{caller}    ret\n}}"))]
    }

    fn seed(self, target: &Target, state: &mut Entry) {
        let width = Width::new(target.bits).expect("register width");
        let mut word = |address, pointer: u64| {
            let word = pointer as u32;
            let bytes = if target.words { word.to_be_bytes() } else { word.to_le_bytes() };
            state.ram.extend(bytes.into_iter().enumerate().map(|(i, byte)| (address + i as u64, byte)));
        };
        let root = match self {
            Self::Chain { constant, depth, fields } => {
                // The caller shifts an entry-register root before the call.
                for displace in [0, CALLER_DISPLACEMENT].into_iter().take(if constant { 1 } else { 2 }) {
                    let mut ptr = PROBE_DATA + displace;
                    for (i, field) in fields.into_iter().take(depth).enumerate() {
                        let next = ptr + 0x100;
                        word(ptr + if i == 0 && constant { 0 } else { u64::from(field) }, next);
                        ptr = next;
                    }
                }
                (!constant).then_some(PROBE_DATA)
            }
            Self::Bytes { constant, .. } => (!constant).then_some(PROBE_DATA),
            Self::Rotated { low } => {
                let address = PROBE_DATA + u64::from(low);
                word(address, u64::from(((PROBE_DATA + 0x300) as u32).rotate_left(u32::from(low) * 8)));
                Some(address)
            }
        };
        if let Some(root) = root { state.regs.insert(RegId(target.arg), Bits::from_u64(width, root)); }
    }

    /// Unknown is allowed in the general oracle, not as a substitute for one
    /// of these places. Crossing the acyclic depth cap must lose the place.
    fn audit(self, target: &Target, published: &Published) -> Result<&'static str, String> {
        let leaf = &published[&at(PROBE_LEAF)];
        let origins = leaf.return_origins.iter().filter(|origin| origin.register == target.result);
        let mut places = origins.flat_map(|origin| &origin.places);
        let local = &published.effects[&at(PROBE_LEAF)];
        let caller = &published.effects[&at(PROBE_CALLER)];
        if matches!(self, Self::Chain { depth, .. } if depth > effects::MAX_LOAD_DEPTH) {
            return if places.next().is_none() && local.unknown_memory_write && caller.unknown_memory_read
                && local.unknown_causes.write.contains(effects::UnknownCause::LoadDepthLimit)
            {
                Ok("over-depth chain stayed unknown")
            } else { Err(format!("an over-depth chain retained a place or had the wrong cause: {self:?}; {:?}; {local:?}; {caller:?}", leaf.return_origins)) };
        }
        let expected = |region: &MemoryRegion| {
            if region.width != Width::B8 { return false; }
            match self {
                Self::Chain { constant, depth, .. } => matches!(region.base, RegionBase::LoadedFrom(slot) if slot.loads() == depth
                    && matches!(slot.base, SlotBase::Cell(_)) == constant),
                Self::Bytes { max, .. } => region.stride.is_some_and(|stride| {
                    stride.step.unsigned_abs() == 1 && stride.index_bounds == Some((0, u64::from(max)))
                }),
                Self::Rotated { .. } => matches!(region.base, RegionBase::LoadedFrom(slot) if slot.loads() == 1),
            }
        };
        if !places.any(|place| target.returned(place).is_some_and(|region| expected(&region)))
            || !local.memory_writes.iter().any(expected) || !caller.memory_reads.iter().any(expected)
            || local.unknown_memory_write || caller.unknown_memory_read
        {
            return Err(format!("missing probe place: {self:?}; {:?}; {local:?}; {caller:?}", leaf.return_origins));
        }
        Ok(match self {
            Self::Chain { constant: true, .. } => "acyclic chain from a constant cell",
            Self::Chain { constant: false, .. } => "acyclic chain from an entry register",
            Self::Bytes { subtract: true, .. } => "bounded byte subtraction",
            Self::Bytes { subtract: false, .. } => "bounded byte addition",
            Self::Rotated { .. } => "unaligned ARM word load",
        })
    }
}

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
    /// Callee effect summaries built under entry conditions.
    footprints: usize,
    /// Functions of a linked library: they run, but have no row here.
    linked: BTreeSet<Address>,
}

impl std::ops::Index<&Address> for Published {
    type Output = FunctionSummary;

    fn index(&self, function: &Address) -> &FunctionSummary {
        &self.rows[function]
    }
}

impl Published {
    /// The row of `function`, or `None` for a linked library's function,
    /// which has none in the host's index.
    fn row(&self, function: &Address) -> Option<&FunctionSummary> {
        (!self.linked.contains(function)).then(|| &self[function])
    }
}

fn publish(code: &Module, abi: &Abi<'_>) -> Result<Published, String> {
    publish_with(code, abi, false)
}

fn publish_with(code: &Module, abi: &Abi<'_>, private_stack_values: bool) -> Result<Published, String> {
    publish_declared(code, abi, private_stack_values, None)
}

/// The module's rows as the whole-image indexer builds them from one root per
/// function, after a round trip through the index's own bytes, with or
/// without the opt-in private-stack value contract. The function `declared`
/// names is lifted as an instruction the lifter has no model for and
/// analyzed as the body its contract declares; the code that runs is still
/// `code`'s.
fn publish_declared(code: &Module, abi: &Abi<'_>, private_stack_values: bool, declared: Option<&CalleeContract>) -> Result<Published, String> {
    let width = abi.pointer_width;
    let declared = declared.map(|contract| Ok::<_, String>((Address::from(contract.address), contract.model(width, &|_| Some(width))?)))
        .transpose()?.into_iter().collect::<BTreeMap<_, _>>();
    publish_replacements(code, abi, private_stack_values, Some(&declared), None)
}

fn publish_replacements(code: &Module, abi: &Abi<'_>, private_stack_values: bool, declared: Option<&Module>, proved: Option<&Module>)
    -> Result<Published, String> {
    let entries: BTreeMap<_, _> = code.keys().map(|&entry| (entry, format!("f{:x}", entry.pc))).collect();
    let limits = Limits { max_functions: 1, ..Limits::default() };
    let declared = declared.filter(|bodies| !bodies.is_empty());
    let proved = proved.filter(|bodies| !bodies.is_empty());
    let host = parse("fn @host() -> () {\nentry:\n    trap_exit[unimplemented]\n}")?;
    let lifted = |a: Address| if declared.is_some_and(|bodies| bodies.contains_key(&a))
        || proved.is_some_and(|bodies| bodies.contains_key(&a)) { Some(host.clone()) } else { code.get(&a).cloned() };
    let options = whole::BuildOptions { private_stack_values, declared, proved, ..Default::default() };
    let mut effects = BTreeMap::new();
    let (mut functions, profile) = whole::build_audited(&entries, abi, &[], Limits::default(), options,
        &mut |function, summary: &Effects| { effects.insert(function, summary.clone()); },
        // The module's functions are the entries: a jump to one may be a tail call.
        |entry| discover_scoped(&[entry], abi, &[], limits, |_, a| Ok(lifted(a).map(|f| Lifted::new(f, BTreeMap::new(), 4))), None,
            ir_analysis::discover::Tails { starts: &|a| code.contains_key(&a), ..ir_analysis::discover::Tails::REFUSED }))?;
    functions.sort_unstable_by_key(|f| f.entry);
    let mut contracts = if private_stack_values { vec![whole::PRIVATE_STACK_VALUE_CONTRACT.to_owned()] } else { vec![] };
    if declared.is_some() {
        contracts.push(whole::DECLARED_BODY_CONTRACT.to_owned());
    }
    if let Some(bodies) = proved {
        contracts.push(whole::PROVED_RECEIPT_CONTRACT.to_owned());
        // The receipt evidence each proved body's row names in the header.
        contracts.extend(bodies.keys().map(|&entry| format!("{}{}: SHA-1 {}", whole::PROVED_RECEIPT_PREFIX, Pc::from(entry), "cd".repeat(20))));
    }
    let isa = match abi.name {
        "aapcs" => "gba",
        "o32" => "mips",
        other => return Err(format!("unhandled oracle ABI {other}")),
    };
    let mut semantic_contract = ir_index::SemanticContract::new(&"ab".repeat(20), isa, abi.name, Default::default());
    semantic_contract.assumptions.private_stack_values = private_stack_values;
    if let Some(bodies) = declared {
        semantic_contract.declared = ir_index::driver::declaration_identities(bodies, &BTreeMap::new());
    }
    if let Some(bodies) = proved {
        semantic_contract.proved = bodies.keys().map(|&entry| ir_index::EntryIdentity { entry: entry.into(), sha1: "cd".repeat(20) }).collect();
    }
    let header = Header { semantic_contract, contracts };
    let index = Index { header, functions, ..Index::default() };
    let mut bytes = Vec::new();
    index.write(&mut bytes)?;
    let read = Index::read(bytes.as_slice())?;
    if read.functions != index.functions {
        return Err("the published rows changed in a round trip through their index".into());
    }
    let rows = read.functions.into_iter().map(|f| (f.entry.into(), f)).collect();
    Ok(Published { rows, effects, footprints: profile.specialization_footprints, linked: BTreeSet::new() })
}

/// A library of one exported function, `library`'s only one, as its index
/// exports it.
fn exported(library: &Module, abi: &Abi<'_>) -> Result<ExportSummary, String> {
    let entries: BTreeMap<_, _> = library.keys().map(|&entry| (entry, format!("f{:x}", entry.pc))).collect();
    let exports: BTreeSet<Address> = library.keys().copied().collect();
    let limits = Limits { max_functions: 1, ..Limits::default() };
    let options = whole::BuildOptions { exports: Some(&exports), ..Default::default() };
    let (_, _, mut summaries) = whole::build_exporting(&entries, abi, &[], Limits::default(), options,
        |entry| discover_scoped(&[entry], abi, &[], limits, |_, a| Ok(library.get(&a).cloned().map(|f| Lifted::new(f, BTreeMap::new(), 4))), None,
            ir_analysis::discover::Tails { starts: &|a| library.contains_key(&a), ..ir_analysis::discover::Tails::REFUSED }))?;
    let (_, summary) = summaries.exports.pop_first().ok_or("the library exported nothing")?;
    Ok(summary)
}

/// The rows of `code` but the `linked` functions, which run as `code` has
/// them and are analyzed as the summaries bound at their addresses.
fn publish_linked(code: &Module, abi: &Abi<'_>, linked: &BTreeMap<Address, (ExportSummary, Vec<Placement>)>) -> Result<Published, String> {
    let entries: BTreeMap<_, _> = code.keys().filter(|entry| !linked.contains_key(entry)).map(|&entry| (entry, format!("f{:x}", entry.pc))).collect();
    let limits = Limits { max_functions: 1, ..Limits::default() };
    let sources = linked.keys().map(|&at| (at, "cd".repeat(20))).collect();
    let options = whole::BuildOptions { linked: Some(linked), linked_sources: Some(&sources), ..Default::default() };
    let mut effects = BTreeMap::new();
    let (mut functions, profile) = whole::build_audited(&entries, abi, &[], Limits::default(), options,
        &mut |function, summary: &Effects| { effects.insert(function, summary.clone()); },
        |entry| discover_scoped(&[entry], abi, &[], limits, |_, a| Ok(entries.contains_key(&a).then(|| code[&a].clone()).map(|f| Lifted::new(f, BTreeMap::new(), 4))), None,
            ir_analysis::discover::Tails { starts: &|a| entries.contains_key(&a), ..ir_analysis::discover::Tails::REFUSED }))?;
    functions.sort_unstable_by_key(|f| f.entry);
    let placement = linked.values().next().and_then(|(_, places)| places.first().copied()).ok_or("nothing linked")?;
    let library = whole::LinkedLibrary { name: "library".into(), sha1: "cd".repeat(20), exports_sha256: "0".repeat(64),
        bound: linked.len(), declared: linked.values().any(|(summary, _)| summary.uses_declared_contract()), placement };
    let mut semantic_contract = ir_index::SemanticContract::new(&"ab".repeat(20), "gba", "aapcs", Default::default());
    semantic_contract.linked_exports.push(library);
    let header = Header { semantic_contract, contracts: vec![] };
    let index = Index { header, functions, ..Index::default() };
    let mut bytes = Vec::new();
    index.write(&mut bytes)?;
    let read = Index::read(bytes.as_slice())?;
    let rows = read.functions.into_iter().map(|f| (f.entry.into(), f)).collect();
    Ok(Published { rows, effects, footprints: profile.specialization_footprints, linked: linked.keys().copied().collect() })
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
        self.read_pointer(to, &self.immediate(self.cell))
    }

    fn read_pointer(&self, to: &str, address: &str) -> String {
        if self.words {
            self.read(&format!("{to}w"), 32, address) + &format!("    {to}: bv{} = sext[bv{}] {to}w\n", self.bits, self.bits)
        } else {
            self.read(to, self.bits, address)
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
            // A pointer loaded through the argument: a word loaded through a pointer, two loads deep.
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
        body += &match rng.below(10) {
            // The address of one of the pointee's fields.
            6 => {
                let field = 4 * rng.below(4);
                self.offset(rng, "%r", "%p", field) + &self.set(self.result, "%r")
            }
            // Null for small scalars, else the address of a field.
            7 => {
                let (field, below) = (4 * rng.below(4), self.immediate(1 + rng.below(4) as u64));
                format!("    %nz: bv1 = ult %k, {below}\n    br_if %nz, rnull, rptr\nrnull:\n{}    jump rjoin\nrptr:\n", self.set(self.result, &self.immediate(0)))
                    + &self.offset(rng, "%nf", "%p", field) + &self.set(self.result, "%nf") + "    jump rjoin\nrjoin:\n"
            }
            // The word at a field of the pointee: an address two loads deep.
            8 => {
                let field = 4 * rng.below(3);
                let loaded = if self.words { self.read("%lw", 32, "%la") + &format!("    %lq: bv{bits} = sext[bv{bits}] %lw\n") } else { self.read("%lq", bits, "%la") };
                self.offset(rng, "%la", "%p", field) + &loaded + &self.set(self.result, "%lq")
            }
            9 => format!("    %r: bv{bits} = urem %p, %k\n") + &self.set(self.result, "%r"),
            0 | 1 => format!("    %r: bv{bits} = and %k, {mask}:bv{bits}\n") + &self.set(self.result, "%r"),
            2 => format!("    %low: bv{bits} = and %k, {mask}:bv{bits}\n    %r: bv{bits} = add %low, {constant}:bv{bits}\n") + &self.set(self.result, "%r"),
            3 => self.set(self.result, &self.immediate(constant)),
            4 => self.set(self.result, "%k"),
            _ => String::new(),
        };
        let threshold = self.immediate(rng.below(5) as u64);
        let (small, large) = (self.set(self.result, &self.immediate(rng.below(9) as u64)), self.set(self.result, &self.immediate(16 + rng.below(9) as u64)));
        let exit = match rng.below(14) {
            // A return fixed to one mode: the link value with its mode bits cleared.
            12 | 13 if !self.words => self.get("%lr", self.link) + "    %back: bv32 = and %lr, 4294967292:bv32\n    indirect_jump 0:bv32, %back\n",
            12 | 13 => "    ret\n".into(),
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
        // What the leaf returned may be an address: use it as one, through a
        // field only where it is not null.
        if rng.chance(30) {
            let (field, width) = (4 * rng.below(3), rng.pick(&[8, 16, 32]));
            let checked = field != 0;
            if checked {
                body += &format!("    %isnull: bv1 = eq %r, {}\n    br_if %isnull, unused, used\nused:\n", self.immediate(0));
            }
            body += &self.offset(rng, "%through", "%r", field);
            body += &if rng.chance(50) { self.read("%got", width, "%through") } else { self.write(width, "%through", 4 + rng.below(59)) };
            if checked {
                body += "    jump unused\nunused:\n";
            }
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

    /// The module, and the contract of its host call if the second leaf is one.
    fn generate(&self, seed: u64, index: usize) -> (Vec<(u64, String)>, Option<CalleeContract>) {
        let mut rng = Rng::new(seed ^ (index as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x1c9a_11ed);
        let mut side = Rng::new(seed ^ (index as u64).wrapping_mul(0x2545_f491_4f6c_dd1d) ^ 0xdec1_a7ed);
        let first = self.any_leaf(&mut rng, "leaf_a");
        let (second, wrapper, declared) = if rng.chance(8) {
            (self.bounce(), self.mid(&mut rng, Some(LEAF_B)), None)
        } else if side.chance(12) {
            let (host, contract) = self.host(&mut side, LEAF_B);
            (host, self.mid(&mut rng, None), Some(contract))
        } else {
            (self.any_leaf(&mut rng, "leaf_b"), self.mid(&mut rng, None), None)
        };
        (vec![(LEAF_A, first), (LEAF_B, second), (MID, wrapper), (TOP, self.top(&mut rng))], declared)
    }

    /// A leaf the lifter cannot model (a host call), as the code that runs
    /// and the contract a project declares for it: byte accesses at fields
    /// of its pointer and at globals, a result bounded by a mask, a remainder
    /// by its scalar or the scalar itself, and a scratch register. The
    /// contract claims all the code does, and sometimes more; addresses are
    /// native sums, as a declared range is.
    fn host(&self, rng: &mut Rng, address: u64) -> (String, CalleeContract) {
        let bits = self.bits;
        let mut body = self.get("%p", self.arg) + &self.get("%k", self.scalar);
        // Fields and globals, each read and written.
        let mut touched = [[false; 2]; 2];
        for n in 0..rng.below(4) {
            let (global, write) = (rng.chance(40), rng.chance(50));
            let at = if global {
                self.immediate(self.globals + rng.below(48) as u64)
            } else {
                body += &format!("    %a{n}: bv{bits} = add %p, {}:bv{bits}\n", rng.below(24));
                format!("%a{n}")
            };
            body += &if write { self.write(8, &at, 4 + rng.below(59)) } else { self.read(&format!("%v{n}"), 8, &at) };
            touched[usize::from(write)][usize::from(global)] = true;
        }
        let mut declare = |[fields, globals]: [bool; 2]| {
            let mut ranges = Vec::new();
            if fields {
                ranges.push(if rng.chance(50) {
                    DeclaredRange::Relative(RelativeRange { register: self.arg, start: 0, end: 24 })
                } else {
                    DeclaredRange::Walk(DeclaredWalk { walk: self.arg })
                });
            }
            if globals {
                ranges.push(DeclaredRange::Absolute(ByteRange { start: self.globals, end: self.globals + 48 }));
            }
            if rng.chance(15) { DeclaredMemory::Unknown } else if ranges.is_empty() { DeclaredMemory::None } else { DeclaredMemory::Ranges(ranges) }
        };
        let (memory_reads, memory_writes) = (declare(touched[0]), declare(touched[1]));
        let (mut writes, mut must_write, mut returns) = (Vec::new(), Vec::new(), Vec::new());
        let result = match rng.below(4) {
            0 => {
                let mask = rng.pick(&[1, 3, 7, 255]);
                returns.push(DeclaredReturn { register: self.result, max: Some(mask), remainder_by: None });
                Some(format!("    %r: bv{bits} = and %k, {mask}:bv{bits}\n"))
            }
            1 => {
                returns.push(DeclaredReturn { register: self.result, max: None, remainder_by: Some(self.scalar) });
                Some(format!("    %r: bv{bits} = urem %p, %k\n"))
            }
            2 => Some(format!("    %r: bv{bits} = add %k, 0:bv{bits}\n")),
            _ => None,
        };
        if let Some(result) = result {
            body += &(result + &self.set(self.result, "%r"));
            writes.push(self.result);
            must_write.push(self.result);
        }
        if rng.chance(40) {
            body += &self.set(self.index, "%k");
            writes.push(self.index);
        }
        // A scratch register the code leaves alone may still be declared written.
        if rng.chance(30) {
            writes.push(if self.words { 8 } else { 3 });
        }
        let contract = CalleeContract {
            allocator: None,
            address: Pc::from(at(address)), evidence: "generated host call".into(), reads: vec![self.arg, self.scalar],
            writes, must_write, memory_reads, memory_writes, returns, noreturn: false,
        };
        (format!("fn @host() -> () {{\nentry:\n{body}    ret\n}}"), contract)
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

    /// The address form of a published return place, as [`Self::place`].
    fn returned(&self, place: &ReturnPlace) -> Option<MemoryRegion> {
        let arithmetic = |word: u16| Some(match word {
            0 => AddressArithmetic::Native,
            word => AddressArithmetic::SignExtended { word: Width::new(word)?, outer_offset: 0 },
        });
        let address_width = Width::new(self.bits)?;
        let base = match place.root {
            PlaceRoot::Constant => RegionBase::Global(place.base),
            PlaceRoot::EntryRegister => RegionBase::Register(RegId(place.register)),
            PlaceRoot::LoadedWord => RegionBase::Loaded(CellKey { address: place.base, width: Width::new(place.loaded_bits)? }),
            PlaceRoot::LoadedThrough => {
                let mut cells = place.inner.iter().chain(std::iter::once(place.through.as_ref()?));
                let first = cells.next()?;
                let root = match first.root {
                    PlaceRoot::Constant => SlotBase::Global(first.base),
                    PlaceRoot::EntryRegister => SlotBase::Register(RegId(first.register)),
                    PlaceRoot::LoadedWord => SlotBase::Cell(CellKey { address: first.base, width: Width::new(first.loaded_bits)? }),
                    PlaceRoot::LoadedThrough => return None,
                };
                let link = |cell: &ir_index::PlaceCell| Some(Link {
                    offset: cell.offset, arithmetic: arithmetic(cell.word)?, address: address_width, width: Width::new(cell.bits)?, step: cell.step,
                    repeated: cell.repeated,
                });
                let first_link = link(first)?;
                let mut links = [first_link; effects::MAX_LOAD_DEPTH];
                let mut len = 1;
                for cell in cells {
                    if cell.root != PlaceRoot::LoadedThrough { return None; }
                    *links.get_mut(len)? = link(cell)?;
                    len += 1;
                }
                RegionBase::LoadedFrom(Slot::new(root, &links[..len])?)
            }
        };
        let stride = (place.stride != 0).then_some(Stride { step: place.stride, index_bounds: place.bounds });
        Some(MemoryRegion { base, offset: place.offset, arithmetic: arithmetic(place.word)?, address_width, width: Width::B8, stride })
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
        (RegionBase::Fresh(_), _) => "a fresh allocation",
        (RegionBase::Register(_) | RegionBase::Parameter(_), false) => "an entry register",
        (RegionBase::Register(_) | RegionBase::Parameter(_), true) => "an entry register element",
    }
}

fn bounded(value: AbsVal) -> bool {
    value != AbsVal::top(value.width())
}

/// The GBA lifter emits four adjacent operations for a potentially unaligned
/// LDR. The IR evaluator supplies the actual rotated word; never infer one
/// for a raw read or for a different use of the low address bits.
fn gba_word_rotation(insts: &[Inst]) -> Option<ValueId> {
    let [.., load, mask, shift, rotate] = insts else { return None };
    if rotate.op != Op::Binary(Binary::Ror) { return None; }
    let three = Operand::Imm(Bits::from_u64(Width::B32, 3));
    if load.op != Op::ReadMem(Access { width: Width::B32, endian: Endian::Little, align: 1 })
        || mask.op != Op::Binary(Binary::And) || mask.args[0] != load.args[0] || mask.args[1] != three
        || shift.op != Op::Binary(Binary::Shl) || shift.args.as_slice() != [Operand::Value(mask.results[0].id), three]
        || rotate.args.as_slice() != [Operand::Value(load.results[0].id), Operand::Value(shift.results[0].id)]
    {
        return None;
    }
    Some(rotate.results[0].id)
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
            if !self.target.words && let Site::Inst(block, index) = site {
                self.observe_rotation(f, &machine, block, index)?;
            }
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
                    let sites = self.published.and_then(|rows| rows.row(&function)).into_iter()
                        .flat_map(|row| &row.remainder_uses).filter(|site| site.block == block.0);
                    let mut remainder_checks = Vec::new();
                    for site in sites {
                        if Address::from(site.callee) != target {
                            return Err(format!("{function:?} scoped remainder names the wrong callee at {block:?}"));
                        }
                        let claim = &site.claim;
                        if let Some(bit) = claim.scoped.scope.link_mode {
                            let link = self.host.state.regs.get(&RegId(self.target.link)).map(Bits::low_u64);
                            if !link.is_some_and(|link| if bit { link & 1 == 1 } else { link & 3 == 0 }) {
                                return Err(format!("{function:?} scoped remainder did not establish its link mode at {block:?}"));
                            }
                        }
                        let width = claim.scoped.width().ok_or("invalid scoped remainder width")?;
                        if let Some(divisor) = self.register(RegId(claim.divisor), width)? {
                            if divisor == 0 {
                                return Err(format!("{function:?} scoped remainder divisor was zero at {block:?}"));
                            }
                            remainder_checks.push((RegId(claim.register), width, divisor));
                        }
                    }
                    let nested = self.call(target)?;
                    if nested != Leave::Return {
                        break nested;
                    }
                    for (result, width, divisor) in remainder_checks {
                        if let Some(value) = self.register(result, width)? {
                            if value >= divisor {
                                return Err(format!("{function:?} scoped remainder {result:?}={value:#x} is not below the pre-call divisor {divisor:#x}"));
                            }
                            self.tally.add("published", "scoped remainder discharge held");
                        }
                    }
                }
                Step::Exit(Exit::Return(_)) => {
                    self.returned(function, link, &entry, first)?;
                    break Leave::Return;
                }
                Step::Exit(Exit::Trap(TrapReason::Unimplemented)) => break self.unmodeled()?,
                Step::Exit(Exit::Trap(_)) => break Leave::Trap,
                // A jump to the address the activation was entered with returns to its caller.
                Step::Exit(Exit::IndirectJump(to)) if Some(to.pc) == link => {
                    self.returned(function, link, &entry, first)?;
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
                // A jump to another function's entry that leaves the stack
                // pointer and the link value as this activation was entered
                // with is a tail call: the callee's return is this activation's.
                // A summary that does not recognize the jump has it as an open
                // transfer: like an unrecognized machine return, only such a
                // summary may then have no returning path.
                Step::Exit(Exit::IndirectJump(to)) if to != function && code.contains_key(&to) && self.tail(&entry) => {
                    self.passed(function, to, &entry, first)?;
                    let nested = self.call(to)?;
                    if nested != Leave::Return {
                        break nested;
                    }
                    self.returned(function, link, &entry, first)?;
                    self.machine_returns += 1;
                    self.tally.add("run", "tail call");
                    break Leave::Return;
                }
                Step::Exit(Exit::IndirectJump(_)) => break Leave::Open,
            }
        };
        self.active.pop();
        let fixed = (self.fixed_returns.0 != returns_before.1.0, self.fixed_returns.1 != returns_before.1.1);
        self.footprint(function, (&entry, link), first, leave, (self.machine_returns != returns_before.0, fixed))?;
        Ok(leave)
    }

    /// Whether the stack pointer and the link register hold what the activation entered with.
    fn tail(&self, entry: &Entry) -> bool {
        [self.target.abi.stack_pointer, RegId(self.target.link)].iter().all(|reg| self.host.state.regs.get(reg) == entry.regs.get(reg))
    }

    fn observe_rotation(&mut self, f: &Function, machine: &Machine<'_>, block: BlockId, index: usize) -> Result<(), String> {
        let Some(result) = gba_word_rotation(&f.blocks[block.0 as usize].insts[..=index]) else { return Ok(()) };
        // The intermediate operations are pure: the read must be the last event.
        let Some((Site::Inst(read_block, read_index), Effect::Loaded(load))) = self.host.effects.last_mut() else {
            return Err("an executed GBA rotation has no traced load".into());
        };
        if *read_block != block || *read_index + 3 != index {
            return Err("a GBA rotation did not follow its traced load".into());
        }
        let value = machine.value(result).ok_or("missing concrete GBA rotation")?.low_u64();
        load.rotated = Some(value);
        if !load.address.is_multiple_of(4) && value != load.raw {
            self.tally.add("probe", "unaligned rotation changed the loaded word");
        }
        Ok(())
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
            if self.published.and_then(|published| published.row(function)).is_some_and(|row| !row.unmodeled && row.failure.is_none()) {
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
        // Evidence of known callers says nothing of a call from a linked
        // library, and no row describes a callee outside the module.
        let (Some(from), Some(to)) = (published.row(&caller), self.code.contains_key(&callee).then(|| published.row(&callee)).flatten()) else {
            self.tally.add("published", "call across a linked library or out of the module");
            return Ok(());
        };
        if from.failure.is_some() {
            self.tally.add("published", "call from a failed row");
            return Ok(());
        }
        let loads = self.loads(first);
        let stack = self.target.abi.stack_pointer;
        for argument in &to.caller_arguments {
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

    fn out_writes(&mut self, row: &FunctionSummary, entry: &Entry, first: usize) -> Result<(), String> {
        let pointer = self.target.abi.pointer_width;
        let mask = u64::MAX >> (64 - pointer.bits());
        let loads = self.loads(first);
        for field in &row.out_writes {
            let Some(base) = entry.regs.get(&RegId(field.register)) else { continue };
            let at = base.low_u64().wrapping_add_signed(field.offset) & mask;
            let bytes = field.bits / 8;
            let mut payload = 0u64;
            for byte in 0..bytes {
                let address = at.wrapping_add(u64::from(byte)) & mask;
                let wrote = self.host.effects[first..].iter().any(|(_, effect)| {
                    let Effect::Request(Request::WriteMem(dst, access, _)) = effect else { return false };
                    (address.wrapping_sub(*dst) & mask) < u64::from(access.width.bits().div_ceil(8))
                });
                if !wrote { return Err(format!("{} did not write byte {address:#x} of {field:?}", row.entry)); }
                let bits = *self.host.state.ram.get(&address).ok_or("an out-write did not reach RAM")?;
                let lane = if field.big_endian { bytes - byte - 1 } else { byte };
                payload |= u64::from(bits) << (lane * 8);
            }
            if let Some(fact) = &field.value
                && !admits(fact, &Bits::from_u64(Width::new(field.bits).ok_or("invalid field width")?, payload))?
            {
                return Err(format!("{} wrote {payload:#x} outside its published out-write {field:?}", row.entry));
            }
            if !field.places.is_empty() {
                let places = field.places.iter().map(|place| self.target.returned(place)).collect::<Option<Vec<_>>>()
                    .ok_or("out-write place has no address form")?;
                if !places.iter().any(|place| covers(place, entry, self.target.abi.stack_pointer, &loads, payload, Width::B8)) {
                    return Err(format!("{} wrote {payload:#x} at none of its published out-write payload places {field:?}", row.entry));
                }
            }
            self.tally.add("published", "out-write held");
        }
        Ok(())
    }

    /// The words loads read since event `first`: the bases of loaded-pointer regions.
    fn loads(&self, first: usize) -> Vec<Load> {
        self.host.effects[first..].iter().filter_map(|(_, effect)| match effect {
            Effect::Loaded(load) => Some(*load),
            Effect::Request(_) | Effect::Call(_) => None,
        }).collect()
    }

    /// A return of `function`, entered with `link` in the link register and
    /// in the state `entry`; its first event was `first`. Facts fixed to a
    /// link mode describe only an activation entered in that mode.
    fn returned(&mut self, function: Address, link: Option<u64>, entry: &Entry, first: usize) -> Result<(), String> {
        let facts = self.facts;
        let entered = |bit: bool| link.is_some_and(|value| if bit { value & 1 == 1 } else { value & 3 == 0 });
        // A remainder by an entry register is below that register's entry value unless it was zero.
        let remainder = |state: &Entry, (reg, divisor): (RegId, RegId)| -> Result<bool, String> {
            let (Some(value), Some(by)) = (state.regs.get(&reg), entry.regs.get(&divisor)) else { return Ok(false) };
            match (value.low_u64(), by.low_u64()) {
                (_, 0) => Ok(false),
                (value, by) if value < by => Ok(true),
                (value, by) => Err(format!("{function:?} returned {reg:?}={value:#x}, not below the entry {divisor:?}={by:#x} it is a remainder by")),
            }
        };
        if let Some(row) = self.published.and_then(|published| published.row(&function)) {
            if row.declared_here {
                self.tally.add("published", "declared body returned");
            }
            if !row.out_writes.is_empty() && row.effects_mode.is_none_or(|mode| entered(mode.bit)) {
                self.out_writes(row, entry, first)?;
            }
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
                // The returned address is at one of the published places.
                let loads = self.loads(first);
                let stack = self.target.abi.stack_pointer;
                for origin in &row.return_origins {
                    let reg = RegId(origin.register);
                    let Some(bits) = self.host.state.regs.get(&reg) else { continue };
                    let value = bits.low_u64();
                    let places = origin.places.iter().map(|place| self.target.returned(place)).collect::<Option<Vec<_>>>()
                        .ok_or_else(|| format!("{function:?} publishes an origin of {reg:?} with no address form: {origin:?}"))?;
                    if !places.iter().any(|place| covers(place, entry, stack, &loads, value, Width::B8)) {
                        return Err(format!("{function:?} returned {reg:?}={value:#x} at none of its published origins {:?}", origin.places));
                    }
                    self.tally.add("published", if value == 0 { "null return origin held" } else { "return origin held" });
                }
            }
            for claim in &row.return_remainders {
                if claim.scoped.as_ref().and_then(|scoped| scoped.scope.link_mode).is_some_and(|bit| !entered(bit)) {
                    continue;
                }
                if remainder(&self.host.state, (RegId(claim.register), RegId(claim.divisor)))? {
                    self.tally.add("published", "return remainder held");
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
        for claim in values.remainder_claims() {
            if remainder(&self.host.state, (RegId(claim.register), RegId(claim.divisor)))? {
                self.tally.add("return values", "remainder held");
            }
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
    /// An activation entered in the one link mode a function returns in is
    /// checked against the coverage a call establishing that mode imports.
    fn footprint(&mut self, function: Address, (entry, link): (&Entry, Option<u64>), first: usize, leave: Leave, (machine, fixed): (bool, (bool, bool))) -> Result<(), String> {
        let facts = self.facts;
        let entered = |bit: bool| link.is_some_and(|value| if bit { value & 1 == 1 } else { value & 3 == 0 });
        let analyzed = &facts.effects[&function];
        let mode = analyzed.link_mode_coverage().filter(|&(bit, _)| entered(bit)).map(|(_, (_, read, write))| (read, write));
        self.covered(function, analyzed, (false, mode), facts.analysis.unmodeled.contains(&function), (entry, first), leave, (machine, fixed.0))?;
        let Some(published) = self.published else { return Ok(()) };
        // A linked library's function has no row of the host's: its
        // callers' rows carry what it does.
        let Some(row) = published.row(&function) else { return Ok(()) };
        // No generated module is beyond the indexer: a failed row would skip the check below.
        if let Some(failure) = &row.failure {
            return Err(format!("{function:?} failed indexing: {failure}"));
        }
        // Every analyzed row was recorded from a summary: one that is missing is not a pass.
        let effects = published.effects.get(&function).ok_or_else(|| format!("{function:?} has an analyzed row and no audited summary"))?;
        if row.effects.guarded {
            self.tally.add("index", "activation of a guarded row");
        }
        let mode = row.effects_mode.filter(|mode| entered(mode.bit)).map(|mode| (mode.unknown_read, mode.unknown_write));
        if mode.is_some() {
            self.tally.add("index", "activation entered in its row's link mode");
        }
        self.covered(function, effects, (true, mode), row.unmodeled, (entry, first), leave, (machine, fixed.1))
    }

    /// [`Self::footprint`] against one summary of the function, the indexer's if `indexed`;
    /// with `mode`, the unknown reads and writes of its link-mode coverage instead of its flags.
    #[allow(clippy::too_many_arguments)]
    fn covered(
        &mut self, function: Address, effects: &Effects, (indexed, mode): (bool, Option<(bool, bool)>), unmodeled: bool,
        (entry, first): (&Entry, usize), leave: Leave, (machine, fixed): (bool, bool),
    ) -> Result<(), String> {
        let which = if indexed { "index" } else { "analysis" };
        let mut loads = Vec::new();
        for (n, (site, effect)) in self.host.effects.iter().enumerate().skip(first) {
            let (regions, unknown, address, width, direction) = match effect {
                Effect::Loaded(load) => {
                    loads.push(*load);
                    continue;
                }
                Effect::Request(Request::ReadMem(address, access)) =>
                    (&effects.memory_reads, mode.map_or(effects.unknown_memory_read, |(read, _)| read), *address, access.width, "read"),
                Effect::Request(Request::WriteMem(address, access, _)) =>
                    (&effects.memory_writes, mode.map_or(effects.unknown_memory_write, |(_, write)| write), *address, access.width, "write"),
                Effect::Request(_) | Effect::Call(_) => continue,
            };
            let nested = self.owners[n] != function;
            let covering = regions.iter().find(|region| covers_bytes(region, entry, self.target.abi.stack_pointer, &loads, address, width));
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
            if mode.is_some() {
                self.tally.add(which, "access covered by a link-mode coverage");
            }
            if indexed {
                self.tally.add("indexed access", if effects.guarded { "covered under a guarded summary" } else { "covered" });
                if nested && region.stride.is_some_and(|stride| stride.index_bounds.is_none()) {
                    self.tally.add("indexed access", "of a callee, covered by an unbounded element");
                }
                if effects.declared {
                    self.tally.add("indexed access", "covered resting on a declared body");
                }
                if effects.proved_receipt {
                    self.tally.add("indexed access", "covered resting on a proof receipt");
                }
                if matches!(region.base, RegionBase::LoadedFrom(_)) {
                    self.tally.add("indexed access", "covered by a word loaded through a pointer");
                }
                continue;
            }
            self.tally.add(if nested { "callee access covered by" } else { "own access covered by" }, kind(region));
            if matches!(region.arithmetic, AddressArithmetic::SignExtended { .. }) {
                if nested {
                    self.tally.add("callee access covered by", "a sign-extended word sum");
                }
                if region.stride.is_some() {
                    self.tally.add("access covered by", "a sign-extended element sequence");
                }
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
fn check(target: &Target, summaries: (&Facts, Option<&Published>), code: &Module, state: &Entry, tally: &mut Tally) -> Result<(), String> {
    check_entries(target, summaries, code, code.keys().map(|&pc| (pc, state)), tally)
}

fn check_entries<'a>(
    target: &Target, (facts, published): (&Facts, Option<&Published>), code: &Module,
    entries: impl Iterator<Item = (Address, &'a Entry)>, tally: &mut Tally,
) -> Result<(), String> {
    for (root, state) in entries {
        let host = Host { state: state.clone(), replies: None, site: Site::Term(BlockId(0)), input_index: 0, peripheral_index: 0, effects: Vec::new() };
        let mut runner = Runner { facts, published, code, host, owners: Vec::new(), active: Vec::new(), steps: 0, machine_returns: 0, fixed_returns: (0, 0), target, tally: &mut *tally };
        match runner.call(root).map_err(|error| format!("{error}\nconcrete entry for {root:?}: {state:?}"))? {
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
        let (mut sources, declared) = target.generate(seed, index);
        let probe = Probe::generate(seed, index);
        sources.extend(probe.sources(target));
        let describe = || sources.iter().map(|(pc, text)| format!("@{pc:#x}:\n{text}\n")).collect::<String>() + &format!("declared: {declared:?}\n");
        let mut run = || -> Result<(), String> {
            let code = module(&sources)?;
            let facts = facts(&code, target.abi)?;
            // Both targets are indexed with and without the private-stack value contract.
            let published = publish_declared(&code, target.abi, index % 4 >= 2, declared.as_ref())?;
            if declared.is_some() {
                tally.add("index", "a declared host body");
            }
            if published.footprints != 0 {
                tally.add("index", "callee summaries for entry constants");
            }
            let mut rng = Rng::new(seed ^ index as u64 ^ 0x7e57_ab1e);
            for _ in 0..8 {
                let entry = target.entry(&mut rng);
                let mut probe_entry = entry.clone();
                probe.seed(target, &mut probe_entry);
                let entries = code.keys().map(|&pc| (pc, if matches!(pc.pc, PROBE_LEAF | PROBE_CALLER) { &probe_entry } else { &entry }));
                check_entries(target, (&facts, Some(&published)), &code, entries, &mut tally)?;
            }
            tally.add("probe", probe.audit(target, &published)?);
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
        ("published", "argument origin held"), ("published", "return origin held"),
        // A pointer walked by a loop, the indexer's own summaries, and those it prunes by a proved constant.
        ("own access covered by", "an entry register element"), ("indexed access", "covered"), ("indexed access", "flagged unknown"),
        ("indexed access", "of a callee, covered by an unbounded element"), ("index", "callee summaries for entry constants"),
        // Two loads deep, and a host call analyzed as its declared body.
        ("callee access covered by", "a word loaded through a pointer"), ("indexed access", "covered by a word loaded through a pointer"),
        ("index", "a declared host body"), ("published", "declared body returned"), ("indexed access", "covered resting on a declared body"),
        ("probe", "acyclic chain from a constant cell"), ("probe", "acyclic chain from an entry register"), ("probe", "over-depth chain stayed unknown"),
        ("probe", "bounded byte addition"), ("probe", "bounded byte subtraction"), ("probe", "unaligned ARM word load"),
        ("probe", "unaligned rotation changed the loaded word"),
    ];
    let rare = [("callee access covered by", "an element of a loaded word"), ("callee access covered by", "the frame"),
        ("run", "trapped"), ("run", "left the module"), ("run", "machine return"),
        ("run", "came back from an unmodeled instruction"), ("run", "stopped at an unmodeled instruction"),
        ("callee access covered by", "an entry register element"),
        ("index", "activation of a guarded row"), ("indexed access", "covered under a guarded summary"),
        ("run", "mode-fixed return"), ("published", "mode-fixed return fact held"), ("return values", "mode-fixed and entered in that mode"),
        ("published", "null return origin held"), ("published", "return remainder held"), ("return values", "remainder held"),
        ("access covered by", "a sign-extended element sequence")];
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

#[test]
fn scoped_remainder_mutant_controls() -> Result<(), String> {
    let leaf = "fn @remainder() -> () {
    entry:
        %x: bv32 = read_reg[0, bv32]
        %d: bv32 = read_reg[1, bv32]
        %r: bv32 = urem %x, %d
        write_reg[0, bv32] %r
        ret
    }";
    let guarded = "fn @guarded() -> () {
    entry:
        %raw: bv32 = read_reg[1, bv32]
        %d: bv32 = and %raw, 3:bv32
        %safe: bv1 = ne %d, 0:bv32
        br_if %safe, invoke, skip
    invoke:
        write_reg[0, bv32] 7:bv32
        write_reg[1, bv32] %d
        write_reg[2, bv32] 1:bv32
        write_reg[14, bv32] 0x08000100:bv32
        call 0:bv32, 4096:bv32, back
    back:
        %res: bv32 = read_reg[0, bv32]
        %in_bounds: bv1 = ult %res, %d
        br_if %in_bounds, skip, too_far
    too_far:
        trap_exit[1]
    skip:
        ret
    }";
    let original = control(leaf, guarded)?;
    let proved = facts(&original, &AAPCS)?;
    let published = publish(&original, &AAPCS)?;
    let [genuine] = published[&at(MID)].remainder_uses.as_slice() else { panic!("one discharge") };
    assert!(genuine.divisor_value.is_some());
    assert_eq!(violation_of((&proved, Some(&published)), &original), None);

    let check_mutant = |mid: &str, edit: &dyn Fn(&mut ir_index::RemainderUse), error: &str| -> Result<(), String> {
        let code = control(leaf, mid)?;
        let actual = facts(&code, &AAPCS)?;
        let mut rows = publish(&code, &AAPCS)?;
        assert_eq!(violation_of((&actual, Some(&rows)), &code), None);
        let mut wrong = genuine.clone();
        edit(&mut wrong);
        rows.rows.get_mut(&at(MID)).expect("wrapper").remainder_uses = vec![wrong];
        let failure = violation_of((&actual, Some(&rows)), &code).ok_or("a false scoped claim survived")?;
        assert!(failure.contains(error), "expected {error:?}; got {failure}");
        Ok(())
    };
    let unguarded = guarded.replace("br_if %safe, invoke, skip", "jump invoke");
    let open = control(leaf, &unguarded)?;
    assert!(publish(&open, &AAPCS)?[&at(MID)].remainder_uses.is_empty());
    check_mutant(&unguarded, &|_| {}, "divisor was zero")?;
    let zero = unguarded.replace("write_reg[1, bv32] %d", "write_reg[1, bv32] 0:bv32");
    check_mutant(&zero, &|_| {}, "divisor was zero")?;
    // At d=3 the concrete remainder is one, not below the other entry register.
    let three = guarded.replace("and %raw, 3:bv32", "or 3:bv32, 3:bv32");
    check_mutant(&three, &|site| site.claim.divisor = 2, "not below the pre-call divisor")?;
    check_mutant(guarded, &|site| site.claim.scoped.scope.link_mode = Some(true), "did not establish its link mode")?;
    Ok(())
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

    // A store through a pointer loaded from the argument is two loads deep: a
    // word loaded through the leaf's argument, then through the cell up the chain.
    let untracked = control(&CONTROL_LEAF.replace("    write_mem[bv16, le, align=1] %a, 9:bv16",
        "    %q: bv32 = read_mem[bv32, le, align=1] %a\n    write_mem[bv16, le, align=1] %q, 9:bv16"), CONTROL_MID)?;
    let facts_untracked = facts(&untracked, &AAPCS)?;
    assert_eq!(violation(&facts_untracked, &untracked), None);
    for (function, base) in [(LEAF_A, SlotBase::Register(RegId(0))), (MID, SlotBase::Cell(CellKey { address: GBA.cell, width: Width::B32 })),
        (TOP, SlotBase::Cell(CellKey { address: GBA.cell, width: Width::B32 }))]
    {
        let effects = &facts_untracked.effects[&at(function)];
        let deep = effects.memory_writes.iter().any(|region| matches!(region.base, RegionBase::LoadedFrom(slot) if slot.base == base && slot.last().offset == 8));
        assert!(deep && !effects.unknown_memory_write, "{function:#x}: {effects:?}");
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
        // The leaf's published return place catches the mutant first, where the run returns.
        let error = violation_of((&facts(&mutant, &AAPCS)?, Some(&summaries)), &mutant).ok_or_else(|| format!("{what} survived the index summaries"))?;
        assert!(error.contains("at none of its published origins") || (error.contains("omits the write of") && error.contains("(index summary)")), "{what}: {error}");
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

/// A callee returning only to a word-aligned link value writes through a
/// product (no place); its caller establishes that mode with a constant link.
const MODE_LEAF: &str = "fn @leaf() -> () {
entry:
    %p: bv32 = read_reg[0, bv32]
    %q: bv32 = mul %p, %p
    write_mem[bv8, le, align=1] %q, 1:bv8
    %link: bv32 = read_reg[14, bv32]
    %target: bv32 = and %link, 0xfffffffc:bv32
    indirect_jump 0:bv32, %target
}";

const MODE_CALLER: &str = "fn @mid() -> () {
entry:
    write_reg[14, bv32] 4100:bv32
    call 0:bv32, 4096:bv32, after
after:
    ret
}";

/// A leaf storing more nearby words than a summary exports, as `extra` lets
/// it, and a caller that imports them.
fn many_words(extra: &str) -> Result<Module, String> {
    use std::fmt::Write as _;
    let mut leaf = "fn @leaf() -> () {\nentry:\n".to_owned();
    // One more than the 128 regions a summary exports.
    for n in 0..129u32 {
        writeln!(leaf, "    write_mem[bv32, le, align=4] {}:bv32, 7:bv32", 0x0200_0000 + 8 * n).map_err(|e| e.to_string())?;
    }
    leaf.push_str(extra);
    leaf.push_str("    ret\n}");
    let caller = "fn @mid() -> () {\nentry:\n    call 0:bv32, 4096:bv32, after\nafter:\n    ret\n}";
    module(&[(LEAF_A, leaf), (MID, caller.into())])
}

/// Round 16: a caller imports the leaf's words as one merged hull, words
/// starting at every byte; the verdict accepts each word at its start, and
/// catches the caller's own summary once its hull stops short of one.
#[test]
fn merged_hull_controls() -> Result<(), String> {
    let original = many_words("")?;
    let published = publish(&original, &AAPCS)?;
    let facts = facts(&original, &AAPCS)?;
    let caller = &published.effects[&at(MID)];
    assert!(!caller.unknown_memory_write, "{caller:?}");
    let hull = *caller.memory_writes.iter().find(|region| region.stride.is_some_and(|s| s.step == 1)).ok_or("no hull")?;
    assert_eq!((hull.width, hull.stride), (Width::B32, Some(Stride { step: 1, index_bounds: Some((0, 0x400)) })), "{caller:?}");
    assert_eq!(violation_of((&facts, Some(&published)), &original), None);
    let mut short = published.clone();
    let writes = &mut short.effects.get_mut(&at(MID)).ok_or("caller summary")?.memory_writes;
    writes.remove(&hull);
    writes.insert(MemoryRegion { stride: Some(Stride { step: 1, index_bounds: Some((0, 0x3ff)) }), ..hull });
    let error = violation_of((&facts, Some(&short)), &original).ok_or("a hull short of the last word survived")?;
    assert!(error.contains(&format!("{:?} omits the write of 0x2000400", at(MID))) && error.contains("index summary"), "{error}");
    Ok(())
}

/// Round 16: an activation entered in its row's link mode is checked against
/// `effects_mode`; a row claiming that mode imports no unknown write is
/// caught by the write it omits.
#[test]
fn link_mode_coverage_controls() -> Result<(), String> {
    let original = module(&[(LEAF_A, MODE_LEAF.into()), (MID, MODE_CALLER.into())])?;
    let published = publish(&original, &AAPCS)?;
    let facts = facts(&original, &AAPCS)?;
    let mode = published.rows[&at(LEAF_A)].effects_mode.ok_or("no link-mode coverage recorded")?;
    assert!(!mode.bit && mode.unknown_write, "{mode:?}");
    assert_eq!(violation_of((&facts, Some(&published)), &original), None);
    let mut lying = published.clone();
    lying.rows.get_mut(&at(LEAF_A)).and_then(|row| row.effects_mode.as_mut()).ok_or("row")?.unknown_write = false;
    let error = violation_of((&facts, Some(&lying)), &original).ok_or("a false link-mode coverage survived")?;
    assert!(error.contains("omits the write") && error.contains("index summary"), "{error}");
    Ok(())
}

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
    // The module analysis walks its functions callee first and places the store too.
    let module = facts(&original, &AAPCS)?;
    assert!(!module.effects[&at(MID)].unknown_memory_write);
    assert!(module.effects[&at(MID)].memory_writes.iter().any(|region| matches!(region.base, RegionBase::Loaded(_)) && region.offset == 8));

    // Another field than the summaries say.
    let moved = control(&FIELD_LEAF.replace("add %p, 8:bv32", "add %p, 12:bv32"), THROUGH_MID)?;
    let error = violation_of((&facts(&moved, &AAPCS)?, Some(&summaries)), &moved).ok_or("a moved return survived")?;
    assert!(error.contains("pc: 4096") && error.contains("at none of its published origins"), "{error}");
    // Without the leaf's own row on trial, the wrapper's store is caught.
    let mut stores_only = summaries.clone();
    stores_only.rows.values_mut().for_each(|row| row.return_origins.clear());
    let error = violation_of((&facts(&moved, &AAPCS)?, Some(&stores_only)), &moved).ok_or("a moved return survived the stores")?;
    assert!(error.contains("omits the write of") && error.contains("(index summary)"), "{error}");
    // A leaf that returns a global instead for some scalars: its own summaries
    // place the store at either address, and those of the original do not
    // cover its run.
    let sometimes = control(&FIELD_LEAF.replace("    write_reg[0, bv32] %f\n    ret", "    %k: bv32 = read_reg[1, bv32]\n    %odd: bv32 = and %k, 1:bv32\n    \
        %c: bv1 = eq %odd, 0:bv32\n    br_if %c, field, other\nfield:\n    write_reg[0, bv32] %f\n    ret\nother:\n    write_reg[0, bv32] 50331680:bv32\n    ret"), THROUGH_MID)?;
    let own = publish(&sometimes, &AAPCS)?;
    assert_eq!(stored(&own, MID), (vec![(8, Width::B16, None)], false));
    assert!(own.effects[&at(MID)].memory_writes.iter().any(|region| region.base == RegionBase::Global(0x0300_0020) && region.width == Width::B16));
    assert_eq!(violation_of((&facts(&sometimes, &AAPCS)?, Some(&own)), &sometimes), None);
    let error = violation_of((&facts(&sometimes, &AAPCS)?, Some(&summaries)), &sometimes).ok_or("a second return value survived")?;
    assert!(error.contains("returned RegId(0)=0x3000020 at none of its published origins"), "{error}");
    let mut stores_only = summaries.clone();
    stores_only.rows.values_mut().for_each(|row| row.return_origins.clear());
    let error = violation_of((&facts(&sometimes, &AAPCS)?, Some(&stores_only)), &sometimes).ok_or("a second return value survived the stores")?;
    assert!(error.contains("omits the write of 0x3000020") && error.contains("(index summary)"), "{error}");
    Ok(())
}

/// `published` with `edit` applied to every write region of the wrapper's and the root's summaries.
fn rewritten(published: &Published, edit: impl Fn(&mut MemoryRegion)) -> Published {
    let mut copy = published.clone();
    for function in [MID, TOP] {
        let effects = copy.effects.get_mut(&at(function)).expect("wrapper and root summaries");
        effects.memory_writes = effects.memory_writes.iter().map(|&region| { let mut region = region; edit(&mut region); region }).collect();
    }
    copy
}

/// Returns null for small scalars, else the address of field 8 of its pointee.
const NULLABLE_LEAF: &str = "fn @leaf() -> () {
entry:
    %p: bv32 = read_reg[0, bv32]
    %k: bv32 = read_reg[1, bv32]
    %small: bv1 = ult %k, 4:bv32
    br_if %small, null, field
null:
    write_reg[0, bv32] 0:bv32
    ret
field:
    %f: bv32 = add %p, 8:bv32
    write_reg[0, bv32] %f
    ret
}";

/// Passes the cell's pointer and stores through what the leaf returns where it is not null.
const CHECKED_MID: &str = "fn @mid() -> () {
entry:
    %p: bv32 = read_mem[bv32, le, align=1] 50331904:bv32
    write_reg[0, bv32] %p
    call 0:bv32, 4096:bv32, after
after:
    %r: bv32 = read_reg[0, bv32]
    %null: bv1 = eq %r, 0:bv32
    br_if %null, done, store
store:
    write_mem[bv16, le, align=1] %r, 9:bv16
    jump done
done:
    ret
}";

/// A null check leaves only the other places of a nullable return: a
/// pruning that kept null and dropped the field instead is caught.
#[test]
fn nullable_return_controls() -> Result<(), String> {
    let original = control(NULLABLE_LEAF, CHECKED_MID)?;
    let summaries = publish(&original, &AAPCS)?;
    assert_eq!(violation_of((&facts(&original, &AAPCS)?, Some(&summaries)), &original), None);
    let places: Vec<_> = summaries[&at(LEAF_A)].return_origins.iter().filter(|origin| origin.register == 0).flat_map(|origin| &origin.places)
        .map(|place| (place.root, place.base, place.offset)).collect();
    assert_eq!(places, [(PlaceRoot::Constant, 0, 0), (PlaceRoot::EntryRegister, 0, 8)]);
    let cell = CellKey { address: GBA.cell, width: Width::B32 };
    for function in [MID, TOP] {
        let effects = &summaries.effects[&at(function)];
        let stores: Vec<_> = effects.memory_writes.iter().filter(|region| region.width == Width::B16).map(|region| (region.base, region.offset)).collect();
        assert_eq!((stores, effects.unknown_memory_write), (vec![(RegionBase::Loaded(cell), 8)], false), "{function:#x}");
    }
    // The null member's store is at address 0 itself.
    let kept_null = rewritten(&summaries, |region| if region.base == RegionBase::Loaded(cell) { (region.base, region.offset) = (RegionBase::Global(0), 0) });
    let error = violation_of((&facts(&original, &AAPCS)?, Some(&kept_null)), &original).ok_or("a pruning that dropped the field survived")?;
    assert!(error.contains("omits the write of") && error.contains("(index summary)"), "{error}");
    // A published origin list without null is caught at the leaf's null return.
    let mut no_null = summaries.clone();
    no_null.rows.get_mut(&at(LEAF_A)).expect("leaf row").return_origins[0].places.remove(0);
    let error = violation_of((&facts(&original, &AAPCS)?, Some(&no_null)), &original).ok_or("an origin list without null survived")?;
    assert!(error.contains("returned RegId(0)=0x0 at none of its published origins"), "{error}");
    Ok(())
}

/// Stores through the word at field 4 of its pointee.
const DEEP_LEAF: &str = "fn @leaf() -> () {
entry:
    %p: bv32 = read_reg[0, bv32]
    %a: bv32 = add %p, 4:bv32
    %q: bv32 = read_mem[bv32, le, align=1] %a
    %b: bv32 = add %q, 8:bv32
    write_mem[bv16, le, align=1] %b, 9:bv16
    ret
}";

/// Callers rebase a store two loads deep onto what they pass: another slot,
/// another displacement or another root is caught.
#[test]
fn two_load_rebasing_controls() -> Result<(), String> {
    let original = control(DEEP_LEAF, CONTROL_MID)?;
    let proved = facts(&original, &AAPCS)?;
    let summaries = publish(&original, &AAPCS)?;
    assert_eq!(violation_of((&proved, Some(&summaries)), &original), None);
    let cell = CellKey { address: GBA.cell, width: Width::B32 };
    let slot = |region: &MemoryRegion| if let RegionBase::LoadedFrom(slot) = region.base { Some((slot.base, slot.last().offset, region.offset)) } else { None };
    for function in [MID, TOP] {
        let effects = &summaries.effects[&at(function)];
        assert_eq!(effects.memory_writes.iter().filter_map(slot).collect::<Vec<_>>(), [(SlotBase::Cell(cell), 4, 8)], "{function:#x}");
        assert!(!effects.unknown_memory_write);
    }
    let moved_slot = |region: &mut MemoryRegion| if let RegionBase::LoadedFrom(slot) = &mut region.base {
        *slot = Slot::new(slot.base, &[Link { offset: 8, ..slot.last() }]).expect("one cell");
    };
    let moved_field = |region: &mut MemoryRegion| if matches!(region.base, RegionBase::LoadedFrom(_)) { region.offset = 12 };
    let other_root = |region: &mut MemoryRegion| if let RegionBase::LoadedFrom(slot) = &mut region.base {
        *slot = Slot::new(SlotBase::Global(GBA.cell), slot.links()).expect("the same cells");
    };
    for (what, edit) in [("another slot", &moved_slot as &dyn Fn(&mut MemoryRegion)), ("another field", &moved_field), ("another root", &other_root)] {
        let error = violation_of((&proved, Some(&rewritten(&summaries, edit))), &original).ok_or_else(|| format!("{what} survived"))?;
        assert!(error.contains("omits the write of") && error.contains("(index summary)"), "{what}: {error}");
    }
    Ok(())
}

/// Returns one of `places` addresses by its scalar: null, fields 8 and 16
/// of its pointee, and globals.
fn choosing(places: usize) -> String {
    let targets = ["0:bv32", "%f8", "%f16", "50331680:bv32", "50331712:bv32", "50331744:bv32"];
    let mut body = String::from("fn @leaf() -> () {\nentry:\n    %p: bv32 = read_reg[0, bv32]\n    %k: bv32 = read_reg[1, bv32]\n    \
        %f8: bv32 = add %p, 8:bv32\n    %f16: bv32 = add %p, 16:bv32\n    %s: bv32 = and %k, 7:bv32\n    jump arm0\n");
    for (n, target) in targets.iter().take(places).enumerate() {
        let last = n + 1 == places;
        body += &format!("arm{n}:\n");
        if !last {
            body += &format!("    %is{n}: bv1 = eq %s, {n}:bv32\n    br_if %is{n}, take{n}, arm{}\ntake{n}:\n", n + 1);
        }
        body += &format!("    write_reg[0, bv32] {target}\n    ret\n");
    }
    body + "}"
}

/// Keeps the places of a return separate up to the cap, then tries a bounded
/// hull of nearby relative offsets before falling back to widening.
#[test]
fn origin_set_controls() -> Result<(), String> {
    let original = control(&choosing(4), THROUGH_MID)?;
    let proved = facts(&original, &AAPCS)?;
    let summaries = publish(&original, &AAPCS)?;
    assert_eq!(violation_of((&proved, Some(&summaries)), &original), None);
    let counts = |published: &Published| published[&at(LEAF_A)].return_origins.iter().filter(|origin| origin.register == 0).map(|origin| origin.places.len()).collect::<Vec<_>>();
    assert_eq!(counts(&summaries), [4]);
    let stores = |published: &Published| {
        let effects = &published.effects[&at(MID)];
        (effects.memory_writes.iter().filter(|region| region.width == Width::B16).count(), effects.unknown_memory_write)
    };
    assert_eq!(stores(&summaries), (4, false));
    let places = |published: &Published| published[&at(LEAF_A)]
        .return_origins.iter().filter(|origin| origin.register == 0).flat_map(|origin| &origin.places)
        .map(|place| (place.root, place.base, place.offset, place.stride, place.bounds)).collect::<Vec<_>>();
    // At five places, the two relative offsets fit one bounded hull, leaving the globals exact.
    let over = control(&choosing(5), THROUGH_MID)?;
    let bounded = publish(&over, &AAPCS)?;
    assert_eq!(violation_of((&facts(&over, &AAPCS)?, Some(&bounded)), &over), None);
    assert_eq!(places(&bounded), [(PlaceRoot::Constant, 0, 0, 0, None),
        (PlaceRoot::Constant, 50331680, 0, 0, None), (PlaceRoot::Constant, 50331712, 0, 0, None),
        (PlaceRoot::EntryRegister, 0, 8, 8, Some((0, 1)))]);
    assert_eq!(stores(&bounded), (4, false));
    // Another global exceeds the cap even with that hull; unbounded widening still covers all places.
    let over = control(&choosing(6), THROUGH_MID)?;
    let wide = publish(&over, &AAPCS)?;
    assert_eq!(violation_of((&facts(&over, &AAPCS)?, Some(&wide)), &over), None);
    assert_eq!(places(&wide), [(PlaceRoot::Constant, 50331680, 0, 32, None),
        (PlaceRoot::EntryRegister, 0, 8, 8, Some((0, 1)))]);
    assert_eq!(stores(&wide), (2, false));
    // A set that dropped the second field instead.
    let cell = CellKey { address: GBA.cell, width: Width::B32 };
    let mut dropped = summaries.clone();
    for function in [MID, TOP] {
        dropped.effects.get_mut(&at(function)).expect("summary").memory_writes.retain(|region| !(region.base == RegionBase::Loaded(cell) && region.offset == 16));
    }
    let error = violation_of((&proved, Some(&dropped)), &original).ok_or("a set without a member survived")?;
    assert!(error.contains("omits the write of") && error.contains("(index summary)"), "{error}");
    Ok(())
}

/// Writes the byte at field 8 of its pointee and returns its scalar's low two bits.
const HOST_LEAF: &str = "fn @leaf() -> () {
entry:
    %p: bv32 = read_reg[0, bv32]
    %k: bv32 = read_reg[1, bv32]
    %a: bv32 = add %p, 8:bv32
    write_mem[bv8, le, align=1] %a, 9:bv8
    %r: bv32 = and %k, 3:bv32
    write_reg[0, bv32] %r
    ret
}";

/// The rows of a module whose first leaf is a host call: what the project
/// declares of it, against code that keeps that contract or breaks it.
#[test]
fn declared_contract_controls() -> Result<(), String> {
    let contract = CalleeContract {
        allocator: None,
        address: Pc::from(at(LEAF_A)), evidence: "control host call".into(), reads: vec![0, 1], writes: vec![0], must_write: vec![0],
        memory_reads: DeclaredMemory::None, memory_writes: DeclaredMemory::Ranges(vec![DeclaredRange::Relative(RelativeRange { register: 0, start: 8, end: 9 })]),
        returns: vec![DeclaredReturn { register: 0, max: Some(3), remainder_by: None }], noreturn: false,
    };
    let storing = CONTROL_MID.replace("after:\n", "after:\n    %sp: bv32 = read_reg[13, bv32]\n    %below: bv32 = sub %sp, 8:bv32\n    \
        write_mem[bv32, le, align=1] %below, 7:bv32\n");
    for mid in [CONTROL_MID, storing.as_str()] {
        let original = control(HOST_LEAF, mid)?;
        let rows = publish_declared(&original, &AAPCS, false, Some(&contract))?;
        // The code keeps the contract: every row holds, and rests on it.
        assert_eq!(violation_of((&facts(&original, &AAPCS)?, Some(&rows)), &original), None);
        assert!(rows[&at(LEAF_A)].declared_here && rows[&at(MID)].declared && rows[&at(TOP)].declared && !rows[&at(LEAF_B)].declared);
        assert_eq!(rows[&at(MID)].returns.iter().find(|fact| fact.register == 0).map(|fact| fact.unsigned), Some((5, 8)));
        let lie = |leaf: &str| -> Result<Option<String>, String> {
            let code = control(leaf, mid)?;
            Ok(violation_of((&facts(&code, &AAPCS)?, Some(&rows)), &code))
        };
        let lies = [
            // A callee-saved register the contract says it keeps.
            (HOST_LEAF.replace("    ret", "    write_reg[4, bv32] 77:bv32\n    ret"), "outside its published"),
            // A global the contract says it leaves alone.
            (HOST_LEAF.replace("    ret", "    write_mem[bv8, le, align=1] 50331700:bv32, 1:bv8\n    ret"), "omits the write of 0x3000034"),
            // A result past the declared bound.
            (HOST_LEAF.replace("and %k, 3:bv32", "and %k, 7:bv32"), "outside its published"),
        ];
        for (leaf, fact) in lies {
            let error = lie(&leaf)?.ok_or_else(|| format!("a host breaking the contract survived: {fact}"))?;
            assert!(error.contains(fact), "expected {fact:?}; got {error}");
        }
        // A stack pointer the contract says it keeps: the store below it lands elsewhere.
        let moved = lie(&HOST_LEAF.replace("    ret", "    %sp: bv32 = read_reg[13, bv32]\n    %down: bv32 = sub %sp, 64:bv32\n    write_reg[13, bv32] %down\n    ret"))?;
        if mid == storing {
            let error = moved.ok_or("a host that moves the stack pointer survived")?;
            assert!(error.contains("pc: 12288") && error.contains("omits the write of"), "{error}");
        }
    }
    Ok(())
}

/// Reuse the runner against a scalar receipt model rather than decoded host IR.
/// A mutated executable host exceeds the bound of its proved result.
#[test]
fn proved_receipt_controls() -> Result<(), String> {
    const HOST: &str = "fn @host() -> () {
entry:
    %k: bv32 = read_reg[1, bv32]
    %r: bv32 = and %k, 3:bv32
    write_reg[0, bv32] %r
    ret
}";
    let original = control(HOST, CONTROL_MID)?;
    let models = BTreeMap::from([(at(LEAF_A), parse(HOST)?)]);
    let rows = publish_replacements(&original, &AAPCS, false, None, Some(&models))?;
    assert!(rows[&at(LEAF_A)].proved_receipt_here && rows[&at(MID)].proved_receipt && rows[&at(TOP)].proved_receipt);
    assert!(rows[&at(LEAF_A)].proved_receipt_callers);
    assert!(!rows[&at(LEAF_B)].proved_receipt && rows.rows.values().all(|row| !row.declared));
    assert!(rows.effects[&at(TOP)].proved_receipt);
    assert_eq!(violation_of((&facts(&original, &AAPCS)?, Some(&rows)), &original), None);

    let mutant = control(&HOST.replace("and %k, 3:bv32", "and %k, 7:bv32"), CONTROL_MID)?;
    let error = violation_of((&facts(&mutant, &AAPCS)?, Some(&rows)), &mutant).ok_or("a host violating the proved bound survived")?;
    assert!(error.contains("outside its published"), "{error}");
    Ok(())
}

/// A word two loads deep is read through a pointer an earlier load left: the
/// oracle accepts it only when the first load came before the second, even
/// where a later load of the cell returns the same pointer.
#[test]
fn a_word_two_loads_deep_needs_its_first_load_before_the_second() {
    let (pointer, word) = (GBA.heap, GBA.globals + 0x10);
    let slot = Slot::new(SlotBase::Cell(CellKey { address: GBA.cell, width: Width::B32 }), &[Link {
        offset: 4, arithmetic: AddressArithmetic::Native, address: Width::B32, width: Width::B32, step: 0, repeated: false,
    }]).expect("one cell");
    let region = MemoryRegion { base: RegionBase::LoadedFrom(slot), offset: 0, arithmetic: AddressArithmetic::Native,
        address_width: Width::B32, width: Width::B8, stride: None };
    let held = |loads: &[Load]| covers(&region, &Entry::default(), AAPCS.stack_pointer, loads, word, Width::B8);
    let (outer, inner) = (Load::new(GBA.cell, Width::B32, pointer), Load::new(pointer + 4, Width::B32, word));
    assert!(held(&[outer, inner]));
    assert!(!held(&[inner, outer]));
}

/// Use fixed end-to-end runs to isolate a corrupted place in the index rows,
/// without changing the execution, the module analysis, or the effect summary.
#[test]
fn interprocedural_place_mutant_controls() -> Result<(), String> {
    let middle_cell = |place: &mut ReturnPlace| place.inner[1].offset += 4;
    let shrink = |place: &mut ReturnPlace| {
        let (lo, hi) = place.bounds.expect("bounded place");
        place.bounds = Some((lo, hi - 1));
    };
    let unrotated = |place: &mut ReturnPlace| {
        assert_eq!(place.root, PlaceRoot::LoadedThrough);
        (place.root, place.base, place.loaded_bits, place.through) = (PlaceRoot::LoadedWord, PROBE_DATA + 1, 32, None);
    };
    type Mutant = (Probe, &'static str, fn(&mut ReturnPlace));
    let cases: [Mutant; 3] = [
        (Probe::Chain { constant: false, depth: 3, fields: [4, 8, 12, 16, 4] }, "middle link offset", middle_cell),
        (Probe::Bytes { constant: false, subtract: false, shift: 2, max: 7 }, "upper byte bound", shrink),
        (Probe::Rotated { low: 1 }, "unrotated word", unrotated),
    ];
    for (probe, what, edit) in cases {
        let code = module(&probe.sources(&GBA))?;
        let proved = facts(&code, GBA.abi)?;
        let published = publish(&code, GBA.abi)?;
        let mut entry = Entry::default();
        entry.regs.insert(RegId(GBA.scalar), Bits::from_u64(Width::B32, 7 << 2));
        probe.seed(&GBA, &mut entry);
        check(&GBA, (&proved, Some(&published)), &code, &entry, &mut Tally::default())?;
        probe.audit(&GBA, &published)?;
        let mut rewritten = published.clone();
        let origins = &mut rewritten.rows.get_mut(&at(PROBE_LEAF)).expect("probe leaf").return_origins;
        let origin = origins.iter_mut().find(|origin| origin.register == GBA.result).expect("probe result");
        assert_eq!(origin.places.len(), 1);
        edit(&mut origin.places[0]);
        let error = check(&GBA, (&proved, Some(&rewritten)), &code, &entry, &mut Tally::default()).expect_err(what);
        assert!(error.contains("pc: 20480") && error.contains("at none of its published origins"), "{what}: {error}");
    }
    Ok(())
}

/// The indexed contract leaves register 0 arbitrary. Run two concrete hosts
/// keeping that same contract, not the non-executable havoc body itself.
#[test]
fn interprocedural_havoc_mutant_controls() -> Result<(), String> {
    let code = module(&[(LEAF_A, "fn @host() -> () {
entry:
    %k: bv32 = read_reg[1, bv32]
    write_reg[0, bv32] %k
    ret
}".into()), (MID, format!("fn @caller() -> () {{\nentry:\n{}    ret\n}}", GBA.call(LEAF_A, "after")))])?;
    let contract = CalleeContract {
        allocator: None,
        address: Pc::from(at(LEAF_A)), evidence: "unconstrained result".into(), reads: vec![1], writes: vec![0], must_write: vec![0],
        memory_reads: DeclaredMemory::None, memory_writes: DeclaredMemory::None, returns: vec![], noreturn: false,
    };
    let model = contract.model(Width::B32, &|_| Some(Width::B32))?;
    assert!(model.blocks.iter().flat_map(|block| &block.insts).any(|inst| inst.op == Op::Havoc(Width::B32)));
    let proved = facts(&code, GBA.abi)?;
    let published = publish_declared(&code, GBA.abi, false, Some(&contract))?;
    assert!(published[&at(LEAF_A)].declared_here && published[&at(MID)].declared);
    assert!([LEAF_A, MID].into_iter().all(|pc| published[&at(pc)].returns.iter().all(|fact| fact.register != 0)));
    let mut rewritten = published.clone();
    rewritten.rows.get_mut(&at(LEAF_A)).expect("declared row").returns.push(
        RegisterFact::new(0, AbsVal::constant(Width::B32, 0)).expect("constant fact"),
    );
    let run = |summaries: &Published, value| {
        let entry = Entry { regs: BTreeMap::from([(RegId(1), Bits::from_u64(Width::B32, value))]), ..Entry::default() };
        check(&GBA, (&proved, Some(summaries)), &code, &entry, &mut Tally::default())
    };
    run(&published, 0)?;
    run(&published, 0x8000_0000)?;
    run(&rewritten, 0)?;
    let error = run(&rewritten, 0x8000_0000).expect_err("bound on a havoc result survived");
    assert!(error.contains("pc: 4096") && error.contains("outside its published"), "{error}");
    Ok(())
}

/// Ends in a jump to the leaf with the entry stack pointer and link value:
/// the indexer makes it a tail call. The module analysis has no discovery,
/// so its summaries come from the same body spelled as a call that returns.
const TAIL_MID: &str = "fn @mid() -> () {
entry:
    %p: bv32 = read_mem[bv32, le, align=1] 50331904:bv32
    write_reg[0, bv32] %p
    indirect_jump 0:bv32, 4096:bv32
}";

const TAIL_MID_AS_CALL: &str = "fn @mid() -> () {
entry:
    %p: bv32 = read_mem[bv32, le, align=1] 50331904:bv32
    write_reg[0, bv32] %p
    call 0:bv32, 4096:bv32, back
back:
    ret
}";

/// Round 17: a tail callee's write and return value reach the tail caller and
/// its caller; a row that drops the write is caught; a jump that moved the
/// stack pointer or the link value is no tail call and stays unresolved; and
/// a tail call to a mode-fixed leaf imports no coverage for an unknown mode.
#[test]
fn tail_call_controls() -> Result<(), String> {
    let code = control(CONTROL_LEAF, TAIL_MID)?;
    let facts = facts(&control(CONTROL_LEAF, TAIL_MID_AS_CALL)?, &AAPCS)?;
    let published = publish(&code, &AAPCS)?;
    let mid = &published[&at(MID)];
    assert!(mid.calls.iter().any(|c| c.target == Pc::from(at(LEAF_A)) && c.kind == ir_index::EdgeKind::Direct), "{:?}", mid.calls);
    assert!(!mid.local_unresolved && !mid.effects.unresolved_indirect && !mid.effects.unknown_write, "{:?}", mid.effects);
    assert!(mid.returns.iter().any(|fact| fact.register == 0 && fact.unsigned == (0, 3)), "{:?}", mid.returns);
    let mut tally = Tally::default();
    let mut rng = Rng::new(DEEP_SEED);
    for _ in 0..16 {
        check(&GBA, (&facts, Some(&published)), &code, &GBA.entry(&mut rng), &mut tally)?;
    }
    assert!(tally.0.contains_key(&("run", "tail call")), "{:?}", tally.0);
    // A tail caller's row without its callee's write.
    let mut dropped = published.clone();
    for function in [MID, TOP] {
        dropped.effects.get_mut(&at(function)).ok_or("summary")?.memory_writes.clear();
    }
    let error = violation_of((&facts, Some(&dropped)), &code).ok_or("a dropped tail-callee write survived")?;
    assert!(error.contains("omits the write") && error.contains("index summary"), "{error}");

    // Off the entry contract the jump is no call: the leaf's code is decoded
    // into the jumping function, as any jump into decodable code is.
    for moved in ["    %sp: bv32 = read_reg[13, bv32]\n    %low: bv32 = sub %sp, 8:bv32\n    write_reg[13, bv32] %low\n",
        "    write_reg[14, bv32] 0:bv32\n"]
    {
        let code = control(CONTROL_LEAF, &TAIL_MID.replace("    indirect_jump", &format!("{moved}    indirect_jump")))?;
        let published = publish(&code, &AAPCS)?;
        let mid = &published[&at(MID)];
        assert!(mid.calls.iter().all(|c| c.target != Pc::from(at(LEAF_A))), "{moved}: {:?}", mid.calls);
        assert!(published.effects[&at(MID)].memory_writes.iter().any(|region| matches!(region.base, RegionBase::Loaded(_))), "{moved}: {:?}", mid.effects);
    }

    // A tail call to a leaf that returns only in one link mode: no mode is
    // established at the jump, so the tail caller's row stays unknown there.
    let mode = module(&[(LEAF_A, MODE_LEAF.into()), (MID, "fn @mid() -> () {\nentry:\n    indirect_jump 0:bv32, 4096:bv32\n}".into())])?;
    let published = publish(&mode, &AAPCS)?;
    let mid = &published[&at(MID)];
    assert!(mid.calls.iter().any(|c| c.kind == ir_index::EdgeKind::Direct) && mid.effects.unknown_write, "{:?}", mid.effects);
    let mut lying = published.clone();
    lying.effects.get_mut(&at(MID)).ok_or("summary")?.unknown_memory_write = false;
    let as_call = module(&[(LEAF_A, MODE_LEAF.into()), (MID, "fn @mid() -> () {\nentry:\n    call 0:bv32, 4096:bv32, back\nback:\n    ret\n}".into())])?;
    let error = violation_of((&facts_of(&as_call)?, Some(&lying)), &mode).ok_or("a tail caller claiming the mode-fixed leaf's coverage survived")?;
    assert!(error.contains("omits the write") && error.contains("index summary"), "{error}");
    Ok(())
}

fn facts_of(code: &Module) -> Result<Facts, String> {
    facts(code, &AAPCS)
}

/// A pure register trampoline: it jumps to what r1 holds.
const VIA_R1: &str = "fn @via() -> () {
entry:
    %0: bv32 = read_reg[1, bv32]
    indirect_jump 0:bv32, %0
}";

const GLOBAL_LEAF: &str = "fn @leaf() -> () {
entry:
    write_mem[bv16, le, align=1] 50331936:bv32, 9:bv16
    ret
}";

/// Round 17: a trampoline call whose target the caller proves (a constant)
/// imports the target's effects in place of the trampoline's unresolved
/// transfer; a row that drops the target's write is caught. A target loaded
/// from writable memory is only corroborated and closes nothing.
#[test]
fn trampoline_target_controls() -> Result<(), String> {
    let caller = |r1: &str| format!("fn @mid() -> () {{\nentry:\n{r1}    call 0:bv32, 8192:bv32, after\nafter:\n    ret\n}}");
    let code = module(&[(LEAF_A, GLOBAL_LEAF.into()), (LEAF_B, VIA_R1.into()), (MID, caller("    write_reg[1, bv32] 4096:bv32\n"))])?;
    let published = publish(&code, &AAPCS)?;
    let mid = &published.effects[&at(MID)];
    assert!(!mid.unknown_memory_write && !mid.unresolved_indirect, "{mid:?}");
    assert!(mid.memory_writes.iter().any(|region| region.base == RegionBase::Global(0x0300_0120)), "{:?}", mid.memory_writes);
    // The module analysis has no trampoline targets: its summaries come from
    // the trampoline spelled as the call of this run's target that returns.
    let facts = facts_of(&module(&[(LEAF_A, GLOBAL_LEAF.into()),
        (LEAF_B, "fn @via() -> () {\nentry:\n    call 0:bv32, 4096:bv32, back\nback:\n    ret\n}".into()),
        (MID, caller("    write_reg[1, bv32] 4096:bv32\n"))])?)?;
    let mut tally = Tally::default();
    let mut rng = Rng::new(DEEP_SEED);
    for _ in 0..16 {
        check_entries(&GBA, (&facts, Some(&published)), &code, std::iter::once((at(MID), &GBA.entry(&mut rng))), &mut tally)?;
    }
    assert!(tally.0.contains_key(&("run", "tail call")), "{:?}", tally.0);
    let mut dropped = published.clone();
    dropped.effects.get_mut(&at(MID)).ok_or("summary")?.memory_writes.clear();
    let mut rng = Rng::new(DEEP_SEED);
    let error = (0..16).find_map(|_| check_entries(&GBA, (&facts, Some(&dropped)), &code,
        std::iter::once((at(MID), &GBA.entry(&mut rng))), &mut Tally::default()).err()).ok_or("a dropped trampoline-target write survived")?;
    assert!(error.contains("omits the write") && error.contains("index summary"), "{error}");

    let field = module(&[(LEAF_A, GLOBAL_LEAF.into()), (LEAF_B, VIA_R1.into()),
        (MID, caller("    %f: bv32 = read_mem[bv32, le, align=4] 50331920:bv32\n    write_reg[1, bv32] %f\n"))])?;
    let mid = &publish(&field, &AAPCS)?.effects[&at(MID)];
    assert!(mid.unknown_memory_write && mid.unresolved_indirect, "{mid:?}");
    Ok(())
}

// Round 18: D1/D2 query controls.
#[test]
fn explain_unknown_query_controls() -> Result<(), String> {
    let leaf = "fn @leaf() -> () {
entry:
    %x: bv32 = read_reg[0, bv32]
    %y: bv32 = read_reg[1, bv32]
    %p: bv32 = mul %x, %y
    write_mem[bv16, le, align=1] %p, 9:bv16
    ret
}";
    let relay = "fn @relay() -> () {
entry:
    call 0:bv32, 4096:bv32, back
back:
    ret
}";
    let code = control(leaf, relay)?;
    let rows = publish(&code, &AAPCS)?.rows.into_values().collect();
    let mut index = Index { functions: rows, ..Index::default() };
    let query = |index: &Index| -> Result<String, String> {
        let mut bytes = Vec::new();
        index.query("--explain-unknown", Some(&format!("{TOP:#x}")), &mut bytes)?;
        String::from_utf8(bytes).map_err(|error| error.to_string())
    };
    let root = format!("f{LEAF_A:x}@{LEAF_A:#x}/ctx0: non_affine_address (2 hops)");
    let explained = query(&index)?;
    assert!(explained.contains(&root), "{explained}");
    let relay = index.functions.iter_mut().find(|row| row.entry == Pc::from(at(MID))).ok_or("missing relay")?;
    let edge = relay.calls.iter_mut().find(|edge| edge.target == Pc::from(at(LEAF_A))).ok_or("missing leaf edge")?;
    edge.kind = ir_index::EdgeKind::TraceCall;
    let mutant = query(&index)?;
    assert!(!mutant.contains(&root), "{mutant}");
    Ok(())
}

#[test]
fn selector_breakdown_query_controls() -> Result<(), String> {
    let path = std::env::temp_dir().join(format!("custom-ir-selector-controls-{}.index", std::process::id()));
    let report = |selectors: [&str; 2]| -> Result<String, String> {
        let code = module(&[(LEAF_A, SELECT_LEAF.into()), (MID, selecting(selectors[0])), (TOP, selecting(selectors[1]))])?;
        let functions = publish(&code, &AAPCS)?.rows.into_values().collect();
        let header = Header { semantic_contract: ir_index::SemanticContract::new(&"ab".repeat(20), "gba", "aapcs", Default::default()), contracts: vec![] };
        let index = Index { header, functions, ..Index::default() };
        let (opts, _) = ir_index::driver::IndexOptions::peel_os([
            "--query-index".into(), path.as_os_str().to_owned(), "--who-touches".into(), "0x2000048".into(), "--selector-breakdown".into(),
        ])?;
        let mut bytes = Vec::new();
        index.write(&mut bytes)?;
        std::fs::write(&path, &bytes).map_err(|error| error.to_string())?;
        bytes.clear();
        let result = opts.run_query(&mut bytes);
        std::fs::remove_file(&path).map_err(|error| error.to_string())?;
        result?;
        String::from_utf8(bytes).map_err(|error| error.to_string())
    };
    let constants = report(["    write_reg[1, bv32] 0:bv32\n", "    write_reg[1, bv32] 2:bv32\n"])?;
    // Both constants were observed for the callee, not necessarily at the
    // particular caller or arm which supplied this field witness.
    assert!(constants.contains("unpaired by site; not exhaustive") && constants.contains("r1={0x0, 0x2}"), "{constants}");
    let nonconstant = report(["", ""])?;
    assert!(nonconstant.contains("via_call") && !nonconstant.contains("r1={"), "{nonconstant}");
    Ok(())
}

// Round 18 B2: bounded congruence-preserving address sums.
const GRID_LEAF: &str = "fn @leaf() -> () {
entry:
    %base: bv32 = read_reg[0, bv32]
    %i: bv32 = read_reg[1, bv32]
    %j: bv32 = read_reg[2, bv32]
    %t: bv32 = read_reg[3, bv32]
    %row: bv32 = and %i, 3:bv32
    %col: bv32 = and %j, 3:bv32
    %rows: bv32 = mul %row, 24:bv32
    %cols: bv32 = mul %col, 6:bv32
    %row_ptr: bv32 = add %base, %rows
    %cell: bv32 = add %row_ptr, %cols
    %tail: bv32 = and %t, 10:bv32
    %addr: bv32 = add %cell, %tail
    write_mem[bv8, le, align=1] %addr, 9:bv8
    ret
}";

#[test]
fn bounded_grid_controls() -> Result<(), String> {
    let caller = "fn @mid() -> () {
entry:
    write_reg[0, bv32] 33554432:bv32
    call 0:bv32, 4096:bv32, back
back:
    ret
}";
    let build = |leaf: &str| module(&[(LEAF_A, leaf.into()), (MID, caller.into())]);
    let code = build(GRID_LEAF)?;
    let proved = facts(&code, &AAPCS)?;
    let indexed = publish(&code, &AAPCS)?;
    for effects in [&proved.effects, &indexed.effects] {
        let leaf = &effects[&at(LEAF_A)];
        assert!(!leaf.unknown_memory_write, "{leaf:?}");
        assert!(leaf.memory_writes.iter().any(|region| region.base == RegionBase::Register(RegId(0))
            && region.offset == 0 && region.stride == Some(Stride { step: 2, index_bounds: Some((0, 50)) })), "{leaf:?}");
    }

    let check_grid = |code: &Module, facts: &Facts, summaries: &Published, row, col, tail| {
        let entry = Entry {
            regs: BTreeMap::from([(RegId(1), Bits::from_u64(Width::B32, row)),
                (RegId(2), Bits::from_u64(Width::B32, col)), (RegId(3), Bits::from_u64(Width::B32, tail))]),
            ..Entry::default()
        };
        check_entries(&GBA, (facts, Some(summaries)), code, std::iter::once((at(MID), &entry)), &mut Tally::default())
    };
    for row in 0..4 {
        for col in 0..4 {
            for tail in [0, 2, 8, 10] {
                check_grid(&code, &proved, &indexed, row, col, tail)?;
            }
        }
    }

    let mutant = build(&GRID_LEAF.replace("and %t, 10:bv32", "xor %t, 10:bv32"))?;
    let open = publish(&mutant, &AAPCS)?;
    for pc in [LEAF_A, MID] {
        let effects = &open.effects[&at(pc)];
        assert!(effects.unknown_memory_write, "{effects:?}");
    }
    let error = check_grid(&mutant, &proved, &indexed, 3, 3, 0x100)
        .expect_err("the bounded summary covered an unbounded offset");
    assert!(error.contains("omits the write of 0x2000164"), "{error}");
    Ok(())
}

// --- C2: bounded-range call-site specialization ---

#[test]
fn interprocedural_range_specialization_controls() -> Result<(), String> {
    const SUBSET: u64 = 0x4100;
    const OUTSIDE: u64 = 0x4200;
    // Both arms stay reachable for [0,255]. The range makes the address
    // returned by the masked arm bounded, not the branch outcome constant.
    let leaf = "fn @leaf() -> () {
entry:
    %arg: bv32 = read_reg[1, bv32]
    %masked: bv32 = and %arg, 240:bv32
    %has_index: bv1 = eq %masked, 32:bv32
    br_if %has_index, indexed, other
indexed:
    %offset: bv32 = lshr %arg, 3:bv32
    %ptr: bv32 = add 50332160:bv32, %offset
    write_reg[0, bv32] %ptr
    ret
other:
    write_reg[0, bv32] 50332256:bv32
    ret
}";
    let mid = "fn @mid() -> () {
entry:
    call 0:bv32, 4096:bv32, done
done:
    %p: bv32 = read_reg[0, bv32]
    %old: bv8 = read_mem[bv8, le, align=1] %p
    write_mem[bv8, le, align=1] %p, %old
    ret
}";
    let outer = |mask, high_bits, through_call: bool| format!("fn @outer() -> () {{
entry:
    %arg: bv32 = read_reg[1, bv32]
    %low: bv32 = and %arg, {mask}:bv32
    %held: bv32 = or %low, {high_bits}:bv32
    write_reg[1, bv32] %held
{}    call 0:bv32, {MID}:bv32, done
done:
    ret
}}", if through_call { "    call 0:bv32, 8192:bv32, invoke\ninvoke:\n" } else { "" });
    // SUBSET's pre-scan cannot see through the first call. Its proof is
    // strictly narrower than TOP's request when the noop's summary is known.
    let code = module(&[(LEAF_A, leaf.into()), (LEAF_B, "fn @noop() -> () { entry: ret }".into()),
        (MID, mid.into()), (TOP, outer(255, 0, false)), (SUBSET, outer(127, 0, true)),
        (OUTSIDE, outer(0x1fff_ffff, 65536, false))])?;
    let facts = facts_of(&code)?;
    let published = publish(&code, &AAPCS)?;
    for pc in [TOP, SUBSET] {
        let row = &published[&at(pc)];
        assert!(row.effects.range_specialized && !row.effects.unknown_read && !row.effects.unknown_write, "{row:?}");
    }
    for pc in [MID, OUTSIDE] {
        let row = &published[&at(pc)];
        assert!(!row.effects.range_specialized && row.effects.unknown_read && row.effects.unknown_write, "{row:?}");
    }
    let generic = publish(&module(&[(LEAF_A, leaf.into())])?, &AAPCS)?;
    let leaf_row = &published[&at(LEAF_A)];
    assert!(!leaf_row.effects.range_specialized);
    assert_eq!(leaf_row.return_origins, generic[&at(LEAF_A)].return_origins);
    assert_eq!(leaf_row.returns, generic[&at(LEAF_A)].returns);

    let mut rng = Rng::new(DEEP_SEED);
    for arg in [0, 32, 47, 127, 255] {
        let mut state = GBA.entry(&mut rng);
        state.regs.insert(RegId(1), Bits::from_u64(Width::B32, arg));
        check(&GBA, (&facts, Some(&published)), &code, &state, &mut Tally::default())?;
    }

    // An unsound variant silently discards the upper input bits. Its
    // footprint claims only the unindexed address, missing the actual write.
    let mut narrow = code.clone();
    narrow.insert(at(TOP), parse(&outer(3, 0, false))?);
    let narrow = publish(&narrow, &AAPCS)?;
    assert!(!narrow[&at(TOP)].effects.unknown_write);
    let mut mutant = published;
    mutant.effects.insert(at(SUBSET), narrow.effects[&at(TOP)].clone());
    let mut state = GBA.entry(&mut rng);
    state.regs.insert(RegId(1), Bits::from_u64(Width::B32, 47));
    let error = check_entries(&GBA, (&facts, Some(&mutant)), &code,
        std::iter::once((at(SUBSET), &state)), &mut Tally::default()).expect_err("narrowed range variant survived");
    assert!(error.contains("index summary") && (error.contains("omits the write") || error.contains("omits the read")), "{error}");
    Ok(())
}

// B1: regular pointer paths.
const REGULAR_WALK: &str = "fn @walk() -> () {
entry:
    %root: bv32 = read_reg[0, bv32]
    %count: bv32 = read_reg[1, bv32]
    jump loop(%root, %count)
loop(%p: bv32, %left: bv32):
    %done: bv1 = eq %left, 0:bv32
    br_if %done, write, next
next:
    %slot: bv32 = add %p, 4:bv32
    %next: bv32 = read_mem[bv32, le, align=4] %slot
    %remaining: bv32 = sub %left, 1:bv32
    jump loop(%next, %remaining)
write:
    %field: bv32 = add %p, 12:bv32
    write_mem[bv16, le, align=2] %field, 9:bv16
    write_reg[0, bv32] %p
    ret
}";

#[test]
fn regular_path_multihop_and_rebased_mutant_controls() -> Result<(), String> {
    let caller = format!("fn @caller() -> () {{\nentry:\n    write_reg[0, bv32] {PROBE_DATA}:bv32\n    \
        call 0:bv32, {LEAF_A}:bv32, after\nafter:\n    ret\n}}");
    let code = module(&[(LEAF_A, REGULAR_WALK.into()), (MID, caller)])?;
    let proved = facts(&code, &AAPCS)?;
    let published = publish(&code, &AAPCS)?;
    let matches = |region: &MemoryRegion, base| matches!(region.base, RegionBase::LoadedFrom(slot) if slot.base == base
        && slot.loads() == 1 && slot.last().repeated && slot.last().offset == 4);
    for (function, base) in [(LEAF_A, SlotBase::Register(RegId(0))), (MID, SlotBase::Global(PROBE_DATA))] {
        let summary = &published.effects[&at(function)];
        assert!(!summary.unknown_memory_read && !summary.unknown_memory_write, "{function:#x}: {summary:?}");
        assert!(summary.memory_writes.iter().any(|r| matches(r, base) && r.offset == 12), "{function:#x}: {summary:?}");
        assert!(published[&at(function)].regular_accesses.iter().any(|r| r.write && r.place.cells().any(|cell| cell.repeated)));
    }

    let mut entry = Entry::default();
    entry.regs.insert(RegId(0), Bits::from_u64(Width::B32, PROBE_DATA));
    for hop in 0..6u64 {
        let node = PROBE_DATA + hop * 0x100;
        entry.ram.extend(((node + 0x100) as u32).to_le_bytes().into_iter().enumerate()
            .map(|(i, byte)| (node + 4 + i as u64, byte)));
    }
    let mut narrowed = published.clone();
    let caller = narrowed.effects.get_mut(&at(MID)).expect("caller summary");
    caller.memory_writes = std::mem::take(&mut caller.memory_writes).into_iter().map(|mut region| {
        if let RegionBase::LoadedFrom(slot) = region.base {
            region.base = RegionBase::LoadedFrom(Slot::new(slot.base, &[Link { repeated: false, ..slot.last() }]).expect("one load"));
        }
        region
    }).collect();
    let mut wrong_return = published.clone();
    let leaf = wrong_return.rows.get_mut(&at(LEAF_A)).expect("leaf row");
    for place in leaf.return_origins.iter_mut().flat_map(|origin| &mut origin.places) {
        if let Some(cell) = &mut place.through { cell.repeated = false; }
    }
    for hops in [0, 1, 6] {
        entry.regs.insert(RegId(1), Bits::from_u64(Width::B32, hops));
        check(&GBA, (&proved, Some(&published)), &code, &entry, &mut Tally::default())?;
        if hops < 6 {
            check(&GBA, (&proved, Some(&narrowed)), &code, &entry, &mut Tally::default())?;
            continue;
        }
        let error = check(&GBA, (&proved, Some(&narrowed)), &code, &entry, &mut Tally::default())
            .expect_err("a write at the sixth hop cannot be represented by one load");
        assert!(error.contains(&format!("omits the write of {:#x}", PROBE_DATA + 0x60c)) && error.contains("(index summary)"), "{error}");
        let error = check(&GBA, (&proved, Some(&wrong_return)), &code, &entry, &mut Tally::default())
            .expect_err("a one-load return origin cannot describe the sixth node");
        assert!(error.contains("none of its published origins"), "{error}");
    }
    Ok(())
}

#[test]
fn regular_path_oracle_requires_each_segment_in_trace_order() {
    let link = Link { offset: 4, arithmetic: AddressArithmetic::Native, address: Width::B32, width: Width::B32, step: 0, repeated: true };
    let tail = Link { offset: 8, repeated: false, ..link };
    let slot = Slot::new(SlotBase::Global(PROBE_DATA), &[link, tail]).expect("two path segments");
    let region = MemoryRegion { base: RegionBase::LoadedFrom(slot), offset: 12, width: Width::B16, ..tail.at(slot.root()) };
    let load = |offset, raw| Load::new(PROBE_DATA + offset, Width::B32, PROBE_DATA + raw);
    let first = load(4, 0x100);
    let second = load(0x104, 0x200);
    let last = load(0x208, 0x300);
    let held = |loads: &[Load]| covers(&region, &Entry::default(), AAPCS.stack_pointer, loads, PROBE_DATA + 0x30c, Width::B16);
    assert!(held(&[first, second, last]));
    assert!(held(&[first, load(0x108, 0x300)]));
    assert!(!held(&[load(8, 0x300)]), "the leading + cannot be skipped");
    assert!(!held(&[second, first, last]));
    assert!(!held(&[first, last, second]));
    assert!(!held(&[first, load(0x108, 0x200), last]), "another offset is not an iteration");
    assert!(!held(&[first, Load::new(PROBE_DATA + 0x104, Width::B16, PROBE_DATA + 0x200), last]));
}

// R19 0A: a run of one displacement becomes a + link only where a loop
// comes back; read straight through it keeps its exact depth.
const TWO_HOPS: &str = "fn @two_hops() -> () {
entry:
    %root: bv32 = read_reg[0, bv32]
    %slot: bv32 = add %root, 4:bv32
    %next: bv32 = read_mem[bv32, le, align=4] %slot
    %again: bv32 = add %next, 4:bv32
    %last: bv32 = read_mem[bv32, le, align=4] %again
    %field: bv32 = add %last, 12:bv32
    write_mem[bv16, le, align=2] %field, 9:bv16
    ret
}";

#[test]
fn loop_only_repeated_link_controls() -> Result<(), String> {
    let code = module(&[(LEAF_A, TWO_HOPS.into()), (LEAF_B, REGULAR_WALK.into())])?;
    let proved = facts(&code, &AAPCS)?;
    let published = publish(&code, &AAPCS)?;
    let chain = |region: &MemoryRegion| if let RegionBase::LoadedFrom(slot) = region.base && region.offset == 12 {
        Some(slot.links().iter().map(|link| (link.offset, link.repeated)).collect::<Vec<_>>())
    } else { None };
    let writes = |function| published.effects[&at(function)].memory_writes.iter().filter_map(chain).collect::<Vec<_>>();
    assert_eq!(writes(LEAF_A), [vec![(4, false), (4, false)]], "straight-line loads keep their depth");
    assert!(writes(LEAF_B).contains(&vec![(4, true)]), "a loop's run is a + link: {:?}", writes(LEAF_B));

    let mut entry = Entry::default();
    entry.regs.insert(RegId(0), Bits::from_u64(Width::B32, PROBE_DATA));
    for hop in 0..6u64 {
        let node = PROBE_DATA + hop * 0x100;
        entry.ram.extend(((node + 0x100) as u32).to_le_bytes().into_iter().enumerate()
            .map(|(i, byte)| (node + 4 + i as u64, byte)));
    }
    entry.regs.insert(RegId(1), Bits::from_u64(Width::B32, 6));
    check(&GBA, (&proved, Some(&published)), &code, &entry, &mut Tally::default())?;
    // Each mutant rewrites one function's chains: dropping a load of the
    // straight-line pair, or fixing the loop's + at two loads.
    for (function, links, missed) in [(LEAF_A, 1, PROBE_DATA + 0x20c), (LEAF_B, 2, PROBE_DATA + 0x60c)] {
        let mut mutant = published.clone();
        let summary = mutant.effects.get_mut(&at(function)).expect("published summary");
        summary.memory_writes = std::mem::take(&mut summary.memory_writes).into_iter().map(|mut region| {
            if let RegionBase::LoadedFrom(slot) = region.base {
                let exact = Link { repeated: false, ..slot.last() };
                region.base = RegionBase::LoadedFrom(Slot::new(slot.base, &vec![exact; links]).expect("bounded chain"));
            }
            region
        }).collect();
        let error = check(&GBA, (&proved, Some(&mutant)), &code, &entry, &mut Tally::default())
            .expect_err("a chain of the wrong depth survived");
        assert!(error.contains(&format!("omits the write of {missed:#x}")) && error.contains("(index summary)"), "{error}");
    }
    Ok(())
}

// R19 0C: where a row's own causes arose, and which local accesses rest on
// an out-write reload.
#[test]
fn cause_site_and_guarded_access_controls() -> Result<(), String> {
    let leaf = "fn @leaf() -> () {\nentry:\n    %dst: bv32 = read_reg[0, bv32]\n    write_mem[bv32, le, align=4] %dst, 7:bv32\n    ret\n}";
    let caller = format!("fn @caller() -> () {{
entry:
    %q: bv32 = havoc[bv32]
    write_mem[bv8, le, align=1] %q, 0:bv8
    %r: bv32 = havoc[bv32]
    write_reg[0, bv32] %r
    call 0:bv32, {LEAF_A}:bv32, back
back:
    ret
}}");
    let code = module(&[(LEAF_A, leaf.into()), (MID, caller)])?;
    let published = publish(&code, &AAPCS)?;
    let row = &published[&at(MID)];
    let sites: Vec<_> = row.unknown_sites.write.iter().map(|site| (site.block, site.op, site.cause.as_str())).collect();
    assert_eq!(sites, [(0, Some(1), "non_affine_address"), (0, None, "callee_rebase")], "{row:?}");
    assert!(row.unknown_sites.read.is_empty() && !row.unknown_sites.write_truncated, "{row:?}");

    // A reload of the callee's out-write places one access; the other is plain.
    let fill = "fn @fill() -> () {\nentry:\n    %dst: bv32 = read_reg[0, bv32]\n    write_mem[bv32, le, align=4] %dst, 50331936:bv32\n    ret\n}";
    let caller = format!("fn @caller() -> () {{
entry:
    %sp: bv32 = read_reg[13, bv32]
    %slot: bv32 = sub %sp, 8:bv32
    write_reg[13, bv32] %slot
    write_reg[0, bv32] %slot
    call 0:bv32, {LEAF_A}:bv32, back
back:
    %p: bv32 = read_mem[bv32, le, align=4] %slot
    %x: bv8 = read_mem[bv8, le, align=1] %p
    %y: bv8 = read_mem[bv8, le, align=1] 50331940:bv32
    write_reg[13, bv32] %sp
    ret
}}");
    let code = module(&[(LEAF_A, fill.into()), (MID, caller)])?;
    let row = &publish_with(&code, &AAPCS, true)?[&at(MID)];
    assert!(row.effects.guarded, "{row:?}");
    let marks: Vec<_> = row.accesses.iter().map(|access| (access.base.wrapping_add_signed(access.offset), access.guarded)).collect();
    assert!(marks.contains(&(50331936, true)) && marks.contains(&(50331940, false)), "{marks:?}");
    Ok(())
}

// C1: Out-parameter and SRET postconditions.
#[test]
fn out_write_private_stack_and_mutant_controls() -> Result<(), String> {
    let leaf = |before: &str, after: &str| format!("fn @fill() -> () {{
entry:
    %dst: bv32 = read_reg[0, bv32]
{before}    write_mem[bv32, le, align=4] %dst, 50331936:bv32
{after}    ret
}}");
    let caller = |before: &str, after: &str| format!("fn @caller() -> () {{
entry:
    %sp: bv32 = read_reg[13, bv32]
    %slot: bv32 = sub %sp, 8:bv32
    write_reg[13, bv32] %slot
    write_reg[0, bv32] %slot
{before}    call 0:bv32, 4096:bv32, back
back:
{after}    %p: bv32 = read_mem[bv32, le, align=4] %slot
    %x: bv8 = read_mem[bv8, le, align=1] %p
    write_reg[13, bv32] %sp
    ret
}}");
    let code = module(&[(LEAF_A, leaf("", "")), (MID, caller("", ""))])?;
    let plain = publish(&code, &AAPCS)?;
    let proved = publish_with(&code, &AAPCS, true)?;
    let field = &proved[&at(LEAF_A)].out_writes;
    assert_eq!(field.len(), 1, "{:?}", proved[&at(LEAF_A)]);
    assert_eq!(field[0].value.map(|fact| fact.unsigned), Some((50331936, 50331936)));
    let reads = &proved.effects[&at(MID)];
    assert!(plain[&at(MID)].effects.unknown_read && !reads.unknown_memory_read && reads.guarded, "{reads:?}");
    assert!(reads.memory_reads.iter().any(|r| r.base == RegionBase::Global(50331936) && r.width == Width::B8));

    let facts = facts_of(&code)?;
    let mut entry = GBA.entry(&mut Rng::new(DEEP_SEED));
    entry.ram.insert(50331936, 19);
    let run = |published, tally: &mut Tally| check_entries(&GBA, (&facts, Some(published)), &code,
        std::iter::once((at(MID), &entry)), tally);
    let mut tally = Tally::default();
    run(&proved, &mut tally)?;
    assert!(tally.0.contains_key(&("published", "out-write held")), "{:?}", tally.0);
    let mut wrong = proved.clone();
    wrong.rows.get_mut(&at(LEAF_A)).expect("published callee").out_writes[0].value =
        RegisterFact::new(0, AbsVal::constant(Width::B32, 50331940));
    let error = run(&wrong, &mut Tally::default()).expect_err("wrong out-write value must fail");
    assert!(error.contains("outside its published out-write"), "{error}");

    // The payload itself can be a rebased entry register, without an
    // unconditional numeric value in the callee.
    let relative = leaf("    %src: bv32 = read_reg[1, bv32]\n", "")
        .replace("%dst, 50331936:bv32", "%dst, %src");
    let code = module(&[(LEAF_A, relative), (MID, caller("    write_reg[1, bv32] 50331936:bv32\n", ""))])?;
    let result = publish_with(&code, &AAPCS, true)?;
    let [field] = result[&at(LEAF_A)].out_writes.as_slice() else { return Err("missing origin-only out-write".into()); };
    assert!(field.value.is_none() && field.places.len() == 1 && field.places[0].register == 1);
    assert!(!result[&at(MID)].effects.unknown_read && result[&at(MID)].effects.guarded);

    let fixed = leaf("", "").replace("    ret", "    %link: bv32 = read_reg[14, bv32]\n    %target: bv32 = and %link, 0xfffffffc:bv32\n    indirect_jump 0:bv32, %target");
    for (token, matched) in [("    write_reg[14, bv32] 8200:bv32\n", true), ("", false)] {
        let code = module(&[(LEAF_A, fixed.clone()), (MID, caller(token, ""))])?;
        let result = publish_with(&code, &AAPCS, true)?;
        let callee = &result[&at(LEAF_A)];
        assert!(callee.effects_mode.is_some_and(|mode| !mode.bit) && !callee.out_writes.is_empty(), "{callee:?}");
        assert_eq!(result[&at(MID)].effects.guarded, matched, "{:?}", result[&at(MID)]);
    }

    let alias = "    %other: bv32 = read_reg[1, bv32]\n    write_mem[bv32, le, align=4] %other, 50331936:bv32\n";
    let alias_arg = "    write_reg[1, bv32] %slot\n";
    let publish_addr = "    write_mem[bv32, le, align=4] 50331920:bv32, %slot\n";
    let unknown = "    %random: bv32 = havoc[bv32]\n    write_mem[bv32, le, align=4] %random, 0:bv32\n";
    let replaced = "    write_mem[bv32, le, align=4] %slot, 50331940:bv32\n";
    for (name, leaf, caller, expected_summary) in [
        ("same slot via another register", leaf(alias, ""), caller(alias_arg, ""), true),
        ("later possibly aliasing store in callee", leaf("", alias), caller(alias_arg, ""), false),
        ("escaped slot", leaf("", ""), caller(publish_addr, ""), true),
        ("unknown store in callee", leaf(unknown, ""), caller("", ""), false),
        ("intervening caller store", leaf("", ""), caller("", replaced), true),
    ] {
        let code = module(&[(LEAF_A, leaf), (MID, caller)])?;
        let result = publish_with(&code, &AAPCS, true)?;
        assert_eq!(result[&at(LEAF_A)].out_writes.iter().any(|w| w.register == 0), expected_summary, "{name}: {:?}", result[&at(LEAF_A)]);
        assert!(!result[&at(MID)].effects.guarded && result[&at(MID)].effects.unknown_read, "{name}: {:?}", result[&at(MID)]);
    }
    Ok(())
}

// R19 B: a call bound to another image's exported summary. The library's
// code runs; the host's rows must cover it through the summary alone.
#[test]
fn linked_library_controls() -> Result<(), String> {
    const LIBRARY_GLOBAL: u64 = 0x0300_8000;
    let leaf = format!("fn @leaf() -> () {{
entry:
    %p: bv32 = read_reg[0, bv32]
    %a: bv32 = add %p, 8:bv32
    write_mem[bv16, le, align=1] %a, 9:bv16
    write_mem[bv8, le, align=1] {LIBRARY_GLOBAL}:bv32, 1:bv8
    write_reg[0, bv32] 3:bv32
    ret
}}");
    // The library's own addresses stay where they are: the code that runs
    // is the library's as it was indexed.
    let own = Placement { start: LIBRARY_GLOBAL, end: LIBRARY_GLOBAL + 0x100, window: LIBRARY_GLOBAL };
    let bind = |summary: &ExportSummary, placement: Placement| BTreeMap::from([(at(LEAF_A), (summary.clone(), vec![placement]))]);
    // The summary as an importer would take it, edited, and exported again.
    let edited = |summary: &ExportSummary, edit: &dyn Fn(&mut Effects)| -> Result<ExportSummary, String> {
        let (mut effects, scheme) = summary.import(&[own])?;
        edit(&mut effects);
        Ok(ExportSummary::new(&effects, &scheme))
    };
    let summary = exported(&module(&[(LEAF_A, leaf.clone())])?, &AAPCS)?;
    let code = control(&leaf, CONTROL_MID)?;
    let proved = facts(&code, &AAPCS)?;
    let linked = publish_linked(&code, &AAPCS, &bind(&summary, own))?;
    for (function, marked) in [(MID, true), (TOP, true), (LEAF_B, false)] {
        let row = &linked[&at(function)];
        assert_eq!(row.linked_library, marked, "{row:?}");
        assert!(!row.effects.unknown_call && !row.effects.unknown_write, "{row:?}");
    }
    assert_eq!(violation_of((&proved, Some(&linked)), &code), None);

    // A summary missing the library's write to its own global, or one whose
    // addresses moved to where the host keeps its own data.
    let dropped = edited(&summary, &|effects| effects.memory_writes.retain(|region| !matches!(region.base, RegionBase::Global(_))))?;
    let collided = Placement { window: 0x0300_0000, ..own };
    for (summary, placement, why) in [(&dropped, own, "dropped write"), (&summary, collided, "window collision")] {
        let mutant = publish_linked(&code, &AAPCS, &bind(summary, placement))?;
        let error = violation_of((&proved, Some(&mutant)), &code).ok_or_else(|| format!("a {why} survived"))?;
        assert!(error.contains(&format!("omits the write of {LIBRARY_GLOBAL:#x}")) && error.contains("(index summary)"), "{why}: {error}");
    }

    // The library calls back into whatever the host passes: the host's rows
    // know nothing of what it does, unless a summary lies about it.
    let calling = "fn @leaf() -> () {\nentry:\n    %f: bv32 = read_reg[1, bv32]\n    call 0:bv32, %f, back\nback:\n    ret\n}";
    let mid = CONTROL_MID.replace("    write_reg[4, bv32] 5:bv32\n", &format!("    write_reg[4, bv32] 5:bv32\n    write_reg[1, bv32] {LEAF_B}:bv32\n"));
    let code = control(calling, &mid)?;
    let proved = facts(&code, &AAPCS)?;
    let summary = exported(&module(&[(LEAF_A, calling.into())])?, &AAPCS)?;
    let honest = publish_linked(&code, &AAPCS, &bind(&summary, own))?;
    let row = &honest[&at(MID)];
    assert!(row.linked_library && row.effects.unknown_call && row.effects.unknown_write, "{row:?}");
    // Run from the host's functions: the library's, entered alone, calls
    // wherever its argument points.
    let from_host = |published: &Published| {
        let mut rng = Rng::new(DEEP_SEED);
        (0..16).find_map(|_| {
            let state = GBA.entry(&mut rng);
            let roots = code.keys().filter(|&&function| function != at(LEAF_A)).map(|&function| (function, &state));
            check_entries(&GBA, (&proved, Some(published)), &code, roots, &mut Tally::default()).err()
        })
    };
    assert_eq!(from_host(&honest), None);
    let quiet = edited(&summary, &|effects| {
        (effects.unknown_call, effects.unresolved_indirect, effects.unknown_memory_read, effects.unknown_memory_write) = (false, false, false, false);
        effects.unknown_causes = Default::default();
    })?;
    let mutant = publish_linked(&code, &AAPCS, &bind(&quiet, own))?;
    let error = from_host(&mutant).ok_or("a summary hiding the callback survived")?;
    assert!(error.contains("omits the write of") && error.contains("(index summary)"), "{error}");

    // An index whose rows rest on a linked library must say which.
    let mut index = Index {
        header: Header { semantic_contract: ir_index::SemanticContract::new(&"ab".repeat(20), "gba", "aapcs", Default::default()), contracts: Vec::new() },
        functions: honest.rows.into_values().collect(), ..Index::default()
    };
    let error = index.write(&mut Vec::new()).expect_err("linked rows without their contract");
    assert!(error.contains("linked"), "{error}");
    index.header.contracts.push(whole::LINKED_LIBRARY_CONTRACT.to_owned());
    let error = index.write(&mut Vec::new()).expect_err("a contract naming no library");
    assert!(error.contains("linked"), "{error}");
    Ok(())
}

/// The module's rows and reuse records as the whole-image indexer builds
/// them, replaying `reuse`'s records where they hold; as `publish_declared`.
fn build_reusing(code: &Module, abi: &Abi<'_>, private_stack_values: bool, declared: Option<&CalleeContract>, reuse: Option<&ir_index::ReuseTable>)
    -> Result<(Vec<FunctionSummary>, whole::RunProfile, Vec<whole::SccRecord>), String> {
    let width = abi.pointer_width;
    let declared = declared.map(|contract| Ok::<_, String>((Address::from(contract.address), contract.model(width, &|_| Some(width))?)))
        .transpose()?.into_iter().collect::<BTreeMap<_, _>>();
    let entries: BTreeMap<_, _> = code.keys().map(|&entry| (entry, format!("f{:x}", entry.pc))).collect();
    let limits = Limits { max_functions: 1, ..Limits::default() };
    let host = parse("fn @host() -> () {\nentry:\n    trap_exit[unimplemented]\n}")?;
    let lifted = |a: Address| if declared.contains_key(&a) { Some(host.clone()) } else { code.get(&a).cloned() };
    let options = whole::BuildOptions {
        private_stack_values, declared: (!declared.is_empty()).then_some(&declared), reusable: Some("fuzz"), reuse, ..Default::default()
    };
    let (rows, profile, products) = whole::build_products(&entries, abi, &[], Limits::default(), options, None,
        |entry| discover_scoped(&[entry], abi, &[], limits, |_, a| Ok(lifted(a).map(|f| Lifted::new(f, BTreeMap::new(), 4))), None,
            ir_analysis::discover::Tails { starts: &|a| code.contains_key(&a), ..ir_analysis::discover::Tails::REFUSED }))?;
    Ok((rows, profile, products.components))
}

// R19 D: over generated modules, a build replaying an earlier build's records
// gives the rows and records a build without them gives: unchanged, after one
// body changes, and after the declared contract of a host call changes.
#[test]
fn reuse_controls() -> Result<(), String> {
    let seed = env_number("IR_FUZZ_SEED", DEEP_SEED);
    let count = usize::try_from(env_number("IR_FUZZ_CASES", 32)).expect("case count fits usize");
    let (mut replayed, mut edited, mut redeclared) = (0, 0, 0);
    for index in 0..count {
        let target = if index.is_multiple_of(2) { &GBA } else { &N64 };
        let (sources, declared) = target.generate(seed, index);
        let private = index % 4 >= 2;
        let mut run = || -> Result<(), String> {
            let code = module(&sources)?;
            let cold = build_reusing(&code, target.abi, private, declared.as_ref(), None)?;
            let table = ir_index::ReuseTable { fingerprint: "fuzz".into(), components: cold.2.clone(), ..Default::default() };
            let warm = build_reusing(&code, target.abi, private, declared.as_ref(), Some(&table))?;
            if (&warm.0, &warm.2) != (&cold.0, &cold.2) || warm.1.reanalyzed_sccs != 0 {
                return Err("an unchanged module did not replay to the cold build".into());
            }
            replayed += warm.1.reused_sccs;
            // Another generated leaf in place of the first.
            let mut changed = sources.clone();
            changed[0].1 = target.generate(seed, index + count).0[0].1.clone();
            let code = module(&changed)?;
            let cold = build_reusing(&code, target.abi, private, declared.as_ref(), None)?;
            let warm = build_reusing(&code, target.abi, private, declared.as_ref(), Some(&table))?;
            if (&warm.0, &warm.2) != (&cold.0, &cold.2) {
                return Err("a body edit did not replay to the cold build".into());
            }
            edited += warm.1.reused_sccs;
            // The host call's declaration claims one scratch register more, or one fewer.
            if let Some(contract) = &declared {
                let scratch = if target.words { 8 } else { 3 };
                let mut other = contract.clone();
                if let Some(at) = other.writes.iter().position(|&reg| reg == scratch) { other.writes.remove(at); } else { other.writes.push(scratch); }
                let code = module(&sources)?;
                let cold = build_reusing(&code, target.abi, private, Some(&other), None)?;
                let warm = build_reusing(&code, target.abi, private, Some(&other), Some(&table))?;
                if (&warm.0, &warm.2) != (&cold.0, &cold.2) || warm.1.reanalyzed_sccs == 0 {
                    return Err("a contract edit did not replay to the cold build".into());
                }
                redeclared += 1;
            }
            Ok(())
        };
        run().map_err(|error| format!("seed={seed:#x} case={index}: {error}"))?;
    }
    eprintln!("reuse seed={seed:#x} cases={count}: replayed {replayed}, kept {edited} across body edits, {redeclared} contract edits");
    assert!(replayed > 0 && edited > 0 && (count < 32 || redeclared > 0));
    Ok(())
}

#[test]
fn scoped_cell_reload_requires_the_bytes_and_lifetime_not_just_a_live_ssa_value() -> Result<(), String> {
    use ir_analysis::value::{PlainRamCell, analyze_with_plain_ram_cell};
    let helper = Address { context: ContextId(0), pc: 64 };
    for (before_test, before_reload, preserves, known) in [
        ("", "", true, true),
        ("", "", false, false),
        ("write_mem[bv8, le, align=1] 17:bv32, 1:bv8", "", true, false),
        ("", "write_mem[bv8, le, align=1] 18:bv32, 1:bv8", true, false),
        ("", "write_mem[bv64, le, align=1] 21:bv32, 0:bv64", true, false),
        ("", "write_mem[bv32, le, align=4] 24:bv32, 0:bv32", true, true),
    ] {
        let body = parse(&format!("fn @cell() -> () {{
            entry: %before: bv32 = read_mem[bv32, le, align=4] 16:bv32
            {before_test}
            %yes: bv1 = eq %before, 3:bv32
            br_if %yes, selected, exit
            selected: call 0:bv32, 64:bv32, resume
            resume: {before_reload}
            %after: bv32 = read_mem[bv32, le, align=4] 16:bv32
            %equal: bv1 = eq %after, 3:bv32
            br_if %equal, exit, different
            different: ret
            exit: ret
        }}"))?;
        let preserving_calls = if preserves { [helper].into() } else { BTreeSet::new() };
        let ram = PlainRamCell { address: &body.blocks[0].insts[0].args[0], pointer: Width::B32,
            access: Access { width: Width::B32, endian: Endian::Little, align: 4 }, preserving_calls: &preserving_calls };
        let guarded = analyze_with_plain_ram_cell(&body, &ram)?;
        assert_eq!(!guarded.reachable(BlockId(3)), known, "{before_test}/{before_reload}/{preserves}");
        assert!(ir_analysis::value::analyze(&body)?.reachable(BlockId(3)));
    }
    Ok(())
}

#[test]
fn computed_transfer_capabilities_describe_only_observed_lanes() -> Result<(), String> {
    let entry = Address { context: ContextId(0), pc: 12 };
    let f = parse("fn @invoke(%receiver: bv32) -> () {
        entry: %target: bv32 = read_mem[bv32, le, align=4] %receiver
        write_reg[1, bv32] 7:bv32
        call 0:bv32, %target, resume
        resume: write_reg[1, bv32] 0:bv32
        %used: bv32 = read_reg[0, bv32]
        ret
    }")?;
    let target = f.blocks[0].insts[0].results[0].id;
    let analysis = ir_analysis::analyze(&[(entry, f)].into(), &AAPCS)?;
    let layout = ir_analysis::layout::Layout::build(&analysis)?;
    let mut uses = layout.transfer_uses(analysis.values[&(entry,target)]);
    let (site, usage) = uses.next().ok_or("missing indirect call witness")?;
    assert_eq!(site.site, Site::Term(BlockId(0)));
    assert_eq!((&usage.inputs, &usage.outputs), (&vec![(1,Width::B32)], &vec![(0,Width::B32)]));
    assert!(!usage.jump);
    assert!(uses.next().is_none());
    Ok(())
}

#[test]
fn allocator_events_do_not_prove_a_live_cell_on_null_or_after_reuse() {
    use ir_analysis::project::Allocation;
    let alloc = Allocation::Allocate { bytes: 1, count: None, result: 0, nullable: true, zeroed: false, exclusive: false };
    let event = |op: Allocation, size, old, result| op.normal_return(Width::B32, |r| Some(if r == 1 {size} else {old}), |_| Some(result), None);
    assert_eq!(event(alloc, 16, 0, 0).expect("nullable failure").fresh, None);
    let resize = Allocation::Resize { bytes: 1, old: 2, result: 0 };
    let failed = event(resize, 16, 64, 0).expect("nonzero-size failure");
    assert_eq!((failed.retire, failed.fresh), (None, None));
    let inplace = event(resize, 16, 64, 64).expect("successful in-place resize");
    assert_eq!((inplace.retire, inplace.fresh), (Some(64), Some((64,16))));
    assert!(event(resize, 0, 64, 0).is_none());
    let release = Allocation::Release { pointer: 2, null_noop: true };
    assert_eq!(event(release, 0, 64, 0).expect("live allocation").retire, Some(64));
    assert_eq!(event(alloc, 8, 0, 64).expect("new generation at old address").fresh, Some((64,8)));
    assert!(event(alloc, 8, 0, u32::MAX.into()).is_none());
}

#[test]
fn factory_join_is_not_a_guarantee_about_every_instance() -> Result<(), String> {
    use ir_analysis::{Graph, Field, AccessKind, solve::{FieldView, solve_view}};
    for (left, right) in [(0, 4), (12, -8), (16, 20)] {
        let mut g = Graph::default();
        let [a,b,join,p,q,r] = std::array::from_fn(|_| g.fresh());
        g.flow(a,join);
        g.flow(b,join);
        let load = |offset| Field { offset, access: AccessKind::Load, width: Width::B32, big_endian: false };
        g.field(a,load(left),p);
        g.field(b,load(right),q);
        assert!(solve_view(&g, FieldView::Required)?[join.0].fields().next().is_none());
        assert!(solve_view(&g, FieldView::RelatedCandidate)?[join.0].field(&load(right)).is_some());
        g.field(join,load(8),r);
        let observed = solve_view(&g, FieldView::Observed)?;
        assert!(observed[a.0].field(&load(8)).is_none());
        let required = solve_view(&g, FieldView::Required)?;
        assert!(required[a.0].field(&load(right)).is_none() && required[b.0].field(&load(left)).is_none());
        for node in [a,b,join] { assert!(required[node.0].field(&load(8)).is_some()); }
    }
    Ok(())
}
