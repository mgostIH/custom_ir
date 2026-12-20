//! Equality saturation of bounded, effect-free regions of verified L1 SSA.
use std::collections::{BTreeMap, HashMap};
use std::mem;
use std::ops::Range;

use egglog::ast::{Literal, ResolvedCommand, Span};
use egglog::extract::{Extractor, TreeAdditiveCostModel};
use egglog::prelude::run_ruleset;
use egglog::{CommandOutput, EGraph, Error, FullState, Read, Term, TermDag, TermId, Value, Write};
use ir_core::ast::{Binary, Binding, Bits, Function, Inst, Op, Operand, Unary, ValueId, Width};

pub mod registry;

mod packs;
pub use packs::{RULES, RulePacks};
const REGION_LIMIT: usize = 128;
const ITERATION_LIMIT: usize = 6;
const TUPLE_LIMIT: usize = 8192;

type Widths = HashMap<ValueId, Width>;

/// Simplify total bitvector DAGs in verified L1 without moving any architectural events.
/// Block boundaries, effects, and operations without an egglog encoding cut the DAG into regions.
/// Reports regions stopped by a budget; their extracted rewrites remain sound.
pub fn saturate(f: &mut Function) -> Result<SaturationStops, String> {
    saturate_with_facts(f, &HashMap::new())
}

/// Known-zero and known-one bits of an SSA definition, for widths up to 64.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KnownBits {
    pub zero: u64,
    pub one: u64,
}

/// Run [`saturate`] with facts that hold whenever each keyed SSA value is defined.
/// The caller supplies the facts; this pass validates their IDs, widths, and masks,
/// not their truth. Facts that only hold along particular uses cannot be supplied.
pub fn saturate_with_facts(
    f: &mut Function,
    facts: &HashMap<ValueId, KnownBits>,
) -> Result<SaturationStops, String> {
    saturate_with_packs(f, facts, RulePacks::CORE)
}

/// Run only the selected compiler/ISA rewrites. Facts have the same contract as
/// [`saturate_with_facts`]; selecting a rule pack implies no ABI assumption.
pub fn saturate_with_packs(
    f: &mut Function,
    facts: &HashMap<ValueId, KnownBits>,
    packs: RulePacks,
) -> Result<SaturationStops, String> {
    saturate_impl(f, facts, packs, None)
}

/// Counts of regions that stopped at a saturation cap rather than a fixed point.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SaturationStops {
    pub tuple_limited_regions: usize,
    pub iteration_limited_regions: usize,
}

/// Egglog match and stop counts for a single saturation pass.
#[derive(Debug, PartialEq, Eq)]
pub struct SaturationStats {
    /// Matches across all executed rounds and regions, keyed by registry slug.
    /// Rules with no matches are included.
    pub matches: BTreeMap<String, usize>,
    pub stops: SaturationStops,
}

/// Run [`saturate`] and also collect counts from egglog's run reports.
pub fn saturate_profiled(f: &mut Function) -> Result<SaturationStats, String> {
    saturate_with_facts_profiled(f, &HashMap::new())
}

/// Run [`saturate_with_facts`] and also collect counts from egglog's run reports.
pub fn saturate_with_facts_profiled(
    f: &mut Function,
    facts: &HashMap<ValueId, KnownBits>,
) -> Result<SaturationStats, String> {
    saturate_with_packs_profiled(f, facts, RulePacks::CORE)
}

pub fn saturate_with_packs_profiled(
    f: &mut Function,
    facts: &HashMap<ValueId, KnownBits>,
    packs: RulePacks,
) -> Result<SaturationStats, String> {
    let mut profile = Profile::new(packs.source())?;
    let stops = saturate_impl(f, facts, packs, Some(&mut profile))?;
    Ok(SaturationStats { matches: profile.matches, stops })
}

struct Profile {
    slugs: HashMap<String, &'static str>,
    matches: BTreeMap<String, usize>,
}

impl Profile {
    fn new(source: &'static str) -> Result<Self, String> {
        // Desugaring supplies the exact names used by the engine's reports.
        // Its source spans link those names to the labels the proofs use.
        let commands = EGraph::default()
            .with_num_threads(1)
            .resolve_program(Some("rewrites.egg".into()), source)
            .map_err(egg_error)?;
        let mut slugs = HashMap::new();
        let mut matches = BTreeMap::new();
        let mut end = 0;
        for command in commands {
            let (span, name) = if let ResolvedCommand::Function { span, .. } = command {
                (span, None)
            } else if let ResolvedCommand::Rule { rule } = command {
                let name = (rule.name != registry::ZERO_PROJECTION).then_some(rule.name);
                (rule.span, name)
            } else {
                continue;
            };
            let Span::Egglog(span) = span else {
                return Err("missing egglog registry source span".into());
            };
            if let Some(name) = name {
                let mut labels = source[end..span.i].lines().filter_map(|line| {
                    line.trim_start()
                        .strip_prefix(';')?
                        .trim_start()
                        .strip_prefix("rule:")
                        .map(str::trim)
                });
                let slug = labels
                    .next()
                    .filter(|slug| !slug.is_empty())
                    .ok_or_else(|| format!("missing registry label for {name}"))?;
                if labels.next().is_some() || matches.insert(slug.into(), 0).is_some() {
                    return Err(format!("ambiguous registry label for {name}"));
                }
                slugs.insert(name, slug);
            }
            end = span.j;
        }
        Ok(Self { slugs, matches })
    }

    fn record(&mut self, graph: &EGraph) -> Result<(), String> {
        for (key, &count) in &graph.get_overall_run_report().num_matches_per_rule {
            if key.as_ref() == registry::ZERO_PROJECTION {
                continue;
            }
            let &slug = self
                .slugs
                .get(key.as_ref())
                .ok_or_else(|| format!("unknown egglog rule in run report: {key}"))?;
            *self.matches.get_mut(slug).expect("registered rule slug") += count;
        }
        Ok(())
    }
}

fn saturate_impl(
    f: &mut Function,
    facts: &HashMap<ValueId, KnownBits>,
    packs: RulePacks,
    mut profile: Option<&mut Profile>,
) -> Result<SaturationStops, String> {
    let mut widths = Widths::new();
    let mut uses = HashMap::new();
    let mut constants = HashMap::new();
    for &param in &f.params {
        widths.insert(param.id, param.width);
    }
    let mut count_use = |operand: &Operand| {
        if let Operand::Value(id) = operand {
            *uses.entry(*id).or_insert(0usize) += 1;
        }
    };
    for block in &f.blocks {
        for binding in block
            .params
            .iter()
            .chain(block.insts.iter().flat_map(|i| &i.results))
        {
            widths.insert(binding.id, binding.width);
        }
        for inst in &block.insts {
            inst.args.iter().for_each(&mut count_use);
            if !facts.is_empty()
                && let Op::Const(bits) = &inst.op
                && bits.width().bits() <= 64
            {
                constants.insert(inst.results[0].id, bits);
            }
        }
        block.term.visit_operands(&mut count_use);
    }
    for (id, bits) in facts {
        let width = widths
            .get(id)
            .ok_or_else(|| format!("known bits reference unknown SSA value {id:?}"))?;
        if width.bits() > 64 {
            return Err(format!("known bits width for {id:?} exceeds 64: {width}"));
        }
        if bits.zero & bits.one != 0 {
            return Err(format!("known-zero and known-one masks overlap for {id:?}"));
        }
        if (bits.zero | bits.one) & !low_mask(width.bits()) != 0 {
            return Err(format!("known bits masks exceed {width} for {id:?}"));
        }
    }
    let facts = Facts {
        values: facts,
        constants,
    };

    let mut fresh = 0;
    let mut aliases = HashMap::new();
    let mut template = Template { packs, graph: None, stops: SaturationStops::default() };
    let mut local_uses = HashMap::new();
    let mut edits = Vec::new();
    for (block_id, block) in f.blocks.iter().enumerate() {
        let mut changes = Vec::<(Range<usize>, Vec<Inst>)>::new();
        let mut end = 0;
        while end < block.insts.len() {
            let start = end;
            end += 1;
            if !supported(&block.insts[start].op, packs) {
                continue;
            }
            while end < block.insts.len()
                && end - start < REGION_LIMIT
                && supported(&block.insts[end].op, packs)
            {
                end += 1;
            }
            let region = &block.insts[start..end];
            for id in region.iter().flat_map(|i| &i.args).filter_map(value_id) {
                *local_uses.entry(id).or_insert(0usize) += 1;
            }
            let roots = region.iter().map(|i| i.results[0]).filter(|p| {
                uses.get(&p.id).copied().unwrap_or(0) > local_uses.get(&p.id).copied().unwrap_or(0)
            });
            if let Some((replacement, new_aliases, next_fresh)) = rewrite_region(
                &mut template,
                region,
                roots,
                &widths,
                &facts,
                fresh,
                profile.as_deref_mut(),
            )? {
                changes.push((start..end, replacement));
                aliases.extend(new_aliases);
                fresh = next_fresh;
            }
            local_uses.clear();
        }
        if !changes.is_empty() {
            edits.push((block_id, changes));
        }
    }

    // Apply plans only after successful extraction of all regions. Unchanged
    // blocks retain their storage; no edits to an earlier block survive an error.
    for (block, changes) in edits {
        let insts = &mut f.blocks[block].insts;
        let size = insts.len()
            - changes
                .iter()
                .map(|(r, v)| r.len() - v.len())
                .sum::<usize>();
        let mut old = mem::replace(insts, Vec::with_capacity(size)).into_iter();
        let mut at = 0;
        for (range, replacement) in changes {
            insts.extend(old.by_ref().take(range.start - at));
            let _ = old.nth(range.len() - 1);
            insts.extend(replacement);
            at = range.end;
        }
        insts.extend(old);
    }

    // Resolve only after all regions have been visited: a dominating definition can
    // reside in a block with a greater index than that of its use.
    if !aliases.is_empty() {
        for block in &mut f.blocks {
            let mut replace = |o: &mut Operand| replace_operand(o, &mut aliases);
            for inst in &mut block.insts {
                inst.args.iter_mut().for_each(&mut replace);
            }
            block.term.visit_operands_mut(&mut replace);
        }
    }
    Ok(template.stops)
}

fn value_id(operand: &Operand) -> Option<ValueId> {
    match operand {
        Operand::Value(id) => Some(*id),
        Operand::Imm(_) => None,
    }
}

fn replace_operand(operand: &mut Operand, aliases: &mut HashMap<ValueId, Operand>) {
    let Operand::Value(id) = operand else { return };
    if !aliases.contains_key(id) {
        return;
    }
    let mut tail = *id;
    while let Some(Operand::Value(next)) = aliases.get(&tail) {
        tail = *next;
    }
    // Shorten chains without copying a wide immediate into each intermediate alias.
    let mut node = *id;
    while let Some(Operand::Value(next)) = aliases.get_mut(&node) {
        if *next == tail {
            break;
        }
        node = mem::replace(next, tail);
    }
    *operand = aliases.get(&tail).cloned().unwrap_or(Operand::Value(tail));
}

macro_rules! binary_heads {
    ($($op:ident => $head:literal),+ $(,)?) => {
        fn binary_head(op: Binary) -> Option<&'static str> {
            match op {
                $(Binary::$op => Some($head),)+
                Binary::UDiv | Binary::URem | Binary::SRem => None,
            }
        }

        fn head_binary(head: &str) -> Option<Binary> {
            match head {
                $($head => Some(Binary::$op),)+
                _ => None,
            }
        }
    };
}

binary_heads! {
    Add => "Add", Sub => "Sub", Mul => "Mul", SDiv => "Sdiv", And => "And", Or => "Or", Xor => "Xor",
    Shl => "Shl", LShr => "Lshr", AShr => "Ashr", Rol => "Rotl", Ror => "Rotr",
    Eq => "Eq", Ne => "Ne", ULt => "Ult", ULe => "Ule", SLt => "Slt", SLe => "Sle",
}

fn supported(op: &Op, packs: RulePacks) -> bool {
    match op {
        Op::Binary(Binary::SDiv) => packs.includes_idioms(),
        Op::Concat => packs.includes_x86(),
        Op::Binary(b) => binary_head(*b).is_some(),
        Op::Const(_)
        | Op::Unary(Unary::Not | Unary::Neg)
        | Op::Select
        | Op::Extract { .. }
        | Op::ZExt(_)
        | Op::SExt(_)
        | Op::Trunc(_) => true,
        Op::Unary(Unary::Clz | Unary::Ctz | Unary::Popcnt)
        | Op::Adc
        | Op::Sbb
        | Op::LaneMap { .. }
        | Op::ByteSelect
        | Op::Fp(_)
        | Op::ReadReg(..)
        | Op::WriteReg(..)
        | Op::ReadMem(_)
        | Op::WriteMem(_)
        | Op::ReadInput(..)
        | Op::Havoc(_) | Op::Observe(_)
        | Op::Trap(_)
        | Op::Barrier(_)
        | Op::DeviceRead(..)
        | Op::DeviceWrite(..) => false,
    }
}

fn operand_width(o: &Operand, widths: &Widths) -> Width {
    match o {
        Operand::Value(id) => widths[id],
        Operand::Imm(bits) => bits.width(),
    }
}

fn low_mask(bits: u16) -> u64 {
    u64::MAX >> (64 - bits)
}

struct Facts<'a> {
    values: &'a HashMap<ValueId, KnownBits>,
    constants: HashMap<ValueId, &'a Bits>,
}

impl Facts<'_> {
    fn operand(&self, operand: &Operand, mask: u64) -> KnownBits {
        let constant = match operand {
            Operand::Imm(bits) => Some(bits),
            Operand::Value(id) => self.constants.get(id).copied(),
        };
        if let Some(bits) = constant {
            return literal_mask(bits, mask);
        }
        value_id(operand)
            .and_then(|id| self.values.get(&id).copied())
            .unwrap_or_default()
    }

    fn seed_value(
        &self,
        state: &mut FullState<'_, '_>,
        id: ValueId,
        width: Width,
        value: Value,
    ) -> Result<(), Error> {
        if self.values.is_empty() || width.bits() > 64 {
            return Ok(());
        }
        let bits = if let Some(constant) = self.constants.get(&id) {
            literal_mask(constant, low_mask(width.bits()))
        } else if let Some(&known) = self.values.get(&id) {
            known
        } else {
            return Ok(());
        };
        seed_known(state, width, value, bits)
    }

    fn seed_literal(
        &self,
        state: &mut FullState<'_, '_>,
        bits: &Bits,
        value: Value,
    ) -> Result<(), Error> {
        if !self.values.is_empty() && bits.width().bits() <= 64 {
            seed_known(
                state,
                bits.width(),
                value,
                literal_mask(bits, low_mask(bits.width().bits())),
            )?;
        }
        Ok(())
    }

    fn seed_mask(
        &self,
        state: &mut FullState<'_, '_>,
        op: Binary,
        width: u16,
        (a, ea): (&Operand, Value),
        (b, eb): (&Operand, Value),
    ) -> Result<(), Error> {
        // Seed only pairs that can be consumed; the Cartesian product of region
        // values could exhaust the tuple budget before the first rewrite round.
        let is_and = match op {
            Binary::And => true,
            Binary::Or => false,
            Binary::Add
            | Binary::Sub
            | Binary::Mul
            | Binary::UDiv
            | Binary::SDiv
            | Binary::URem
            | Binary::SRem
            | Binary::Xor
            | Binary::Shl
            | Binary::LShr
            | Binary::AShr
            | Binary::Rol
            | Binary::Ror
            | Binary::Eq
            | Binary::Ne
            | Binary::ULt
            | Binary::ULe
            | Binary::SLt
            | Binary::SLe => return Ok(()),
        };
        let mask = low_mask(width);
        let a = self.operand(a, mask);
        let b = self.operand(b, mask);
        let w = i64::from(width);
        if is_and {
            if a.zero | b.one == mask {
                state.add("FactAndIdentity", (w, ea, eb))?;
            }
            if b.zero | a.one == mask {
                state.add("FactAndIdentity", (w, eb, ea))?;
            }
            if a.zero | b.zero == mask {
                state.add("FactDisjoint", (w, ea, eb))?;
            }
        } else {
            if a.one | b.zero == mask {
                state.add("FactOrIdentity", (w, ea, eb))?;
            }
            if b.one | a.zero == mask {
                state.add("FactOrIdentity", (w, eb, ea))?;
            }
        }
        Ok(())
    }

    fn seed_extension(
        &self,
        state: &mut FullState<'_, '_>,
        signed: bool,
        width: u16,
        narrow: u16,
        (operand, value): (&Operand, Value),
    ) -> Result<(), Error> {
        let mask = low_mask(width);
        let bits = self.operand(operand, mask);
        let high = mask ^ low_mask(narrow);
        let key = (i64::from(width), i64::from(narrow), value);
        if signed {
            // The retained sign bit must agree with every discarded bit.
            let sign_and_high = high | (1 << (narrow - 1));
            if bits.zero & sign_and_high == sign_and_high
                || bits.one & sign_and_high == sign_and_high
            {
                state.add("FactSignExt", key)?;
            }
        } else if bits.zero & high == high {
            state.add("FactZeroExt", key)?;
        }
        Ok(())
    }
}

fn literal_mask(bits: &Bits, mask: u64) -> KnownBits {
    let one = bits.low_u64();
    KnownBits {
        zero: mask ^ one,
        one,
    }
}

fn seed_known(
    state: &mut FullState<'_, '_>,
    width: Width,
    value: Value,
    bits: KnownBits,
) -> Result<(), Error> {
    if bits.zero | bits.one != 0 {
        let w = i64::from(width.bits());
        // The egglog integers are carriers for the patterns, not signed quantities.
        state.add("KnownBits", (w, value, bits.zero as i64, bits.one as i64))?;
        if bits.zero == low_mask(width.bits()) {
            state.add("FactWidthMask", (w, bits.zero as i64))?;
        }
    }
    Ok(())
}

#[derive(Default)]
struct Constants<'a> {
    ids: HashMap<&'a Bits, i64>,
    literals: Vec<&'a Bits>,
}

impl<'a> Constants<'a> {
    fn insert(&mut self, state: &mut FullState<'_, '_>, bits: &'a Bits) -> Result<Value, Error> {
        let w = i64::from(bits.width().bits());
        let lo = bits.low_u64();
        let wide = bits.as_biguint();
        if w > 1
            && wide.map_or_else(
                || lo == u64::MAX >> (64 - w),
                |v| v.bits() == w as u64 && v.count_ones() == w as u64,
            )
        {
            return state.add("Ones", w);
        }
        if let Ok(k) = u16::try_from(lo)
            && wide.is_none_or(|v| v.bits() <= 16)
        {
            return state.add("K", (w, i64::from(k)));
        }
        // Negative leaf IDs denote interned full-width bit patterns; nonnegative IDs
        // refer to boundary SSA values. Only the host inspects opaque immediates.
        let token = *self.ids.entry(bits).or_insert_with(|| {
            self.literals.push(bits);
            -(self.literals.len() as i64)
        });
        state.add("Leaf", (w, token))
    }
}

struct Inputs<'a> {
    widths: &'a Widths,
    facts: &'a Facts<'a>,
    values: HashMap<ValueId, Value>,
    constants: Constants<'a>,
    lows: HashMap<ValueId, (&'a Operand, Value)>,
}

impl<'a> Inputs<'a> {
    fn arg(&mut self, state: &mut FullState<'_, '_>, operand: &'a Operand) -> Result<Value, Error> {
        match operand {
            Operand::Imm(bits) => {
                let value = self.constants.insert(state, bits)?;
                self.facts.seed_literal(state, bits, value)?;
                Ok(value)
            }
            Operand::Value(id) => {
                if let Some(value) = self.values.get(id) {
                    return Ok(*value);
                }
                let value =
                    state.add("Leaf", (i64::from(self.widths[id].bits()), i64::from(id.0)))?;
                self.facts.seed_value(state, *id, self.widths[id], value)?;
                self.values.insert(*id, value);
                Ok(value)
            }
        }
    }

    fn insert(&mut self, state: &mut FullState<'_, '_>, inst: &'a Inst) -> Result<(), Error> {
        let out = inst.results[0];
        let w = i64::from(out.width.bits());
        let value = match (&inst.op, inst.args.as_slice()) {
            (Op::Const(bits), []) => self.constants.insert(state, bits)?,
            (Op::Unary(Unary::Not), [a]) => {
                let a = self.arg(state, a)?;
                state.add("Not", (w, a))?
            }
            (Op::Unary(Unary::Neg), [a]) => {
                let a = self.arg(state, a)?;
                state.add("Neg", (w, a))?
            }
            (Op::Binary(op), [a, b]) => {
                let width = operand_width(a, self.widths).bits();
                let ea = self.arg(state, a)?;
                let eb = self.arg(state, b)?;
                if !self.facts.values.is_empty() && width <= 64 {
                    self.facts.seed_mask(state, *op, width, (a, ea), (b, eb))?;
                }
                state.add(
                    binary_head(*op).expect("supported binary operation"),
                    (i64::from(width), ea, eb),
                )?
            }
            (Op::Concat, [a, b]) => {
                let hi = i64::from(operand_width(a, self.widths).bits());
                let lo = i64::from(operand_width(b, self.widths).bits());
                let a = self.arg(state, a)?;
                let b = self.arg(state, b)?;
                state.add("Concat", (w, hi, lo, a, b))?
            }
            (Op::Select, [cond, a, b]) => {
                let cond = self.arg(state, cond)?;
                let a = self.arg(state, a)?;
                let b = self.arg(state, b)?;
                state.add("Select", (w, cond, a, b))?
            }
            (Op::Extract { lo: 0, .. } | Op::Trunc(_), [a]) => {
                let input = i64::from(operand_width(a, self.widths).bits());
                let ea = self.arg(state, a)?;
                if !self.facts.values.is_empty() && input <= 64 && w < input {
                    self.lows.insert(out.id, (a, ea));
                }
                state.add("Low", (w, input, ea))?
            }
            (Op::Extract { lo, .. }, [a]) => {
                let input = i64::from(operand_width(a, self.widths).bits());
                let ea = self.arg(state, a)?;
                if w == 1 && i64::from(*lo) + 1 == input {
                    state.add("Sign", (input, ea))?
                } else {
                    state.add("Slice", (w, input, i64::from(*lo), ea))?
                }
            }
            (Op::ZExt(_), [a]) => self.extension(state, out.width, a, false)?,
            (Op::SExt(_), [a]) => self.extension(state, out.width, a, true)?,
            // Input must be verified SSA, and the region contains only supported ops.
            _ => unreachable!("invalid saturation input: {inst:?}"),
        };
        self.facts.seed_value(state, out.id, out.width, value)?;
        self.values.insert(out.id, value);
        Ok(())
    }

    fn extension(
        &mut self,
        state: &mut FullState<'_, '_>,
        out: Width,
        a: &'a Operand,
        signed: bool,
    ) -> Result<Value, Error> {
        let w = out.bits();
        let input = operand_width(a, self.widths).bits();
        if let Some(low) = value_id(a).and_then(|id| self.lows.get(&id).copied())
            && operand_width(low.0, self.widths) == out
        {
            self.facts.seed_extension(state, signed, w, input, low)?;
        }
        let a = self.arg(state, a)?;
        let head = if signed { "Sext" } else { "Zext" };
        state.add(head, (i64::from(w), i64::from(input), a))
    }
}

type RegionRewrite = (Vec<Inst>, Vec<(ValueId, Operand)>, u64);

struct Template {
    packs: RulePacks,
    graph: Option<EGraph>,
    stops: SaturationStops,
}

enum SaturationStop {
    Tuples,
    Iterations,
}

fn run_rounds(
    graph: &mut EGraph,
    max_iterations: usize,
    max_tuples: usize,
) -> Result<Option<SaturationStop>, String> {
    for _ in 0..max_iterations {
        if graph.num_tuples() >= max_tuples {
            return Ok(Some(SaturationStop::Tuples));
        }
        let output = run_ruleset(graph, "").map_err(egg_error)?;
        if !output
            .iter()
            .any(|o| matches!(o, CommandOutput::RunSchedule(report) if report.updated))
        {
            return Ok(None);
        }
    }
    Ok(Some(if graph.num_tuples() >= max_tuples {
        SaturationStop::Tuples
    } else {
        SaturationStop::Iterations
    }))
}

fn rewrite_region(
    template: &mut Template,
    region: &[Inst],
    roots: impl Iterator<Item = Binding>,
    widths: &Widths,
    facts: &Facts<'_>,
    fresh: u64,
    profile: Option<&mut Profile>,
) -> Result<Option<RegionRewrite>, String> {
    let roots: Vec<_> = roots.collect();
    if roots.is_empty() {
        return Ok(Some((Vec::new(), Vec::new(), fresh)));
    }
    let graph_template = match &mut template.graph {
        Some(template) => template,
        None => {
            let mut graph = EGraph::default().with_num_threads(1);
            graph
                .parse_and_run_program(Some("rewrites.egg".into()), template.packs.source())
                .map_err(egg_error)?;
            template.graph.insert(graph)
        }
    };
    let mut graph = graph_template.clone();
    let mut inputs = Inputs {
        widths,
        facts,
        values: HashMap::new(),
        constants: Constants::default(),
        lows: HashMap::new(),
    };
    graph
        .update(|mut state| {
            for inst in region {
                inputs.insert(&mut state, inst)?;
            }
            for root in &roots {
                // The mapping is rebuilt on merges, so lookup returns canonical eclasses.
                state.set("Root", i64::from(root.id.0), inputs.values[&root.id])?;
            }
            Ok(())
        })
        .map_err(egg_error)?;

    match run_rounds(&mut graph, ITERATION_LIMIT, TUPLE_LIMIT)? {
        Some(SaturationStop::Tuples) => template.stops.tuple_limited_regions += 1,
        Some(SaturationStop::Iterations) => template.stops.iteration_limited_regions += 1,
        None => {}
    }
    if let Some(profile) = profile {
        // Each region clones the untouched template; its accumulated report
        // contains every executed round, including the final unchanged one.
        profile.record(&graph)?;
    }

    let sort = graph
        .get_sort_by_name("E")
        .ok_or("missing egglog expression sort")?;
    let extractor = Extractor::compute_costs_from_rootsorts(
        Some(vec![sort.clone()]),
        &graph,
        TreeAdditiveCostModel::default(),
    );
    let values = graph
        .update(|state| {
            roots
                .iter()
                .map(|root| state.lookup("Root", i64::from(root.id.0)))
                .collect::<Result<Vec<_>, _>>()
        })
        .map_err(egg_error)?;
    let mut dag = TermDag::default();
    let terms = values
        .into_iter()
        .map(|v| {
            extractor
                .extract_best(&graph, &mut dag, v.ok_or("missing egglog root")?)
                .map(|(_, term)| term)
                .ok_or("no egglog extraction for SSA root")
        })
        .collect::<Result<Vec<_>, _>>()?;

    let mut output = Output {
        dag: &dag,
        widths,
        constants: &inputs.constants.literals,
        values: vec![None; dag.size()],
        insts: Vec::new(),
        fresh,
    };
    let mut aliases = Vec::with_capacity(roots.len());
    for (root, term) in roots.into_iter().zip(terms) {
        aliases.push((root.id, output.arg(term, root.width)?));
    }
    // Egglog minimizes tree cost. Check distinct emitted SSA instructions too;
    // break ties by operand count so that a unary operation can replace a
    // binary constant idiom, but a commutation alone does not churn IDs.
    let cost = |insts: &[Inst]| {
        (
            insts.len(),
            insts.iter().map(|i| i.args.len()).sum::<usize>(),
        )
    };
    Ok((cost(&output.insts) < cost(region)).then_some((output.insts, aliases, output.fresh)))
}

fn egg_error(error: Error) -> String {
    format!("egglog saturation: {error}")
}

struct Output<'a> {
    dag: &'a TermDag,
    widths: &'a Widths,
    constants: &'a [&'a Bits],
    values: Vec<Option<(Width, Operand)>>,
    insts: Vec<Inst>,
    fresh: u64,
}

impl Output<'_> {
    fn arg(&mut self, term: TermId, expected: Width) -> Result<Operand, String> {
        if self.values[term].is_none() {
            self.values[term] = Some(self.decode(term)?);
        }
        let (width, operand) = self.values[term].as_ref().expect("decoded term");
        if *width != expected {
            return Err(format!(
                "egglog produced {width} term in {expected} position"
            ));
        }
        Ok(operand.clone())
    }

    fn int(&self, term: TermId) -> Result<i64, String> {
        if let Term::Lit(Literal::Int(i)) = self.dag.get(term) {
            Ok(*i)
        } else {
            Err("expected integer index in egglog extraction".into())
        }
    }

    fn width(&self, term: TermId) -> Result<Width, String> {
        u16::try_from(self.int(term)?)
            .ok()
            .and_then(Width::new)
            .ok_or_else(|| "invalid width in egglog extraction".into())
    }

    fn decode(&mut self, term: TermId) -> Result<(Width, Operand), String> {
        let Term::App(head, fields) = self.dag.get(term) else {
            return Err("expected a constructor in egglog extraction".into());
        };
        match (head.as_str(), fields.as_slice()) {
            ("Leaf", [w, token]) => {
                let w = self.width(*w)?;
                let token = self.int(*token)?;
                let operand = if token < 0 {
                    let bits = self
                        .constants
                        .get((-1 - token) as usize)
                        .filter(|bits| bits.width() == w)
                        .ok_or("invalid egglog constant leaf")?;
                    Operand::Imm((*bits).clone())
                } else {
                    let id = ValueId(u32::try_from(token).map_err(|_| "invalid egglog SSA leaf")?);
                    if self.widths.get(&id) != Some(&w) {
                        return Err("egglog SSA leaf width mismatch".into());
                    }
                    Operand::Value(id)
                };
                Ok((w, operand))
            }
            ("K", [w, k]) => {
                let w = self.width(*w)?;
                let k = u16::try_from(self.int(*k)?).map_err(|_| "invalid egglog small literal")?;
                if w.bits() < 16 && k >> w.bits() != 0 {
                    return Err("egglog small literal does not fit its width".into());
                }
                Ok((w, Operand::Imm(Bits::from_u64(w, k.into()))))
            }
            (op @ ("KAdd" | "KAnd" | "KOr" | "KShl"), [w, c, k]) => {
                let w = self.width(*w)?;
                let small = |term| u16::try_from(self.int(term)?)
                    .map(u64::from).map_err(|_| "invalid literal operand".to_string());
                let (c, k) = (small(*c)?, small(*k)?);
                let bits = match op {
                    "KAdd" => Bits::from_u64(w, c + k),
                    "KAnd" => Bits::from_u64(w, c & k),
                    "KOr" => Bits::from_u64(w, c | k),
                    _ if k >= u64::from(w.bits()) => Bits::from_u64(w, 0),
                    _ if k <= 48 || w.bits() <= 64 => Bits::from_u64(w, c << k),
                    _ => {
                        let mut wide = c.into();
                        wide <<= k;
                        Bits::from_biguint(w, wide)
                    }
                };
                Ok((w, Operand::Imm(bits)))
            }
            ("Concat", [w, hi, lo, a, b]) => {
                let (w, hi, lo) = (self.width(*w)?, self.width(*hi)?, self.width(*lo)?);
                if hi.bits().checked_add(lo.bits()) != Some(w.bits()) {
                    return Err("invalid concatenation widths in egglog extraction".into());
                }
                let args = vec![self.arg(*a, hi)?, self.arg(*b, lo)?];
                self.emit(w, Op::Concat, args)
            }
            ("Ones", [w]) => {
                let w = self.width(*w)?;
                Ok((w, Operand::Imm(Bits::low_ones(w, w.bits()))))
            }
            ("OnesLshr", [w, k]) => {
                let w = self.width(*w)?;
                let shift = u16::try_from(self.int(*k)?).map_err(|_| "invalid literal shift")?;
                let bits = Bits::low_ones(w, w.bits().saturating_sub(shift));
                Ok((w, Operand::Imm(bits)))
            }
            ("Pow2", [w, k]) => {
                let w = self.width(*w)?;
                let k = u16::try_from(self.int(*k)?).map_err(|_| "invalid power-of-two index")?;
                let bits = Bits::one_hot(w, k).ok_or("power of two does not fit its width")?;
                Ok((w, Operand::Imm(bits)))
            }
            ("Not" | "Neg" | "Sign", [w, a]) => {
                let w = self.width(*w)?;
                let a = self.arg(*a, w)?;
                let (op, out) = match head.as_str() {
                    "Not" => (Op::Unary(Unary::Not), w),
                    "Neg" => (Op::Unary(Unary::Neg), w),
                    _ => (
                        Op::Extract {
                            lo: w.bits() - 1,
                            width: Width::B1,
                        },
                        Width::B1,
                    ),
                };
                self.emit(out, op, vec![a])
            }
            ("Select", [w, c, a, b]) => {
                let w = self.width(*w)?;
                let args = vec![self.arg(*c, Width::B1)?, self.arg(*a, w)?, self.arg(*b, w)?];
                self.emit(w, Op::Select, args)
            }
            ("Zext" | "Sext" | "Low", [out, input, a]) => {
                let out = self.width(*out)?;
                let input = self.width(*input)?;
                let op = match head.as_str() {
                    "Zext" if out >= input => Op::ZExt(out),
                    "Sext" if out >= input => Op::SExt(out),
                    "Low" if out <= input => Op::Trunc(out),
                    _ => return Err("invalid egglog width conversion".into()),
                };
                let a = self.arg(*a, input)?;
                self.emit(out, op, vec![a])
            }
            ("Slice", [out, input, lo, a]) => {
                let out = self.width(*out)?;
                let input = self.width(*input)?;
                let lo =
                    u16::try_from(self.int(*lo)?).map_err(|_| "invalid egglog slice offset")?;
                if lo
                    .checked_add(out.bits())
                    .is_none_or(|end| end > input.bits())
                {
                    return Err("egglog slice exceeds input width".into());
                }
                let a = self.arg(*a, input)?;
                self.emit(out, Op::Extract { lo, width: out }, vec![a])
            }
            (head, [w, a, b]) if let Some(bin) = head_binary(head) => {
                let w = self.width(*w)?;
                let out = if bin.is_comparison() { Width::B1 } else { w };
                let args = vec![self.arg(*a, w)?, self.arg(*b, w)?];
                self.emit(out, Op::Binary(bin), args)
            }
            _ => Err(format!("unexpected egglog expression constructor {head}")),
        }
    }

    fn emit(
        &mut self,
        width: Width,
        op: Op,
        args: Vec<Operand>,
    ) -> Result<(Width, Operand), String> {
        loop {
            let id =
                ValueId(u32::try_from(self.fresh).map_err(|_| "SSA identifier space exhausted")?);
            self.fresh += 1;
            if !self.widths.contains_key(&id) {
                self.insts.push(Inst {
                    results: vec![Binding { id, width }],
                    op,
                    args,
                });
                return Ok((width, Operand::Value(id)));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rewrite_rounds_distinguish_fixed_point_tuple_cap_and_iteration_cap() -> Result<(), String> {
        let mut graph = EGraph::default().with_num_threads(1);
        assert!(run_rounds(&mut graph, 1, usize::MAX)?.is_none());
        assert!(matches!(run_rounds(&mut graph, 1, 0)?, Some(SaturationStop::Tuples)));
        assert!(matches!(run_rounds(&mut graph, 0, usize::MAX)?, Some(SaturationStop::Iterations)));
        Ok(())
    }
}
