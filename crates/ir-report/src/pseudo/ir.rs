//! Site-ordered presentation nodes, independent of the legacy CFG region formatter.

use super::{EffectRun, PseudoOptions, effects_diagnostic, facts, locally_unmodeled};
use crate::dossier::Input;
use ir_analysis::{
    AxisExtent, IndexArithmetic, StridedAxis, StridedLayout,
    effects::Effects,
    stride::{AddressArithmetic, IndexKind},
};
use ir_core::{
    ast::{BlockId, Function, Inst, Op, Operand, Term, ValueId},
    provenance::{Address, Site},
    text::display_inst,
};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, HashSet},
    fmt::{self, Write as _},
};

#[derive(Debug)]
pub enum EffectAvailability<'a> {
    Available(&'a Effects),
    NotNeeded,
    Unavailable(String),
}

/// Status of effect analysis, not a claim that the body has no effects.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EffectAvailabilityOwned {
    Available,
    NotNeeded,
    Unavailable(String),
}

impl From<EffectAvailability<'_>> for EffectAvailabilityOwned {
    fn from(availability: EffectAvailability<'_>) -> Self {
        match availability {
            EffectAvailability::Available(_) => Self::Available,
            EffectAvailability::NotNeeded => Self::NotNeeded,
            EffectAvailability::Unavailable(error) => Self::Unavailable(error),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Located<T> {
    pub site: Site,
    pub node: T,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ElisionReason {
    DeadPure,
    FoldedConstant,
    PromotedRegister,
    UnobservedFlag,
    Other(&'static str),
}

impl ElisionReason {
    fn kind(self) -> &'static str {
        match self {
            Self::DeadPure => "dead_pure",
            Self::FoldedConstant => "folded_constant",
            Self::PromotedRegister => "promoted_register",
            Self::UnobservedFlag => "unobserved_flag",
            Self::Other(_) => "other",
        }
    }

    fn to_json(self) -> Value {
        match self {
            Self::Other(detail) => json!({"kind": self.kind(), "detail": detail}),
            Self::DeadPure | Self::FoldedConstant | Self::PromotedRegister | Self::UnobservedFlag => {
                json!({"kind": self.kind()})
            }
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AddressView<B, I> {
    Direct(B),
    Strided(StridedLayout<B, I>),
}

impl<B: fmt::Display, I: fmt::Display> fmt::Display for AddressView<B, I> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Direct(base) => base.fmt(out),
            // Same formatter as format_honest(), without an intermediate String.
            Self::Strided(layout) => layout.fmt(out),
        }
    }
}

type MemoryAddress = AddressView<String, String>;

fn address_json(address: &MemoryAddress) -> Value {
    match address {
        AddressView::Direct(base) => json!({"kind": "direct", "base": base}),
        AddressView::Strided(layout) => json!({"kind": "strided", "layout": layout}),
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PseudoExpr {
    pub kind: PseudoExprKind,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PseudoExprKind {
    Atom(String),
    Address(AddressView<String, String>),
    Raw(String),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PseudoStmt {
    Assign { target: String, expr: Located<PseudoExpr> },
    MemoryRead { target: String, address: AddressView<String, String> },
    MemoryWrite { address: AddressView<String, String>, value: String },
    /// `args` lists explicit presentation arguments, not an inferred arity.
    Call { target: String, args: Vec<String> },
    Return { values: Vec<String> },
    Branch { cond: String },
    Elided { reason: ElisionReason },
    Raw(String),
}

impl fmt::Display for PseudoStmt {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Assign { target, expr } => {
                write!(out, "{target} = ")?;
                match &expr.node.kind {
                    PseudoExprKind::Atom(text) | PseudoExprKind::Raw(text) => out.write_str(text)?,
                    PseudoExprKind::Address(address) => address.fmt(out)?,
                }
                out.write_str(";")
            }
            Self::MemoryRead { target, address } => write!(out, "{target} = load({address});"),
            Self::MemoryWrite { address, value } => write!(out, "store({address}, {value});"),
            Self::Call { target, args } => {
                write!(out, "call {target}")?;
                if !args.is_empty() {
                    out.write_str("(")?;
                    fmt_list(out, args)?;
                    out.write_str(")")?;
                }
                out.write_str(";")
            }
            Self::Return { values } => {
                out.write_str("return")?;
                if !values.is_empty() {
                    out.write_str(" ")?;
                    fmt_list(out, values)?;
                }
                out.write_str(";")
            }
            Self::Branch { cond } => write!(out, "branch ({cond});"),
            Self::Elided { reason } => match reason {
                ElisionReason::Other(detail) => write!(out, "// elided: {}", super::render::note_text(detail)),
                ElisionReason::DeadPure | ElisionReason::FoldedConstant | ElisionReason::PromotedRegister
                | ElisionReason::UnobservedFlag => write!(out, "// elided: {}", reason.kind()),
            },
            Self::Raw(text) => write!(out, "{text};"),
        }
    }
}

fn fmt_list(out: &mut fmt::Formatter<'_>, items: &[String]) -> fmt::Result {
    if let Some((first, rest)) = items.split_first() {
        out.write_str(first)?;
        for item in rest { write!(out, ", {item}")?; }
    }
    Ok(())
}

impl PseudoStmt {
    fn to_json(&self) -> Value {
        match self {
            Self::Assign { target, expr } => {
                let node = match &expr.node.kind {
                    PseudoExprKind::Atom(text) => json!({"kind": "atom", "text": text}),
                    PseudoExprKind::Address(address) => json!({"kind": "address", "address": address_json(address)}),
                    PseudoExprKind::Raw(text) => json!({"kind": "raw", "text": text}),
                };
                json!({"kind": "assign", "target": target, "expr": {"site": expr.site, "node": node}})
            }
            Self::MemoryRead { target, address } => json!({"kind": "memory_read", "target": target, "address": address_json(address)}),
            Self::MemoryWrite { address, value } => json!({"kind": "memory_write", "address": address_json(address), "value": value}),
            Self::Call { target, args } => json!({"kind": "call", "target": target, "args": args}),
            Self::Return { values } => json!({"kind": "return", "values": values}),
            Self::Branch { cond } => json!({"kind": "branch", "cond": cond}),
            Self::Elided { reason } => json!({"kind": "elided", "reason": reason.to_json()}),
            Self::Raw(text) => json!({"kind": "raw", "text": text}),
        }
    }
}

/// A read-only view of the supplied L1 sites, not an executable CFG or a full
/// memory contract. Sites index the live body, including `elided` records for
/// operations omitted from display. Use the original L1 for exact transfers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PseudoFunction {
    pub entry: Address,
    pub effect_availability: EffectAvailabilityOwned,
    pub statements: Vec<Located<PseudoStmt>>,
    pub elided: Vec<Located<ElisionReason>>,
}

impl PseudoFunction {
    /// Format the site-ordered artifact, not the legacy regioned listing.
    pub fn format_text(&self) -> String {
        let mut out = String::new();
        if let EffectAvailabilityOwned::Unavailable(error) = &self.effect_availability {
            writeln!(out, "{}", effects_diagnostic(error)).expect("writing to String");
        }
        writeln!(out, "fn @{:#x} (ctx {}):", self.entry.pc, self.entry.context.0).expect("writing to String");
        for Located { site, node } in &self.statements {
            match site {
                Site::Inst(block, i) => write!(out, "  bb{}.{i}: ", block.0),
                Site::Term(block) => write!(out, "  bb{}.term: ", block.0),
            }.expect("writing to String");
            writeln!(out, "{node}").expect("writing to String");
        }
        out
    }

    pub fn to_json(&self) -> Value {
        let availability = match &self.effect_availability {
            EffectAvailabilityOwned::Available => json!({"kind": "available"}),
            EffectAvailabilityOwned::NotNeeded => json!({"kind": "not_needed"}),
            EffectAvailabilityOwned::Unavailable(error) => json!({"kind": "unavailable", "error": error}),
        };
        let statements: Vec<_> = self.statements.iter().map(|stmt| json!({"site": stmt.site, "node": stmt.node.to_json()})).collect();
        let elided: Vec<_> = self.elided.iter().map(|record| json!({"site": record.site, "node": record.node.to_json()})).collect();
        json!({"entry": self.entry, "effect_availability": availability, "statements": statements, "elided": elided})
    }
}

/// Build a deterministic presentation of one supplied L1 body. Strict mode
/// retains all instructions; otherwise only unused total-pure SSA producers
/// are omitted. No call-register assumptions are used for that sweep.
///
/// # Panics
/// Panics if `entry` does not identify a body in `input.functions`.
pub fn build_pseudo_function(input: &Input<'_>, entry: Address, opts: &PseudoOptions<'_>) -> PseudoFunction {
    let body = &input.functions[&entry];
    let effect_availability = EffectAvailabilityOwned::from(EffectRun::compute(input, opts.strict).at(entry));
    let strict = opts.strict || matches!(effect_availability, EffectAvailabilityOwned::Unavailable(_)) || locally_unmodeled(body);
    let values = facts::Values::new(body);
    let (mut indexed, address_inputs) = indexed_addresses(input, entry, body, &values);
    let live = (!strict).then(|| live_values(body, &values, address_inputs));
    let mut function = PseudoFunction { entry, effect_availability, statements: Vec::new(), elided: Vec::new() };
    for (n, block) in body.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        for (i, inst) in block.insts.iter().enumerate() {
            let site = Site::Inst(id, i);
            let node = if inst.op.is_total_pure() && live.as_ref().is_some_and(|live| {
                inst.results.iter().all(|result| !live.contains(&result.id))
            }) {
                let reason = ElisionReason::DeadPure;
                function.elided.push(Located { site, node: reason });
                PseudoStmt::Elided { reason }
            } else {
                instruction(input, site, inst, indexed.remove(&site))
            };
            function.statements.push(Located { site, node });
        }
        function.statements.push(Located { site: Site::Term(id), node: terminator(&block.term) });
    }
    function
}

fn live_values(body: &Function, values: &facts::Values<'_>, mut pending: Vec<ValueId>) -> HashSet<ValueId> {
    for block in &body.blocks {
        block.term.visit_operands(|arg| pending.extend(facts::value(arg)));
        pending.extend(block.insts.iter().filter(|inst| !inst.op.is_total_pure())
            .flat_map(|inst| &inst.args).filter_map(facts::value));
    }
    let mut live = HashSet::new();
    while let Some(id) = pending.pop() {
        if live.insert(id) && let Some(def) = values.def(&Operand::Value(id)) {
            pending.extend(def.inst.args.iter().filter_map(facts::value));
        }
    }
    live
}

fn indexed_addresses(
    input: &Input<'_>, entry: Address, body: &Function, values: &facts::Values<'_>,
) -> (BTreeMap<Site, MemoryAddress>, Vec<ValueId>) {
    let accesses = input.analysis.strided.range((entry, Site::Inst(BlockId(0), 0))..=(entry, Site::Term(BlockId(u32::MAX))));
    let mut bases: BTreeMap<_, _> = accesses.clone().filter(|(_, access)| access.constant_base.is_none())
        .map(|(_, access)| (access.base, None)).collect();
    if !bases.is_empty() {
        for (&(_, id), node) in input.analysis.values.range((entry, ValueId(0))..=(entry, ValueId(u32::MAX))) {
            if let Some(base) = bases.get_mut(node) { base.get_or_insert(id); }
        }
    }
    let mut roots = Vec::new();
    let mut addresses = BTreeMap::new();
    for (&(_, site), access) in accesses {
        let Site::Inst(block, i) = site else { continue };
        let inst = &body.blocks[block.0 as usize].insts[i];
        let (Op::ReadMem(attrs) | Op::WriteMem(attrs)) = inst.op else { continue };
        let base = if let Some(bits) = access.constant_base {
            format!("{bits:#x}")
        } else if let Some(id) = bases[&access.base] {
            roots.push(id);
            format!("%{}", id.0)
        } else {
            continue;
        };
        roots.push(access.index);
        let index = match access.index_kind {
            IndexKind::Value => format!("%{}", access.index.0),
            IndexKind::Iteration => format!("iteration(%{})", access.index.0),
        };
        let pointer_width = values.width(&inst.args[0]);
        let arithmetic = match access.arithmetic {
            AddressArithmetic::Native => IndexArithmetic::WrapMod(pointer_width),
            AddressArithmetic::SignExtended { word, outer_offset } => {
                IndexArithmetic::SignExtended { word, pointer_width, outer_offset }
            }
        };
        // A recurrence witness is not itself an ordinal or a bound on trip count.
        let extent = access.count_bound.filter(|&(min, max)| min <= max && access.index_kind == IndexKind::Value)
            .map(|(min, max)| AxisExtent::UnsignedRange { min, max });
        let axis = StridedAxis { index, stride_bytes: access.stride, arithmetic, extent };
        addresses.insert(site, AddressView::Strided(StridedLayout {
            base, base_offset_bytes: access.offset, axes: vec![axis], access_width_bytes: attrs.width.bits().div_ceil(8),
        }));
    }
    (addresses, roots)
}

fn instruction(input: &Input<'_>, site: Site, inst: &Inst, indexed: Option<MemoryAddress>) -> PseudoStmt {
    let assign = |target, kind| PseudoStmt::Assign { target, expr: Located { site, node: PseudoExpr { kind } } };
    let address = || indexed.unwrap_or_else(|| AddressView::Direct(inst.args[0].to_string()));
    match &inst.op {
        Op::ReadMem(_) => PseudoStmt::MemoryRead { target: inst.results[0].to_string(), address: address() },
        Op::WriteMem(_) => PseudoStmt::MemoryWrite { address: address(), value: inst.args[1].to_string() },
        Op::Const(bits) => assign(inst.results[0].to_string(), PseudoExprKind::Atom(format!("{bits}"))),
        Op::WriteReg(reg, width) => {
            let target = input.supplements.reg_names.and_then(|lookup| lookup(*reg))
                .map_or_else(|| format!("r#{}: {width}", reg.0), |name| format!("{name}: {width}"));
            assign(target, PseudoExprKind::Atom(inst.args[0].to_string()))
        }
        Op::Unary(op) => assign(inst.results[0].to_string(), PseudoExprKind::Raw(format!("{}({})", op.name(), inst.args[0]))),
        Op::Binary(op) => assign(inst.results[0].to_string(), PseudoExprKind::Raw(format!("{}({}, {})", op.name(), inst.args[0], inst.args[1]))),
        Op::Adc | Op::Sbb | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
        | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadReg(..) | Op::ReadInput(..) | Op::Havoc(_)
        | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => {
            PseudoStmt::Raw(display_inst(inst, input.supplements.reg_names).to_string())
        }
    }
}

fn terminator(term: &Term) -> PseudoStmt {
    match term {
        Term::Call { context, target, .. } => PseudoStmt::Call {
            target: format!("{target} in context {context}"), args: Vec::new(),
        },
        Term::Return(values) => PseudoStmt::Return { values: values.iter().map(ToString::to_string).collect() },
        Term::BranchIf { cond, .. } => PseudoStmt::Branch { cond: cond.to_string() },
        Term::Jump(_) | Term::IndirectJump { .. } | Term::TrapExit(_) => PseudoStmt::Raw(term.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dossier::{Image, ReadonlyContract, Supplements};
    use ir_analysis::{discover::{Discovery, Limits}, frame::FrameContract, view::IrView};
    use ir_core::{ast::{ContextId, Width}, memory::MemoryContract, text::parse};

    #[test]
    fn strided_address_keeps_byte_geometry_and_arithmetic() {
        let wrap = StridedAxis { index: "i", stride_bytes: -16, arithmetic: IndexArithmetic::WrapMod(Width::B64), extent: None };
        let sext = StridedAxis { index: "j", stride_bytes: 4, arithmetic: IndexArithmetic::SignExtended {
            word: Width::B32, pointer_width: Width::B64, outer_offset: -2,
        }, extent: None };
        for (axes, expected) in [
            (vec![wrap.clone()], "wrap:bv64(base + 8 + i*-16) (access 2B)"),
            (vec![sext.clone()], "wrap:bv64(sext:bv32(wrap:bv32(base + 8 + j*4)) - 2) (access 2B)"),
            (vec![wrap, sext], "base + 8 + i*-16[wrap:bv64] + j*4[sext:bv32->bv64 - 2] (access 2B)"),
        ] {
            let layout = StridedLayout { base: "base", base_offset_bytes: 8, axes, access_width_bytes: 2 };
            assert_eq!(layout.format_honest(), expected);
            assert_eq!(AddressView::Strided(layout).to_string(), expected);
        }
    }

    #[test]
    fn builder_preserves_original_sites_and_formats_deterministically() -> Result<(), Box<dyn std::error::Error>> {
        let entry = Address { pc: 0x1000, context: ContextId(0) };
        let body = parse("fn @table(%0: bv32) -> (bv16) {
          bb0:
            %1: bv32 = const 9
            %2: bv32 = mul %1, 3:bv32
            %3: bv32 = mul %0, 16:bv32
            %4: bv32 = add 0x2000:bv32, %3
            %5: bv16 = read_mem[bv16, le, align=1] %4
            ret %5
        }")?;
        let functions = BTreeMap::from([(entry, body)]);
        let provenance = BTreeMap::new();
        let frame = FrameContract::AbiPrivateLocals;
        let abi = &arch_gba::AAPCS;
        let analysis = ir_analysis::analyze_with_options(&functions, abi, 100_000, &provenance, frame)?;
        let discovery = Discovery::default();
        let input = Input {
            module: "fixture", isa: "gba", abi_name: abi.name, abi,
            image: Image { readonly_contract: ReadonlyContract::Supplied, placement: ir_index::ImagePlacement::Unmapped,
                origin: "fixture", digest: None, mappings: &[], readonly: &[] },
            discovery: &discovery, view: IrView::Canonical, functions: &functions, provenance: &provenance,
            analysis: &analysis, memory: MemoryContract::Normal, frame, limits: Limits::default(),
            supplements: Supplements::default(),
        };
        let opts = PseudoOptions::default();
        let function = build_pseudo_function(&input, entry, &opts);
        let block = BlockId(0);
        assert_eq!(function.effect_availability, EffectAvailabilityOwned::NotNeeded);
        assert_eq!(function.elided, [
            Located { site: Site::Inst(block, 0), node: ElisionReason::DeadPure },
            Located { site: Site::Inst(block, 1), node: ElisionReason::DeadPure },
        ]);
        assert!(matches!(&function.statements[2], Located {
            site, node: PseudoStmt::Assign { expr, .. },
        } if *site == Site::Inst(block, 2) && expr.site == *site));
        assert!(matches!(&function.statements[4], Located {
            site, node: PseudoStmt::MemoryRead { address: AddressView::Strided(layout), .. },
        } if *site == Site::Inst(block, 4) && layout.axes[0].stride_bytes == 16 && layout.access_width_bytes == 2));
        assert_eq!(function.statements[5], Located {
            site: Site::Term(block), node: PseudoStmt::Return { values: vec!["%5".to_owned()] },
        });

        let text = function.format_text();
        assert!(text.contains("bb0.4: %5: bv16 = load(wrap:bv32(0x2000 + %0*16) (access 2B));"), "{text}");
        let json = function.to_json();
        assert_eq!(json["elided"][0], json!({"site": {"Inst": [0, 0]}, "node": {"kind": "dead_pure"}}));
        assert_eq!(json["statements"][4]["node"]["address"]["layout"]["axes"][0]["stride_bytes"], 16);
        let rebuilt = build_pseudo_function(&input, entry, &opts);
        assert_eq!(rebuilt.format_text(), text);
        assert_eq!(rebuilt.to_json(), json);

        let strict = build_pseudo_function(&input, entry, &PseudoOptions { strict: true, ..opts });
        assert!(strict.elided.is_empty());
        assert!(strict.format_text().contains("bb0.0: %1: bv32 = 9;"));
        Ok(())
    }
}
