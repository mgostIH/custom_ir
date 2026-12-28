use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, Write},
};

use arch_common::Abi;
use ir_analysis::{
    AccessKind, Analysis, Direction, Node, Origin, Strength, StridedAccess, Tag, Witnesses,
    discover::{Diagnostic, DiagnosticKind},
    effects::{self, Effects, RegionBase},
    frame::{FrameContract, SlotKind, SlotLifetime},
    globals::{self, Accesses, Payload, Sites},
    layout::{FieldGroup, Layout, LayoutField, Region},
    slice::{MemoryPolicy, Seed, SliceGraph},
    stride::{AddressArithmetic, IndexKind},
    value::AbsVal,
    view::IrView,
};
use ir_core::{
    ast::{BlockId, ContextId, Function, Op, Operand, RegId, Term, ValueId},
    provenance::{Address, Provenance, Site},
};
use ir_report::dossier::Input;

use arch_common::MachineTarget;

const ITEMS: usize = 6;
const WITNESSES: usize = 3;
const ROWS: usize = 12;

// Keep the total even when the display is capped, and render only the displayed items.
pub(super) fn preview<T>(
    items: impl IntoIterator<Item = T>,
    limit: usize,
    fmt: impl Fn(T) -> String,
) -> String {
    let mut items = items.into_iter();
    let head: Vec<_> = items.by_ref().take(limit).map(fmt).collect();
    let omitted = items.count();
    if omitted != 0 {
        format!("{}, … (+{omitted})", head.join(", "))
    } else if head.is_empty() {
        "none".into()
    } else {
        head.join(", ")
    }
}

pub(super) fn rows<T, W: Write>(
    out: &mut W,
    items: impl IntoIterator<Item = T>,
    limit: usize,
    indent: &str,
    mut show: impl FnMut(&mut W, T) -> io::Result<()>,
) -> io::Result<()> {
    let mut items = items.into_iter();
    for item in items.by_ref().take(limit) {
        show(out, item)?;
    }
    let omitted = items.count();
    if omitted != 0 {
        writeln!(out, "{indent}… ({omitted} more rows)")?;
    }
    Ok(())
}

pub(super) fn pc(address: Address) -> String {
    format!("{:#x}/ctx{}", address.pc, address.context.0)
}

pub(super) fn ir_site(site: Site) -> String {
    match site {
        Site::Inst(block, idx) => format!("b{}:{idx}", block.0),
        Site::Term(block) => format!("b{}:term", block.0),
    }
}

pub(super) fn slice_site(block: ir_core::ast::BlockId, instruction: Option<usize>) -> String {
    instruction.map_or_else(
        || format!("bb{}:term", block.0),
        |i| format!("bb{}:{i}", block.0),
    )
}

fn off(offset: impl Into<i128>) -> String {
    let offset = offset.into();
    let sign = if offset < 0 { '-' } else { '+' };
    format!("{sign}{:#x}", offset.unsigned_abs())
}

pub(super) fn reg(target: MachineTarget, reg: RegId) -> String {
    target
        .bank()
        .name(reg)
        .map_or_else(|| format!("r{}", reg.0), str::to_owned)
}

pub(super) fn operand(arg: &Operand) -> String {
    match arg {
        Operand::Value(id) => format!("%{}", id.0),
        Operand::Imm(bits) => bits.to_string(),
    }
}

fn bounds(range: Option<(u64, u64)>) -> String {
    range.map_or_else(
        || "index bounds unknown".into(),
        |(lo, hi)| format!("index [{lo}..{hi}]"),
    )
}

fn index_name(kind: IndexKind, index: ValueId) -> String {
    match kind {
        IndexKind::Value => format!("%{}", index.0),
        IndexKind::Iteration => format!("iteration(%{})", index.0),
    }
}

fn diagnostic_kind(kind: &DiagnosticKind) -> (&'static str, Option<&str>) {
    match kind {
        DiagnosticKind::Unavailable => ("unavailable code", None),
        DiagnosticKind::DecodeFailed(msg) => ("decode failed", Some(msg)),
        DiagnosticKind::InvalidLift(msg) => ("invalid lift", Some(msg)),
        DiagnosticKind::UnsupportedInstruction => ("unsupported instruction", None),
        DiagnosticKind::MxcsrControlGuard => ("MXCSR-control guard", None),
        DiagnosticKind::InvalidTarget => ("invalid target", None),
        DiagnosticKind::FunctionLimit => ("function limit", None),
        DiagnosticKind::BlockLimit => ("block limit", None),
        DiagnosticKind::IndirectLimit => ("indirect target limit", None),
        DiagnosticKind::IndirectAnalysisLimit => ("indirect analysis limit", None),
        DiagnosticKind::ReadOnlyBytesUnavailable => ("read-only bytes unavailable", None),
        DiagnosticKind::ValueBudgetExceeded => ("value analysis budget exceeded", None),
        DiagnosticKind::ValueAnalysisFailed(msg) => ("value analysis failed", Some(msg)),
        DiagnosticKind::ResolverFailed(msg) => ("resolver failed", Some(msg)),
        DiagnosticKind::ResolverStopped(stop) => ("resolver stopped", Some(stop.reason())),
        DiagnosticKind::MachineReturn => ("machine return (ABI)", None),
        DiagnosticKind::ResidualIndirect => ("residual indirect transfer", None),
        DiagnosticKind::ObservedGuard => ("observed local target guarded", None),
        DiagnosticKind::ObservedExternalEntry => ("observed independent entry", None),
    }
}

pub(super) struct Module<'a> {
    pub names: &'a BTreeMap<Address, String>,
    pub functions: &'a dyn ir_analysis::body::BodyTable<Function>,
    pub provenance: &'a dyn ir_analysis::body::BodyTable<Provenance>,
    pub diagnostics: &'a [Diagnostic],
}

struct Report<'a> {
    module: Module<'a>,
    target: MachineTarget,
    analysis: &'a Analysis,
    layout: Layout<'a>,
}

impl Report<'_> {
    fn name(&self, func: Address) -> &str {
        self.module.names.get(&func).map_or("", String::as_str)
    }

    fn function_label(&self, func: Address) -> String {
        let name = self.name(func);
        if name.is_empty() {
            pc(func)
        } else {
            format!("{name}@{}", pc(func))
        }
    }

    fn at(&self, function: Address, site: Site) -> String {
        let Some(bundle) = self
            .module
            .provenance
            .get(&function)
            .and_then(|p| p.get(&site))
        else {
            return format!("{} (IR {})", self.function_label(function), ir_site(site));
        };
        let addresses: BTreeSet<_> = bundle.iter().map(|source| source.address).collect();
        if addresses.is_empty() {
            return format!("{} (IR {})", self.function_label(function), ir_site(site));
        }
        let pcs = preview(addresses, WITNESSES, pc);
        self.guest_in(function, &pcs)
    }

    fn guest_in(&self, function: Address, pcs: &str) -> String {
        let name = self.name(function);
        if name.is_empty() {
            format!("{pcs} in {}", pc(function))
        } else {
            format!("{name}: {pcs}")
        }
    }

    fn witness_labels<'a>(&self, witnesses: impl IntoIterator<Item = &'a Origin>) -> String {
        let sources: BTreeSet<_> = witnesses
            .into_iter()
            .map(|origin| {
                if let Some(image) = origin.image {
                    return format!(
                        "linked({image}):{} {:?}{}",
                        pc(origin.function),
                        origin.site,
                        origin
                            .address
                            .map_or_else(String::new, |at| format!(" @ {}", pc(at)))
                    );
                }
                origin.address.map_or_else(
                    || self.at(origin.function, origin.site),
                    |address| self.guest_in(origin.function, &pc(address)),
                )
            })
            .collect();
        preview(sources, WITNESSES, |source| source)
    }

    fn graph(&self, out: &mut impl Write) -> io::Result<()> {
        writeln!(
            out,
            "Call graph ({} functions; names and PCs are from this module):",
            self.module.functions.len()
        )?;
        for &function in self.module.functions.keys() {
            let mut calls = BTreeMap::<Option<Address>, Vec<BlockId>>::new();
            for (&(_, block), call) in self
                .analysis
                .calls
                .range((function, BlockId(0))..=(function, BlockId(u32::MAX)))
            {
                let target = call.target.or_else(|| {
                    let Term::Call {
                        context, target, ..
                    } = &self.module.functions[&function].blocks[block.0 as usize].term
                    else {
                        return None;
                    };
                    let values = self.analysis.ranges.get(&function)?;
                    let singleton = |arg| {
                        let (lo, hi) = values.operand(block, arg)?.unsigned()?;
                        (lo == hi).then_some(lo)
                    };
                    Some(Address {
                        context: ContextId(u32::try_from(singleton(context)?).ok()?),
                        pc: singleton(target)?,
                    })
                });
                calls.entry(target).or_default().push(block);
            }
            writeln!(out, "  {}", self.function_label(function))?;
            if calls.is_empty() {
                writeln!(out, "    no call sites")?;
            }
            rows(out, calls, ROWS, "    ", |out, (target, blocks)| {
                let label = match target {
                    Some(target) if self.module.functions.contains_key(&target) => {
                        self.function_label(target)
                    }
                    Some(target) => format!("{} [body unavailable]", self.function_label(target)),
                    None => "unresolved indirect call".into(),
                };
                writeln!(
                    out,
                    "    -> {label} ({} sites: {})",
                    blocks.len(),
                    preview(blocks, WITNESSES, |block| self
                        .at(function, Site::Term(block)))
                )
            })?;
        }
        writeln!(
            out,
            "Discovery diagnostics ({}):",
            self.module.diagnostics.len()
        )?;
        let mut diagnostics = BTreeMap::<_, Vec<_>>::new();
        for d in self.module.diagnostics {
            let (kind, detail) = diagnostic_kind(&d.kind);
            diagnostics.entry(kind).or_default().push((d, detail));
        }
        for (kind, sites) in diagnostics {
            writeln!(
                out,
                "  {kind} ({}): {}",
                sites.len(),
                preview(sites, ITEMS, |(d, detail)| {
                    let target = d.target.map_or_else(String::new, |target| {
                        format!(" -> {}", self.function_label(target))
                    });
                    let detail = detail.map_or_else(String::new, |detail| format!(": {detail}"));
                    format!(
                        "{} in {}{target}{detail}",
                        pc(d.source),
                        self.function_label(d.function)
                    )
                })
            )?;
        }
        Ok(())
    }

    fn signature(&self, out: &mut impl Write, function: Address) -> io::Result<()> {
        let sig = &self.analysis.signatures[&function];
        let registers = |regs: &BTreeMap<RegId, Node>| {
            preview(regs, ITEMS, |(&r, &node)| {
                format!("{}: {}", reg(self.target, r), self.layout.render_node(node))
            })
        };
        let args = |nodes: &[Node]| {
            preview(nodes.iter().copied().enumerate(), ITEMS, |(i, node)| {
                format!("#{i}: {}", self.layout.render_node(node))
            })
        };
        writeln!(
            out,
            "  Signature evidence: live-in [{}] -> possible result [{}]",
            registers(&sig.inputs),
            registers(&sig.outputs)
        )?;
        if !(sig.params.is_empty() && sig.returns.is_empty()) {
            writeln!(
                out,
                "    explicit IR params [{}] -> results [{}]",
                args(&sig.params),
                args(&sig.returns)
            )?;
        }
        Ok(())
    }

    fn frame(&self, out: &mut impl Write, function: Address) -> io::Result<()> {
        let frame = &self.analysis.frames[&function];
        let locals = self.layout.locals(function);
        let coarse = |slot: &&ir_analysis::frame::Slot| slot.lifetime == SlotLifetime::Escaping;
        let coarse_count = frame.slots.values().filter(coarse).count();
        writeln!(
            out,
            "  Stack (entry SP): {} scoped webs, {coarse_count} coarse slots",
            locals.len()
        )?;
        rows(out, locals, ROWS, "    ", |out, local| {
            let slot = local.slot;
            writeln!(
                out,
                "    SP{} {} web#{}: {}; R{} W{}; live {}",
                off(slot.offset),
                slot.width,
                slot.web_id,
                self.layout.render_node(local.node),
                slot.reads.len(),
                slot.writes.len(),
                preview(&slot.live_blocks, ITEMS, |b| format!("b{}", b.0))
            )
        })?;
        rows(
            out,
            frame.slots.values().filter(coarse),
            ITEMS,
            "    ",
            |out, slot| {
                let kind = match slot.kind {
                    SlotKind::Local => "local",
                    SlotKind::Incoming => "incoming",
                };
                writeln!(
                    out,
                    "    SP{} {} coarse {kind} (escape/overlap/opaque alias possible): R{} W{}",
                    off(slot.offset),
                    slot.width,
                    slot.reads.len(),
                    slot.writes.len()
                )
            },
        )
    }

    fn ranges(&self, out: &mut impl Write, function: Address) -> io::Result<()> {
        let facts = self
            .analysis
            .values
            .range((function, ValueId(0))..=(function, ValueId(u32::MAX)))
            .filter_map(|(&(_, id), node)| Some((id, *self.analysis.facts.get(node)?)));
        let mut ranges: Vec<_> = facts
            .filter(|(_, fact)| {
                fact.unsigned().is_some_and(|(lo, hi)| lo != hi)
                    && *fact != AbsVal::top(fact.width())
            })
            .collect();
        // Show distinct facts, not six SSA spellings of the same promoted flag.
        // The narrowest non-Boolean ranges usually describe indices or counts.
        ranges.sort_unstable_by_key(|&(id, fact)| {
            let span = fact.unsigned().map_or(u64::MAX, |(lo, hi)| hi - lo);
            let full = AbsVal::top(fact.width())
                .unsigned()
                .map_or(u64::MAX, |(_, hi)| hi);
            (
                span == full,
                span <= 1,
                span,
                fact.width(),
                fact.unsigned(),
                fact.signed(),
                fact.known_bits(),
                id,
            )
        });
        let total = ranges.len();
        ranges.dedup_by_key(|(_, fact)| *fact);
        writeln!(
            out,
            "  Value ranges ({total} nonconstant definitions; {} distinct facts): {}",
            ranges.len(),
            preview(ranges, 3, |(id, fact)| {
                let (lo, hi) = fact.unsigned().unwrap_or_default();
                let (slo, shi) = fact.signed().unwrap_or_default();
                let (zero, one) = fact.known_bits().unwrap_or_default();
                format!(
                    "%{} {} u[{lo}..{hi}] s[{slo}..{shi}] bits(z={zero:#x},o={one:#x})",
                    id.0,
                    fact.width()
                )
            })
        )?;
        let ivs = self
            .analysis
            .inductions
            .get(&function)
            .map_or(&[][..], Vec::as_slice);
        writeln!(
            out,
            "    Inductions ({}; k counts backedges; arithmetic wraps): {}",
            ivs.len(),
            preview(ivs, ITEMS, |iv| {
                format!(
                    "b{} %{} = {}{} {:+}*k",
                    iv.header.0,
                    iv.variable.0,
                    operand(&iv.initial),
                    off(iv.offset),
                    iv.step
                )
            })
        )?;
        let regions = self.layout.regions();
        let start = regions.partition_point(|region| region.key.function < function);
        let end = regions.partition_point(|region| region.key.function <= function);
        writeln!(
            out,
            "    Strided arrays ({} observed regions; index bounds are not lengths):",
            end - start
        )?;
        rows(out, &regions[start..end], ITEMS, "      ", |out, region| {
            self.region(out, region)
        })
    }

    fn region(&self, out: &mut impl Write, region: &Region) -> io::Result<()> {
        let key = region.key;
        let base = key.constant_base.map_or_else(
            || format!("n{} ({})", key.base.0, self.layout.render_node(key.base)),
            |base| format!("{base:#x}"),
        );
        writeln!(
            out,
            "      {base} {:+}*{} ({} accesses): {}",
            key.stride,
            index_name(key.index_kind, key.index),
            region.accesses.len(),
            preview(&region.accesses, ITEMS, |a| {
                let mode = match a.field.access {
                    AccessKind::Load => "R",
                    AccessKind::Store => "W",
                };
                let symbolic = a
                    .symbolic_bound
                    .map_or_else(String::new, |b| format!(", {b}"));
                format!(
                    "{mode} {} {} ({}) {}{symbolic} at {}",
                    off(a.field.offset),
                    a.field.width,
                    self.layout.render_node(a.payload),
                    bounds(a.index_bound),
                    self.at(key.function, a.site)
                )
            })
        )
    }

    fn shape_field(
        &self,
        out: &mut impl Write,
        indent: &str,
        field: &LayoutField,
    ) -> io::Result<()> {
        let access = |nodes: &BTreeMap<Node, Witnesses>| {
            if nodes.is_empty() {
                return None;
            }
            let payloads: BTreeSet<_> = nodes
                .keys()
                .map(|&node| self.layout.render_node(node))
                .collect();
            let witnesses = self.witness_labels(nodes.values().flat_map(Witnesses::iter));
            Some(format!(
                "{} at {witnesses}",
                preview(payloads, ITEMS, |text| text)
            ))
        };
        let loc = format!("{indent}{} {}", off(field.offset), field.width);
        match (access(&field.reads), access(&field.writes)) {
            (Some(read), Some(write)) => writeln!(out, "{loc} R/W: read {read}; write {write}")?,
            (Some(read), None) => writeln!(out, "{loc} R: {read}")?,
            (None, Some(write)) => writeln!(out, "{loc} W: {write}")?,
            (None, None) => {}
        }
        let mut claims = BTreeMap::<_, BTreeSet<_>>::new();
        for &node in field.reads.keys().chain(field.writes.keys()) {
            if let Some(scalar) = self.layout.scalar(node) {
                for (&claim, witnesses) in scalar.evidence {
                    if claim.strength == Strength::Strong && claim.tag != Tag::Integer {
                        claims.entry(claim).or_default().extend(witnesses.iter());
                    }
                }
            }
        }
        if !claims.is_empty() {
            writeln!(
                out,
                "{indent}  payload evidence: {}",
                preview(claims, 2, |(claim, witnesses)| {
                    let direction = match claim.direction {
                        Direction::Requires => "requires",
                        Direction::Produces => "produces",
                    };
                    format!(
                        "{direction} {:?} at {}",
                        claim.tag,
                        self.witness_labels(witnesses)
                    )
                })
            )?;
        }
        Ok(())
    }

    fn shapes(&self, out: &mut impl Write) -> io::Result<()> {
        let shapes = self.layout.shapes();
        writeln!(
            out,
            "Consolidated layouts ({} shapes; field witnesses are bounded evidence, not declarations):",
            shapes.len()
        )?;
        // Prefer richer shapes over the many one-field views of derived addresses.
        let mut shapes: Vec<_> = shapes.iter().collect();
        shapes.sort_unstable_by_key(|shape| {
            (
                std::cmp::Reverse(shape.fields.len() + shape.regions.len()),
                shape.id,
            )
        });
        rows(out, shapes, 2 * ROWS, "  ", |out, shape| {
            let regions = preview(&shape.regions, ITEMS, |&i| {
                let key = self.layout.regions()[i].key;
                format!(
                    "{:+}*{} in {}",
                    key.stride,
                    index_name(key.index_kind, key.index),
                    self.function_label(key.function)
                )
            });
            writeln!(
                out,
                "  {}{} ({} field groups; strided: {regions})",
                shape.id,
                if shape.recursive { " (recursive)" } else { "" },
                shape.fields.len()
            )?;
            rows(out, &shape.fields, ROWS, "    ", |out, group| match group {
                FieldGroup::Field(field) => self.shape_field(out, "    ", field),
                FieldGroup::Overlap { bytes, fields } => {
                    writeln!(
                        out,
                        "    Overlap [{}..{})",
                        off(bytes.start),
                        off(bytes.end)
                    )?;
                    rows(out, fields, ITEMS, "      ", |out, field| {
                        self.shape_field(out, "      ", field)
                    })
                }
            })
        })
    }

    fn payload(&self, payload: &Payload) -> String {
        match payload {
            Payload::Node(node) => self.layout.render_node(*node),
            Payload::Immediate(bits) => bits.to_string(),
        }
    }

    fn strided_payload(&self, access: &StridedAccess) -> String {
        let index = index_name(access.index_kind, access.index);
        let base = access.constant_base.map_or_else(
            || format!("node#{}", access.base.0),
            |base| format!("{base:#x}"),
        );
        let inner = format!("{base}{:+}{:+}*{index}", access.offset, access.stride);
        let expression = match access.arithmetic {
            AddressArithmetic::Native => inner,
            AddressArithmetic::SignExtended { word, outer_offset } => {
                format!("sext({word}: {inner}){outer_offset:+}")
            }
        };
        format!(
            "{}; {expression}; {}",
            self.layout.render_node(access.payload),
            bounds(access.count_bound)
        )
    }

    fn global_access<P>(
        &self,
        out: &mut impl Write,
        field: &str,
        access: &Accesses<P>,
        payload: impl Fn(&P) -> String,
    ) -> io::Result<()> {
        for (mode, sites) in [("R", &access.reads), ("W", &access.writes)] {
            if !sites.is_empty() {
                writeln!(
                    out,
                    "    {field} {mode}{}: {}",
                    sites.len(),
                    self.global_sites(sites, &payload)
                )?;
            }
        }
        Ok(())
    }

    fn global_sites<P>(&self, sites: &Sites<P>, payload: impl Fn(&P) -> String) -> String {
        preview(sites, ITEMS, |(&(func, site), p)| {
            format!("{} at {}", payload(p), self.at(func, site))
        })
    }

    fn hardware_constants(&self, out: &mut impl Write) -> io::Result<()> {
        let sites =
            self.analysis
                .constant_accesses
                .iter()
                .filter_map(|(&(function, site), access)| {
                    let address = u32::try_from(access.address)
                        .ok()
                        .filter(|&address| super::dossier::hardware(address))?;
                    Some((
                        function,
                        site,
                        address,
                        access.field.access,
                        access.field.width.bits().div_ceil(8),
                    ))
                });
        writeln!(
            out,
            "Hardware constants in reported IR (static effective addresses, not inferred from bus samples): {}",
            sites.clone().count()
        )?;
        rows(
            out,
            sites,
            ROWS,
            "  ",
            |out, (function, site, address, kind, bytes)| {
                let mode = if kind == AccessKind::Store { "W" } else { "R" };
                let label = arch_gba::hardware::Label(address, bytes);
                writeln!(
                    out,
                    "  {mode}{} {label} [{address:#010x}] at {}",
                    bytes * 8,
                    self.at(function, site)
                )
            },
        )
    }

    fn immutable_literals(&self, out: &mut impl Write) -> io::Result<()> {
        let literals = &self.analysis.immutable_literals;
        writeln!(
            out,
            "Immutable literals ({} ordered read sites):",
            literals.len()
        )?;
        rows(
            out,
            literals,
            ROWS,
            "  ",
            |out, (&(function, site), literal)| {
                writeln!(
                    out,
                    "  [{:#x}] {} {:?} (align {}) = {} at {}",
                    literal.address,
                    literal.access.width,
                    literal.access.endian,
                    literal.access.align,
                    literal.value_hex(),
                    self.at(function, site)
                )
            },
        )
    }

    fn globals(&self, out: &mut impl Write, globals: &globals::Globals) -> io::Result<()> {
        writeln!(
            out,
            "Global objects ({} observation clusters; half-open byte ranges, not allocations):",
            globals.clusters.len()
        )?;
        rows(
            out,
            globals.clusters.iter().enumerate(),
            ROWS,
            "  ",
            |out, (i, cluster)| {
                writeln!(
                    out,
                    "  cluster #{i}: direct bytes {}; {} indexed coordinate groups",
                    preview(&cluster.direct_bytes, ITEMS, |r| format!(
                        "[{:#x}..{:#x})",
                        r.start, r.end
                    )),
                    cluster.strided.len()
                )?;
                rows(
                    out,
                    &cluster.direct,
                    ROWS,
                    "    ",
                    |out, (&(addr, width), access)| {
                        self.global_access(out, &format!("{addr:#x} {width}"), access, |p| {
                            let value = self.payload(&p.payload);
                            if let Some(anchor) = p.anchor.filter(|&anchor| anchor != addr) {
                                format!("{value}; base {anchor:#x}")
                            } else {
                                value
                            }
                        })
                    },
                )?;
                rows(
                    out,
                    &cluster.strided,
                    ITEMS,
                    "    ",
                    |out, (key, fields)| {
                        writeln!(
                            out,
                            "    table origin {:#x} stride {:+} (zero-index coordinates)",
                            key.base, key.stride
                        )?;
                        rows(
                            out,
                            fields,
                            ITEMS,
                            "    ",
                            |out, (&(offset, width), access)| {
                                self.global_access(
                                    out,
                                    &format!("{} {width}", off(offset)),
                                    access,
                                    |p| {
                                        let value = self.strided_payload(&p.observation);
                                        if let Some(r) = &p.byte_envelope {
                                            format!(
                                                "{value}; address {}; envelope [{:#x}..{:#x})",
                                                p.address_width, r.start, r.end
                                            )
                                        } else {
                                            format!("{value}; address {}", p.address_width)
                                        }
                                    },
                                )
                            },
                        )
                    },
                )
            },
        )?;
        writeln!(
            out,
            "Global pointer cells ({}; loaded pointees are not assumed equal or immutable):",
            globals.pointer_cells.len()
        )?;
        rows(
            out,
            &globals.pointer_cells,
            ROWS,
            "  ",
            |out, (cell, fields)| {
                writeln!(
                    out,
                    "  [{:#x}] {} R{}: {}",
                    cell.address,
                    cell.width,
                    fields.loads.len(),
                    self.global_sites(&fields.loads, |&node| self.layout.render_node(node))
                )?;
                rows(
                    out,
                    &fields.fields,
                    ROWS,
                    "    ",
                    |out, (&(offset, width), access)| {
                        self.global_access(out, &format!("{} {width}", off(offset)), access, |p| {
                            self.payload(p)
                        })
                    },
                )?;
                rows(
                    out,
                    &fields.strided,
                    ITEMS,
                    "    ",
                    |out, (&stride, fields)| {
                        writeln!(out, "    pointee stride {stride:+}")?;
                        rows(
                            out,
                            fields,
                            ITEMS,
                            "    ",
                            |out, (&(offset, width), access)| {
                                self.global_access(
                                    out,
                                    &format!("{} {width}", off(offset)),
                                    access,
                                    |p| self.strided_payload(&p.observation),
                                )
                            },
                        )
                    },
                )
            },
        )
    }

    fn slices(
        &self,
        out: &mut impl Write,
        function: Address,
        body: &Function,
        abi: &Abi<'_>,
        label: &str,
    ) -> io::Result<()> {
        let validator = label.starts_with("fixture ") && self.name(function) == "validator";
        let computed: BTreeSet<_> = if validator {
            body.blocks
                .iter()
                .flat_map(|block| &block.insts)
                .filter(|inst| matches!(inst.op, Op::Binary(_) | Op::Select))
                .flat_map(|inst| inst.results.iter().map(|binding| binding.id))
                .collect()
        } else {
            BTreeSet::new()
        };
        let mut candidates = Vec::new();
        for (b, block) in body.blocks.iter().enumerate() {
            let id = BlockId(b as u32);
            for (i, inst) in block.insts.iter().enumerate() {
                let site = Site::Inst(id, i);
                if let Op::WriteReg(r, _) = inst.op
                    && validator
                    && r == RegId(6)
                {
                    // Report arithmetic status updates before register restore or setup.
                    let priority = match inst.args.first() {
                        Some(Operand::Value(id)) if computed.contains(id) => 0,
                        Some(Operand::Imm(_)) => 2,
                        Some(Operand::Value(_)) | None => 1,
                    };
                    candidates.push((priority, site, "WriteReg r6".into()));
                } else if !validator {
                    if let Op::WriteReg(r, _) = inst.op
                        && (abi.is_result_register(r) || abi.is_result_companion(r))
                    {
                        candidates.push((1, site, format!("WriteReg {}", reg(self.target, r))));
                    } else if matches!(inst.op, Op::WriteMem(_)) {
                        candidates.push((2, site, "WriteMem".into()));
                    } else if matches!(inst.op, Op::DeviceWrite(..)) {
                        candidates.push((2, site, "DeviceWrite".into()));
                    }
                }
            }
            if !validator && matches!(&block.term, Term::Return(values) if !values.is_empty()) {
                candidates.push((0, Site::Term(id), "explicit return".into()));
            }
        }
        if candidates.is_empty() {
            let sought = if validator {
                "WriteReg r6"
            } else {
                "explicit return, ABI-result WriteReg, or memory/device write"
            };
            return writeln!(
                out,
                "  Backward slice: no {sought} seed in this analyzed IR"
            );
        }
        let graph = match SliceGraph::new(body) {
            Ok(graph) => graph,
            Err(err) => return writeln!(out, "  Backward slice unavailable (generic bus): {err}"),
        };
        // A representative late result/store is often more informative than setup.
        candidates
            .sort_unstable_by_key(|(priority, site, _)| (*priority, std::cmp::Reverse(*site)));
        let total: usize = body.blocks.iter().map(|block| block.insts.len() + 1).sum();
        writeln!(
            out,
            "  Backward slice (generic bus, may-dependence on seed success; {} candidate sites):",
            candidates.len()
        )?;
        // A conditional comparison, not a claim that arbitrary cartridge I/O is byte RAM.
        let private = validator.then(|| {
            SliceGraph::with_policy(
                body,
                MemoryPolicy::PlainRam {
                    frame: Some(&self.analysis.frames[&function]),
                },
            )
        });
        rows(
            out,
            candidates,
            if validator { ITEMS } else { 1 },
            "    ",
            |out, (_, site, output)| {
                let where_ = self.at(function, site);
                match graph.backward(Seed::Site(site)) {
                    Ok(slice) => {
                        let insts = slice
                            .sites
                            .iter()
                            .filter(|site| matches!(site, Site::Inst(..)))
                            .count();
                        let terms = slice.sites.len() - insts;
                        let flags = preview(
                            [
                                (slice.entry_memory, "memory"),
                                (slice.entry_host_state, "host state"),
                                (slice.other_input_regs, "other registers"),
                            ]
                            .into_iter()
                            .filter_map(|(has, label)| has.then_some(label)),
                            ITEMS,
                            str::to_owned,
                        );
                        writeln!(
                            out,
                            "    {output} at {where_}: {}/{total} IR ops ({insts} instructions + {terms} terminators), {}/{} blocks",
                            slice.sites.len(),
                            slice.blocks.len(),
                            body.blocks.len()
                        )?;
                        writeln!(
                            out,
                            "      entry regs [{}], explicit params [{}], other entry state [{}]; memory reads {}, input reads {}, opaque sites {}",
                            preview(slice.input_regs, ITEMS, |r| reg(self.target, r)),
                            preview(slice.params, ITEMS, |id| format!("%{}", id.0)),
                            flags,
                            slice.memory_reads.len(),
                            slice.input_reads.len(),
                            slice.opaque_sites.len()
                        )?;
                        if let Some(graph) = &private {
                            match graph
                                .as_ref()
                                .map_err(Clone::clone)
                                .and_then(|graph| graph.backward(Seed::Site(site)))
                            {
                                Ok(other) => writeln!(
                                    out,
                                    "      if ordinary memory is plain RAM and the ABI protects private slots: {}/{total} IR ops",
                                    other.sites.len()
                                ),
                                Err(e) => {
                                    writeln!(out, "      plain RAM comparison unavailable: {e}")
                                }
                            }?;
                        }
                        Ok(())
                    }
                    Err(err) => writeln!(out, "    {output} at {where_}: unavailable: {err}"),
                }
            },
        )
    }
}

enum AccessDirection { Read, Write }

fn memory_effects(
    out: &mut impl Write,
    target: MachineTarget,
    effects: &Effects,
    direction: AccessDirection,
) -> io::Result<()> {
    use ir_analysis::stride::AddressArithmetic;
    use std::fmt::Write as _;

    let (direction, regions, unknown) = match direction {
        AccessDirection::Read => ("reads", &effects.memory_reads, effects.unknown_memory_read),
        AccessDirection::Write => ("writes", &effects.memory_writes, effects.unknown_memory_write),
    };

    writeln!(
        out,
        "    Memory {direction}: {} known regions; unknown additional regions: {}",
        regions.len(),
        if unknown { "yes" } else { "no" }
    )?;
    let kind = |base| match base {
        RegionBase::Global(_) => "absolute/global",
        RegionBase::Stack => "stack-relative",
        RegionBase::Fresh(_) => "declared-fresh allocation",
        RegionBase::Register(_) => "register-relative",
        RegionBase::Parameter(_) => "parameter-relative",
        RegionBase::Loaded(_) => {
            "loaded-pointer-relative (pointee of a pointer cell; address not fixed)"
        }
        RegionBase::LoadedFrom(_) => {
            "loaded-pointer-relative (pointee of a pointer read through another base; address not fixed)"
        }
    };
    let mut grouped = BTreeMap::<_, Vec<_>>::new();
    for r in regions {
        grouped.entry(kind(r.base)).or_default().push(r);
    }
    for (kind, regions) in grouped {
        writeln!(
            out,
            "      {kind} ({}): {}",
            regions.len(),
            preview(regions, ITEMS, |r| {
                // A pointer read through cells shows each cell's own base first.
                fn region_base(base: RegionBase, target: MachineTarget) -> String {
                    match base {
                        RegionBase::Global(base) => format!("{base:#x}"),
                        RegionBase::Register(r) => format!("entry {}", reg(target, r)),
                        RegionBase::Parameter(i) => format!("param#{i}"),
                        RegionBase::Stack => "entry SP".into(),
                        RegionBase::Fresh(site) => format!("allocation at bb{}", site.block),
                        RegionBase::Loaded(cell) => format!("*{:#x}", cell.address),
                        RegionBase::LoadedFrom(slot) => {
                            let (root, last) = (region_base(slot.cell().base, target), slot.last());
                            let step = if last.step == 0 {
                                String::new()
                            } else {
                                format!("+{}*k", last.step)
                            };
                            if last.repeated {
                                let displacement = format!(
                                    "{}{step}",
                                    ir_index::display::Offset(i128::from(last.offset))
                                );
                                return match last.arithmetic {
                                    AddressArithmetic::Native => {
                                        format!("{root} -> ({displacement})+")
                                    }
                                    AddressArithmetic::SignExtended { word, outer_offset } => {
                                        format!(
                                            "{root} -> (sext[{word}]({displacement}){})+",
                                            off(outer_offset)
                                        )
                                    }
                                };
                            }
                            let sum = format!("{root}{}{step}", off(last.offset));
                            match last.arithmetic {
                                AddressArithmetic::Native => format!("*({sum})"),
                                AddressArithmetic::SignExtended { word, outer_offset } => {
                                    format!("*(sext[{word}]({sum}){})", off(outer_offset))
                                }
                            }
                        }
                    }
                }
                let base = region_base(r.base, target);
                let mut expression = String::new();
                if let AddressArithmetic::SignExtended { word, .. } = r.arithmetic {
                    write!(expression, "sext[{word}](").expect("String write");
                }
                write!(expression, "{base}{}", off(r.offset)).expect("String write");
                if let Some(stride) = r.stride {
                    write!(expression, "{:+}*i", stride.step).expect("String write");
                }
                if let AddressArithmetic::SignExtended { outer_offset, .. } = r.arithmetic {
                    write!(expression, "){}", off(outer_offset)).expect("String write");
                }
                write!(expression, " {} @{}", r.width, r.address_width).expect("String write");
                if let Some(stride) = r.stride {
                    write!(expression, " ({})", bounds(stride.index_bounds)).expect("String write");
                }
                expression
            })
        )?;
    }
    Ok(())
}

fn show_effects(out: &mut impl Write, target: MachineTarget, e: &Effects) -> io::Result<()> {
    let reg = |id| reg(target, id);
    writeln!(
        out,
        "  May-effects (including resolved callees): entry register reads [{}]; register writes [{}]",
        preview(e.register_inputs.iter().copied(), ITEMS, reg),
        preview(e.register_outputs.iter().copied(), ITEMS, reg)
    )?;
    if !e.preserved_registers.is_empty() {
        writeln!(
            out,
            "    Preserved entry registers (ABI): [{}]",
            preview(e.preserved_registers.iter().copied(), ITEMS, reg)
        )?;
    }
    memory_effects(out, target, e, AccessDirection::Read)?;
    memory_effects(out, target, e, AccessDirection::Write)?;
    if !e.immutable_reads.is_empty() {
        writeln!(
            out,
            "    Immutable reads: {} originating L1 sites",
            e.immutable_reads.len()
        )?;
    }
    let flags = [
        (e.device_read, "device R"),
        (e.device_write, "device W"),
        (e.read_input, "input R"),
        (e.trap, "trap"),
        (e.barrier, "barrier"),
        (e.unresolved_indirect, "unresolved indirect jump"),
        (e.unknown_call, "unknown callee effects"),
    ];
    writeln!(
        out,
        "    Other effects: {}; direct/transitive callee targets: {}/{}",
        preview(
            flags
                .into_iter()
                .filter_map(|(has, label)| has.then_some(label)),
            flags.len(),
            str::to_owned
        ),
        e.direct_callees.len(),
        e.transitive_callees.len()
    )
}

pub(super) fn show_text(
    out: &mut impl Write,
    input: &Input<'_>,
    target: MachineTarget,
) -> Result<(), String> {
    writeln!(out, "{} — {}, {:?}; memory {:?}, frame {:?}, max functions {}; dynamic GBA load alignment assumed: {}",
        input.module, input.abi_name, input.view, input.memory, input.frame, input.limits.max_functions,
        input.supplements.assume_aligned_loads)
        .and_then(|_| write!(out, "  Image: {}", input.image.origin))
        .and_then(|_| match input.image.digest {
            Some(digest) => writeln!(out, " (SHA-1 {digest})"),
            None => writeln!(out),
        })
        .map_err(|error| error.to_string())?;
    if let Some(notice) = input.supplements.type_notice {
        writeln!(out, "  Notice: {notice}").map_err(|e| e.to_string())?;
    }
    input.write_mxcsr_guards(out).map_err(|e| e.to_string())?;
    input
        .supplements
        .write_declared_contracts(out, "  Contract: ")
        .map_err(|e| e.to_string())?;
    if let Some(contract) = match input.view {
        IrView::FactGuided => Some("core rules and definition facts from unconstrained entry"),
        IrView::Clean { .. } => Some("core, compiler-idiom and ISA rules with definition facts"),
        IrView::Canonical | IrView::Unconditional => None,
    } {
        writeln!(
            out,
            "  Analysis view: {contract}; discovery sites are canonical L1"
        )
        .map_err(|error| error.to_string())?;
        if let IrView::Clean { private_stack, .. } = input.view {
            writeln!(
                out,
                "  ABI entry SP alignment seeded: {}",
                input.frame == FrameContract::AbiPrivateLocals
            )
            .map_err(|error| error.to_string())?;
            if private_stack {
                writeln!(
                    out,
                    "  Private-stack mem2reg: {}",
                    ir_analysis::view::PRIVATE_STACK_CONTRACT
                )
                .map_err(|error| error.to_string())?;
            }
        }
        let count = |body: &Function| {
            body.blocks
                .iter()
                .map(|block| block.insts.len())
                .sum::<usize>()
        };
        for (&entry, body) in input.functions {
            writeln!(
                out,
                "  {} L1 ops: canonical {}, reported {}",
                pc(entry),
                count(input.discovery.bodies[&entry].function()),
                count(body)
            )
            .map_err(|error| error.to_string())?;
        }
    }
    let empty_names = BTreeMap::new();
    show_module(
        out,
        input.module,
        input.abi,
        Module {
            names: input.supplements.names.unwrap_or(&empty_names),
            functions: input.functions,
            provenance: input.provenance,
            diagnostics: &input.discovery.graph.diagnostics,
        },
        input,
        target,
    )
}

fn show_module(
    out: &mut impl Write,
    label: &str,
    abi: &Abi<'_>,
    module: Module<'_>,
    input: &Input<'_>,
    target: MachineTarget,
) -> Result<(), String> {
    let analysis = input.analysis;
    let report = Report {
        module,
        target,
        analysis,
        layout: Layout::build(analysis)?,
    };
    let (effects, effects_err) = match effects::summarize(report.module.functions, analysis, abi) {
        Ok(map) => (Some(map), None),
        Err(err @ effects::SummaryError::BudgetExceeded) => (None, Some(err)),
        Err(effects::SummaryError::Invalid(reason)) => return Err(reason),
    };
    let io_err = |error: io::Error| error.to_string();
    writeln!(out, "\n=== {label} — L2 module inspection ===").map_err(io_err)?;
    report.graph(out).map_err(io_err)?;
    for (&function, body) in report.module.functions {
        writeln!(
            out,
            "\n{} ({} IR blocks)",
            report.function_label(function),
            body.blocks.len()
        )
        .map_err(io_err)?;
        if let Some(effects) = &effects {
            input
                .write_declared_dependencies(out, function, &effects[&function])
                .map_err(io_err)?;
        }
        if input.view == IrView::Canonical {
            writeln!(out, "  {}", ir_analysis::value::compare_saturation(body)?).map_err(io_err)?;
            let packed = ir_analysis::value::optimize_with_rule_packs(
                body.clone(),
                super::target::rule_packs(target),
            )?;
            writeln!(
                out,
                "  ISA + compiler-idiom packs, definition facts only: {} ops",
                packed.blocks.iter().map(|b| b.insts.len()).sum::<usize>()
            )
            .map_err(io_err)?;
        }
        if let Some(effects) = &effects {
            show_effects(out, target, &effects[&function]).map_err(io_err)?;
        } else if let Some(err) = &effects_err {
            writeln!(out, "  effects unavailable: {err}").map_err(io_err)?;
        }
        report.signature(out, function).map_err(io_err)?;
        report.frame(out, function).map_err(io_err)?;
        report.ranges(out, function).map_err(io_err)?;
        report
            .slices(out, function, body, abi, label)
            .map_err(io_err)?;
    }
    writeln!(out).map_err(io_err)?;
    if target.profile().isa() == arch_common::Isa::Gba {
        report.hardware_constants(out).map_err(io_err)?;
    }
    report.immutable_literals(out).map_err(io_err)?;
    if let Some(effects) = &effects {
        report
            .globals(
                out,
                &globals::aggregate(analysis, report.module.functions, effects),
            )
            .map_err(io_err)?;
    } else if let Some(err) = &effects_err {
        writeln!(out, "Globals unavailable: {err}").map_err(io_err)?;
    }
    report.shapes(out).map_err(io_err)
}
