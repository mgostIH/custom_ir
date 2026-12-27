//! Bounded L1 specialization and premises for live inspection.
use std::{borrow::Cow, collections::BTreeMap, io::Write};

use arch_common::{Abi, Lifter};
use ir_analysis::{
    discover::{Discovery, Limits},
    frame::FrameContract,
    view::{IrView, PreparedModule},
};
use ir_core::{
    MemoryContract,
    ast::{Bits, RegId},
    provenance::Address,
};
use ir_passes::{
    ReadOnlyImage,
    specialize::{self, Budget},
};
use ir_report::{
    dossier::{Image, Input, RegNameFn, Supplements},
    pseudo::PseudoOptions,
};
use serde_json::json;

use super::session::InspectionFormat as Format;

#[derive(Default)]
pub struct Query {
    values: Vec<(String, String)>,
    pub inline_leaves: bool,
    pub probe: bool,
    pub include_initial_data: bool,
    pub closed_image: bool,
    pub saturate: bool,
}

impl Query {
    pub fn add(&mut self, binding: &str) -> Result<(), String> {
        let bad = || {
            format!("invalid --specialize binding {binding:?}; expected REG=DECIMAL or REG=0xHEX")
        };
        let (reg, value) = binding
            .split_once('=')
            .filter(|(reg, value)| Self::valid_binding(reg, value))
            .ok_or_else(bad)?;
        self.values.push((reg.to_owned(), value.to_owned()));
        Ok(())
    }

    fn valid_binding(reg: &str, value: &str) -> bool {
        let hex = value
            .strip_prefix("0x")
            .or_else(|| value.strip_prefix("0X"));
        super::slice::register_token(reg)
            && hex.map_or_else(
                || !value.is_empty() && value.bytes().all(|b| b.is_ascii_digit()),
                |digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_hexdigit()),
            )
    }

    pub fn bindings(&self, lifter: &dyn Lifter) -> Result<BTreeMap<RegId, Bits>, String> {
        let mut out = BTreeMap::new();
        for (reg, raw) in &self.values {
            let desc = super::slice::register(lifter, reg)?;
            let value =
                Bits::parse(desc.width, raw).map_err(|why| format!("--specialize {reg}: {why}"))?;
            match out.entry(desc.id) {
                std::collections::btree_map::Entry::Vacant(slot) => {
                    slot.insert(value);
                }
                std::collections::btree_map::Entry::Occupied(slot) if slot.get() == &value => {}
                std::collections::btree_map::Entry::Occupied(_) => {
                    return Err(format!("conflicting --specialize bindings for {reg}"));
                }
            }
        }
        Ok(out)
    }
}

pub(crate) struct Context<'a> {
    pub(crate) observation: &'a ir_passes::ObservationContract,
    pub(crate) entry: Address,
    pub(crate) module: &'a str,
    pub(crate) image: Image<'a>,
    pub(crate) initial_data: &'a [(u64, &'a [u8])],
    pub(crate) target: (&'a str, &'a str),
    pub(crate) lifter: &'a dyn Lifter,
    pub(crate) abi: &'a Abi<'a>,
    pub(crate) discovery: &'a Discovery,
    pub(crate) names: Option<&'a BTreeMap<Address, String>>,
    pub(crate) reg_names: &'a RegNameFn<'a>,
    pub(crate) frame: FrameContract,
    pub(crate) limits: Limits,
    pub(crate) aligned_loads: bool,
    pub(crate) assume_default_mxcsr: ir_index::MxcsrAssumption,
    pub(crate) verbose: bool,
    pub(crate) strict: bool,
    pub(super) prune_policy: Option<super::prune::Policy>,
}

pub(crate) fn write(
    out: &mut impl Write,
    query: &Query,
    format: Format,
    context: Context<'_>,
    resolve: &mut impl FnMut(ir_core::ast::BlockId, Address) -> Result<Option<specialize::Leaf>, String>,
) -> Result<(), String> {
    let Context {
        entry,
        observation,
        module,
        image,
        initial_data,
        target: (isa, abi_name),
        lifter,
        abi,
        discovery,
        names,
        reg_names,
        frame,
        limits,
        aligned_loads,
        assume_default_mxcsr,
        verbose,
        strict,
        prune_policy,
    } = context;
    if discovery.is_declared(entry) {
        return Err("--specialize requires a lifted L1 body, not a declared replacement".into());
    }
    let f = discovery.function(&entry).ok_or_else(|| {
        format!(
            "cannot specialize root {}: no lifted body; check the entry and executable code ranges",
            ir_analysis::Pc::from(entry)
        )
    })?;
    let source = discovery
        .source(&entry)
        .ok_or("lifted root has no provenance map")?;
    let bindings = query.bindings(lifter)?;
    let merged;
    let ranges = if query.include_initial_data {
        merged = image
            .readonly
            .iter()
            .chain(initial_data)
            .copied()
            .collect::<Vec<_>>();
        merged.as_slice()
    } else {
        image.readonly
    };
    let readonly = ReadOnlyImage::new(ranges)?;
    let memory = observation.memory();
    let budget = Budget::default();
    let leaf_abi = (query.inline_leaves
        && frame == FrameContract::AbiPrivateLocals
        && matches!(abi.return_address, arch_common::ReturnAddress::Stack { .. }))
    .then_some(specialize::LeafAbi {
        private_bytes: 4096,
        arguments: abi.args,
        min_token_width: ir_core::ast::Width::B64,
        status_input: (arch_x86::UNDEFINED_FLAGS, ir_core::ast::Width::B16),
    });
    // The pass has an Option-only leaf hook. Never publish a partial residual
    // when discovery failed rather than simply declining an optional leaf.
    let mut failure = None;
    let mut lookup = |block, target| {
        if failure.is_some() {
            return None;
        }
        match resolve(block, target) {
            Ok(leaf) => leaf,
            Err(error) => {
                failure = Some(error);
                None
            }
        }
    };
    let calls = if query.closed_image {
        let immutable = ReadOnlyImage::new(image.readonly)?;
        let closed = specialize::Closed {
            stack_pointer: Some(abi.stack_pointer),
            immutable: Some(immutable),
            inline_leaves: query.inline_leaves,
            result_regs: [abi.results, abi.fp_results],
            leaf_abi,
        };
        Some((closed, &mut lookup as &mut specialize::ResolveLeaf<'_>))
    } else {
        None
    };
    let result = ir_passes::specialize(
        ir_passes::SpecializationInput {
            function: f,
            source,
            bindings: &bindings,
            image: &readonly,
            budget,
            calls,
        },
        observation,
    );
    if let Some(error) = failure {
        return Err(error);
    }
    let mut residual = result?;
    let origins: std::collections::BTreeSet<_> = residual.blocks.iter().copied().collect();
    let removed = f.blocks.len() - origins.len();
    // Both tracked transformations include dominator CSE and verified cleanup.
    for saturate in [false, true] {
        if saturate && !query.saturate {
            break;
        }
        let input = ir_passes::VerifiedBody::new(
            residual.function,
            residual.provenance,
            &residual.observation,
        )?;
        let cleanup = if saturate {
            ir_passes::saturate_with_pack_sources(
                input,
                &Default::default(),
                ir_passes::saturate::RulePacks::IDIOMS,
            )?
        } else if query.closed_image {
            // Eliminate stale commits at removed immutable reads and linked
            // call boundaries. Do not introduce any new image assumptions.
            ir_passes::canonicalize(input, &ReadOnlyImage::new(&[])?)?
        } else {
            ir_passes::cleanup_with_sources(input)?
        };
        (residual.function, residual.provenance) = cleanup.transformed.body.into_parts();
        residual.blocks = cleanup
            .terminators
            .into_iter()
            .map(|origin| residual.blocks[origin.0 as usize])
            .collect();
    }
    let mut probe = ir_sat::probe::Stats::default();
    if query.probe || query.saturate {
        probe = ir_sat::probe::simplify(
            &mut residual.function,
            &mut residual.provenance,
            &residual.observation,
        )?;
        if probe.proved != 0 {
            let input = ir_passes::VerifiedBody::new(
                residual.function,
                residual.provenance,
                &residual.observation,
            )?;
            let cleanup = ir_passes::cleanup_with_sources(input)?;
            (residual.function, residual.provenance) = cleanup.transformed.body.into_parts();
            residual.blocks = cleanup
                .terminators
                .into_iter()
                .map(|origin| residual.blocks[origin.0 as usize])
                .collect();
        }
    }
    ir_core::verify::verify_observed(&residual.function, &residual.observation)?;
    let stats = residual.stats;
    let premise = if query.closed_image {
        let closed = "Entry registers and spans match. Ordinary memory is flat byte RAM; input events do not change bytes. Local calls execute the exact linked bodies without interposition. Immutable image reads are always mapped, fault-free and unobservable. Other accesses and alignment traps are retained.";
        if let Some(abi) = leaf_abi {
            Cow::Owned(format!(
                "{closed} The private {} bytes below entry SP do not wrap or overlap image spans. ABI arguments are not opaque save tokens.",
                abi.private_bytes
            ))
        } else {
            Cow::Borrowed(closed)
        }
    } else {
        Cow::Borrowed(
            "Specified registers and byte spans match at function entry; ordinary memory is byte RAM within admitted spans, and disjoint ordinary accesses cannot change them. Original read events and faults are retained; opaque effects and possibly aliasing writes invalidate byte facts.",
        )
    };
    let render_regs = || {
        bindings.iter().map(|(&reg, value)| {
            (
                reg_names(reg).expect("binding was resolved by the target lifter"),
                value,
            )
        })
    };
    let spans = || {
        readonly
            .ranges()
            .iter()
            .map(|&(start, bytes)| (start, bytes.len()))
    };
    let name = names.and_then(|m| m.get(&entry)).unwrap_or(&f.name);
    if format != Format::IrJson {
        writeln!(
            out,
            "// Specialization: {} at {:#x}/ctx{} ({})",
            comment(name),
            entry.pc,
            entry.context.0,
            comment(module)
        )
        .map_err(io_error)?;
        writeln!(out, "// {premise}").map_err(io_error)?;
        writeln!(out, "// image contract: {}; frame={frame:?}; memory={memory:?}; aligned_loads={aligned_loads}", comment(image.origin)).map_err(io_error)?;
        writeln!(
            out,
            "// entry bindings: {}",
            render_regs()
                .map(|(reg, bits)| format!("{reg}={bits}"))
                .collect::<Vec<_>>()
                .join(", ")
        )
        .map_err(io_error)?;
        writeln!(
            out,
            "// include_initial_data={}; admitted constant spans (start+length): {}",
            query.include_initial_data,
            spans()
                .map(|(start, len)| format!("{start:#x}+{len:#x}"))
                .collect::<Vec<_>>()
                .join(", ")
        )
        .map_err(io_error)?;
        writeln!(out, "// original_blocks={}; removed_original_blocks={removed}; specialized_blocks={}; general_blocks={}; folded_branches={}; folded_reads={}; folded_targets={}; budget_hit={}",
            f.blocks.len(), stats.specialized_blocks, stats.general_blocks, stats.folded_branches, stats.folded_reads,
            stats.folded_targets, stats.budget_hit).map_err(io_error)?;
        writeln!(out, "// closed_image={}; saturate={}; memo_hits={}; widened={}; split_edges={}; summarized_calls={}",
            query.closed_image, query.saturate, stats.memo_hits, stats.widened, stats.split_edges, stats.summarized_calls).map_err(io_error)?;
        writeln!(
            out,
            "// inline_leaves={}; inlined_calls={}; pruned_reads={}; forwarded_slots={}",
            query.inline_leaves, stats.inlined_calls, stats.pruned_reads, stats.forwarded_slots
        )
        .map_err(io_error)?;
        if query.probe || query.saturate {
            write_probe(out, probe).map_err(io_error)?;
        }
        ir_report::pseudo::write_diagnostics(
            out,
            discovery
                .graph
                .diagnostics
                .iter()
                .filter(|d| d.function == entry),
            verbose || strict,
            true,
            "before specialization: ",
        )
        .map_err(io_error)?;
        if matches!(format, Format::Text | Format::Ir) {
            replay_sites(out, &residual.function, &residual.provenance).map_err(io_error)?;
            writeln!(out, "{}", residual.function).map_err(io_error)?;
            return Ok(());
        }
    }
    // Normal-memory promotion is only a presentation step, never a premise
    // for specialization, strict pseudo or executable export.
    let display = format == Format::Pseudo && !strict && frame == FrameContract::AbiPrivateLocals;
    if display {
        let input = ir_passes::VerifiedBody::canonical(residual.function, residual.provenance)?;
        (residual.function, residual.provenance) =
            ir_passes::canonicalize(input, &ReadOnlyImage::new(&[])?)?
                .transformed
                .body
                .into_parts();
    }
    let direct_calls = |body: &ir_core::ast::Function| -> std::collections::BTreeSet<_> {
        body.blocks
            .iter()
            .filter_map(|block| ir_analysis::extract::destination(&block.term))
            .collect()
    };
    let calls = direct_calls(&residual.function);
    let mut bodies = BTreeMap::new();
    let separate_names;
    let possible_self_call = calls.contains(&entry)
        || residual.function.blocks.iter().any(|b| {
            matches!(b.term, ir_core::ast::Term::Call { .. })
                && ir_analysis::extract::destination(&b.term).is_none()
        });
    let (render_entry, render_names, residual_entry) = if possible_self_call {
        // Type analysis resolves literal call operands. Keep this key out of that
        // set; the report also excludes it from abstract machine-target lookup.
        let generic_calls = direct_calls(f);
        let pc = (0..=u64::MAX)
            .rev()
            .find(|&pc| {
                let key = Address { pc, ..entry };
                key != entry && !calls.contains(&key) && !generic_calls.contains(&key)
            })
            .expect("finite L1 leaves an unused analysis key");
        let key = Address { pc, ..entry };
        bodies.insert(entry, discovery.bodies[&entry].clone());
        separate_names = names
            .cloned()
            .unwrap_or_default()
            .into_iter()
            .chain([(key, name.clone()), (entry, name.clone())])
            .collect();
        (key, Some(&separate_names), Some((key, entry)))
    } else {
        (entry, names, None)
    };
    let product = ir_passes::VerifiedBody::new(
        residual.function,
        residual.provenance,
        &residual.observation,
    )?;
    bodies.insert(
        render_entry,
        std::sync::Arc::new(ir_analysis::CanonicalBody::standalone(
            render_entry,
            product,
        )),
    );
    let report_roots = [render_entry];
    let mut module_view = PreparedModule {
        bodies: Cow::Owned(bodies),
    };
    let proofs = prune_policy
        .map(|policy| {
            super::prune::prepare(
                &mut module_view,
                abi,
                IrView::Canonical,
                FrameContract::StrictFlatMemory,
                &[],
                Some(&report_roots),
                policy,
            )
        })
        .transpose()?;
    let functions = &module_view;
    let provenance = &module_view;
    // Do not feed entry-only bytes or the original CFG's computed-transfer
    // evidence back into render-time analyses of the residual site IDs.
    let analysis = ir_analysis::module::analyze_observed(
        functions,
        abi,
        100_000,
        provenance,
        frame,
        &residual.observation,
    )
    .map_err(|error| error.to_string())?;
    let memory = if display {
        MemoryContract::Normal
    } else {
        memory
    };
    let input = Input {
        module,
        isa,
        abi_name,
        abi,
        image: Image {
            readonly: &[],
            ..image
        },
        discovery: &Discovery::default(),
        view: IrView::Canonical,
        functions,
        provenance,
        analysis: &analysis,
        memory,
        frame,
        limits,
        supplements: Supplements {
            names: render_names,
            reg_names: Some(reg_names),
            assume_aligned_loads: aligned_loads,
            assume_default_mxcsr,
            report_roots: Some(&report_roots),
            residual_entry,
            ..Default::default()
        },
    };
    if format == Format::Pseudo {
        if display {
            writeln!(
                out,
                "// Pseudo only: ordinary fault snapshots omitted; executable L1 retains them."
            )
            .map_err(io_error)?;
        }
        return super::session::write_pseudo(
            out,
            &input,
            PseudoOptions {
                strict,
                verbose,
                proofs: proofs.as_ref(),
                ..Default::default()
            },
            None,
        );
    }
    let metadata = json!({
        "premise": premise,
        "bindings": render_regs().map(|(reg, bits)| json!({"register":reg,"value":bits.to_string(),"width_bits":bits.width().bits()})).collect::<Vec<_>>(),
        "include_initial_data": query.include_initial_data,
        "admitted_constant_spans": spans().map(|(start, len)| json!({"start":format!("{start:#x}"),"length":len})).collect::<Vec<_>>(),
        "original_blocks": f.blocks.len(), "specialized_blocks":stats.specialized_blocks, "general_blocks":stats.general_blocks,
        "removed_original_blocks": removed,
        "folded_branches":stats.folded_branches,"folded_reads":stats.folded_reads,"folded_targets":stats.folded_targets,
        "budget_hit":stats.budget_hit,
        "closed_image":query.closed_image, "saturate":query.saturate,
        "memo_hits":stats.memo_hits, "widened":stats.widened, "split_edges":stats.split_edges,
        "summarized_calls":stats.summarized_calls,
        "inline_leaves":query.inline_leaves, "inlined_calls":stats.inlined_calls,
        "pruned_reads":stats.pruned_reads, "forwarded_slots":stats.forwarded_slots,
        "probe":(query.probe || query.saturate).then(|| probe_json(probe)),
        "block_origins":residual.blocks,
        "discovery_diagnostics":discovery.graph.diagnostics.iter().filter(|d| d.function == entry).map(|d| json!({
            "kind":format!("{:?}",d.kind),"source":format!("{:#x}",d.source.pc),"context":d.source.context.0,
        })).collect::<Vec<_>>(),
    });
    ir_report::ir_json::write_specialized(out, &input, &metadata).map_err(io_error)
}

fn io_error(error: std::io::Error) -> String {
    error.to_string()
}

fn comment(s: &str) -> std::borrow::Cow<'_, str> {
    if s.contains(['\r', '\n']) {
        s.replace(['\r', '\n'], " ").into()
    } else {
        s.into()
    }
}

use crate::eval::{diagnostic_kind, diagnostic_term};
use ir_core::{
    ast::{BlockId, Function, Term},
    provenance::{Provenance, Site},
};
use serde_json::Value;
fn probe_json(stats: ir_sat::probe::Stats) -> Value {
    json!({"proved": stats.proved, "rejected": stats.rejected, "unknown": stats.unknown,
        "ticks": stats.ticks, "budget_hit": stats.budget_hit})
}

fn write_probe(out: &mut impl Write, stats: ir_sat::probe::Stats) -> std::io::Result<()> {
    writeln!(
        out,
        "// sat-smt probe: proved={}; rejected={}; unknown={}; ticks={}; budget_hit={}",
        stats.proved, stats.rejected, stats.unknown, stats.ticks, stats.budget_hit
    )
}
fn replay_sites(
    out: &mut impl Write,
    body: &Function,
    provenance: &Provenance,
) -> std::io::Result<()> {
    for (i, block) in body.blocks.iter().enumerate() {
        for (index, inst) in block.insts.iter().enumerate() {
            let Some(kind) = diagnostic_kind(&inst.op) else {
                continue;
            };
            if let Some(at) = provenance
                .get(&Site::Inst(BlockId(i as u32), index))
                .and_then(|b| b.first())
            {
                writeln!(
                    out,
                    "// {kind}-site bb{i}:{index} {:#x}/ctx{}",
                    at.address.pc, at.address.context.0
                )?;
            }
        }
        let Some(bundle) = provenance.get(&Site::Term(BlockId(i as u32))) else {
            continue;
        };
        // A paired call must be decoded from its first instruction.
        if matches!(block.term, Term::Call { .. })
            && let Some(at) = bundle.first()
        {
            writeln!(
                out,
                "// call-site bb{i} {:#x}/ctx{}",
                at.address.pc, at.address.context.0
            )?;
        } else if let Some(kind) = diagnostic_term(&block.term)
            && let Some(at) = bundle.first()
        {
            writeln!(
                out,
                "// {kind}-site bb{i} {:#x}/ctx{}",
                at.address.pc, at.address.context.0
            )?;
        }
    }
    Ok(())
}
