//! N64 reports share the indexer's admitted immutable spans and decode
//! ceilings. This module has no archive builder or replay implementation.
pub mod dossier;
mod report;
use arch_common::{Lifter, abi::O32};
use ir_analysis::{
    discover::{Limits, Tails},
    project::{CodeRange, Project},
    view::{IrView, prepare_module},
};
pub use ir_image::fixture::n64 as fixture;

use super::IndexBuildOptions;
use crate::{program::Program, target::N64};
use ir_report::dossier::{Image, ImageMapping, Input, Supplements};
use ir_workbench::{index_build::BootView, workspace::Identity};
use std::io::Write;

pub enum Source<'a> {
    Rom(&'a Program<N64>),
    LinkedFixture,
}
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Format {
    Dossier,
    IrJson,
    Text,
}

/// The same policy governs data admission for both inspection and indexing.
pub struct ReportRequest<'a> {
    pub source: Source<'a>,
    pub options: &'a IndexBuildOptions,
    pub project: Option<&'a Project>,
    pub view: IrView,
    pub format: Format,
}

impl ReportRequest<'_> {
    pub fn write(&self, out: &mut impl Write) -> crate::error::Result<()> {
        let opts = self.options;
        let project = self.project;
        let fixture_bytes = matches!(self.source, Source::LinkedFixture).then(fixture::image);
        let fixture_code;
        let digest;
        let (rom, root, mapping, code, view, sha1) = match self.source {
            Source::Rom(program) => {
                let ir_image::ImageBytes::N64(rom) = program.image().bytes() else {
                    unreachable!("N64 program")
                };
                let mapping = ImageMapping {
                    guest: rom.entry,
                    file_offset: ir_image::n64::BOOT_START as u64,
                    len: rom.payload().len() as u64,
                };
                (
                    Some(rom),
                    rom.entry,
                    mapping,
                    program.image().executable().ranges(),
                    BootView::rom(rom, project, opts)?,
                    program.digest(),
                )
            }
            Source::LinkedFixture => {
                let fixture_bytes = fixture_bytes.as_deref().expect("fixture bytes");
                fixture_code = fixture::TEXT.map(|r| CodeRange {
                    context: fixture::ENTRY.context.0,
                    start: r.start,
                    end: r.end,
                });
                digest = ir_image::hex_digest(arch_common::image_sha1(fixture_bytes));
                let mapping = ImageMapping {
                    guest: fixture::ENTRY,
                    file_offset: 0,
                    len: fixture_bytes.len() as u64,
                };
                (
                    None,
                    fixture::ENTRY,
                    mapping,
                    fixture_code.as_slice(),
                    BootView::linked_fixture(fixture_bytes, project, opts)?,
                    digest.as_str(),
                )
            }
        };
        let identity = Identity::target(sha1, arch_common::MachineTarget::MIPS_O32, view.placement);
        let binding = identity.bind(project)?;
        let code = binding.code(code);
        let frame = binding.frame(opts.frame);
        let readonly = &view.readonly;
        let mut limits = Limits {
            max_functions: opts.max_functions.unwrap_or(16),
            ..Limits::default()
        };
        if limits.max_functions == 0 {
            return Err("N64 max_functions must be positive".into());
        }
        if readonly.is_empty() {
            limits.max_indirect_targets = 32;
        }
        let roots = if opts.roots.is_empty() {
            std::slice::from_ref(&root)
        } else {
            &opts.roots
        };
        let entry = roots[0];
        for &root in roots {
            if ir_workbench::index_build::n64_code_end(&code, root).is_none() {
                return Err(format!("entry {:#x} outside mapped boot code", root.pc).into());
            }
        }
        if self.format == Format::Text {
            writeln!(out,"Root {:#018x}; limits: {} functions, {} lifted blocks/function, {} indirect targets/site",entry.pc,limits.max_functions,limits.max_blocks_per_function,limits.max_indirect_targets).map_err(|e|crate::error::SdkError::io("N64 report",e))?;
        }
        let mut contracts = vec![];
        let bodies = ir_index::driver::declared_bodies(
            project,
            &O32,
            &|r| arch_mips::Vr4300.register(r).map(|d| d.width),
            &mut contracts,
        )?;
        let declarations = ir_index::driver::declaration_identities(
            &bodies,
            &ir_index::driver::declared_allocators(project),
        );
        let tails = Tails {
            enabled: true,
            contract: frame,
            ..Tails::REFUSED
        };
        let mut decode = |_root, at| {
            let Some(end) = ir_workbench::index_build::n64_code_end(&code, at) else {
                return Ok(None);
            };
            if let Some(rom) = rom {
                rom.decode_with_contract(at, Some(arch_common::StaticVa(end)), opts.assume_aligned_loads.into())
            } else {
                fixture::decode_with_contract(
                    fixture_bytes.as_deref().expect("fixture bytes"),
                    at,
                    Some(arch_common::StaticVa(end)),
                    opts.assume_aligned_loads.into(),
                )
            }
        };
        let discovery = match project {
            Some(p) => p.discover_with_declared(
                roots,
                &O32,
                readonly,
                limits,
                &mut decode,
                None,
                &bodies,
                tails,
            )?,
            None => ir_analysis::discover::discover_scoped(
                roots,
                &O32,
                readonly,
                limits,
                &mut decode,
                None,
                tails,
            )?,
        };
        let prepared = prepare_module(&discovery, &O32, frame, self.view)?;
        let (analysis, types) = prepared.analyze_for_report(&O32, 100_000, frame, readonly)?;
        let image = Image {
            origin: &view.origin,
            digest: Some(sha1),
            placement: view.placement,
            mappings: std::slice::from_ref(&mapping),
            readonly_contract: Default::default(),
            readonly,
        };
        let type_notice = (!types.partial_regions.is_empty() || !types.widened_regions.is_empty()
        || !types.reduced_summaries.is_empty() || !types.withheld_summaries.is_empty()).then(|| format!(
        "type-analysis budget: partial types ({} functions in partial regions, {} widened; {} callee summaries reduced, {} withheld). Lifted IR and effects are retained.",
        types.partial_regions.len(), types.widened_regions.len(), types.reduced_summaries.len(), types.withheld_summaries.len(),
    ));
        let base = dossier::input(&discovery, &analysis, limits, image);
        let input = Input {
            functions: &prepared,
            provenance: &prepared,
            view: self.view,
            frame,
            supplements: Supplements {
                type_notice: type_notice.as_deref(),
                project,
                names: project.map(|p| &p.entries),
                declared_contracts: &contracts,
                register_declarations: &declarations,
                register_admission: Some(ir_index::ImageAdmission::from_scoped_ranges(
                    &code,
                    &[],
                    readonly,
                )),
                assume_aligned_loads: opts.assume_aligned_loads,
                ..base.supplements
            },
            ..base
        };
        match self.format {
            Format::Text => report::show(out, &input)
                .map_err(|e| crate::error::SdkError::io("N64 report", e))?,
            Format::IrJson => ir_report::ir_json::write(out, &input)
                .map_err(|e| crate::error::SdkError::analysis(e.to_string()))?,
            Format::Dossier => {
                let header = rom.map(|rom| {
                (rom.order.name(), serde_json::json!({
                    "entry": { "context": rom.entry.context.0, "pc": format!("{:#x}", rom.entry.pc) },
                    "title": rom.title,
                    "media": rom.media,
                    "cart_id": rom.code,
                    "region": rom.region,
                    "crc1": format!("{:08x}", rom.crc1),
                    "crc2": format!("{:08x}", rom.crc2),
                }))
            });

                dossier::write(out, input, entry, header)
                    .map_err(|e| crate::error::SdkError::analysis(e.to_string()))?;
            }
        }
        Ok(())
    }
}
