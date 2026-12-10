//! Structured, read-only presentation of the supplied L1 view.
mod calls;
mod cfg;
mod facts;
mod predicate;
mod render;

use crate::{brief::indexed, dossier::Input};
use ir_core::provenance::Address;
use ir_passes::ReadOnlyImage;
use std::io::{self, Write};

#[derive(Clone, Copy, Debug)]
pub struct PseudoOptions {
    /// Keep statements, flag writes, branch conditions, and trap blocks verbatim.
    pub strict: bool,
    pub verbose: bool,
    pub max_inline_callees: usize,
}

impl Default for PseudoOptions {
    fn default() -> Self {
        Self {
            strict: false,
            verbose: false,
            max_inline_callees: 8,
        }
    }
}

/// Presentation-only labels. No method supplies a semantic fact or a proof.
pub trait PresentationOverlay {
    fn function_name(&self, _entry: Address) -> Option<&str> {
        None
    }
    fn param_name(&self, _entry: Address, _reg_name: &str) -> Option<&str> {
        None
    }
    /// Optional structure hint for the entry value of an ABI parameter.
    fn param_type(&self, _entry: Address, _reg_name: &str) -> Option<&str> {
        None
    }
    fn function_comment(&self, _entry: Address) -> Option<&str> {
        None
    }
    fn global_name(&self, _addr: u64) -> Option<&str> {
        None
    }
    fn struct_field(&self, _struct_hint: &str, _offset: i64) -> Option<(&str, Option<&str>)> {
        None
    }
    fn site_note(&self, _entry: Address, _pc: Address) -> Option<&str> {
        None
    }
    fn image_preview(&self, _addr: u64) -> Option<String> {
        None
    }
}

/// Render the selected functions (all supplied functions unless report roots were set).
pub fn render_pseudo(
    out: &mut impl Write,
    input: &Input<'_>,
    opts: &PseudoOptions,
    overlay: Option<&dyn PresentationOverlay>,
) -> io::Result<()> {
    indexed::validate(input)?;
    let image = ReadOnlyImage::new(input.image.readonly).map_err(io::Error::other)?;
    let effects = if input.functions.values().any(|f| {
        f.blocks
            .iter()
            .any(|b| matches!(b.term, ir_core::ast::Term::Call { .. }))
    }) {
        ir_analysis::effects::summarize_with_memory(
            input.functions,
            input.analysis,
            input.abi,
            input.memory,
        )
        .unwrap_or_default()
    } else {
        Default::default()
    };
    let caller_flags = if opts.strict {
        Default::default()
    } else {
        facts::caller_flags(input, &effects)
    };
    for (&entry, body) in input.functions {
        if input
            .supplements
            .report_roots
            .is_none_or(|roots| roots.contains(&entry))
        {
            render::function(
                out,
                input,
                entry,
                body,
                opts,
                overlay,
                &image,
                &effects,
                caller_flags.get(&entry).copied().unwrap_or_default(),
            )?;
        }
    }
    Ok(())
}

pub fn render_pseudo_to_string(
    input: &Input<'_>,
    opts: &PseudoOptions,
    overlay: Option<&dyn PresentationOverlay>,
) -> io::Result<String> {
    let mut bytes = Vec::new();
    render_pseudo(&mut bytes, input, opts, overlay)?;
    String::from_utf8(bytes).map_err(io::Error::other)
}
