use std::path::Path;

use ir_sat::path::Limits;

use super::{
    BoundImage,
    parse::{AssertionAtom, assertion, site},
};
use crate::format::TextFormat;

/// A query with its observation site separate from its operands.
/// Names and registers are resolved only after preparing the subject.
#[derive(Debug)]
pub(crate) enum CheckQuery<'a> {
    Reach { block: &'a str },
    Bounds { block: &'a str, operand: &'a str },
    Assert { block: &'a str, clauses: Vec<Vec<AssertionAtom<'a>>> },
    DependsOn { block: &'a str, operand: &'a str, input: &'a str },
    Sink { selector: &'a str },
}

impl CheckQuery<'_> {
    fn kind(&self) -> CheckKind {
        match self {
            Self::Reach { .. } => CheckKind::Reach,
            Self::Bounds { .. } => CheckKind::Bounds,
            Self::Assert { .. } => CheckKind::Assert,
            Self::DependsOn { .. } => CheckKind::DependsOn,
            Self::Sink { .. } => CheckKind::Sink,
        }
    }
}

/// Shared decoding for the two input spellings: a separate block or BLOCK:QUERY.
#[derive(Clone, Copy)]
pub(crate) enum CheckKind {
    Reach,
    Bounds,
    Assert,
    DependsOn,
    Sink,
}

impl CheckKind {
    pub(crate) fn parse<'a>(self, block: Option<&'a str>, query: &'a str) -> Result<CheckQuery<'a>, String> {
        let (block, operand) = match (self, block) {
            (Self::Reach, None) => return Ok(CheckQuery::Reach { block: query }),
            (Self::Sink, None) => return Ok(CheckQuery::Sink { selector: query }),
            (Self::Reach | Self::Sink, Some(_)) => return Err("use query alone for reach or sink".into()),
            (_, Some(block)) if block.contains(':') => return Err("expected a single block selector".into()),
            (_, Some(block)) => (block, query),
            (_, None) => site(query)?,
        };
        match self {
            Self::Bounds => Ok(CheckQuery::Bounds { block, operand }),
            Self::Assert => assertion(block, operand).map(|clauses| CheckQuery::Assert { block, clauses }),
            Self::DependsOn => {
                let (operand, input) = operand.split_once(':').ok_or("expected BLOCK:%VALUE:INPUT")?;
                Ok(CheckQuery::DependsOn { block, operand, input })
            }
            Self::Reach | Self::Sink => unreachable!("handled above"),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum SeedOutput<'a> {
    File(&'a Path),
    Inline,
}

#[derive(Clone, Copy)]
pub(crate) struct BoundOptions {
    pub limits: Limits,
    pub replay_steps: usize,
    pub inline_depth: usize,
    pub private_stack: bool,
    pub ordinary_ram: bool,
    pub aligned: bool,
    pub mxcsr: bool,
    pub require_reachable: bool,
    pub synthesize: bool,
}

pub(crate) const DEFAULT_REPLAY_STEPS: usize = 8192;
pub(crate) const MAX_INLINE_DEPTH: usize = 2;

impl Default for BoundOptions {
    fn default() -> Self {
        Self {
            limits: Limits::default(),
            replay_steps: DEFAULT_REPLAY_STEPS,
            inline_depth: 0,
            private_stack: false,
            ordinary_ram: false,
            aligned: false,
            mxcsr: false,
            require_reachable: false,
            synthesize: false,
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum ProofPolicy {
    Local,
    Bounded,
}

/// Request admission does not require the image to have been loaded.
#[derive(Clone, Copy)]
pub(crate) enum CheckMode {
    Inline,
    Image { modified: bool },
}

#[derive(Clone, Copy)]
pub(super) enum ImageKind {
    Cartridge,
    N64,
    X86,
}

impl ImageKind {
    pub(super) fn validate_contract(self, settings: BoundOptions, modified: bool) -> Result<(), String> {
        if settings.mxcsr && !matches!(self, Self::X86) {
            return Err("assume_default_mxcsr requires an ELF or PE image".into());
        }
        if settings.aligned && !matches!(self, Self::N64) {
            return Err("assume_aligned_loads requires an N64 image".into());
        }
        if settings.inline_depth != 0 && (modified || !matches!(self, Self::Cartridge)) {
            return Err("inlining requires a cartridge image without a project or summaries".into());
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
pub(crate) struct CheckConfig<'a> {
    pub settings: BoundOptions,
    pub format: TextFormat,
    pub use_caller_ranges: bool,
    pub emit_ir: bool,
    pub seed: Option<SeedOutput<'a>>,
    pub telemetry: Option<&'a Path>,
}

impl CheckConfig<'_> {
    /// Check the option contract using query kinds, before parsing expressions.
    pub(crate) fn validate(
        self,
        mode: CheckMode,
        policy: ProofPolicy,
        mut kinds: impl ExactSizeIterator<Item = CheckKind> + Clone,
    ) -> Result<(), String> {
        use CheckKind::{Assert, Bounds, Reach};

        let image = matches!(mode, CheckMode::Image { .. });
        let count = kinds.len();
        if count == 0 && !self.emit_ir {
            return Err("no query: select reach, bounds, assert, dependences, sinks or IR output".into());
        }
        if self.settings.synthesize && kinds.clone().any(|kind| !matches!(kind, Reach | Bounds | Assert)) {
            return Err("synthesis requires an assertion, bounds or reachability query".into());
        }
        if self.telemetry.is_some() && !self.settings.synthesize {
            return Err("tactic telemetry requires synthesis".into());
        }
        if self.use_caller_ranges && (!image || count == 0 || kinds.clone().any(|kind| !matches!(kind, Reach | Bounds)))
        {
            return Err("caller ranges require image-backed --reach or --bounds".into());
        }
        if let Some(output) = self.seed {
            if !image || count != 1 || !matches!(kinds.next(), Some(Reach)) {
                return Err("seed export requires exactly one image-backed reachability query".into());
            }
            if matches!(output, SeedOutput::Inline) && self.format != TextFormat::Json {
                return Err("inline seed export requires JSON format".into());
            }
            if matches!(mode, CheckMode::Image { modified: true }) {
                return Err("seed export requires an unmodified image without project or summary overrides".into());
            }
            if self.settings.inline_depth > MAX_INLINE_DEPTH {
                return Err(format!("seed export requires inline_depth at most {MAX_INLINE_DEPTH}"));
            }
        }
        if !image {
            self.validate_inline_contract()?;
        }
        validate_budgets(self.settings, policy)
    }

    fn validate_inline_contract(self) -> Result<(), String> {
        let settings = self.settings;
        if settings.private_stack {
            return Err("private stack requires an image-backed check".into());
        }
        if settings.mxcsr {
            return Err("assume_default_mxcsr requires an ELF or PE image".into());
        }
        if settings.aligned {
            return Err("assume_aligned_loads requires an N64 image".into());
        }
        if settings.inline_depth != 0 {
            return Err("options like --inline-depth require --real, not inline IR".into());
        }
        Ok(())
    }
}

pub(crate) struct CheckRequest<'a> {
    pub queries: &'a [CheckQuery<'a>],
    pub config: CheckConfig<'a>,
}

pub(crate) struct ValidatedInlineCheck<'a>(CheckRequest<'a>);

impl<'a> ValidatedInlineCheck<'a> {
    pub(super) fn into_request(self) -> CheckRequest<'a> {
        self.0
    }
}

pub(crate) struct ValidatedImageCheck<'q, 'b, 'guest, 'elf> {
    image: &'b BoundImage<'guest, 'elf>,
    request: CheckRequest<'q>,
}

impl<'q, 'b, 'guest, 'elf> ValidatedImageCheck<'q, 'b, 'guest, 'elf> {
    pub(super) fn into_parts(self) -> (&'b BoundImage<'guest, 'elf>, CheckRequest<'q>) {
        (self.image, self.request)
    }
}

impl<'a> CheckRequest<'a> {
    pub(crate) fn new(queries: &'a [CheckQuery<'a>], settings: BoundOptions, format: TextFormat) -> Self {
        let config =
            CheckConfig { settings, format, use_caller_ranges: false, emit_ir: false, seed: None, telemetry: None };
        Self { queries, config }
    }

    pub(crate) fn validate_inline(self, policy: ProofPolicy) -> Result<ValidatedInlineCheck<'a>, String> {
        self.config.validate(CheckMode::Inline, policy, self.queries.iter().map(CheckQuery::kind))?;
        Ok(ValidatedInlineCheck(self))
    }

    pub(crate) fn validate_image<'b, 'guest, 'elf>(
        self,
        image: &'b BoundImage<'guest, 'elf>,
        policy: ProofPolicy,
    ) -> Result<ValidatedImageCheck<'a, 'b, 'guest, 'elf>, String> {
        let modified = image.has_overrides();
        self.config.validate(CheckMode::Image { modified }, policy, self.queries.iter().map(CheckQuery::kind))?;
        image.image_kind().validate_contract(self.config.settings, modified)?;
        Ok(ValidatedImageCheck { image, request: self })
    }
}

fn validate_budgets(settings: BoundOptions, policy: ProofPolicy) -> Result<(), String> {
    let bounded = matches!(policy, ProofPolicy::Bounded);
    let max_steps = if bounded { DEFAULT_REPLAY_STEPS } else { usize::MAX };
    if !(1..=max_steps).contains(&settings.replay_steps) {
        return Err(format!("max_steps must be in 1..={max_steps}"));
    }
    if bounded && settings.inline_depth > MAX_INLINE_DEPTH {
        return Err(format!("inline_depth must be at most {MAX_INLINE_DEPTH}"));
    }
    validate_limits(settings.limits, policy)
}

pub(crate) fn validate_limits(limits: Limits, policy: ProofPolicy) -> Result<(), String> {
    let caps = Limits::default();
    let bounded = matches!(policy, ProofPolicy::Bounded);
    for (name, value, cap) in [
        ("max_blocks", limits.max_blocks, caps.max_blocks),
        ("max_ops", limits.max_ops, caps.max_ops),
        ("max_gates", limits.max_gates, caps.max_gates),
        ("max_calls", limits.max_calls, caps.max_calls),
        ("max_table_bytes", limits.max_table_cells, caps.max_table_cells),
    ] {
        if value == 0 || bounded && value > cap {
            return Err(if bounded {
                format!("{name} must be in 1..={cap}")
            } else {
                format!("{name} must be positive")
            });
        }
    }
    if limits.max_ticks == 0 || bounded && limits.max_ticks > caps.max_ticks {
        return Err(if bounded {
            format!("max_ticks must be in 1..={}", caps.max_ticks)
        } else {
            "max_ticks must be positive".into()
        });
    }
    Ok(())
}
