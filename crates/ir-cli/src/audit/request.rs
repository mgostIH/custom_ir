//! Shared audit arguments and transport-independent validation.
use ir_index::overlay::PcSelector;
use ir_sat::path::Limits;
use serde::Deserialize;

use crate::{format::TextFormat, image_bytes::{self, value}};
use super::{MAX_FUNCTIONS, MAX_OOB_INDICES, MAX_RESULTS, Mode, USAGE};

const MAX_OPTION_STR_LEN: usize = 64;

// An absent optional field is allowed; an explicit null is not.
fn present<'de, D: serde::Deserializer<'de>, T: Deserialize<'de>>(de: D) -> Result<Option<T>, D::Error> {
    T::deserialize(de).map(Some)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct AuditRequest {
    pub(super) mode: Mode,
    #[serde(default)]
    pub(super) format: TextFormat,
    #[serde(default, deserialize_with = "present")]
    pub(super) max_results: Option<usize>,
    #[serde(default, deserialize_with = "present")]
    pub(super) min_majority: Option<f64>,
    #[serde(default, deserialize_with = "present")]
    pub(super) min_callers: Option<usize>,
    #[serde(default)]
    pub(super) exclude_pointers: bool,
    #[serde(default)]
    pub functions: Vec<String>,
    #[serde(default, deserialize_with = "present")]
    pub(super) max_functions: Option<usize>,
    #[serde(default, deserialize_with = "present")]
    pub(super) max_ticks: Option<u64>,
    #[serde(default, deserialize_with = "present")]
    pub(super) per_function_ticks: Option<u64>,
    #[serde(default)]
    pub(super) include_trap_guards: bool,
    #[serde(default)]
    pub(super) divisions_only: bool,
    #[serde(default, deserialize_with = "present")]
    pub(super) max_oob_indices: Option<usize>,
    #[serde(default, deserialize_with = "present")]
    pub(super) site: Option<String>,
    #[serde(default, deserialize_with = "present")]
    pub(super) index_range: Option<String>,
}

fn parse_u64_num(text: &str) -> Option<u64> {
    if text.is_empty() || text != text.trim() { return None; }
    if let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else {
        text.parse().ok()
    }
}

pub(super) fn parse_index_range(text: &str) -> Result<(u64, u64), String> {
    if text.is_empty() || text.len() > MAX_OPTION_STR_LEN || text != text.trim() {
        return Err(format!("invalid --index-range {text:?}: expected compact LO..=HI (max {MAX_OPTION_STR_LEN} bytes)"));
    }
    let (lo, hi) = text.split_once("..=")
        .ok_or_else(|| format!("invalid --index-range {text:?}: expected LO..=HI"))?;
    let lo = parse_u64_num(lo).ok_or_else(|| format!("invalid lower bound in --index-range {text:?}; use unsigned decimal or 0x hex"))?;
    let hi = parse_u64_num(hi).ok_or_else(|| format!("invalid upper bound in --index-range {text:?}; use unsigned decimal or 0x hex"))?;
    if lo > hi { return Err(format!("invalid --index-range {text:?}: lower bound exceeds upper bound")); }
    Ok((lo, hi))
}

pub(super) fn parse_site_pc(text: &str) -> Result<PcSelector, String> {
    if text.len() > MAX_OPTION_STR_LEN {
        return Err(format!("invalid --site: expected compact PC (max {MAX_OPTION_STR_LEN} bytes)"));
    }
    if let Some((ctx, pc)) = text.split_once(':') {
        let context = parse_u64_num(ctx).and_then(|v| u32::try_from(v).ok())
            .ok_or_else(|| format!("invalid context in --site {text:?}"))?;
        let pc = ir_index::overlay::parse_address(pc).ok_or_else(|| format!("invalid address in --site {text:?}"))?;
        return Ok(PcSelector { pc, context: Some(context) });
    }
    PcSelector::parse(text).ok_or_else(|| format!("invalid --site {text:?}: expected hex PC[/ctxN] or CTX:PC"))
}

impl AuditRequest {
    pub(crate) fn validate(&self) -> Result<(), String> {
        if self.exclude_pointers && !matches!(self.mode, Mode::OutlierCallers) {
            return Err("--exclude-pointers requires --outlier-callers".into());
        }
        if !matches!(self.mode, Mode::ArithmeticAnomalies)
            && (self.per_function_ticks.is_some() || self.include_trap_guards || self.divisions_only)
        {
            return Err("--per-function-ticks, --include-trap-guards and --divisions-only require --arithmetic-anomalies".into());
        }
        if self.max_results.is_some_and(|n| !(1..=MAX_RESULTS).contains(&n)) {
            return Err(format!("max_results (--max-results) must be in 1..={MAX_RESULTS}"));
        }
        match self.mode {
            Mode::OutlierCallers => {
                if self.max_ticks.is_some() || self.max_functions.is_some() || !self.functions.is_empty()
                    || self.max_oob_indices.is_some() || self.site.is_some() || self.index_range.is_some()
                {
                    return Err("--outlier-callers accepts only --min-callers, --min-majority and --exclude-pointers in addition to common audit options".into());
                }
                if self.min_callers.is_some_and(|n| n < 2) || self.min_majority.is_some_and(|p| !(p > 0.5 && p <= 1.0)) {
                    return Err("min_callers (--min-callers) must be at least 2 and min_majority (--min-majority) must be greater than 0.5 and at most 1".into());
                }
            }
            Mode::ArithmeticAnomalies => {
                if self.min_majority.is_some() || self.min_callers.is_some()
                    || self.max_oob_indices.is_some() || self.site.is_some() || self.index_range.is_some()
                {
                    return Err("--arithmetic-anomalies does not accept --min-majority, --min-callers, --max-oob-indices, --site or --index-range".into());
                }
                let cap = self.max_functions.unwrap_or(16);
                if !(1..=MAX_FUNCTIONS).contains(&cap) || self.functions.len() > cap {
                    return Err(format!("max_functions (--max-functions) must be in 1..={MAX_FUNCTIONS} and cover all {} function selectors; the default is 16", self.functions.len()));
                }
                let ticks = Limits::default().max_ticks;
                if self.max_ticks.is_some_and(|n| !(1..=ticks).contains(&n)) {
                    return Err(format!("max_ticks (--max-ticks) must be in 1..={ticks}"));
                }
                if self.per_function_ticks == Some(0) {
                    return Err("per_function_ticks (--per-function-ticks) must be positive".into());
                }
            }
            Mode::RomTableTargets => {
                if self.min_majority.is_some() || self.min_callers.is_some()
                    || self.max_ticks.is_some() || self.max_functions.is_some()
                    || self.site.is_some() || self.index_range.is_some()
                {
                    return Err("--rom-table-targets accepts only --function and --max-oob-indices in addition to the image and common audit options".into());
                }
                if self.functions.len() > MAX_FUNCTIONS {
                    return Err(format!("at most {MAX_FUNCTIONS} function selectors supported"));
                }
                if self.max_oob_indices.is_some_and(|n| !(1..=MAX_OOB_INDICES).contains(&n)) {
                    return Err(format!("max_oob_indices (--max-oob-indices) must be in 1..={MAX_OOB_INDICES}"));
                }
            }
            Mode::BlastRadius => {
                if self.min_majority.is_some() || self.min_callers.is_some()
                    || self.max_ticks.is_some() || self.max_functions.is_some()
                    || self.max_oob_indices.is_some()
                {
                    return Err("--blast-radius accepts only --function, --site and --index-range in addition to common audit options".into());
                }
                if self.functions.len() != 1 {
                    return Err("--blast-radius requires exactly one --function selector".into());
                }
                if let Some(site) = &self.site { parse_site_pc(site)?; }
                if let Some(range) = &self.index_range { parse_index_range(range)?; }
            }
        }
        Ok(())
    }
}

pub(super) struct CliRequest {
    pub path: String,
    pub cache: Option<String>,
    pub image: image_bytes::Options,
    pub audit: AuditRequest,
}

pub(super) fn parse_cli(args: Vec<String>) -> Result<CliRequest, String> {
    let mut args = args.into_iter().peekable();
    let path = args.next().filter(|s| !s.starts_with('-')).ok_or(USAGE)?;
    let mut image = image_bytes::Options::default();
    let (mut cache, mut mode, mut format) = (None, None, None);
    let (mut max_results, mut min_callers, mut min_majority, mut max_functions, mut max_ticks) = (None, None, None, None, None);
    let (mut max_oob_indices, mut site, mut index_range) = (None, None, None);
    let mut exclude_pointers = false;
    let (mut per_function_ticks, mut include_trap_guards, mut divisions_only) = (None, false, false);
    let mut functions = Vec::new();
    while let Some(flag) = args.next() {
        if image.take(&flag, &mut args)? { continue; }
        let mut next = || value(&flag, &mut args);
        let bad = |_| format!("invalid value for {flag}; expected a positive decimal integer");
        let repeated = match flag.as_str() {
            "--outlier-callers" => mode.replace(Mode::OutlierCallers).is_some(),
            "--exclude-pointers" => std::mem::replace(&mut exclude_pointers, true),
            "--arithmetic-anomalies" => mode.replace(Mode::ArithmeticAnomalies).is_some(),
            "--rom-table-targets" => mode.replace(Mode::RomTableTargets).is_some(),
            "--blast-radius" => mode.replace(Mode::BlastRadius).is_some(),
            "--cache" => cache.replace(next()?).is_some(),
            "--format" => format.replace(match next()?.as_str() {
                "text" => TextFormat::Text, "json" => TextFormat::Json, _ => return Err("--format expects text or json".into()),
            }).is_some(),
            "--function" => { functions.push(next()?); continue; }
            "--limit" | "--witness-limit" | "--all-witnesses" =>
                return Err(format!("{flag} is a query option; audit uses --max-results N (1..={MAX_RESULTS})")),
            "--max-results" => max_results.replace(next()?.parse().map_err(bad)?).is_some(),
            "--min-callers" => min_callers.replace(next()?.parse().map_err(bad)?).is_some(),
            "--min-majority" => min_majority.replace(next()?.parse().map_err(|_| format!("invalid value for {flag}; use a fraction greater than 0.5 and at most 1, e.g. 0.85"))?).is_some(),
            "--max-functions" => max_functions.replace(next()?.parse().map_err(bad)?).is_some(),
            "--max-ticks" => max_ticks.replace(next()?.parse().map_err(bad)?).is_some(),
            "--per-function-ticks" => per_function_ticks.replace(next()?.parse().map_err(bad)?).is_some(),
            "--include-trap-guards" => std::mem::replace(&mut include_trap_guards, true),
            "--divisions-only" => std::mem::replace(&mut divisions_only, true),
            "--max-oob-indices" => max_oob_indices.replace(next()?.parse().map_err(bad)?).is_some(),
            "--site" => site.replace(next()?).is_some(),
            "--index-range" => index_range.replace(next()?).is_some(),
            _ => return Err(format!("unknown audit option {flag}; try custom-ir help audit")),
        };
        if repeated { return Err(format!("repeated or conflicting {flag}")); }
    }
    let audit = AuditRequest { mode: mode.ok_or(USAGE)?, format: format.unwrap_or_default(), max_results,
        per_function_ticks, include_trap_guards, divisions_only,
        min_majority, min_callers, exclude_pointers, functions, max_functions, max_ticks, max_oob_indices, site, index_range };
    audit.validate()?;
    if matches!(audit.mode, Mode::OutlierCallers | Mode::BlastRadius) && image.is_set() {
        return Err("--outlier-callers and --blast-radius use only the index; omit the image and its options".into());
    }
    Ok(CliRequest { path, cache, image, audit })
}

#[test]
fn query_pc_selectors_round_trip_without_guessing_a_mode() -> Result<(), String> {
    use ir_analysis::Pc;

    let mut seed = 0xab05_e017_11cd_63b7u64;
    for i in 0..256 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let context = [0, 1, u32::MAX, seed as u32][i % 4];
        let pc = Pc(context, seed);
        let printed = pc.to_string();
        let selector = PcSelector::parse(&printed).expect("query PC");
        assert_eq!(selector.to_string(), printed);
        assert_eq!(selector.context, Some(context));
        assert_eq!(selector.resolve(7), pc);
        assert_eq!(crate::why::pc_selector(&printed), Some(selector));
        assert_eq!(parse_site_pc(&printed)?, selector);
        assert_eq!(parse_site_pc(&format!("{context}:{seed:#x}"))?, selector);
        let plain = parse_site_pc(&format!("{seed:#x}"))?;
        assert_eq!(plain.context, None);
        assert_eq!(plain.resolve(7), Pc(7, seed));
        assert_eq!(selector.arm(), selector);
        assert_eq!(plain.arm().resolve(7), Pc(if seed & 1 == 0 { 7 } else { arch_common::registers::gba::THUMB.0 }, seed & !1));
        let short = PcSelector { pc: seed & 0xffff_ffff, context: Some(context) };
        let extended = short.mips()?;
        assert_eq!(extended.resolve(7), Pc(context, seed as i32 as i64 as u64));
        assert_eq!(extended.mips()?, extended);
    }
    assert!(parse_site_pc("0x180000000/ctx0")?.mips().is_err());
    for bad in ["0x1000/ctx+1", "0x1000/ctx", "0x1000/ctx-1", "0x1000/ctx4294967296", "0x1000/ctx1/ctx0"] {
        assert!(parse_site_pc(bad).is_err());
        assert!(crate::why::pc_selector(bad).is_none());
        assert!(PcSelector::function(bad).is_err());
        assert!(PcSelector::function(&format!("callee@{bad}")).is_err());
    }
    assert!(parse_site_pc("0x08000101/ctx0")?.instruction("gba").is_err());
    assert_eq!(parse_site_pc("0x08000101")?.instruction("gba")?, parse_site_pc("0x08000100/ctx1")?);
    Ok(())
}
