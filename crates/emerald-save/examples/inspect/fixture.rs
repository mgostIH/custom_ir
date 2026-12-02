use std::collections::BTreeMap;

use arch_common::{Abi, Lifter, Window};
use arch_gba::{AAPCS, ARM, Gba, THUMB};
use arch_x86::{LONG, SYSV, assume_canonical_memory_and_control_targets};
use ir_core::{ast::ContextId, provenance::Address};

macro_rules! corpus {
    ($mode:literal) => {
        (
            include_str!(concat!(
                "../../../ir-analysis/tests/fixtures/inspect-",
                $mode,
                ".hex"
            )),
            include_str!(concat!(
                "../../../ir-analysis/tests/fixtures/inspect-",
                $mode,
                ".map"
            )),
        )
    };
}

pub(super) fn run(mode: Option<&str>) -> Result<(), String> {
    match mode {
        None => {
            for mode in ["arm", "thumb", "x86"] {
                run(Some(mode))?;
            }
            Ok(())
        }
        Some("arm") => run_one("arm", ARM, &AAPCS, 4, Gba, corpus!("arm")),
        Some("thumb") => run_one("thumb", THUMB, &AAPCS, 2, Gba, corpus!("thumb")),
        // In this fixture, valid input objects and the stack occupy canonical
        // ranges, and calls/returns and the immutable jump table target canonical code.
        Some("x86") => run_one(
            "x86",
            LONG,
            &SYSV,
            1,
            assume_canonical_memory_and_control_targets(),
            corpus!("x86"),
        ),
        Some(mode) => Err(format!(
            "unknown fixture architecture {mode:?}; expected arm, thumb or x86"
        )),
    }
}

fn run_one(
    mode: &str,
    context: ContextId,
    abi: &Abi<'_>,
    instruction_alignment: u64,
    lifter: impl Lifter,
    (hex, manifest): (&str, &str),
) -> Result<(), String> {
    let image = hex
        .split_ascii_whitespace()
        .map(|pair| u8::from_str_radix(pair, 16))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|error| format!("invalid {mode} fixture bytes: {error}"))?;
    let mut lines = manifest.lines();
    let base = lines
        .next()
        .and_then(|line| line.strip_prefix("image "))
        .and_then(parse_pc)
        .ok_or_else(|| format!("missing {mode} fixture image base"))?;
    let mut names = BTreeMap::new();
    let mut roots = Vec::new();
    let mut code = Vec::new();
    let mut readonly = Vec::new();
    for line in lines {
        let invalid = || format!("invalid {mode} fixture manifest record: {line:?}");
        let mut words = line.split_ascii_whitespace();
        let kind = words.next().ok_or_else(invalid)?;
        let start = words.next().and_then(parse_pc).ok_or_else(invalid)?;
        let end = words.next().and_then(parse_pc).ok_or_else(invalid)?;
        let offset = |pc: u64| pc.checked_sub(base).and_then(|n| usize::try_from(n).ok());
        let bytes = image
            .get(offset(start).ok_or_else(invalid)?..offset(end).ok_or_else(invalid)?)
            .filter(|bytes| !bytes.is_empty())
            .ok_or_else(invalid)?;
        let address = Address { context, pc: start };
        match kind {
            "fn" | "root" | "object" => {
                let name = words.next().ok_or_else(invalid)?;
                names.insert(address, name.to_owned());
                if kind == "root" {
                    roots.push(address);
                }
            }
            "code" => code.push((start, bytes)),
            "readonly" => readonly.push((start, bytes)),
            _ => return Err(invalid()),
        }
        if words.next().is_some() {
            return Err(invalid());
        }
    }
    if roots.is_empty() {
        return Err(format!("missing {mode} fixture root"));
    }
    super::inspect(
        &format!("fixture {mode}"),
        abi,
        &names,
        &roots,
        &readonly,
        |address| {
            if address.context != context || !address.pc.is_multiple_of(instruction_alignment) {
                return Ok(None);
            }
            for (start, bytes) in &code {
                if let Some(window) = address
                    .pc
                    .checked_sub(*start)
                    .and_then(|n| usize::try_from(n).ok())
                    .and_then(|offset| bytes.get(offset..))
                    .filter(|window| !window.is_empty())
                {
                    return lifter
                        .lift(Window {
                            address,
                            bytes: window,
                        })
                        .map(Some);
                }
            }
            Ok(None)
        },
    )
}

fn parse_pc(text: &str) -> Option<u64> {
    u64::from_str_radix(text, 16).ok()
}
