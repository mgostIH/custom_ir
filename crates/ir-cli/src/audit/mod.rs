//! Index-backed statistics, bounded SAT arithmetic/branch proofs, ROM-table target
//! checks, and stride-preserving global write blast-radius queries.
use ir_image::ImageBytes;
use std::io::Write;

use ir_index::{WorkspaceSession, audit::{blast_radius, outlier_callers}};
use serde::{Deserialize, Serialize};

use crate::{check::BoundImage, guest};
use request::{parse_index_range, parse_site_pc};

use ir_workbench::claim::arithmetic;
mod render;
mod request;
mod rom_tables;

pub(super) use request::AuditRequest;

pub(super) const USAGE: &str = "\
Usage: custom-ir audit INDEX --outlier-callers [--min-majority P] [--min-callers N] [--exclude-pointers]
       custom-ir audit INDEX --arithmetic-anomalies ((--elf|--pe) PATH [--base HEX] | --real [PATH] | --n64 PATH)
                       [--function SELECTOR ...] [--max-functions N] [--max-ticks N]
                       [--per-function-ticks N] [--include-trap-guards] [--divisions-only]
       custom-ir audit INDEX --rom-table-targets ((--elf|--pe) PATH [--base HEX] | --real [PATH] | --n64 PATH)
                       [--function SELECTOR ...] [--max-oob-indices N]
       custom-ir audit INDEX --blast-radius --function SELECTOR
                       [--site 0xPC[/ctxN]] [--index-range LO..=HI]
All: [--cache QIDX] [--max-results N] [--format text|json]

--real DIR accepts a matched cartridge pair (also --real --checkout DIR; omit DIR to use the configured checkout).
Outliers: narrowest inclusive unsigned interval covering P (default 0.85,
0.5 < P <= 1) of at least N (default 4) distinct known direct callers per
callee input register. Ties are joined. Only exact indexed constants give site
intervals; unknowns count in the denominator. This is not a precondition.
Pointer tags are range matches, not types. --exclude-pointers skips groups
with a known constant in a mapped code or data range.

Arithmetic anomalies: dead conditional edges (UNSAT) and reachable division or
modulo by zero (SAT with ir-eval replay verification). Re-lift the matching
image (--real DIR requires the matched cartridge ELF and ROM). Skip declared
bodies and open CFGs. Check up to 16 branches and 16 div/rem ops per function
in context/PC order within each body. Prefer candidates with observed caller
ranges, scheduling smaller CFGs first within a sweep. Only closed flat-memory
exclusions are unconditional. Direct-call
proofs assume private stack slots, indexed normal returns and no re-entry
before the continuation. Numeric premises require matching immutable bytes
and code admission.
Default 16 functions (max 1024), 2000000 SAT ticks across the request.
The request allows 16 solver calls per requested function, minimum 512, max 16384.
Sweeps allow 250000 ticks per function by default; explicit selectors or a
one-function limit use the full allowance. --include-trap-guards includes
ISA memory-fault branches. --divisions-only checks only div/rem sites and
counts only bodies containing such sites toward the function limit.

ROM-table targets: scan indexed read-only dispatch tables over up to N
(default 64, max 4096) out-of-range indices and flag decoded entries landing
in writable RAM regions.

Blast radius: intersect bounded writes of --function (preserving stride gaps;
failing closed on unbounded writes) against the indexed global RAM map and
report overlapped globals and downstream readers.
All audit modes use --max-results N (default 128, range 1..=4096).";

pub(super) const MAX_FUNCTIONS: usize = 1024;
pub(super) const MAX_RESULTS: usize = 4096;
pub(super) const MAX_OOB_INDICES: usize = 4096;

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Mode { OutlierCallers, ArithmeticAnomalies, RomTableTargets, BlastRadius }

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let request::CliRequest { path, cache, image, audit } = request::parse_cli(args)?;
    let mut session = crate::query::open(&path, cache.as_deref())?;
    match image.load()? {
        Some(image) => guest::with_image(&image, None, None, |bound| audit.execute(&mut session, Some(bound), out)),
        None => audit.execute(&mut session, None, out),
    }
}

impl AuditRequest {
    pub(super) fn execute(&self, session: &mut WorkspaceSession, bound: Option<&BoundImage<'_, '_>>, out: &mut impl Write)
        -> Result<(), String> {
        let limit = self.max_results.unwrap_or(128);
        match self.mode {
            Mode::OutlierCallers => {
                let report = outlier_callers(session.report_snapshot()?, self.min_callers.unwrap_or(4),
                    self.min_majority.unwrap_or(0.85), limit, self.exclude_pointers)?;
                render::outliers(out, self.format, report)
            }
            Mode::ArithmeticAnomalies => {
                let image = bound.ok_or("arithmetic anomaly proofs require a matching guest image")?;
                // CLI and MCP both prove against the machine image alone.
                // A server's project may label the index, not change SAT premises.
                if image.project_data.is_some() {
                    return guest::with_image(image.image, None, None, |bare| self.execute(session, Some(bare), out));
                }
                if matches!(image.image.bytes(), ImageBytes::Gba { .. }) && image.cartridge.is_none() {
                    return Err("arithmetic anomaly audit requires a matched cartridge ELF and ROM".into());
                }
                image.image.check_index(session.header())?;
                let request = arithmetic::AuditRequest {
                    functions: &self.functions, max_functions:self.max_functions, max_ticks:self.max_ticks,
                    per_function_ticks:self.per_function_ticks, divisions_only:self.divisions_only,
                    include_trap_guards:self.include_trap_guards,
                };
                let report = arithmetic::branches(session, image.image, &request, limit)?;
                render::arithmetic(out, self.format, report)
            }
            Mode::RomTableTargets => {
                let image = bound.ok_or("--rom-table-targets requires a matching guest image")?;
                image.image.check_index(session.header())?;
                let report = rom_tables::scan(session, image, &self.functions, self.max_oob_indices.unwrap_or(64), limit)?;
                render::rom_tables(out, self.format, report)
            }
            Mode::BlastRadius => {
                let entry = session.select_entry(&self.functions[0], None)?;
                let range = self.index_range.as_deref().map(parse_index_range).transpose()?;
                let index = session.report_snapshot()?;
                let site = self.site.as_deref().map(|s| ir_index::GuestSite::resolve(
                    index.header.guest_abi().ok_or("unknown guest ABI")?, parse_site_pc(s)?).map(ir_index::GuestSite::selector))
                    .transpose()?.map(|s| s.resolve(entry.0));
                let report = blast_radius(index, entry, site, range, limit)?;
                render::blast_radius(out, self.format, report)
            }
        }
    }
}
