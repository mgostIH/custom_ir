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
Usage: custom-ir audit INDEX --outlier-callers [OPTIONS]
       custom-ir audit INDEX --blast-radius --function TARGET [OPTIONS]
       custom-ir audit INDEX --arithmetic-anomalies IMAGE [OPTIONS]
       custom-ir audit INDEX --rom-table-targets IMAGE [OPTIONS]

Check one kind of indexed evidence. Findings do not change the exit status.
Example: custom-ir audit app.index --outlier-callers --max-results 20

All modes:
  --cache FILE        Read a query cache checked against INDEX.
  --format text|json  Write a text report (default) or JSON to stdout.
  --max-results N     Limit displayed findings, not work (default 128, 1 to 4096).
                      Separate lists can each reach this limit.
  TARGET is a function name, 0xPC[/ctxN] or NAME@0xPC[/ctxN].

Index only:
  --outlier-callers   Find constant arguments outside the narrowest unsigned
                      interval covering a majority of direct callers per input
                      register. Ties are joined. Each caller votes once; unknown
                      arguments count in the denominator but cannot vote.
                      This is not a precondition. Limit: 1000000 direct sites.
    --min-majority P  Required fraction (default 0.85; 0.5 < P <= 1).
    --min-callers N   Minimum distinct callers (default 4, minimum 2).
    --exclude-pointers
                      Skip groups with a constant matching code or data addresses.
                      A range match does not establish a pointer type.

  --blast-radius      Find globals and pointer cells overlapped by bounded writes
                      of one function, including delegated writes, and list readers.
                      Stride gaps matter. Incomplete coverage cannot rule out overlap.
    --site 0xPC[/ctxN]     Restrict writes to this instruction (also CTX:PC).
    --index-range LO..=HI  Replace bounds on strided writes with this inclusive
                           range of indices, not bytes (unsigned decimal or 0x hex).

Matching image required:
  IMAGE is --elf FILE, --pe FILE, --n64 ROM or --real [DIR] (matched GBA ELF
  and ROM; omit DIR for the configured checkout or use --real --checkout DIR).
  --base HEX sets the ELF PIE or PE load address (defaults: 0x555555554000 for
  PIE, preferred base for PE). Repeat --function TARGET to restrict either scan;
  otherwise scan eligible indexed bodies.

  --arithmetic-anomalies
      Lift functions again to find impossible branch edges and replayed division
      or remainder by zero. Skip failed, declared and open bodies. Only closed
      flat-memory exclusions are unconditional. Direct-call results assume private
      stack slots, indexed normal returns and no re-entry before continuation.
      Caller and return ranges require matching immutable bytes and code.
    --max-functions N  Inspect up to N bodies (default 16, 1 to 1024). Must cover
                       all selectors. Try up to 4 times N lifts, or 16 times N
                       with --divisions-only. At most 16 branches and 16 division
                       sites per body. Solver calls: 16 times N, minimum 512.
    --max-ticks N      Total solver budget in ticks (default 2000000, 1 to 200000000).
    --per-function-ticks N
                       Positive share of that budget per function (default 250000
                       for sweeps, full budget with selectors or --max-functions 1).
    --include-trap-guards
                       Also check branches guarding against memory faults.
    --divisions-only   Skip branches and bodies with direct calls. Only bodies
                       with division or remainder sites count toward the limit.

  --rom-table-targets
      Look for writable RAM targets in read-only dispatch tables beyond the
      recorded upper bound. Unknown bounds are counted, not scanned.
    --max-oob-indices N   Probe up to N indices past each table (default 64,
                          1 to 4096). Check at most 65536 entries overall.
                          Up to 1024 --function selectors are allowed.";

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
                let image = bound.ok_or("--arithmetic-anomalies requires a matching image: --elf FILE, --pe FILE, --real [DIR] or --n64 ROM")?;
                // CLI and MCP both prove against the machine image alone.
                // A server's project may label the index, not change SAT premises.
                if image.project_data.is_some() {
                    return guest::with_image(image.image, None, None, |bare| self.execute(session, Some(bare), out));
                }
                if matches!(image.image.bytes(), ImageBytes::Gba { .. }) && image.cartridge.is_none() {
                    return Err("--arithmetic-anomalies requires a matched cartridge ELF and ROM; pass their directory with --real DIR".into());
                }
                image.image.check_index(session.header())?;
                let request = arithmetic::AuditRequest {
                    functions: &self.functions, max_functions:self.max_functions, max_ticks:self.max_ticks,
                    per_function_ticks:self.per_function_ticks, divisions_only:self.divisions_only,
                    include_trap_guards:self.include_trap_guards,
                };
                let report = ir_sdk::verify::audit_arithmetic(session, image.image, &request, limit)
                    .map_err(|e| e.to_string())?;
                render::arithmetic(out, self.format, report)
            }
            Mode::RomTableTargets => {
                let image = bound.ok_or("--rom-table-targets requires a matching guest image: --elf FILE, --pe FILE, --real [DIR] or --n64 ROM")?;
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
