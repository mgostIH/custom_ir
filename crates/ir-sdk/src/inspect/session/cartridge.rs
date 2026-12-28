use arch_common::{Lifted, Lifter, Window, registers::gba::THUMB};
use gba_image::{ExecutableRom, ROM};
use ir_analysis::view::ExecutableMap;
use ir_core::provenance::Address;
use ir_report::dossier::ImageMapping;
use std::collections::{BTreeMap, BTreeSet};
pub(super) const QUERY_LABEL: &str = "GBA cartridge ELF";
pub(super) const QUERY_ORIGIN: &str = "GBA cartridge ROM; reachable code restricted to allocated executable ELF sections and ARM/Thumb mappings; data mappings and cartridge header not executable; readonly bytes cross-checked with ELF, excluding first 0x100 cartridge bytes";

/// Cartridge file-to-address identity for the modes the ELF admits.
pub(super) fn cartridge_mappings(cartridge: &ExecutableRom<'_, '_>) -> Vec<ImageMapping> {
    cartridge
        .code_contexts()
        .into_iter()
        .map(|context| ImageMapping {
            guest: Address { context, pc: ROM },
            file_offset: 0,
            len: cartridge.rom_len(),
        })
        .collect()
}

pub(crate) fn cartridge_code(
    cartridge: &ExecutableRom<'_, '_>,
) -> Vec<ir_analysis::project::CodeRange> {
    cartridge
        .code_ranges()
        .map(|(start, end)| ir_analysis::project::CodeRange {
            context: start.context.0,
            start: start.pc,
            end,
        })
        .collect()
}

pub(super) fn cartridge_scopes(
    catalog: &BTreeMap<Address, (String, u64)>,
) -> Vec<(ir_analysis::Pc, u64, u64)> {
    catalog
        .iter()
        .filter(|(_, (_, len))| *len != 0)
        .map(|(&at, (_, len))| (at.into(), at.pc, at.pc.saturating_add(*len)))
        .collect()
}

pub(crate) fn cartridge_map<'a>(
    cartridge: &ExecutableRom<'_, 'a>,
    catalog: &BTreeMap<Address, (String, u64)>,
    options: &super::Options,
) -> Result<ExecutableMap<'a>, String> {
    let code = ExecutableMap::new(cartridge.image_bytes(), cartridge.code_windows())?;
    Ok(if options.indexed_listing() {
        code.with_scopes(cartridge_scopes(catalog))
    } else {
        code
    })
}

pub(super) const ORIGIN: &str = "raw cartridge at 0x08000000; explicit roots and direct exits, or project-declared code; no ELF or reliable inferred code/data map; unconfirmed indirect targets and the cartridge header are not decoded; first 0x100 bytes are not folded";
pub(super) fn root_name(
    address: Address,
    project: Option<&ir_analysis::project::Project>,
) -> String {
    let isa = if address.context == THUMB {
        "thumb"
    } else {
        "arm"
    };
    project
        .and_then(|p| p.function_name(address))
        .map_or_else(|| format!("{isa}_entry_{:08x}", address.pc), str::to_owned)
}

pub(super) struct Decoder<'a> {
    bytes: &'a [u8],
    admitted: BTreeSet<Address>,
    project: Option<&'a ir_analysis::project::Project>,
}

impl<'a> Decoder<'a> {
    pub(super) fn for_root(
        bytes: &'a [u8],
        root: Address,
        project: Option<&'a ir_analysis::project::Project>,
    ) -> Self {
        Self {
            bytes,
            admitted: BTreeSet::from([root]),
            project: project.filter(|p| !p.manifest.code.is_empty()),
        }
    }
}

impl Decoder<'_> {
    fn window(&self, address: Address) -> Option<Window<'_>> {
        // The root's mode is not a property of the cartridge: an admitted `bx`
        // or a declared Thumb extent can switch the instruction context.
        ir_image::raw_cartridge_window(self.bytes, address, None)
    }

    pub(super) fn decode(
        &mut self,
        address: Address,
        lifter: &dyn Lifter,
    ) -> Result<Option<Lifted>, String> {
        if !self.admitted.contains(&address)
            && !self.project.is_some_and(|p| p.admits_code(address, 1))
        {
            return Ok(None);
        }
        let Some(window) = self.window(address) else {
            return Ok(None);
        };
        let unit = lifter.lift(window)?;
        if self.project.is_some_and(|p| {
            !p.manifest.code.is_empty() && !p.admits_code(address, unit.len as u64)
        }) {
            return Ok(None);
        }
        // Unlike an ELF, a raw image does not establish that a candidate from
        // table/value/SAT analysis is executable. Only explicit roots and
        // machine exits known from an individual admitted instruction are seeds.
        let (_, exits) = ir_passes::cfg::window_exits(address, &unit)?;
        self.admitted
            .extend(exits.into_iter().map(|(_, target)| target));
        if let Some(call) = unit.exits.direct_call() {
            self.admitted.extend([call.target, call.resume]);
        }
        Ok(Some(unit))
    }
}
