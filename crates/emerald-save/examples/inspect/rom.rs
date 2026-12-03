use std::{collections::{BTreeMap, BTreeSet}, fs, io::Write, path::Path};

use arch_common::{Lifted, Lifter, Window, image_sha1};
use arch_gba::{AAPCS, ARM, Gba, THUMB, assume_aligned_loads};
use emerald_save::cartridge::{FOLDABLE_START, HEADER_END, OVERLAY_START, ROM, ROM_END, entry_address};
use ir_analysis::{dossier::{Image, ImageMapping}, frame::FrameContract};
use ir_core::{ast::ContextId, provenance::Address};

use super::{Inspection, options::Options, target::{Target, hex_digest}};

struct Decoder<'a> {
    bytes: &'a [u8],
    mode: ContextId,
    admitted: BTreeSet<Address>,
}

impl Decoder<'_> {
    fn window(&self, address: Address) -> Option<Window<'_>> {
        let width = if self.mode == THUMB { 2 } else { 4 };
        if address.context != self.mode || !address.pc.is_multiple_of(width) { return None; }
        let offset = usize::try_from(address.pc.checked_sub(ROM)?).ok()?;
        let bytes = if address.pc == ROM && self.mode == ARM {
            self.bytes.get(..(OVERLAY_START - ROM) as usize)?
        } else if address.pc >= HEADER_END {
            self.bytes.get(offset..)?
        } else {
            return None;
        };
        (bytes.len() >= width as usize).then_some(Window { address, bytes })
    }

    fn decode(&mut self, address: Address, lifter: &dyn Lifter) -> Result<Option<Lifted>, String> {
        if !self.admitted.contains(&address) { return Ok(None); }
        let Some(window) = self.window(address) else { return Ok(None); };
        let unit = lifter.lift(window)?;
        // Unlike an ELF, a raw image does not establish that a candidate from
        // table/value/SAT analysis is executable. Only explicit roots and
        // machine exits known from an individual admitted instruction are seeds.
        let (_, exits) = ir_passes::cfg::window_exits(address, &unit)?;
        self.admitted.extend(exits.into_iter().map(|(_, target)| target));
        if let Some(call) = unit.direct_call {
            self.admitted.extend([call.target, call.resume]);
        }
        Ok(Some(unit))
    }
}

pub(super) fn run(path: &Path, options: &Options, out: &mut impl Write) -> Result<(), String> {
    let mode = options.mode.ok_or("raw ROM requires an explicit ARM or Thumb mode")?;
    let bytes = fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
    if bytes.len() as u64 > ROM_END - ROM {
        return Err("ROM exceeds the primary Game Pak window".into());
    }
    let mut decoder = Decoder { bytes: &bytes, mode, admitted: BTreeSet::new() };
    let mut names = BTreeMap::new();
    let mut roots = Vec::new();
    for &tagged in &options.entries {
        let address = entry_address(tagged, mode)?;
        if decoder.window(address).is_none() {
            return Err(format!("entry {tagged:#010x} is outside file-backed raw ROM code for the selected mode (absolute Game Pak addresses only, no cartridge header)"));
        }
        if decoder.admitted.insert(address) {
            roots.push(address);
            let isa = if mode == THUMB { "thumb" } else { "arm" };
            names.insert(address, format!("{isa}_entry_{:08x}", address.pc));
        }
    }
    let mut readonly = Vec::new();
    if let Some(data) = bytes.get((FOLDABLE_START - ROM) as usize..).filter(|data| !data.is_empty()) {
        readonly.push((FOLDABLE_START, data));
    }
    let mappings = [ImageMapping { guest: Address { context: mode, pc: ROM }, file_offset: 0, len: bytes.len() as u64 }];
    let digest = hex_digest(image_sha1(&bytes));
    let aligned = assume_aligned_loads();
    let lifter: &dyn Lifter = if options.assume_aligned_loads { &aligned } else { &Gba };
    super::inspect(out, options, Inspection {
        label: &format!("raw GBA ROM {}", path.display()), target: Target::Gba,
        abi: &AAPCS, names: &names, roots: &roots,
        image: Image {
            origin: "raw cartridge at 0x08000000; explicit entry mode and direct same-mode exits only; no ELF or reliable code/data map; unconfirmed indirect targets and the cartridge header are not decoded; first 0x100 bytes are not folded",
            digest: Some(&digest), mappings: &mappings, readonly: &readonly,
        },
        frame: FrameContract::AbiPrivateLocals,
    }, |address| decoder.decode(address, lifter), false)
}
