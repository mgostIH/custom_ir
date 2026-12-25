use arch_common::MachineTarget;
use std::{collections::{BTreeMap, BTreeSet}, io::Write, path::Path};

use arch_common::{Lifted, Lifter, Window};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::{ARM, THUMB};
use arch_gba::{Gba, assume_aligned_loads};
use gba_image::{ROM, entry_address};
use ir_report::{dossier::Image, dossier::ImageMapping};
use ir_analysis::frame::FrameContract;
use ir_core::{ast::ContextId, provenance::Address};

use super::{Inspection, options::Options};

pub(super) const ORIGIN: &str = "raw cartridge at 0x08000000; explicit roots and direct exits, or project-declared code; no ELF or reliable inferred code/data map; unconfirmed indirect targets and the cartridge header are not decoded; first 0x100 bytes are not folded";

pub(super) const RAW_ROM_SYMBOL: &str = "A raw ROM has no symbol table. Use --real DIR with a matched ELF and ROM for --symbol, \
    --rom FILE --entry ADDR with --thumb or --arm, or --project DIR to inspect project roots without --symbol. \
    Raw ROM projects accept --symbol only for directional slicing or specialization.";

pub(super) fn label(path: &Path) -> String { format!("raw GBA ROM {}", path.display()) }

pub(super) fn root_name(address: Address, project: Option<&ir_analysis::project::Project>) -> String {
    let isa = if address.context == THUMB { "thumb" } else { "arm" };
    project.and_then(|p| p.function_name(address))
        .map_or_else(|| format!("{isa}_entry_{:08x}", address.pc), str::to_owned)
}

pub(super) struct Decoder<'a> {
    bytes: &'a [u8],
    mode: Option<ContextId>,
    admitted: BTreeSet<Address>,
    project: Option<&'a ir_analysis::project::Project>,
}

impl<'a> Decoder<'a> {
    pub(super) fn for_root(bytes: &'a [u8], root: Address) -> Self {
        Self { bytes, mode: Some(root.context), admitted: BTreeSet::from([root]), project: None }
    }
}

impl Decoder<'_> {
    pub(super) fn decode_ranges(&self) -> Vec<ir_analysis::project::CodeRange> {
        ir_image::raw_cartridge_ranges(self.bytes.len(), self.mode)
    }

    fn window(&self, address: Address) -> Option<Window<'_>> {
        ir_image::raw_cartridge_window(self.bytes, address, self.mode)
    }

    pub(super) fn decode(&mut self, address: Address, lifter: &dyn Lifter) -> Result<Option<Lifted>, String> {
        if !self.admitted.contains(&address) && !self.project.is_some_and(|p| p.admits_code(address,1)) { return Ok(None); }
        let Some(window) = self.window(address) else { return Ok(None); };
        let unit = lifter.lift(window)?;
        if self.project.is_some_and(|p| !p.manifest.code.is_empty() && !p.admits_code(address,unit.len as u64)) {
            return Ok(None);
        }
        // Unlike an ELF, a raw image does not establish that a candidate from
        // table/value/SAT analysis is executable. Only explicit roots and
        // machine exits known from an individual admitted instruction are seeds.
        let (_, exits) = ir_passes::cfg::window_exits(address, &unit)?;
        self.admitted.extend(exits.into_iter().map(|(_, target)| target));
        if let Some(call) = unit.exits.direct_call() {
            self.admitted.extend([call.target, call.resume]);
        }
        Ok(Some(unit))
    }
}

pub(super) fn run(path: &Path, options: &mut Options, out: &mut impl Write) -> Result<(), String> {
    let started=std::time::Instant::now();
    let mode=options.mode;
    let bytes = ir_core::io::read_file(path, gba_image::MAX_ROM_BYTES)
        .map_err(|error| format!("{}: {error}", path.display()))?;
    let admitted = ir_image::admit_cartridge(bytes, None, Default::default(), ir_image::AdmissionPolicy::AllowRawCartridge)
        .map_err(|error| error.to_string())?;
    options.bind(ir_workbench::workspace::Identity::image(&admitted))?;
    let ir_image::ImageBytes::Gba { rom: bytes, .. } = admitted.bytes() else { unreachable!() };
    let mut decoder = Decoder { bytes, mode, admitted: BTreeSet::new(), project:options.project.as_ref() };
    let mut names = BTreeMap::new();
    let mut roots = Vec::new();
    let selected = options.directional_or_specialized() && (!options.entries.is_empty() || !options.symbols.is_empty());
    let mut entries = options.entries.iter().map(|entry| {
        let mode = entry.selector().context.map(ContextId).ok_or("an untagged raw --entry needs --thumb or --arm, or an explicit /ctx1 (Thumb) or /ctx0 (ARM) suffix")?;
        entry_address(entry.code().address().pc, mode)
    }).collect::<Result<Vec<_>, String>>()?;
    for symbol in &options.symbols {
        let project = options.project.as_ref().filter(|_| selected).ok_or(RAW_ROM_SYMBOL)?;
        let mut matches = project.entries.keys().copied().filter(|&at| project.function_name(at) == Some(symbol));
        let at = matches.next().ok_or_else(|| format!("unknown project entry {symbol:?}"))?;
        if matches.next().is_some() { return Err(format!("ambiguous project entry {symbol:?}")); }
        if mode.is_some_and(|mode| mode != at.context) { return Err(format!("wrong mode for project entry {symbol:?}")); }
        entries.push(at);
    }
    if let Some(project)=options.project.as_ref().filter(|_| options.export_ir.is_none() && !selected) {
        for (&address,name) in &project.entries {
            if decoder.window(address).is_none() || (!project.manifest.code.is_empty() && !project.admits_code(address,1)) {
                return Err(format!("project entry {} outside admitted raw ROM code; check the ROM mapping, project code ranges and ARM/Thumb mode", ir_analysis::Pc::from(address)));
            }
            decoder.admitted.insert(address);
            roots.push(address);
            names.insert(address,name.clone());
        }
    }
    for address in entries {
        if decoder.window(address).is_none() {
            return Err(format!("entry {:#010x} is outside file-backed raw ROM code for the selected mode; use an absolute Game Pak address aligned for that mode from 0x080000c0 onward, or the initial ARM instruction at 0x08000000", address.pc));
        }
        if decoder.admitted.insert(address) {
            roots.push(address);
            names.insert(address, root_name(address, options.project.as_ref()));
        }
    }
    if roots.is_empty() { return Err("raw ROM requires an explicit --entry HEX with --arm or --thumb, or a --project DIR with code entries".into()); }
    let readonly = admitted.static_dispatch();
    let mappings:Vec<_>=[ARM,THUMB].into_iter().filter(|&ctx|mode.is_none_or(|m|m==ctx)).map(|context|
        ImageMapping { guest: Address { context, pc: ROM }, file_offset: 0, len: bytes.len() as u64 }).collect();
    let code = decoder.decode_ranges();
    let admission = super::DecodeAdmission::ranges(&code);
    let aligned = assume_aligned_loads();
    let lifter: &dyn Lifter = if options.assume_aligned_loads { &aligned } else { &Gba };
    let image=Image {
        origin: ORIGIN,
        readonly_contract: Default::default(),
        digest:Some(admitted.digest()),mappings:&mappings,readonly:readonly.spans(),
        placement: ir_index::ImagePlacement::Cartridge { load_base: ROM },
    };
    if options.index.index_out.is_some() {
        // Each root's discovery admits only that root: one discovery at a time.
        let decoder = std::sync::Mutex::new(&mut decoder);
        return super::index::build(out,options,super::index::Input {target:MachineTarget::GBA,abi:&AAPCS,
            // A raw cartridge supplies no independent function boundary catalog.
            verified_entry: &|_| false,
            entry_coverage:false,
            decode_admission: admission,
            image,roots:names.clone(),names:&names,objects:Vec::new(),start:started,extent:(0,0),exports:Vec::new(),imports:Vec::new(),dispatch_data:&[],data_ranges:&[],initial_data:&[],leaf_vtables:None,rtti_truncated:false,local_tables:None},false,|root, at| {
            let mut decoder = decoder.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
            if root==at { decoder.admitted.clear(); decoder.admitted.insert(root); }
            decoder.decode(at,lifter)
        });
    }
    let callee_index = super::load_index(options, MachineTarget::GBA, image.digest, image.placement)?;
    super::inspect(out, options, Inspection {
        label: &label(path), target: MachineTarget::GBA,
        abi: &AAPCS, names: &names, roots: &roots, image, frame: FrameContract::AbiPrivateLocals,
        decode_admission: Some(admission),
        initial_data: &[],
        // The index's roots are the explicit entries: the same tail calls live.
        index: callee_index.as_ref(), starts: &|at| names.contains_key(&at)
            || options.project.as_ref().is_some_and(|p| p.entries.contains_key(&at)),
        local_tables: None,
        same_function: None,
        resources: None,
    }, |address| decoder.decode(address, lifter), false)
}
