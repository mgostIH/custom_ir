use std::{collections::{BTreeMap, BTreeSet}, fs, io::Write, path::Path};

use arch_common::{Lifted, Lifter, Window, image_sha1};
use arch_gba::{AAPCS, ARM, Gba, THUMB, assume_aligned_loads};
use gba_image::{FOLDABLE_START, HEADER_END, OVERLAY_START, ROM, ROM_END, entry_address};
use ir_report::{dossier::Image, dossier::ImageMapping};
use ir_analysis::frame::FrameContract;
use ir_core::{ast::ContextId, provenance::Address};

use super::{Inspection, options::Options, target::{Target, hex_digest}};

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
        use ir_analysis::project::CodeRange;
        let mut code = Vec::new();
        let end = ROM + self.bytes.len() as u64;
        if self.mode.is_none_or(|mode| mode == ARM) && end >= OVERLAY_START {
            code.push(CodeRange { context: ARM.0, start: ROM, end: OVERLAY_START });
        }
        code.extend([ARM, THUMB].into_iter().filter(|&context| end > HEADER_END && self.mode.is_none_or(|mode| context == mode))
            .map(|context| CodeRange { context: context.0, start: HEADER_END, end }));
        code
    }

    fn window(&self, address: Address) -> Option<Window<'_>> {
        let width = if address.context == THUMB { 2 } else { 4 };
        if !matches!(address.context, ARM | THUMB) || self.mode.is_some_and(|mode| mode != address.context)
            || !address.pc.is_multiple_of(width) { return None; }
        let offset = usize::try_from(address.pc.checked_sub(ROM)?).ok()?;
        let bytes = if address.pc == ROM && address.context == ARM {
            self.bytes.get(..(OVERLAY_START - ROM) as usize)?
        } else if address.pc >= HEADER_END {
            self.bytes.get(offset..)?
        } else {
            return None;
        };
        (bytes.len() >= width as usize).then_some(Window { address, bytes })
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
        if let Some(call) = unit.direct_call {
            self.admitted.extend([call.target, call.resume]);
        }
        Ok(Some(unit))
    }
}

pub(super) fn run(path: &Path, options: &mut Options, out: &mut impl Write) -> Result<(), String> {
    let started=std::time::Instant::now();
    let mode=options.mode;
    let bytes = fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
    if bytes.len() as u64 > ROM_END - ROM {
        return Err("ROM exceeds the primary Game Pak window".into());
    }
    let digest=if options.use_summaries {
        let project = options.project.as_ref().ok_or("--use-summaries requires --project")?;
        options.bound = Some(project.bind_summaries(&bytes,"gba","aapcs",&AAPCS,|entry,len| {
            if entry.pc < HEADER_END || !project.admits_code(entry,len) {return Err(format!("summary lacks a mapped raw ROM code range: {entry:?}"));}
            gba_image::rom_bytes(&bytes,entry.pc,usize::try_from(len).map_err(|e|e.to_string())?)
        })?);
        project.manifest.sha1.clone()
    } else {hex_digest(image_sha1(&bytes))};
    let mut decoder = Decoder { bytes: &bytes, mode, admitted: BTreeSet::new(), project:options.project.as_ref() };
    let mut names = BTreeMap::new();
    let mut roots = Vec::new();
    let selected = options.directional_or_specialized() && (!options.entries.is_empty() || !options.symbols.is_empty());
    let mut entries = options.entries.iter().map(|entry| {
        let mode = mode.or(entry.arm().context.map(ir_core::ast::ContextId))
            .ok_or("an untagged raw --entry needs --thumb or --arm")?;
        entry_address(entry.pc, mode)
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
                return Err(format!("project entry outside admitted raw ROM code: {address:?}"));
            }
            decoder.admitted.insert(address);
            roots.push(address);
            names.insert(address,name.clone());
        }
    }
    for address in entries {
        if decoder.window(address).is_none() {
            return Err(format!("entry {:#010x} is outside file-backed raw ROM code for the selected mode (absolute Game Pak addresses only, no cartridge header)", address.pc));
        }
        if decoder.admitted.insert(address) {
            roots.push(address);
            names.insert(address, root_name(address, options.project.as_ref()));
        }
    }
    if roots.is_empty() { return Err("raw ROM requires an explicit entry or project code entry".into()); }
    let mut readonly = Vec::new();
    if let Some(data) = bytes.get((FOLDABLE_START - ROM) as usize..).filter(|data| !data.is_empty()) {
        readonly.push((FOLDABLE_START, data));
    }
    let mappings:Vec<_>=[ARM,THUMB].into_iter().filter(|&ctx|mode.is_none_or(|m|m==ctx)).map(|context|
        ImageMapping { guest: Address { context, pc: ROM }, file_offset: 0, len: bytes.len() as u64 }).collect();
    let code = decoder.decode_ranges();
    let admission = super::DecodeAdmission::ranges(&code);
    let aligned = assume_aligned_loads();
    let lifter: &dyn Lifter = if options.assume_aligned_loads { &aligned } else { &Gba };
    let image=Image {
        origin: ORIGIN,
        readonly_contract: Default::default(),
        digest:Some(&digest),mappings:&mappings,readonly:&readonly,
        placement: ir_index::ImagePlacement::Cartridge { load_base: ROM },
    };
    if options.index.index_out.is_some() {
        // Each root's discovery admits only that root: one discovery at a time.
        let decoder = std::sync::Mutex::new(&mut decoder);
        return super::index::build(out,options,super::index::Input {target:Target::Gba,abi:&AAPCS,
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
    let callee_index = super::load_index(options, Target::Gba, image.digest)?;
    super::inspect(out, options, Inspection {
        label: &label(path), target: Target::Gba,
        abi: &AAPCS, names: &names, roots: &roots, image, frame: FrameContract::AbiPrivateLocals,
        decode_admission: Some(admission),
        initial_data: &[],
        // The index's roots are the explicit entries: the same tail calls live.
        index: callee_index.as_ref(), starts: &|at| names.contains_key(&at)
            || options.project.as_ref().is_some_and(|p| p.entries.contains_key(&at)),
        local_tables: None,
        resources: None,
    }, |address| decoder.decode(address, lifter), false)
}
