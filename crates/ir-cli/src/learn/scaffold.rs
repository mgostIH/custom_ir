//! Suggest editable cells from exact, local indexed access witnesses only.
use super::*;
use ir_index::{EdgeKind, GuestDataAddr, WorkspaceSession};
use serde_json::Value;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Request {
    #[serde(default, deserialize_with = "present")]
    entry: Option<String>,
    #[serde(default, deserialize_with = "present")]
    handlers: Option<Vec<String>>,
    #[serde(default, deserialize_with = "present")]
    format: Option<String>,
}

pub(crate) struct Selection<'a> {
    selectors: &'a [String],
    entry: bool,
}

impl Request {
    pub(crate) fn validate(&self) -> Result<Selection<'_>, String> {
        if self.format.as_deref().is_some_and(|s| s != "json") { return Err("scaffold produces JSON only; omit the format or select json".into()); }
        let selectors = match (&self.entry, &self.handlers) {
            (Some(s), None) => std::slice::from_ref(s),
            (None, Some(v)) if (1..=MAX_HANDLERS).contains(&v.len()) => v.as_slice(),
            _ => return Err(format!("select one dispatcher with --entry or 1 to {MAX_HANDLERS} handlers with --handlers or repeated --handler")),
        };
        for s in selectors { crate::image_bytes::validate_selector(s)?; }
        Ok(Selection { selectors, entry: self.entry.is_some() })
    }
}

impl Selection<'_> {
    pub(crate) fn write(&self, session: &mut WorkspaceSession, out: &mut impl Write) -> Result<(), String> {
        let entries = self.selectors.iter().map(|s| session.select_entry(s, None)).collect::<Result<Vec<_>, _>>()?;
        let index = session.report_snapshot()?;
        let abi = index.header.guest_abi().ok_or("unknown guest ABI")?;
        let model = [wire::Abi::Sysv, wire::Abi::Win64, wire::Abi::Aapcs, wire::Abi::O32].into_iter()
            .find(|a| a.frame().name == abi.name).ok_or("unsupported machine ABI")?;
        let pointer = |pc| format!("{:#x}", key(Some(model), Address::from(pc)));
        let by_entry: BTreeMap<_, _> = index.functions.iter().map(|f| (f.entry, f)).collect();
        for pc in &entries {
            require_body(by_entry.get(pc).copied()).map_err(|why| format!("{pc}: {why}"))?;
        }
        let mut inputs = BTreeMap::new();
        let mut bases = BTreeSet::new();
        let mut helpers = BTreeSet::new();
        let mut fields = BTreeMap::new();
        for entry in &entries {
            let f = by_entry[entry];
            for &reg in abi.args {
                if !f.local().inputs.contains(&reg.0) { continue; }
                // Caller observations are hints for editing, not constraints
                // imposed on a proof. Keep the widest witnessed argument.
                let width = f.joined().caller_ranges.as_ref()
                    .and_then(|ranges| ranges.registers.iter().find(|r| r.register == reg.0))
                    .map_or(abi.pointer_width.bits(), |r| (64 - r.unsigned.1.leading_zeros() as u16).max(1));
                let bits = inputs.entry(reg).or_insert(width);
                *bits = (*bits).max(width);
            }
            for call in &f.joined().calls {
                if call.kind == EdgeKind::DirectExternal || call.kind == EdgeKind::Direct
                    && by_entry.get(&call.target).is_none_or(|body| body.failure().is_some() || body.joined().declared_here
                        || body.machine().local_unresolved || body.local().unmodeled_here || body.machine().effects.unknown_call)
                {
                    helpers.insert(call.target);
                }
            }
            for (place, width, write) in accesses(f, abi) {
                if let Place::Relative(reg, _) = place { bases.insert(reg); }
                fields.entry((place, width)).or_insert([false; 2])[usize::from(write)] = true;
            }
        }
        // The mode may only be read by the dispatcher, never by any of
        // its handlers. Prefer matching reads at a common indexed caller
        // over other persistent fields. Never suggest a caller-only write.
        let mut modes = BTreeSet::new();
        if !self.entry {
            for caller in &index.functions {
                if !entries.iter().all(|pc| caller.joined().calls.iter().any(|e| e.target == *pc)) { continue; }
                for (place, width, write) in accesses(caller, abi) {
                    if !write && fields.get(&(place, width)).is_some_and(|f| f[1]) {
                        modes.insert((place, width));
                    }
                }
            }
        }
        let reg_name = |r| model.lifter().register(r).map(|d| d.name.trim_start_matches('$')).ok_or("unknown ABI register");
        // Give each object pointer a separate, deterministic scratch base.
        let mut registers = BTreeMap::new();
        let mut base_addr = BTreeMap::new();
        for (i, reg) in bases.iter().copied().enumerate() {
            let addr = 0x20_0000 + (i as u64) * 0x10_0000;
            registers.insert(reg_name(reg)?, format!("{addr:#x}"));
            base_addr.insert(reg, addr);
        }
        let mut states = Vec::new();
        let mut occupied = Vec::new();
        let candidates = fields.into_iter().filter_map(|(key, [read, write])| (read && write).then_some(key));
        for (place, width) in modes.into_iter().chain(candidates) {
            let Some(cell) = place.cell(width, model, &base_addr) else { continue };
            if occupied.iter().any(|&prior| cell.overlaps(prior) != Ok(false)) { continue; }
            let mut spec = match place {
                Place::Relative(reg, offset) => json!({"reg":reg_name(reg)?,"offset":offset,"width":width}),
                Place::Absolute(_) => json!({"address":format!("{:#x}", cell.address),"width":width}),
            };
            occupied.push(cell);
            spec["name"] = json!(format!("state{}", states.len()));
            states.push(spec);
            if states.len() == MAX_CELLS { break; }
        }
        if states.is_empty() {
            return Err("no exact read/write state cell found in selected functions; supply a machine contract explicitly".into());
        }
        let helpers: BTreeSet<_> = helpers.into_iter()
            .filter(|pc| !entries.contains(pc) && by_entry.get(pc).is_none_or(|f| !may_write_state(f, &occupied)))
            .map(pointer).collect();
        if helpers.len() > MAX_HELPERS { return Err(format!("more than {MAX_HELPERS} open helper suggestions; select fewer handlers or supply an explicit contract")); }
        let mut axes = Vec::new();
        for &reg in abi.args {
            let Some(width) = inputs.get(&reg) else { continue };
            if bases.contains(&reg) { continue; }
            let name = reg_name(reg)?;
            axes.push(json!({"name":name,"register":name,"width":width,"values":[0,1]}));
            if axes.len() == MAX_INPUTS { break; }
        }
        let mut contract = json!({"abi":abi.name,"registers":registers,"inputs":axes,"assume_disjoint":helpers,
            "states":states,"initial":vec![0; states.len()]});
        if self.entry { contract["entry"] = json!(pointer(entries[0])); }
        else { contract["handlers"] = Value::Array(entries.into_iter().map(|pc| Value::String(pointer(pc))).collect()); }
        serde_json::to_writer_pretty(&mut *out, &contract).map_err(|e| e.to_string())?;
        writeln!(out).map_err(|e| e.to_string())
    }
}

fn require_body(row: Option<&ir_index::PublishedSummary>) -> Result<(), &'static str> {
    if row.is_none_or(|f| f.failure().is_some() || f.blocks == 0 || f.joined().declared_here) {
        return Err("selector requires an indexed function body");
    }
    Ok(())
}

// The caller may pass a different object or stack pointer to the callee.
// Only absolute, fully described writes can be ruled out by byte address.
fn may_write_state(f: &ir_index::PublishedSummary, states: &[Cell]) -> bool {
    if f.machine().effects.unknown_write || f.machine().effects.device_write || f.local().param_fields_truncated || f.delegation_truncated()
        || f.local().param_fields.iter().any(|a| a.write)
        || [f.local().unlisted.entry, f.local().unlisted.frame, f.local().unlisted.other].iter().any(|pair| pair[1] != 0)
    {
        return true;
    }
    for &cell in states {
        let Some(end) = cell.address.checked_add(u64::from(cell.width / 8)) else { return true };
        if f.joined().direct_globals.may_write(cell.address..end) || f.joined().transitive_globals.may_write(cell.address..end) {
            return true;
        }
    }
    f.local().accesses.iter().chain(f.local().delegated_accesses.iter().map(|a| &a.access)).filter(|a| a.write).any(|a| {
        let Some(address) = a.direct_addr() else { return true };
        let store = Cell { address, width: a.width };
        states.iter().any(|&cell| store.overlaps(cell) != Ok(false))
    })
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Place { Relative(RegId, i64), Absolute(u64) }

impl Place {
    fn cell(self, width: u16, abi: wire::Abi, registers: &BTreeMap<RegId, u64>) -> Option<Cell> {
        let address = match self {
            Self::Relative(reg, offset) => {
                let coordinates = (None, Some(&wire::Register::Id(reg.0)), Some(offset.into()), None);
                let (Location::Ram(address), _) = resolve_cell(coordinates, width, Some(abi), registers).ok()? else { return None };
                address
            }
            Self::Absolute(address) => {
                let bytes = Cell::last_byte_offset(width).ok()? + 1;
                let bound = GuestDataAddr::span(abi.frame(), address, bytes).ok()?;
                if bound.get() != address { return None; }
                address
            }
        };
        Some(Cell { address, width })
    }
}

fn accesses(f: &ir_index::PublishedSummary, abi: &'static arch_common::Abi<'static>)
    -> impl Iterator<Item = (Place, u16, bool)>
{
    let relative = f.local().param_fields.iter().filter_map(move |a| {
        let reg = RegId(a.register);
        if !abi.args.contains(&reg) { return None; }
        // ParamField.offset already includes the outer displacement.
        Some((Place::Relative(reg, a.offset), a.width, a.write))
    });
    let absolute = f.local().accesses.iter().filter_map(|a| {
        if a.places > 1 { return None; }
        Some((Place::Absolute(a.direct_addr()?), a.width, a.write))
    });
    relative.chain(absolute)
}

pub(super) fn run<'a>(args: impl Iterator<Item = &'a OsString>, out: &mut impl Write) -> Result<(), String> {
    let mut args = args.map(|arg| arg.to_str().map(str::to_owned).ok_or_else(|| format!("argument {arg:?} is not UTF-8")))
        .collect::<Result<Vec<_>, _>>()?.into_iter();
    let mut index = None;
    let mut list = false;
    let mut request = Request { entry: None, handlers: None, format: None };
    while let Some(flag) = args.next() {
        // Selector names can themselves look like flags. Consume exactly
        // one argument and let the shared CLI/MCP validator check its text.
        let mut selector = || args.next().ok_or_else(|| format!("{flag} requires a selector"));
        let repeated = match flag.as_str() {
            "--index" => index.replace(crate::image_bytes::value(&flag, &mut args)?).is_some(),
            "--entry" => request.entry.replace(selector()?).is_some(),
            "--handlers" => {
                list = true;
                request.handlers.replace(selector()?.split(',').map(str::to_owned).collect()).is_some()
            }
            "--handler" => {
                if list { return Err("cannot mix --handler and --handlers".into()); }
                request.handlers.get_or_insert_with(Vec::new).push(selector()?);
                false
            }
            "--format" => request.format.replace(crate::image_bytes::value(&flag, &mut args)?).is_some(),
            _ => return Err(format!("unknown option {flag}\n{USAGE}")),
        };
        if repeated { return Err(format!("repeated {flag}")); }
    }
    let selected = request.validate()?;
    let mut session = crate::query::open(&index.ok_or("--scaffold requires --index")?, None)?;
    selected.write(&mut session, out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_index::{PublishedSummary, GlobalSpan, ParamField};

    #[test]
    fn uses_normalized_parameter_and_physical_absolute_coordinates() {
        let abi = wire::Abi::O32;
        let reg = abi.frame().args[0];
        let f = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_local().param_fields = vec![ParamField {
                register: reg.0, site: (0, 0), offset: 8, width: 16, write: true,
                arithmetic: ir_analysis::stride::AddressArithmetic::SignExtended { word: Width::B32, outer_offset: 4 },
                source: None, type_hint: None, guarded: false, guards: vec![],
            }];
            fixture.edit_local().accesses = vec![ir_index::Access { base: 0x7fff_fffc, offset: 4, width: 32, address_bits: 64,
                arithmetic: ir_analysis::stride::AddressArithmetic::SignExtended { word: Width::B32, outer_offset: 4 },
                ..Default::default() }];
            fixture
        };
        let places = accesses(&f, abi.frame()).collect::<Vec<_>>();
        assert_eq!(places, [(Place::Relative(reg, 8), 16, true), (Place::Absolute(0xffff_ffff_8000_0004), 32, false)]);
        let registers = BTreeMap::from([(reg, 0x20_0000)]);
        assert_eq!(places[0].0.cell(16, abi, &registers).expect("admitted coordinate").address, 0x20_0008);
        assert!(Place::Relative(reg, 0x7fff_fffc).cell(32, abi, &registers).is_none());
    }

    #[test]
    fn failed_and_bodyless_handlers_are_not_admitted() {
        let mut row = PublishedSummary::fixture();
        assert!(require_body(Some(&row)).is_err());
        row.edit_identity().blocks = 1;
        assert!(require_body(Some(&row)).is_ok());
        row.fixture_failure("unavailable".into());
        assert!(require_body(Some(&row)).is_err());
    }

    #[test]
    fn open_callee_writing_secondary_state_is_not_a_disjoint_suggestion() {
        let states = [Cell { address: 16, width: 32 }, Cell { address: 24, width: 16 }];
        let mut callee = PublishedSummary::fixture();
        callee.edit_machine().effects.unknown_call = true;
        callee.edit_joined().direct_globals.writes.push(GlobalSpan::ExactRange { start: 25, end: 27 });
        assert!(!may_write_state(&callee, &states[..1]));
        assert!(may_write_state(&callee, &states));
    }
}
