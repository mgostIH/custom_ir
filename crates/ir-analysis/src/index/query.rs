use super::{CallEdge, FunctionSummary, Index, Pc, globals::{self, Coordinate, Extent, Field, Layout, Observation}};
use crate::project::{Annotations, FieldAnnotation, ObjectKind, Project};
use std::{collections::{BTreeMap, BTreeSet}, fmt, io::{self, Write}, ops::Range};

impl Index {
    pub fn query(&self, option: &str, arg: Option<&str>, out: impl Write) -> Result<(), String> {
        self.query_with_project(option, arg, out, None)
    }

    pub fn query_with_project(&self, option: &str, arg: Option<&str>, mut out: impl Write, project: Option<&Project>) -> Result<(), String> {
        if let Some(project) = project {
            project.check_image(&self.header.sha1, &self.header.isa, &self.header.abi)?;
        }
        let names = Names {
            stored: &self.annotations,
            overlay: project.map(|p| &p.annotations),
            project,
        };
        let required = || arg.filter(|s| !s.is_empty()).ok_or_else(|| format!("{option} requires a query argument"));
        let result = match option {
            "--callers" | "--callees" => self.query_calls(&names, option, required()?, &mut out),
            "--who-touches" | "--global-struct" => {
                let selector = self.select_global(&names, required()?)?;
                let layouts = globals::synthesize(self)?;
                let symbols = self.symbol_names();
                if option == "--who-touches" {
                    who_touches(&names, &symbols, &layouts, &selector, &mut out)
                } else {
                    global_struct(&names, &symbols, &layouts, &selector, &mut out)
                }
            }
            "--top-globals" => {
                let count = arg.map_or(Ok(20), str::parse::<usize>).map_err(|_| "--top-globals expects a nonnegative decimal limit")?;
                let layouts = globals::synthesize(self)?;
                top_globals(&names, &self.symbol_names(), &layouts, count, &mut out)
            }
            "--stats" => {
                if arg.is_some() {
                    return Err("--stats takes no argument".into());
                }
                self.stats(&globals::synthesize(self)?, &mut out)
            }
            _ => return Err(format!("unknown index query {option}")),
        };
        result.map_err(|e| e.to_string())
    }

    fn address(&self, value: &str) -> Option<u64> {
        let digits = value.strip_prefix("0x").or_else(|| value.strip_prefix("0X")).unwrap_or(value);
        let addr = u64::from_str_radix(digits, 16).ok()?;
        Some(if self.header.isa == "mips" && (0x8000_0000..=0xffff_ffff).contains(&addr) {
            (addr as i32 as i64) as u64
        } else {
            addr
        })
    }

    fn select_function(&self, names: &Names<'_>, value: &str, functions: &BTreeMap<Pc, &FunctionSummary>) -> Result<Pc, String> {
        let mut available: BTreeSet<_> = functions.keys().copied().collect();
        available.extend(self.functions.iter().flat_map(|f| f.calls.iter().filter(|edge| is_call(edge)).map(|edge| edge.target)));
        available.extend(names.function_entries());
        let named = |pc: Pc, name: &str| {
            functions.get(&pc).is_some_and(|f| f.name == name) || names.function(pc) == Some(name)
        };
        let (qualifier, coordinate) = value.rsplit_once('@').map_or((None, value), |(name, coord)| (Some(name), coord));
        let (raw, context) = coordinate.split_once("/ctx").map_or((coordinate, None), |(raw, ctx)| (raw, Some(ctx)));
        let literal = raw.starts_with("0x") || raw.starts_with("0X") || raw.starts_with(|c: char| c.is_ascii_digit())
            || !available.iter().any(|&pc| named(pc,value));
        let matches: Vec<_> = if let Some(addr) = self.address(raw).filter(|_|literal) {
            let context = context.map(str::parse::<u32>).transpose().map_err(|_| format!("invalid context in {value:?}"))?;
            available.into_iter().filter(|&pc| {
                pc.1 == addr && context.is_none_or(|context| pc.0 == context)
                    && qualifier.is_none_or(|name| named(pc, name))
            }).collect()
        } else {
            available.into_iter().filter(|&pc| named(pc, value)).collect()
        };
        match matches.as_slice() {
            &[entry] => Ok(entry),
            [] => Err(format!("no indexed function or target matching {value:?}")),
            many => Err(format!("ambiguous function {value:?}: {} (use a name@PC/context or PC/context)",
                many.iter().map(|&pc| format!("{}", FnName(names, functions.get(&pc).copied(), pc))).collect::<Vec<_>>().join(", "))),
        }
    }

    fn query_calls(&self, names: &Names<'_>, option: &str, value: &str, out: &mut impl Write) -> io::Result<()> {
        let functions: BTreeMap<_, _> = self.functions.iter().map(|f| (f.entry, f)).collect();
        let target = self.select_function(names, value, &functions).map_err(io::Error::other)?;
        let label = |pc| FnName(names, functions.get(&pc).copied(), pc);
        let focus = functions.get(&target).copied();
        if option == "--callers" {
            writeln!(out, "Callers of {}", label(target))?;
            let mut found = false;
            for function in functions.values() {
                let mut edges: Vec<_> = function.calls.iter().filter(|e| e.target == target && is_call(e)).collect();
                edges.sort_unstable();
                for edge in edges {
                    found = true;
                    writeln!(out, "  {} via {} at {} continuation-reads={}", label(function.entry), edge_label(edge), edge.source, Reads(&edge.reads))?;
                }
            }
            if !found {
                writeln!(out, "  no recorded callers")?;
            }
            if let Some(focus) = focus {
                if focus.unknown_callers {
                    writeln!(out, "  unknown callers possible (open world)")?;
                }
                if !focus.caller_dead.is_empty() {
                    let scope = if focus.unknown_callers { "among known callers only" } else { "among recorded callers" };
                    writeln!(out, "  caller-dead outputs ({scope}): {:?}", focus.caller_dead)?;
                }
            } else {
                writeln!(out, "  no indexed body; caller information incomplete")?;
            }
            let unresolved = self.functions.iter().filter(|f| f.local_unresolved || f.effects.unknown_call || f.effects.unresolved_indirect || f.failure.is_some()).count();
            if unresolved != 0 {
                writeln!(out, "  {unresolved} functions have unresolved transfers, unknown calls or unavailable bodies; incoming list is not exhaustive")?;
            }
        } else {
            writeln!(out, "Callees of {}", label(target))?;
            let Some(focus) = focus else {
                return writeln!(out, "  no indexed body; outgoing transfers unknown");
            };
            let mut edges: Vec<_> = focus.calls.iter().collect();
            edges.sort_unstable();
            for edge in edges {
                write!(out, "  {} -> {} at {}", edge_label(edge), label(edge.target), edge.source)?;
                if is_call(edge) {
                    write!(out, " continuation-reads={}", Reads(&edge.reads))?;
                }
                writeln!(out)?;
            }
            if focus.calls.is_empty() {
                writeln!(out, "  no recorded transfers")?;
            }
            if focus.local_unresolved {
                writeln!(out, "  unresolved local transfers; outgoing list is not exhaustive")?;
            } else if focus.effects.unknown_call {
                writeln!(out, "  transitive callees have unknown calls or unavailable bodies")?;
            } else if focus.effects.unresolved_indirect {
                writeln!(out, "  transitive callees have unresolved transfers")?;
            }
            if focus.machine_returns != 0 {
                write!(out, "  machine returns: {}", focus.machine_returns)?;
                for site in &focus.machine_return_sites {
                    write!(out, " {site}")?;
                }
                writeln!(out)?;
            }
            for diagnostic in &focus.diagnostics {
                writeln!(out, "  {diagnostic}")?;
            }
            if let Some(failure) = &focus.failure {
                writeln!(out, "  unavailable body: {failure}")?;
            }
        }
        Ok(())
    }

    fn symbol_names(&self) -> BTreeMap<Extent, BTreeSet<&str>> {
        let mut names = BTreeMap::<_, BTreeSet<_>>::new();
        for object in &self.objects {
            names.entry(Extent(object.base, object.size)).or_default().insert(object.name.as_str());
        }
        names
    }

    fn select_global(&self, names: &Names<'_>, value: &str) -> Result<Selector, String> {
        if let Some((lo, hi)) = value.split_once("..") {
            let (inclusive,hi) = hi.strip_prefix('=').map_or((false,hi), |hi|(true,hi));
            let start=self.address(lo).ok_or("invalid hexadecimal range start")?;
            let end=u128::from(self.address(hi).ok_or("invalid hexadecimal range end")?)+u128::from(inclusive);
            if u128::from(start)>=end { return Err("empty or inverted query range".into()); }
            return Ok(Selector::Range(start,end));
        }
        let mut matches: BTreeSet<_> = self.objects.iter().filter(|o| o.name == value).map(|o| Selector::Symbol(Extent(o.base, o.size))).collect();
        for (base, kind) in names.object_coordinates() {
            if names.object(base, kind) == Some(value) || names.structure(base, kind) == Some(value) {
                let mut elf = self.objects.iter().filter(|o| o.base == base && kind == ObjectKind::Global).map(|o| Extent(o.base, o.size));
                let first = elf.next();
                matches.insert(if let Some(first) = first && elf.all(|next| next == first) {
                    Selector::Symbol(first)
                } else {
                    Selector::Human(base, kind)
                });
            }
        }
        if matches.len() == 1 {
            return Ok(matches.pop_first().expect("unique global selector"));
        }
        if !matches.is_empty() {
            return Err(format!("ambiguous global {value:?}: {} (use a numeric address)", matches.iter().map(|s| format!("{s}")).collect::<Vec<_>>().join(", ")));
        }
        self.address(value).map(Selector::Address).ok_or_else(|| format!("unknown global name or address {value:?}"))
    }

    fn stats(&self, layouts: &[Layout<'_>], out: &mut impl Write) -> io::Result<()> {
        let mut blocks = 0u64;
        let mut ops = 0u64;
        let mut returns = 0u64;
        let mut failed = 0;
        let mut unresolved = 0;
        let mut unknown_callers = 0;
        let mut unknown_calls = 0;
        let mut direct = 0;
        let mut external = 0;
        let mut direct_sites = 0;
        let mut pointer_sites = 0;
        let mut strided_sites = 0;
        let mut dead = 0;
        let mut dead_open = 0;
        let mut unknown_reads = 0;
        let mut unknown_writes = 0;
        for function in &self.functions {
            blocks += u64::from(function.blocks);
            ops += u64::from(function.ops);
            returns += u64::from(function.machine_returns);
            failed += usize::from(function.failure.is_some());
            unresolved += usize::from(function.local_unresolved || function.effects.unknown_call || function.effects.unresolved_indirect || function.failure.is_some());
            unknown_callers += usize::from(function.unknown_callers);
            unknown_calls += usize::from(function.effects.unknown_call);
            unknown_reads += usize::from(function.effects.unknown_read);
            unknown_writes += usize::from(function.effects.unknown_write);
            if function.unknown_callers {
                dead_open += function.caller_dead.len();
            } else {
                dead += function.caller_dead.len();
            }
            for edge in &function.calls {
                direct += usize::from(edge.kind == "direct" || edge.kind == "direct_external");
                external += usize::from(edge.kind == "direct_external");
            }
            for access in &function.accesses {
                pointer_sites += usize::from(access.cell);
                direct_sites += usize::from(!access.cell && access.stride == 0);
                strided_sites += usize::from(access.stride != 0);
            }
        }
        writeln!(out, "functions: {} (failed {failed}, unresolved {unresolved}); blocks: {blocks}; ops: {ops}", self.functions.len())?;
        writeln!(out, "image: {} {} {} view={}", self.header.sha1, self.header.isa, self.header.abi, self.header.view)?;
        if !self.header.contracts.is_empty() {
            writeln!(out, "contracts: {}", self.header.contracts.join(", "))?;
        }
        writeln!(out, "proved direct calls: {direct} (external {external}); machine returns: {returns}")?;
        writeln!(out, "functions with unknown callers: {unknown_callers}; unknown calls: {unknown_calls}")?;
        writeln!(out, "caller-dead outputs: {dead} (plus {dead_open} among known callers only)")?;
        let census=globals::counts(layouts);
        writeln!(out, "observed global layouts: {}; pointer-cell layouts: {}; strided tables: {}; ELF labels: {}",
            census.observed_globals,census.pointer_cells,census.strided_tables,self.objects.len())?;
        writeln!(out, "observations: direct {direct_sites}, through pointer cells {pointer_sites}, strided {strided_sites} (including strided pointees)")?;
        writeln!(out, "functions with unknown reads: {unknown_reads}; unknown writes: {unknown_writes}")
    }
}

struct Reads<'a>(&'a Option<Vec<u16>>);

impl fmt::Display for Reads<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 { Some(reads) => write!(f, "{reads:?}"), None => f.write_str("unknown") }
    }
}

fn is_call(edge: &CallEdge) -> bool {
    matches!(edge.kind.as_str(), "direct" | "direct_external" | "human:call" | "trace:call" | "trace:project_call")
}

fn edge_label(edge: &CallEdge) -> &str {
    match edge.kind.as_str() {
        "direct" => "direct (proved)",
        "direct_external" => "direct external (proved target, unavailable body)",
        "static_local" => "static local transfer (not a call)",
        "sat_local" => "SAT local transfer (not a call)",
        "resolver_local" => "resolver local transfer (not a call)",
        "human:call" => "human:call (hint, not proved)",
        "trace:call" => "trace:call (observed, not exhaustive)",
        "trace:project_call" => "trace:project_call (project-reported observation, not proved)",
        "trace:project_entry" => "trace:project_entry (project-reported observation, not proved)",
        "trace:project_branch" => "trace:project_branch (project-reported observation, not proved)",
        kind => kind,
    }
}

struct Names<'a> {
    stored: &'a Annotations,
    overlay: Option<&'a Annotations>,
    project: Option<&'a Project>,
}

impl<'a> Names<'a> {
    fn function(&self, entry: Pc) -> Option<&'a str> {
        self.project.and_then(|p| p.function_name(entry.into()))
            .or_else(|| self.stored.function_entry_name(entry))
    }

    fn function_entries(&self) -> impl Iterator<Item = Pc> + '_ {
        self.overlay.into_iter().chain([self.stored]).flat_map(|a| a.functions.iter().map(|entry| entry.address))
            .chain(self.project.into_iter().flat_map(|p| p.entries.keys().copied().map(Pc::from)))
    }

    fn object(&self, base: u64, kind: ObjectKind) -> Option<&'a str> {
        self.overlay.and_then(|a| a.object_name(base, kind)).or_else(|| self.stored.object_name(base, kind))
    }

    fn structure(&self, base: u64, kind: ObjectKind) -> Option<&'a str> {
        self.overlay.and_then(|a| a.struct_name(base, kind)).or_else(|| self.stored.struct_name(base, kind))
    }

    fn object_coordinates(&self) -> BTreeSet<(u64, ObjectKind)> {
        self.overlay.into_iter().chain([self.stored]).flat_map(|a| {
            a.objects.iter().map(|obj| (obj.base, obj.kind)).chain(a.structs.iter().map(|item| (item.base, item.kind)))
        }).collect()
    }

    fn fields(&self, base: u64, kind: ObjectKind) -> impl Iterator<Item = &'a FieldAnnotation> + '_ {
        self.overlay.into_iter().flat_map(move |a| a.fields_at(base, kind)).chain(self.stored.fields_at(base, kind).filter(move |field| {
            self.overlay.is_none_or(|a| !a.fields_at(base, kind).any(|new| new.offset == field.offset))
        }))
    }
}

struct FnName<'a>(&'a Names<'a>, Option<&'a FunctionSummary>, Pc);

impl fmt::Display for FnName<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(human) = self.0.function(self.2) {
            write!(out, "{human}@{} [human]", self.2)?;
            if let Some(function) = self.1 && function.name != human && !function.name.is_empty() {
                write!(out, " (indexed name {})", function.name)?;
            }
            Ok(())
        } else if let Some(function) = self.1 && !function.name.is_empty() {
            write!(out, "{}@{}", function.name, self.2)
        } else {
            write!(out, "{}", self.2)
        }
    }
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Selector {
    Address(u64),
    Range(u64,u128),
    Symbol(Extent),
    Human(u64, ObjectKind),
}

impl fmt::Display for Selector {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Address(base) => write!(out, "{base:#x}"),
            Self::Range(lo,hi) => write!(out, "[{lo:#x},{hi:#x})"),
            Self::Symbol(Extent(base, 0)) => write!(out, "{base:#x} (label only)"),
            Self::Symbol(extent) => write!(out, "{}", Bytes(&extent.bytes())),
            Self::Human(base, ObjectKind::Global) => write!(out, "{base:#x} [human global]"),
            Self::Human(base, ObjectKind::Cell) => write!(out, "{base:#x} [human pointer-cell]"),
        }
    }
}

impl Selector {
    fn bytes(self) -> Range<u128> {
        match self {
            Self::Symbol(extent) => extent.bytes(),
            Self::Range(start,end) => u128::from(start)..end,
            Self::Address(base) | Self::Human(base, _) => Extent(base, 0).bytes(),
        }
    }

    fn selects(self, layout: &Layout<'_>) -> bool {
        match self {
            Self::Address(_) | Self::Range(..) => layout.coordinate_matches(&self.bytes()),
            Self::Symbol(extent) => layout.extent == Some(extent),
            Self::Human(base, kind) => (layout.base == base || layout.anchors.contains(&base)) && kind == layout_kind(layout),
        }
    }

    fn considers(self, layout: &Layout<'_>) -> bool {
        !matches!(self, Self::Human(_, kind) if kind != layout_kind(layout))
    }
}

struct Bytes<'a>(&'a Range<u128>);

impl fmt::Display for Bytes<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "[{:#x}, {:#x})", self.0.start, self.0.end)
    }
}

struct Offset(i128);

impl fmt::Display for Offset {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{}{:#x}", if self.0 < 0 { "-" } else { "+" }, self.0.unsigned_abs())
    }
}

fn layout_kind(layout: &Layout<'_>) -> ObjectKind {
    if layout.cell.is_some() { ObjectKind::Cell } else { ObjectKind::Global }
}

type Symbols<'a> = BTreeMap<Extent, BTreeSet<&'a str>>;

fn layout_title(names: &Names<'_>, symbols: &Symbols<'_>, layout: &Layout<'_>, out: &mut impl Write) -> io::Result<()> {
    if let Some(cell) = layout.cell {
        write!(out, "pointer-cell {:#x} bv{}; storage {} (pointee address unknown)", cell.0, cell.1, Bytes(&cell.storage()))?;
    } else {
        write!(out, "global {:#x}", layout.base)?;
    }
    if let Some(extent) = layout.extent {
        if let Some(aliases) = symbols.get(&extent) {
            for alias in aliases {
                write!(out, " {alias} [ELF]")?;
            }
        }
        if extent.1 != 0 {
            write!(out, " object-bytes={}", Bytes(&extent.bytes()))?;
        }
    }
    let kind = layout_kind(layout);
    for &base in &layout.anchors {
        if let Some(label) = names.object(base, kind) {
            write!(out, " {label}@{base:#x} [human object]")?;
        }
        if let Some(label) = names.structure(base, kind) {
            write!(out, " {label}@{base:#x} [human struct]")?;
        }
    }
    writeln!(out)
}

fn site_line(names: &Names<'_>, site: &Observation<'_>, certainty: &str, out: &mut impl Write) -> io::Result<()> {
    let a = site.access;
    let function = site.function;
    write!(out, "    {} bv{} {}", if a.write { 'W' } else { 'R' }, a.width, certainty)?;
    match site.coordinate {
        Coordinate::Cell(cell) => write!(out, " through pointer-cell {:#x}{}", cell.0, Offset(i128::from(a.offset)))?,
        Coordinate::Direct { start } => write!(out, " at {start:#x} bytes={}", Bytes(&site.bytes().expect("direct bytes")))?,
        Coordinate::Table { .. } => write!(out, " at {:#x}{}", a.base, Offset(i128::from(a.offset)))?,
    }
    if a.stride != 0 {
        write!(out, "{:+}*i [{}; bv{}; {} index", a.stride, a.arithmetic, a.address_bits, a.index_kind.as_deref().unwrap_or("unknown kind"))?;
        if let Some((lo, hi)) = a.bounds {
            write!(out, " [{lo}..{hi}]")?;
        } else {
            write!(out, " bounds unknown")?;
        }
        if let Some(p) = site.progression() {
            write!(out, "; possible byte envelope {} (not every byte necessarily accessed)", Bytes(&p.envelope()))?;
        } else if !a.cell && a.bounds.is_some() {
            write!(out, "; no single linear byte envelope")?;
        }
        write!(out, "]")?;
    }
    write!(out, " in {}", FnName(names, Some(function), function.entry))?;
    if let Some(source) = a.source {
        writeln!(out, " witness={source}")
    } else {
        writeln!(out, " witness=unavailable")
    }
}

fn who_touches(names: &Names<'_>, symbols: &Symbols<'_>, layouts: &[Layout<'_>], selector: &Selector, out: &mut impl Write) -> io::Result<()> {
    writeln!(out, "Readers and writers for {selector} (static observations; unknown effects are not excluded)")?;
    let range = selector.bytes();
    let mut found = false;
    for layout in layouts.iter().filter(|l| selector.considers(l)) {
        let mut titled = false;
        let associated = selector.selects(layout);
        let human_layout = associated && matches!(selector, Selector::Human(..));
        for site in layout.observations() {
            let label = match site.coordinate {
                Coordinate::Cell(cell) if globals::intersects(&cell.storage(), &range) || (associated && matches!(selector, Selector::Human(..) | Selector::Symbol(_))) => "observed pointee access (not a touch of the cell's bytes)",
                Coordinate::Direct { .. } if site.bytes().is_some_and(|bytes| globals::intersects(&bytes, &range)) => "observed direct access",
                Coordinate::Direct { .. } if human_layout => "observed direct access (layout association)",
                Coordinate::Table { .. } => match site.progression() {
                    Some(p) if p.intersects(&range) => "possible strided access",
                    None if associated => "anchored strided observation (address relation unknown)",
                    Some(_) if human_layout => "observed strided access (layout association)",
                    _ => continue,
                },
                Coordinate::Cell(_) | Coordinate::Direct { .. } => continue,
            };
            if !titled {
                layout_title(names, symbols, layout, out)?;
                titled = true;
                found = true;
            }
            site_line(names, site, label, out)?;
        }
    }
    if !found {
        writeln!(out, "  no matching observed access")?;
    }
    Ok(())
}

fn field_offset(layout: &Layout<'_>, field: Field, base: u64) -> i128 {
    if layout.cell.is_some() {
        field.offset
    } else {
        i128::from(field.table.unwrap_or(layout.base)) + field.offset - i128::from(base)
    }
}

fn global_struct(names: &Names<'_>, symbols: &Symbols<'_>, layouts: &[Layout<'_>], selector: &Selector, out: &mut impl Write) -> io::Result<()> {
    writeln!(out, "Global layouts for {selector} (observations, not declarations)")?;
    let mut found = false;
    let range = selector.bytes();
    for layout in layouts {
        let selected = selector.selects(layout);
        let unassigned = matches!(selector, Selector::Symbol(extent) if extent.1 == 0 || layout.extent.is_none())
            && layout.coordinate_matches(&range);
        if !selected && !unassigned {
            continue;
        }
        found = true;
        layout_title(names, symbols, layout, out)?;
        if !selected {
            writeln!(out, "  intersects the requested coordinates; ELF ownership not assigned")?;
        }
        for span in &layout.direct_bytes {
            writeln!(out, "  observed direct bytes {}", Bytes(span))?;
        }
        let kind = layout_kind(layout);
        let hints: Vec<_> = layout.anchors.iter().flat_map(|&base| names.fields(base, kind).map(move |field| (base, field))).collect();
        for (&field, sites) in &layout.fields {
            let writes = sites.iter().filter(|site| site.access.write).count();
            let reads = sites.len() - writes;
            write!(out, "  field {} bv{} R{reads} W{writes}", Offset(field.offset), field.width)?;
            if field.stride != 0 {
                write!(out, " stride={}", field.stride)?;
                if let Some(table) = field.table {
                    write!(out, " table={table:#x} (zero-index coordinate)")?;
                }
            }
            for &(base, hint) in &hints {
                if field_offset(layout, field, base) == i128::from(hint.offset) {
                    write!(out, " {} [human field", hint.name)?;
                    if sites.iter().any(|site| hint.conflicts(site.access.width, site.access.write)) {
                        write!(out, "; conflict with observed width or direction")?;
                    }
                    write!(out, "]")?;
                }
            }
            writeln!(out)?;
            for site in sites {
                site_line(names, site, "observed", out)?;
            }
        }
        for (base, hint) in hints {
            if !layout.fields.keys().any(|&field| field_offset(layout, field, base) == i128::from(hint.offset)) {
                writeln!(out, "  {} at {base:#x}{} [human field; unobserved]", hint.name, Offset(i128::from(hint.offset)))?;
            }
        }
        if layout.fields.is_empty() {
            writeln!(out, "  no observed fields")?;
        }
    }
    if !found {
        if let Selector::Human(base, kind) = *selector {
            for label in [names.object(base, kind), names.structure(base, kind)].into_iter().flatten() {
                writeln!(out, "  {label} [human; unobserved]")?;
            }
        }
        writeln!(out, "  no matching observed layout")?;
    }
    Ok(())
}

fn top_globals(names: &Names<'_>, symbols: &Symbols<'_>, layouts: &[Layout<'_>], count: usize, out: &mut impl Write) -> io::Result<()> {
    let mut ranked = Vec::new();
    for layout in layouts {
        let mut writes = 0;
        let mut reads = 0;
        let mut functions = BTreeSet::new();
        for site in layout.observations() {
            functions.insert(site.function.entry);
            if site.access.write { writes += 1; } else { reads += 1; }
        }
        if reads + writes != 0 {
            ranked.push((reads, writes, functions.len(), layout));
        }
    }
    ranked.sort_by_key(|&(reads, writes, functions, layout)| (std::cmp::Reverse(reads + writes), std::cmp::Reverse(functions), layout.base));
    writeln!(out, "Top globals by observation count")?;
    for (reads, writes, functions, layout) in ranked.into_iter().take(count) {
        write!(out, "  R{reads} W{writes} ({functions} functions) ")?;
        layout_title(names, symbols, layout, out)?;
    }
    Ok(())
}
