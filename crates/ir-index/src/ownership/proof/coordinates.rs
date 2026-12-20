//! A field shown on a reader is relative to that reader. The physical key
//! used for the join is instead recomputed from independent L1 bindings on
//! the contributing rows. Neither address space substitutes for the other.
use super::*;
use ir_analysis::codeptr::flow::{At, Base, Path};
use ir_core::ast::{RegId, Width};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ShapeField { pub offset: i64, pub width: Width, pub big: bool }

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Signature { pub field: ShapeField, pub features: Vec<(ShapeField,u8)> }

pub type Layout = [(i64,u16,Option<crate::FieldType>);3];

/// One little-endian word of a width-preserving immutable-to-global copy.
/// Bind both endpoints independently of the reader's displayed field.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TableCopy {
    pub call: Supply, pub formal: u16, pub base: u64, pub offset: i64,
    pub read: At, pub write: At, pub width: Width, pub read_align: u16, pub write_align: u16,
    pub destination: u64, pub lane: u64, pub word: u64,
}

impl TableCopy {
    pub(crate) fn valid(self, abi: &arch_common::Abi<'_>) -> bool {
        let pointer = abi.pointer_width;
        let bytes = u64::from(pointer.bits() / 8);
        let size = u64::from(self.width.bits() / 8);
        let Some(src) = self.base.checked_add_signed(self.offset) else { return false };
        let fits = |a| pointer == Width::B64 || pointer == Width::B32 && a <= u64::from(u32::MAX);
        let extent = |a: u64, align: u16| a != 0 && align.is_power_of_two()
            && a.is_multiple_of(bytes.max(u64::from(align))) && a.checked_add(size - 1).is_some_and(fits);
        !self.call.tail && abi.args.contains(&RegId(self.formal)) && self.base != 0 && fits(self.base)
            && self.base.is_multiple_of(bytes) && self.width.bits().is_multiple_of(pointer.bits())
            && extent(src, self.read_align) && src.is_multiple_of(size) && extent(self.destination, self.write_align)
            && self.lane < size && self.lane.is_multiple_of(bytes) && fits(self.word)
            && abi.code_pointer.decode(self.word).is_some()
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Supply { pub caller: Pc, pub block: u32, pub source: Pc, pub callee: Pc, pub tail: bool }

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Cursor { pub base: Base, pub offset: i64 }

impl From<Path> for Cursor {
    fn from(p: Path) -> Self { Self { base:p.base, offset:p.offset } }
}

impl Cursor {
    fn path(self, width: Width) -> Option<Path> { Path::new(self.base).shift(self.offset, width) }

    fn shift(self, d: i64, width: Width) -> Option<Self> {
        Some(self.path(width)?.shift(d,width)?.into())
    }

    fn valid(self, row: &PublishedSummary) -> bool {
        match self.base {
            Base::Result(block,_) => block.0 < row.blocks,
            Base::Load(at) => at.block.0 < row.blocks && at.index < row.ops as usize,
            Base::Entry(_) | Base::Static(_) => true,
        }
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all="snake_case",deny_unknown_fields)]
pub enum Binding {
    Argument { call: Supply, formal: u16, value: Cursor },
    Result { call: Supply, result: u16, returned: Cursor, input: Option<Cursor> },
    Load { owner: Pc, at: At, parent: Cursor },
    TableCopy(TableCopy),
    /// The setter's own load and store, independent of any invocation.
    CopyGeometry { owner: Pc, write: At, read: At, formal: u16, offset: i64, width: Width,
        read_align: u16, write_align: u16, destination: u64 },
    Veneer { call: Supply, source: Pc, alignment: u16 },
    /// A metered exit evaluation recorded on the recognized veneer.
    Decode { owner: Pc, word: u64, target: Pc },
    Class { owner: Pc, register: u16, table: u64 },
    Stack { call: Supply, offset: i64 },
    Field { owner: Pc, block: u32, instruction: Option<usize>, cursor: Cursor, lane: u64 },
    Shape { owner: Pc, block: u32, instruction: Option<usize>, signature: Signature },
}

/// Memory copies can span any whole number of pointer words representable
/// by an IR bit width. Only the inline literal representation stops at 128.
pub(crate) fn copy_lanes(bits: u16, pointer: Width) -> std::ops::Range<u16> {
    0..bits / pointer.bits()
}

impl Binding {
    pub(crate) fn owner(&self) -> Pc {
        match self {
            Self::Argument { call,.. } | Self::Result { call,.. } | Self::Stack { call,.. } => call.caller,
            Self::TableCopy(copy) => copy.call.callee,
            Self::Veneer { call,.. } => call.caller,
            Self::Decode { owner,.. } | Self::CopyGeometry { owner,.. } => *owner,
            Self::Load { owner,.. } | Self::Class { owner,.. } | Self::Field { owner,.. } | Self::Shape { owner,.. } => *owner,
        }
    }

    pub(super) fn valid(&self, row: &PublishedSummary, abi: &arch_common::Abi<'_>) -> bool {
        let bound = |c: Supply| row.bound_call(c.block,c.source,c.callee,c.tail);
        self.owner() == row.entry && row.failure().is_none() && match *self {
            Self::Argument { call,formal,value } => bound(call) && abi.args.contains(&RegId(formal)) && value.valid(row),
            Self::Result { call,result,input,.. } => bound(call) && !call.tail && abi.results.contains(&RegId(result))
                && input.is_none_or(|p| p.valid(row)),
            Self::Stack { call,offset } => bound(call) && !call.tail && ir_analysis::codeptr::flow::stack_argument(abi,offset),
            Self::Load { at,parent,.. } => at.block.0 < row.blocks && at.index < row.ops as usize && parent.valid(row),
            Self::TableCopy(copy) => copy.valid(abi) && row.joined().callback_bindings.binary_search(&Self::CopyGeometry {
                owner:row.entry, read:copy.read, write:copy.write, formal:copy.formal, offset:copy.offset,
                width:copy.width, read_align:copy.read_align, write_align:copy.write_align, destination:copy.destination,
            }).is_ok(),
            Self::CopyGeometry { read,write,formal,width,read_align,write_align,.. } => {
                [read,write].iter().all(|at| at.block.0 < row.blocks && at.index < row.ops as usize)
                    && (read.block != write.block || read.index < write.index) && abi.args.contains(&RegId(formal))
                    && width.bits().is_multiple_of(abi.pointer_width.bits()) && read_align.is_power_of_two() && write_align.is_power_of_two()
            }
            // Public transfers use the start of the bundle. The canonical
            // direct edge of a paired Thumb BL names its issuing halfword.
            Self::Veneer { call,source,alignment } => !call.tail && bound(call) && alignment.is_power_of_two()
                && (source == call.source || matches!(abi.return_address,arch_common::ReturnAddress::Interwork { .. })
                    && source.0 == arch_common::registers::gba::THUMB.0 && source.0 == call.source.0 && source.1.checked_add(2) == Some(call.source.1)),
            Self::Decode { word,target,.. } => abi.code_pointer.decode(word).map(Pc::from) == Some(target),
            Self::Class { register,table,.. } => table != 0 && abi.args.first() == Some(&RegId(register)),
            Self::Field { block,instruction,cursor,lane,.. } => block < row.blocks && instruction.is_none_or(|i| i < row.ops as usize)
                && cursor.valid(row) && {
                    let bytes = u64::from(abi.pointer_width.bits()/8);
                    lane.is_multiple_of(bytes) && lane / bytes < u64::from(copy_lanes(u16::MAX,abi.pointer_width).end)
                },
            Self::Shape { block,instruction,ref signature,.. } => block < row.blocks && instruction.is_none_or(|i| i < row.ops as usize)
                && signature.matches(signature),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Grounding { pub cursor: Cursor, pub lane: u64, pub steps: Vec<Binding> }

#[derive(Clone, Copy, Eq, PartialEq)]
enum Physical {
    Local(Pc,Cursor,Option<i64>),
    Global(u64,Option<i64>),
    Class(u64,i64),
}

impl PublishedSummary {
    pub(crate) fn record_copy_geometry(&mut self, body: &ir_analysis::codeptr::flow::Body) {
        use ir_analysis::codeptr::flow::CopySource;
        let n = self.joined().callback_bindings.len();
        for i in 0..n {
            let Binding::TableCopy(copy) = self.joined().callback_bindings[i] else { continue };
            let write = copy.write;
            let Some(&CopySource::Parameter { path, read, align }) = body.copies.get(&write) else { continue };
            let stores = &body.blocks[write.block.0 as usize].stores;
            let Ok(j) = stores.binary_search_by_key(&write.index, |s| s.index) else { continue };
            let store = &stores[j];
            let (Base::Entry(reg),Some(Base::Static(destination))) = (path.base,store.address.map(|p| p.base)) else { continue };
            let entry = self.entry;
            self.joined_mut().callback_bindings.push(Binding::CopyGeometry { owner:entry, read,write,formal:reg.0,offset:path.offset,
                width:store.access.width,read_align:align,write_align:store.access.align,destination });
        }
    }
}

impl Grounding {
    fn physical<'a>(&self, mut owner: Pc, width: Width, lookup: &impl Fn(Pc) -> Option<&'a PublishedSummary>) -> Option<Physical> {
        if self.steps.len() > 8 { return None; }
        let mut p = self.cursor;
        let mut indirect = None;
        let lane = i64::try_from(self.lane).ok()?;
        for (i,s) in self.steps.iter().enumerate() {
            match *s {
                Binding::Argument { call,formal,value } if call.callee == owner && p.base == Base::Entry(RegId(formal)) => {
                    owner = call.caller;
                    p = value.shift(p.offset,width)?;
                }
                Binding::Result { call,result,returned,input } if call.caller == owner
                    && p.base == Base::Result(ir_core::ast::BlockId(call.block),RegId(result)) => {
                    if !returned.valid(lookup(call.callee)?) { return None; }
                    let (actual, field) = returned.path(width)?.returned(match input {
                        Some(value) => Some(value.path(width)?), None => None,
                    }, p.offset, indirect, width)?;
                    p = actual.into();
                    indirect = field;
                }
                Binding::Load { owner: f,at,parent } if owner == f && p.base == Base::Load(at) && indirect.is_none() => {
                    indirect = Some(p.offset);
                    p = parent;
                }
                Binding::Class { owner:f,register,table } if owner == f && p.base == Base::Entry(RegId(register))
                    && indirect.is_none() && i+1 == self.steps.len() => return Some(Physical::Class(table,p.offset.checked_add(lane)?)),
                Binding::TableCopy(copy) if self.steps.len() == 1 && owner == copy.call.callee
                    && p.base == Base::Static(copy.destination) && p.offset == 0 && self.lane == copy.lane => {}
                Binding::Veneer { call,.. } if self.steps.len() == 1 && owner == call.caller && matches!(p.base,Base::Static(_)) => {}
                Binding::Veneer { .. } | Binding::Decode { .. } | Binding::CopyGeometry { .. } | Binding::TableCopy(_) |
                Binding::Argument { .. } | Binding::Result { .. } | Binding::Load { .. } | Binding::Class { .. }
                | Binding::Stack { .. } | Binding::Field { .. } | Binding::Shape { .. } => return None,
            }
        }
        if let Some(off) = indirect { indirect = Some(off.checked_add(lane)?); } else { p = p.shift(lane,width)?; }
        Some(match p.base {
            Base::Static(base) => Physical::Global(base.checked_add_signed(p.offset)?,indirect),
            Base::Entry(_) | Base::Load(_) | Base::Result(..) => Physical::Local(owner,p,indirect),
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all="snake_case", deny_unknown_fields)]
pub enum CallbackBasis {
    Forwarded(u16),
    StackArgument { offset: i64, supplies: Vec<Supply> },
    Grounded { reader: Grounding, writers: Vec<Grounding> },
    Layout { register: u16, signature: Layout, contributors: Vec<(Pc,u16)>, writers: Vec<Grounding> },
    Shape { reader: Signature, writers: Vec<Signature> },
}

impl CallbackCheck {
    pub(crate) fn required_layouts(&self, reader: Pc, needed: &mut std::collections::BTreeSet<Pc>) {
        if let CallbackBasis::Layout { contributors,.. } = &self.basis {
            needed.insert(reader);
            needed.extend(contributors.iter().map(|p| p.0));
        }
    }

    pub(super) fn dependencies(&self, add: &mut impl FnMut(Pc)) {
        for arg in &self.actuals { add(arg.caller); add(arg.callee); }
        let mut path = |p: &Grounding| for step in &p.steps {
            add(step.owner());
            if let Binding::Result { call,.. } | Binding::Argument { call,.. } | Binding::Veneer { call,.. } = step { add(call.callee); }
        };
        match &self.basis {
            CallbackBasis::Grounded { reader,writers } => { path(reader); writers.iter().for_each(path); }
            CallbackBasis::Layout { writers,contributors,.. } => {
                writers.iter().for_each(path);
                for &(pc,_) in contributors { add(pc); }
            }
            CallbackBasis::StackArgument { supplies,.. } => for c in supplies { add(c.caller); },
            CallbackBasis::Forwarded(_) | CallbackBasis::Shape { .. } => {}
        }
    }

    pub(crate) fn bindings(&self, owner: Pc, site: &IndirectRecord, mut emit: impl FnMut(&Binding)) {
        let Some(block) = site.block else { return };
        let stores = &site.evidence.writers;
        let mut path = |p: &Grounding, owner, block, instruction| {
            emit(&Binding::Field { owner,block,instruction,cursor:p.cursor,lane:p.lane });
            p.steps.iter().for_each(&mut emit);
        };
        match &self.basis {
            CallbackBasis::Forwarded(_) => {}
            CallbackBasis::StackArgument { supplies,offset } => for &call in supplies { emit(&Binding::Stack { call,offset:*offset }); },
            CallbackBasis::Grounded { writers,.. } | CallbackBasis::Layout { writers,.. } => {
                if let CallbackBasis::Grounded { reader,.. } = &self.basis { path(reader,owner,block,None); }
                for (p,w) in writers.iter().zip(stores) { path(p,w.function,w.block,Some(w.instruction)); }
            }
            CallbackBasis::Shape { reader,writers } => {
                emit(&Binding::Shape { owner,block,instruction:None,signature:reader.clone() });
                for (s,w) in writers.iter().zip(stores) {
                    emit(&Binding::Shape { owner:w.function,block:w.block,instruction:Some(w.instruction),signature:s.clone() });
                }
            }
        }
    }

    pub(super) fn coordinates_match<'a>(&self, owner: &PublishedSummary, site: &IndirectRecord, abi: &arch_common::Abi<'_>,
        lookup: &impl Fn(Pc) -> Option<&'a PublishedSummary>) -> bool {
        let Some(accounting) = site.evidence.writer_accounting else { return false };
        let stores = &site.evidence.writers;
        if accounting.coverage != WriterCoverage::OpaqueOrExternal || site.block.is_none() { return false; }
        let mut bound = true;
        self.bindings(owner.entry,site,|b| bound &= lookup(b.owner()).is_some_and(|r| r.joined().callback_bindings.binary_search(b).is_ok()));
        if !bound { return false; }
        let FieldKey { base,byte_offset } = accounting.field;
        let object = base == FieldBase::Object(owner.entry);
        let width = abi.pointer_width;
        let veneer = match &self.basis {
            CallbackBasis::Grounded { reader,.. } => match reader.steps.as_slice() {
                [Binding::Veneer { call,source,alignment }] => {
                    if site.kind != crate::SiteKind::TrampolineCall || Some(*source) != site.source
                        || Some(call.block) != site.block || call.caller != owner.entry
                        || !owner.bound_call(call.block,call.source,call.callee,false)
                        || !matches!(base,FieldBase::GlobalBase(a) if a.is_multiple_of(u64::from(*alignment))) { return false; }
                    Some(call.callee)
                }
                _ => None,
            },
            CallbackBasis::Forwarded(_) | CallbackBasis::StackArgument { .. } | CallbackBasis::Layout { .. }
            | CallbackBasis::Shape { .. } => None,
        };
        if (site.kind == crate::SiteKind::TrampolineCall) != veneer.is_some() { return false; }
        let supplied = |w: &crate::FieldWriter,p: &Grounding,key:Physical| {
            if veneer.is_some() && !matches!(p.steps.as_slice(),[Binding::TableCopy(_)]) { return false; }
            let (call,word,base) = match p.steps.first() {
                Some(Binding::TableCopy(copy)) => {
                    if w.parameter != Some(copy.formal) || (w.block,w.instruction) != (copy.write.block.0,copy.write.index)
                        || !matches!(key,Physical::Global(a,None) if copy.destination.checked_add(copy.lane) == Some(a))
                        || match veneer {
                            Some(pc) => lookup(pc).is_none_or(|row| row.joined().callback_bindings.binary_search(
                                &Binding::Decode { owner:pc,word:copy.word,target:w.target }).is_err()),
                            None => w.target != Pc(owner.entry.0,copy.word),
                        } { return false; }
                    (copy.call,Some(copy.word),Some(copy.base))
                }
                Some(Binding::Argument { call,.. }) if w.parameter.is_some() => (*call,None,None),
                _ => return w.parameter.is_none(),
            };
            self.actuals.iter().any(|a| a.callee == w.function && Some(a.formal) == w.parameter
                && (a.caller,a.block,a.source,a.callee,a.tail) == (call.caller,call.block,call.source,call.callee,call.tail)
                && matches!(a.payload, Payload::Constant(v) if base.is_none_or(|b| b == v)
                    && abi.code_pointer.decode(word.unwrap_or(v)).map(Pc::from) == Some(w.target)))
        };
        match &self.basis {
            CallbackBasis::Forwarded(_) => false,
            CallbackBasis::StackArgument { offset,supplies } => object && *offset == byte_offset && self.actuals.is_empty()
                && site.evidence.conditions.stack_frame && supplies.len() == stores.len()
                && supplies.iter().zip(stores).all(|(s,w)| s.callee == owner.entry && s.caller == w.function && s.block == w.block
                    && w.parameter.is_none() && w.conditions.stack_frame),
            CallbackBasis::Grounded { reader,writers } => {
                let Some(key) = reader.physical(owner.entry,width,lookup) else { return false };
                reader.lane == 0 && !reader.steps.iter().any(|s| matches!(s,Binding::TableCopy(_)))
                    && writers.len() == stores.len() && match base {
                    FieldBase::Object(_) => object && reader.cursor.offset == byte_offset && !matches!(reader.cursor.base,Base::Static(_)),
                    FieldBase::GlobalBase(addr) => key == Physical::Global(addr,None),
                    FieldBase::Vtable(t) => key == Physical::Class(t,byte_offset),
                } && writers.iter().zip(stores).all(|(p,w)| supplied(w,p,key) && p.physical(w.function,width,lookup) == Some(key))
            }
            CallbackBasis::Layout { register,signature,contributors,writers } => object && contributors.len() == stores.len()
                && writers.len() == stores.len() && owner.layout_signature(*register,byte_offset,width) == Some(*signature)
                && contributors.iter().zip(writers).zip(stores).all(|((&(pc,r),p),w)| {
                    let key = Physical::Local(pc,Cursor { base:Base::Entry(RegId(r)),offset:byte_offset },None);
                    supplied(w,p,key) && p.physical(w.function,width,lookup) == Some(key) && lookup(pc).is_some_and(|row|
                            row.layout_signature(r,byte_offset,width) == Some(*signature) && owner.compatible_layout(*register,row,r,width))
                }),
            CallbackBasis::Shape { reader,writers } => object && self.actuals.is_empty() && reader.field.offset == byte_offset
                && stores.len() == writers.len() && stores.iter().all(|w| w.parameter.is_none())
                && writers.iter().all(|s| reader.matches(s)),
        }
    }
}
