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
    fn shift(self, d: i64, width: Width) -> Option<Self> {
        let p = Path::new(self.base).shift(self.offset,width)?.shift(d,width)?;
        Some(p.into())
    }

    fn valid(self, row: &FunctionSummary) -> bool {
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
            Self::Load { owner,.. } | Self::Class { owner,.. } | Self::Field { owner,.. } | Self::Shape { owner,.. } => *owner,
        }
    }

    pub(super) fn valid(&self, row: &FunctionSummary, abi: &arch_common::Abi<'_>) -> bool {
        let bound = |c: Supply| row.bound_call(c.block,c.source,c.callee,c.tail);
        self.owner() == row.entry && row.failure.is_none() && match *self {
            Self::Argument { call,formal,value } => bound(call) && abi.args.contains(&RegId(formal)) && value.valid(row),
            Self::Result { call,result,input,.. } => bound(call) && !call.tail && abi.results.contains(&RegId(result))
                && input.is_none_or(|p| p.valid(row)),
            Self::Stack { call,offset } => bound(call) && !call.tail && ir_analysis::codeptr::flow::stack_argument(abi,offset),
            Self::Load { at,parent,.. } => at.block.0 < row.blocks && at.index < row.ops as usize && parent.valid(row),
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

impl Grounding {
    fn physical<'a>(&self, mut owner: Pc, width: Width, lookup: &impl Fn(Pc) -> Option<&'a FunctionSummary>) -> Option<Physical> {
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
                    p = match (returned.base,input) {
                        (Base::Static(_),None) => returned.shift(p.offset,width)?,
                        (Base::Entry(_),Some(arg)) => arg.shift(returned.offset.checked_add(p.offset)?,width)?,
                        (Base::Load(_),Some(source)) if indirect.is_none() && matches!(source.base,Base::Static(_)) => {
                            indirect = Some(returned.offset.checked_add(p.offset)?);
                            source
                        }
                        _ => return None,
                    };
                }
                Binding::Load { owner: f,at,parent } if owner == f && p.base == Base::Load(at) && indirect.is_none() => {
                    indirect = Some(p.offset);
                    p = parent;
                }
                Binding::Class { owner:f,register,table } if owner == f && p.base == Base::Entry(RegId(register))
                    && indirect.is_none() && i+1 == self.steps.len() => return Some(Physical::Class(table,p.offset.checked_add(lane)?)),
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
            if let Binding::Result { call,.. } | Binding::Argument { call,.. } = step { add(call.callee); }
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

    pub(super) fn coordinates_match<'a>(&self, owner: &FunctionSummary, site: &IndirectRecord, abi: &arch_common::Abi<'_>,
        lookup: &impl Fn(Pc) -> Option<&'a FunctionSummary>) -> bool {
        let Some(accounting) = site.evidence.writer_accounting else { return false };
        let stores = &site.evidence.writers;
        if accounting.coverage != WriterCoverage::OpaqueOrExternal || site.block.is_none() { return false; }
        let mut bound = true;
        self.bindings(owner.entry,site,|b| bound &= lookup(b.owner()).is_some_and(|r| r.callback_bindings.binary_search(b).is_ok()));
        if !bound { return false; }
        let FieldKey { base,byte_offset } = accounting.field;
        let object = base == FieldBase::Object(owner.entry);
        let width = abi.pointer_width;
        let supplied = |w: &crate::FieldWriter,p: &Grounding| w.parameter.is_none_or(|r| {
            let Some(Binding::Argument { call,.. }) = p.steps.first() else { return false };
            self.actuals.iter().any(|a| a.callee == w.function && a.formal == r
                && (a.caller,a.block,a.source,a.callee,a.tail) == (call.caller,call.block,call.source,call.callee,call.tail)
                && matches!(a.payload, Payload::Constant(v) if (abi.code_pointer)(v).map(Pc::from) == Some(w.target)))
        });
        match &self.basis {
            CallbackBasis::Forwarded(_) => false,
            CallbackBasis::StackArgument { offset,supplies } => object && *offset == byte_offset && self.actuals.is_empty()
                && site.evidence.conditions.stack_frame && supplies.len() == stores.len()
                && supplies.iter().zip(stores).all(|(s,w)| s.callee == owner.entry && s.caller == w.function && s.block == w.block
                    && w.parameter.is_none() && w.conditions.stack_frame),
            CallbackBasis::Grounded { reader,writers } => {
                let Some(key) = reader.physical(owner.entry,width,lookup) else { return false };
                reader.lane == 0 && writers.len() == stores.len() && match base {
                    FieldBase::Object(_) => object && reader.cursor.offset == byte_offset && !matches!(reader.cursor.base,Base::Static(_)),
                    FieldBase::GlobalBase(addr) => key == Physical::Global(addr,None),
                    FieldBase::Vtable(t) => key == Physical::Class(t,byte_offset),
                } && writers.iter().zip(stores).all(|(p,w)| supplied(w,p) && p.physical(w.function,width,lookup) == Some(key))
            }
            CallbackBasis::Layout { register,signature,contributors,writers } => object && contributors.len() == stores.len()
                && writers.len() == stores.len() && owner.layout_signature(*register,byte_offset,width) == Some(*signature)
                && contributors.iter().zip(writers).zip(stores).all(|((&(pc,r),p),w)| {
                    supplied(w,p) && p.physical(w.function,width,lookup) == Some(Physical::Local(pc,Cursor {
                        base:Base::Entry(RegId(r)),offset:byte_offset },None)) && lookup(pc).is_some_and(|row|
                            row.layout_signature(r,byte_offset,width) == Some(*signature) && owner.compatible_layout(*register,row,r,width))
                }),
            CallbackBasis::Shape { reader,writers } => object && self.actuals.is_empty() && reader.field.offset == byte_offset
                && stores.len() == writers.len() && stores.iter().all(|w| w.parameter.is_none())
                && writers.iter().all(|s| reader.matches(s)),
        }
    }
}
