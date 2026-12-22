//! Bounded, cycle-safe, display-only type propagation over `Overlay v2` and L1 IR.
//!
//! Strictly non-authoritative: suppressed under `--pseudo-strict` and never
//! feeds L1, Retypd, SMT, or persisted index state.
use std::collections::{BTreeMap, HashMap};

use ir_analysis::{Node, StridedAccess, stride::AddressArithmetic};
use ir_core::{
    ast::*,
    provenance::{Address, Site},
};
use ir_index::display::Offset;

use super::{
    FieldMatch, PresentationOverlay,
    cfg::{Cfg, index},
    facts::{Values, resolve_alias, value},
};

pub(super) const MAX_HOPS: u8 = 4;
const MAX_STEPS: usize = 2048;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum DisplayType {
    /// Pointer to a named overlay struct (e.g. `struct Foo *` or `Foo*`).
    Ptr(String),
    /// Double pointer to a named overlay struct (e.g. `struct Foo **` or `Foo**`).
    /// Cannot be dereferenced for struct fields directly; an exact pointer-width
    /// load at offset 0 resolves to `Ptr(name)`.
    PtrPtr(String),
    /// Pointer/base to an element sequence of a named overlay struct with known byte stride.
    ArrayPtr { elem: String, stride: u64 },
    /// Named overlay enum hint (never dereferenced).
    Enum(String),
    /// Known non-pointer scalar hint (never dereferenced or propagated).
    Scalar,
}

impl DisplayType {
    #[cfg(test)]
    pub(super) fn is_pointer(&self) -> bool {
        matches!(self, Self::Ptr(_))
    }

    pub(super) fn is_pointer_like(&self) -> bool {
        matches!(self, Self::Ptr(_) | Self::PtrPtr(_))
    }

    pub(super) fn struct_target(&self) -> Option<(&str, Option<u64>)> {
        match self {
            Self::Ptr(name) => Some((name.as_str(), None)),
            Self::ArrayPtr { elem, stride } => Some((elem.as_str(), Some(*stride))),
            Self::PtrPtr(_) | Self::Enum(_) | Self::Scalar => None,
        }
    }

    pub(super) fn parse(raw: &str, overlay: &dyn PresentationOverlay) -> Option<Self> {
        let mut s = raw.trim();
        if s.is_empty() {
            return None;
        }
        // Strip leading qualifiers.
        loop {
            if let Some(rest) = s.strip_prefix("const").or_else(|| s.strip_prefix("volatile")).or_else(|| s.strip_prefix("restrict"))
                && rest.starts_with(char::is_whitespace)
            {
                s = rest.trim_start();
            } else {
                break;
            }
        }
        // Pointer syntax: single `*` (`Foo*`) or double `**` (`Foo**`) only;
        // never guess triple+ indirection.
        let star_count = s.bytes().filter(|&b| b == b'*').count();
        if star_count > 2 {
            return None;
        }
        if star_count == 2 {
            let without_outer = strip_trailing_qualifiers(s.strip_suffix('*')?.trim());
            let trimmed = strip_trailing_qualifiers(without_outer.strip_suffix('*')?.trim());
            let name = trimmed.strip_prefix("struct ").map(str::trim).unwrap_or(trimmed);
            if !is_ident(name) {
                return None;
            }
            if overlay.has_struct(name) {
                return Some(Self::PtrPtr(name.to_owned()));
            }
            return None;
        }
        if star_count == 1 {
            let trimmed = s.strip_suffix('*')?.trim();
            let trimmed = strip_trailing_qualifiers(trimmed);
            let name = trimmed.strip_prefix("struct ").map(str::trim).unwrap_or(trimmed);
            if !is_ident(name) {
                return None;
            }
            if overlay.has_struct(name) {
                return Some(Self::Ptr(name.to_owned()));
            }
            return None;
        }
        // Fixed 1D array-of-struct syntax: `struct Foo[N]` or `Foo[N]` with a positive integer length.
        if let Some((base, rest)) = s.split_once('[')
            && let Some(len_str) = rest.strip_suffix(']')
            && !len_str.contains(['[', ']'])
            && parse_positive_array_len(len_str.trim()).is_some()
        {
            let name = base.trim().strip_prefix("struct ").map(str::trim).unwrap_or(base.trim());
            if is_ident(name)
                && let Some(stride) = overlay.struct_size(name)
                && stride > 0
            {
                return Some(Self::ArrayPtr { elem: name.to_owned(), stride });
            }
            return None;
        }
        if s.contains(['[', ']']) {
            return None;
        }
        // Named enum hint.
        let enum_name = s.strip_prefix("enum ").map(str::trim).unwrap_or(s);
        if is_ident(enum_name) && overlay.has_enum(enum_name) {
            return Some(Self::Enum(enum_name.to_owned()));
        }
        // Bare struct name (non-pointer) is treated as non-dereferenced; known scalars stop propagation.
        if is_scalar_hint(s) {
            return Some(Self::Scalar);
        }
        None
    }
}

fn parse_positive_array_len(raw: &str) -> Option<u64> {
    let n = if let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
        if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        u64::from_str_radix(hex, 16).ok()?
    } else {
        if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        raw.parse::<u64>().ok()?
    };
    (n > 0).then_some(n)
}

fn strip_trailing_qualifiers(mut s: &str) -> &str {
    loop {
        s = s.trim_end();
        let next = s
            .strip_suffix("const")
            .or_else(|| s.strip_suffix("volatile"))
            .or_else(|| s.strip_suffix("restrict"));
        if let Some(rest) = next
            && rest.ends_with(char::is_whitespace)
        {
            s = rest;
        } else {
            return s;
        }
    }
}

fn is_ident(s: &str) -> bool {
    let mut bytes = s.bytes();
    bytes.next().is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn is_scalar_hint(s: &str) -> bool {
    matches!(
        s,
        "void" | "bool" | "_Bool" | "char" | "signed char" | "unsigned char"
            | "short" | "unsigned short" | "int" | "unsigned int" | "unsigned" | "signed"
            | "long" | "unsigned long" | "long long" | "unsigned long long"
            | "float" | "double" | "size_t" | "ssize_t" | "uintptr_t" | "intptr_t" | "ptrdiff_t"
            | "u8" | "i8" | "u16" | "i16" | "u32" | "i32" | "u64" | "i64" | "f32" | "f64"
            | "uint8_t" | "int8_t" | "uint16_t" | "int16_t" | "uint32_t" | "int32_t" | "uint64_t" | "int64_t"
    )
}

#[derive(Clone, Debug)]
enum Slot {
    Known(DisplayType, u8),
    Conflicted,
}

/// Propagated display-only types keyed by SSA `ValueId`.
#[derive(Default)]
pub(super) struct PropagatedTypes {
    values: HashMap<ValueId, (DisplayType, u8)>,
}

impl PropagatedTypes {
    pub(super) fn get(&self, id: ValueId) -> Option<&DisplayType> {
        self.values.get(&id).map(|(ty, _)| ty)
    }

    pub(super) fn operand_type(&self, op: &Operand, overlay: &dyn PresentationOverlay, ptr_width: Width) -> Option<DisplayType> {
        match op {
            Operand::Value(id) => self.get(*id).cloned(),
            Operand::Imm(bits) if bits.width() == ptr_width && bits.width().bits() <= 64 => {
                overlay.global_type(bits.low_u64()).and_then(|raw| DisplayType::parse(raw, overlay))
            }
            Operand::Imm(_) => None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn compute<'a>(
        entry: Address,
        body: &'a Function,
        cfg: &Cfg,
        values: &Values<'a>,
        aliases: &HashMap<ValueId, &'a Operand>,
        strided: &BTreeMap<(Address, Site), StridedAccess>,
        node_values: &HashMap<Node, Vec<ValueId>>,
        overlay: &dyn PresentationOverlay,
        ptr_width: Width,
        ptr_storage_width: Width,
        body_id: Option<&str>,
        param_reg: impl Fn(&Inst, Site) -> Option<RegId>,
        reg_name: impl Fn(RegId) -> String,
    ) -> Self {
        let mut slots: HashMap<ValueId, Slot> = HashMap::new();
        let mut steps = 0usize;
        let storage_sext_needed = ptr_storage_width != ptr_width;

        let lookup = |slots: &HashMap<ValueId, Slot>, op: &Operand| -> Option<(DisplayType, u8)> {
            let op = resolve_alias(aliases, op);
            match op {
                Operand::Value(id) => match slots.get(id) {
                    Some(Slot::Known(ty, hop)) => Some((ty.clone(), *hop)),
                    Some(Slot::Conflicted) | None => None,
                },
                Operand::Imm(bits) if bits.width() == ptr_width && bits.width().bits() <= 64 => {
                    let raw = overlay.global_type(bits.low_u64())?;
                    Some((DisplayType::parse(raw, overlay)?, 0))
                }
                Operand::Imm(_) => None,
            }
        };

        let strided_base_type = |slots: &HashMap<ValueId, Slot>, sa: &StridedAccess| -> Option<(DisplayType, u8)> {
            if let Some(addr) = sa.constant_base
                && let Some(raw) = overlay.global_type(addr)
            {
                return Some((DisplayType::parse(raw, overlay)?, 0));
            }
            let ids = node_values.get(&sa.base)?;
            let mut agreed: Option<(DisplayType, u8)> = None;
            for id in ids {
                if storage_sext_needed && values.width(&Operand::Value(*id)) != ptr_width {
                    return None;
                }
                let Some(Slot::Known(ty, hop)) = slots.get(id) else {
                    return None;
                };
                match &mut agreed {
                    None => agreed = Some((ty.clone(), *hop)),
                    Some((prev, prev_hop)) if prev == ty => *prev_hop = (*prev_hop).max(*hop),
                    Some(_) => return None,
                }
            }
            agreed
        };

        let is_conflicted = |slots: &HashMap<ValueId, Slot>, op: &Operand| -> bool {
            let op = resolve_alias(aliases, op);
            matches!(value(op).and_then(|id| slots.get(&id)), Some(Slot::Conflicted))
        };

        // Seed entry parameter reads from Overlay v2 param_types or body-bound ABI local anchors.
        'seed: for (n, block) in body.blocks.iter().enumerate() {
            let b_id = BlockId(n as u32);
            for (i, inst) in block.insts.iter().enumerate() {
                if steps >= MAX_STEPS {
                    break 'seed;
                }
                steps += 1;
                let site = Site::Inst(b_id, i);
                if let Some(reg) = param_reg(inst, site)
                    && let [result] = inst.results.as_slice()
                    && values.width(&Operand::Value(result.id)) == ptr_width
                {
                    let name = reg_name(reg);
                    let raw = overlay
                        .param_type(entry, &name)
                        .or_else(|| overlay.abi_local_type(entry, &name, body_id));
                    if let Some(ty) = raw.and_then(|r| DisplayType::parse(r, overlay)) {
                        slots.insert(result.id, Slot::Known(ty, 0));
                    }
                }
            }
        }

        // Collect incoming edges per block parameter for deterministic phi meets.
        // Charge both parameter slots and incoming edge arguments against MAX_STEPS
        // before allocating or appending so high-arity jumps stay strictly bounded.
        let mut incoming: Vec<Vec<Vec<&'a Operand>>> = Vec::with_capacity(body.blocks.len().min(MAX_STEPS));
        let mut edges_truncated = false;
        for block in &body.blocks {
            if steps.saturating_add(block.params.len()) > MAX_STEPS {
                edges_truncated = true;
                break;
            }
            steps += block.params.len();
            incoming.push(vec![Vec::new(); block.params.len()]);
        }
        if !edges_truncated {
            'edges: for block in &body.blocks {
                if steps >= MAX_STEPS {
                    edges_truncated = true;
                    break 'edges;
                }
                for edge in block.term.edges() {
                    let arg_count = edge.args.len().min(incoming[index(edge.block)].len());
                    if steps.saturating_add(1 + arg_count) > MAX_STEPS {
                        edges_truncated = true;
                        break 'edges;
                    }
                    steps += 1 + arg_count;
                    let dst = index(edge.block);
                    for (slot, arg) in incoming[dst].iter_mut().zip(&edge.args) {
                        slot.push(arg);
                    }
                }
            }
        }
        if edges_truncated {
            incoming.clear();
        }

        // Monotonic fixed-point iteration: Unset -> Known -> Conflicted (never flips back).
        while steps < MAX_STEPS {
            let mut changed = false;
            for (n, block) in body.blocks.iter().enumerate() {
                if steps >= MAX_STEPS {
                    break;
                }
                // Block parameter (phi) meet: fail closed if ANY incoming arm is unknown or disagrees.
                for (p_idx, param) in block.params.iter().enumerate() {
                    if edges_truncated || steps >= MAX_STEPS {
                        break;
                    }
                    let arms = &incoming[n][p_idx];
                    if arms.is_empty() || cfg.pred[n].is_empty() {
                        continue;
                    }
                    let mut agreed: Option<(DisplayType, u8)> = None;
                    let mut reject = false;
                    let mut incomplete = false;
                    for arm in arms {
                        if steps >= MAX_STEPS {
                            incomplete = true;
                            break;
                        }
                        steps += 1;
                        if is_conflicted(&slots, arm) {
                            reject = true;
                            break;
                        }
                        let Some((ty, hop)) = lookup(&slots, arm) else {
                            incomplete = true;
                            continue;
                        };
                        match &mut agreed {
                            None => agreed = Some((ty, hop)),
                            Some((prev_ty, prev_hop)) if *prev_ty == ty => {
                                *prev_hop = (*prev_hop).max(hop);
                            }
                            Some(_) => {
                                reject = true;
                                break;
                            }
                        }
                    }
                    let next = if reject {
                        Some(Slot::Conflicted)
                    } else if incomplete {
                        None
                    } else {
                        agreed.map(|(ty, hop)| Slot::Known(ty, hop))
                    };
                    if let Some(new_slot) = next {
                        changed |= update_slot(&mut slots, param.id, new_slot);
                    }
                }

                // Instruction transfer.
                let b_id = BlockId(n as u32);
                for (i, inst) in block.insts.iter().enumerate() {
                    if steps >= MAX_STEPS {
                        break;
                    }
                    steps += 1;
                    let [result] = inst.results.as_slice() else { continue; };
                    let res_width = values.width(&Operand::Value(result.id));
                    // Seed pointer-width Op::Const global pointers consistently with Operand::Imm.
                    if let Op::Const(bits) = &inst.op
                        && res_width == ptr_width
                        && bits.width().bits() <= 64
                        && !slots.contains_key(&result.id)
                        && let Some(raw) = overlay.global_type(bits.low_u64())
                        && let Some(ty) = DisplayType::parse(raw, overlay)
                        && ty.is_pointer_like()
                    {
                        changed |= update_slot(&mut slots, result.id, Slot::Known(ty, 0));
                        continue;
                    }
                    // Allow O32 sign-extension of an exact storage-width loaded pointer (`lw` -> `sext bv64`).
                    if storage_sext_needed
                        && let Op::SExt(dst_w) = inst.op
                        && dst_w == ptr_width
                        && values.width(&inst.args[0]) == ptr_storage_width
                        && !slots.contains_key(&result.id)
                        && let Some((ty, hop)) = lookup(&slots, &inst.args[0])
                        && ty.is_pointer_like()
                    {
                        changed |= update_slot(&mut slots, result.id, Slot::Known(ty, hop));
                        continue;
                    }
                    if res_width != ptr_width && !(storage_sext_needed && res_width == ptr_storage_width && matches!(inst.op, Op::ReadMem(_))) {
                        continue;
                    }
                    if matches!(slots.get(&result.id), Some(Slot::Known(_, _)) | Some(Slot::Conflicted)) {
                        continue;
                    }
                    let site = Site::Inst(b_id, i);
                    // Zero-offset pointer copy preserves the type without consuming a hop.
                    if res_width == ptr_width
                        && let Some((base, 0)) = values.base_offset(&Operand::Value(result.id))
                        && base != &Operand::Value(result.id)
                        && let Some((ty, hop)) = lookup(&slots, base)
                    {
                        changed |= update_slot(&mut slots, result.id, Slot::Known(ty, hop));
                        continue;
                    }
                    // Exact-storage-width pointer load: `q = p->child` (no partial load, inline array, or overlap promotion).
                    let Op::ReadMem(access) = inst.op else { continue; };
                    if access.width != ptr_storage_width {
                        continue;
                    }
                    let addr = &inst.args[0];
                    // Avoid propagating through non-zero pointer arithmetic that base_offset did not decompose
                    // (e.g., scaled index without a matching strided record).
                    if let Some(sa) = strided.get(&(entry, site)) {
                        if let Some((arr_ty, arr_hop)) = strided_base_type(&slots, sa)
                            && arr_hop < MAX_HOPS
                            && let Some(next_ty) = strided_loaded_type(overlay, &arr_ty, sa, access)
                        {
                            changed |= update_slot(&mut slots, result.id, Slot::Known(next_ty, arr_hop + 1));
                        }
                        continue;
                    }
                    let (base_op, offset) = values.base_offset(addr).unwrap_or((addr, 0));
                    if storage_sext_needed && values.width(base_op) != ptr_width {
                        continue;
                    }
                    let Some((base_ty, hop)) = lookup(&slots, base_op) else {
                        continue;
                    };
                    if hop >= MAX_HOPS {
                        continue;
                    }
                    // Exact pointer-width dereference of `Foo**` resolves to `Foo*` at offset 0 only.
                    if let DisplayType::PtrPtr(name) = base_ty {
                        if offset == 0 {
                            changed |= update_slot(&mut slots, result.id, Slot::Known(DisplayType::Ptr(name), hop + 1));
                        }
                        continue;
                    }
                    if let Some((struct_name, _)) = base_ty.struct_target()
                        && let Some(FieldMatch::Exact(field)) = overlay.struct_access(struct_name, offset, access.width.bits(), access.endian)
                        && let Some(raw_ty) = field.type_hint
                        && let Some(next_ty) = DisplayType::parse(raw_ty, overlay)
                        && next_ty.is_pointer_like()
                    {
                        changed |= update_slot(&mut slots, result.id, Slot::Known(next_ty, hop + 1));
                    }
                }
            }
            if !changed || steps >= MAX_STEPS {
                break;
            }
        }

        let values = slots
            .into_iter()
            .filter_map(|(id, slot)| match slot {
                Slot::Known(ty, hop) if ty.struct_target().is_some() && (!storage_sext_needed || values.width(&Operand::Value(id)) == ptr_width) => Some((id, (ty, hop))),
                Slot::Known(..) | Slot::Conflicted => None,
            })
            .collect();
        Self { values }
    }

    /// Build a display-only overlay annotation for a strided array-of-struct access.
    pub(super) fn strided_note(
        &self,
        overlay: &dyn PresentationOverlay,
        strided: &StridedAccess,
        node_values: &HashMap<Node, Vec<ValueId>>,
        access: Access,
    ) -> Option<String> {
        if strided.stride <= 0 {
            return None;
        }
        let stride_u64 = u64::try_from(strided.stride).ok()?;
        let base_ty = if let Some(addr) = strided.constant_base
            && let Some(raw) = overlay.global_type(addr)
        {
            DisplayType::parse(raw, overlay)?
        } else {
            let ids = node_values.get(&strided.base)?;
            let mut agreed: Option<DisplayType> = None;
            for id in ids {
                let ty = self.get(*id)?;
                match &agreed {
                    None => agreed = Some(ty.clone()),
                    Some(prev) if prev == ty => {}
                    Some(_) => return None,
                }
            }
            agreed?
        };
        let (elem, declared_stride) = base_ty.struct_target()?;
        let struct_size = declared_stride.or_else(|| overlay.struct_size(elem))?;
        if struct_size != stride_u64 {
            return None;
        }
        let field_offset = strided.arithmetic.object_offset(strided.offset)?;
        let arith_tag = match strided.arithmetic {
            AddressArithmetic::Native => "",
            AddressArithmetic::SignExtended { .. } => " sext",
        };
        let idx_label = match strided.index_kind {
            ir_analysis::stride::IndexKind::Value => format!("%{}", strided.index.0),
            ir_analysis::stride::IndexKind::Iteration => "k".into(),
        };
        match overlay.struct_access(elem, field_offset, access.width.bits(), access.endian)? {
            FieldMatch::Exact(field) => Some(format!(
                "{elem}[{idx_label} * {stride_u64:#x}{arith_tag}].{} (overlay, non-authoritative)",
                field.name
            )),
            FieldMatch::Overlapping { candidates, .. } => {
                let alts: Vec<String> = candidates
                    .iter()
                    .map(|c| {
                        if c.width_bits > 0 {
                            format!("{}@{}:bv{}", c.name, Offset(c.offset.into()), c.width_bits)
                        } else {
                            format!("{}@{}", c.name, Offset(c.offset.into()))
                        }
                    })
                    .collect();
                Some(format!(
                    "{elem}[{idx_label} * {stride_u64:#x}{arith_tag}]{} (overlay alt, non-authoritative: {})",
                    Offset(field_offset.into()),
                    alts.join(", ")
                ))
            }
        }
    }
}

fn strided_loaded_type(
    overlay: &dyn PresentationOverlay,
    base_ty: &DisplayType,
    strided: &StridedAccess,
    access: Access,
) -> Option<DisplayType> {
    if strided.stride <= 0 {
        return None;
    }
    let stride_u64 = u64::try_from(strided.stride).ok()?;
    let (elem, declared_stride) = base_ty.struct_target()?;
    let struct_size = declared_stride.or_else(|| overlay.struct_size(elem))?;
    if struct_size != stride_u64 {
        return None;
    }
    let field_offset = strided.arithmetic.object_offset(strided.offset)?;
    let Some(FieldMatch::Exact(field)) = overlay.struct_access(elem, field_offset, access.width.bits(), access.endian) else {
        return None;
    };
    let next = DisplayType::parse(field.type_hint?, overlay)?;
    next.is_pointer_like().then_some(next)
}

fn update_slot(slots: &mut HashMap<ValueId, Slot>, id: ValueId, next: Slot) -> bool {
    match (slots.get(&id), &next) {
        (Some(Slot::Conflicted), _) => false,
        (Some(Slot::Known(a, ah)), Slot::Known(b, bh)) if a == b && ah == bh => false,
        _ => {
            slots.insert(id, next);
            true
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pseudo::{FieldCandidate, FieldMatch, PresentationOverlay};
    use ir_analysis::stride::{AddressArithmetic, IndexKind};
    use ir_core::text::parse;

    struct TestOverlay;
    impl PresentationOverlay for TestOverlay {
        fn param_type(&self, _entry: Address, reg: &str) -> Option<&str> {
            match reg {
                "r0" => Some("struct Root *"),
                "r1" => Some("struct Other *"),
                "r2" => Some("struct Node *"),
                "r3" => Some("struct Item *"),
                _ => None,
            }
        }
        fn has_struct(&self, hint: &str) -> bool {
            matches!(hint, "Root" | "Child" | "Leaf" | "Node" | "Other" | "Item" | "Overlap")
        }
        fn struct_size(&self, hint: &str) -> Option<u64> {
            match hint {
                "Item" => Some(0x2c),
                _ => None,
            }
        }
        fn struct_access(&self, hint: &str, offset: i64, bits: u16, _endian: Endian) -> Option<FieldMatch<'_>> {
            match (hint, offset, bits) {
                ("Root", 0, 64) => Some(FieldMatch::Exact(FieldCandidate { name: "child", offset: 0, width_bits: 64, type_hint: Some("struct Child *") })),
                ("Child", 8, 64) => Some(FieldMatch::Exact(FieldCandidate { name: "leaf", offset: 8, width_bits: 64, type_hint: Some("struct Leaf *") })),
                ("Leaf", 0, 32) => Some(FieldMatch::Exact(FieldCandidate { name: "hp", offset: 0, width_bits: 32, type_hint: Some("uint32_t") })),
                ("Node", 0, 64) => Some(FieldMatch::Exact(FieldCandidate { name: "next", offset: 0, width_bits: 64, type_hint: Some("struct Node *") })),
                ("Item", 0x10, 16) => Some(FieldMatch::Exact(FieldCandidate { name: "hp", offset: 0x10, width_bits: 16, type_hint: Some("uint16_t") })),
                ("Root", 0x10, 64) => Some(FieldMatch::Overlapping {
                    access_offset: 0x10,
                    access_bits: 64,
                    candidates: vec![
                        FieldCandidate { name: "ptr_a", offset: 0x10, width_bits: 64, type_hint: Some("struct Child *") },
                        FieldCandidate { name: "ptr_b", offset: 0x10, width_bits: 64, type_hint: Some("struct Other *") },
                    ],
                }),
                _ => None,
            }
        }
    }

    #[test]
    fn propagation_handles_chains_caps_phis_partial_loads_overlaps_and_strides() -> Result<(), String> {
        let body = parse(
            "fn @test() -> bv64 {
            entry:
                %p: bv64 = read_reg[0, bv64]
                %c: bv64 = read_mem[bv64, le, align=1] %p
                %laddr: bv64 = add %c, 8:bv64
                %l: bv64 = read_mem[bv64, le, align=1] %laddr
                %part: bv32 = read_mem[bv32, le, align=1] %p
                %ovaddr: bv64 = add %p, 0x10:bv64
                %ov: bv64 = read_mem[bv64, le, align=1] %ovaddr
                %cond: bv1 = eq %part, 0:bv32
                br_if %cond, left(%c), right(%c)
            left(%a: bv64):
                jump join_ok(%a)
            right(%b: bv64):
                %other: bv64 = read_reg[1, bv64]
                br_if %cond, join_ok(%b), join_bad(%b)
            join_ok(%ok: bv64):
                ret %ok
            join_bad(%bad: bv64):
                ret %bad
            }"
        )?;
        let cfg = Cfg::new(&body);
        let values = Values::new(&body);
        let aliases = HashMap::new();
        let strided = BTreeMap::new();
        let node_values = HashMap::new();
        let entry = Address { context: ir_core::ast::ContextId(0), pc: 0x1000 };
        let prop = PropagatedTypes::compute(
            entry, &body, &cfg, &values, &aliases, &strided, &node_values, &TestOverlay, Width::B64, Width::B64, None,
            |inst, _| if let Op::ReadReg(r, _) = inst.op { Some(r) } else { None },
            |r| format!("r{}", r.0),
        );
        // p (Root*) -> c (Child*) -> l (Leaf*)
        assert_eq!(prop.get(ValueId(0)), Some(&DisplayType::Ptr("Root".into())));
        assert_eq!(prop.get(ValueId(1)), Some(&DisplayType::Ptr("Child".into())));
        assert_eq!(prop.get(ValueId(3)), Some(&DisplayType::Ptr("Leaf".into())));
        // Partial-width load and overlapping union field never promote.
        assert_eq!(prop.get(ValueId(4)), None);
        assert_eq!(prop.get(ValueId(6)), None);
        // Phi agreeing on Child* propagates cleanly.
        assert_eq!(prop.get(ValueId(11)), Some(&DisplayType::Ptr("Child".into())));

        // Mismatched phi drops to untyped.
        let mismatch = parse(
            "fn @mismatch(%k: bv1) -> bv64 {
            entry:
                %r0: bv64 = read_reg[0, bv64]
                %r1: bv64 = read_reg[1, bv64]
                br_if %k, join(%r0), join(%r1)
            join(%m: bv64):
                ret %m
            }"
        )?;
        let prop_m = PropagatedTypes::compute(
            entry, &mismatch, &Cfg::new(&mismatch), &Values::new(&mismatch), &aliases, &strided, &node_values, &TestOverlay, Width::B64, Width::B64, None,
            |inst, _| if let Op::ReadReg(r, _) = inst.op { Some(r) } else { None },
            |r| format!("r{}", r.0),
        );
        assert_eq!(prop_m.get(ValueId(3)), None);

        // Hop cap (MAX_HOPS = 4) terminates cycles cleanly.
        let chain = parse(
            "fn @chain() -> bv64 {
            entry:
                %n0: bv64 = read_reg[2, bv64]
                %n1: bv64 = read_mem[bv64, le, align=1] %n0
                %n2: bv64 = read_mem[bv64, le, align=1] %n1
                %n3: bv64 = read_mem[bv64, le, align=1] %n2
                %n4: bv64 = read_mem[bv64, le, align=1] %n3
                %n5: bv64 = read_mem[bv64, le, align=1] %n4
                ret %n5
            }"
        )?;
        let prop_c = PropagatedTypes::compute(
            entry, &chain, &Cfg::new(&chain), &Values::new(&chain), &aliases, &strided, &node_values, &TestOverlay, Width::B64, Width::B64, None,
            |inst, _| if let Op::ReadReg(r, _) = inst.op { Some(r) } else { None },
            |r| format!("r{}", r.0),
        );
        assert_eq!(prop_c.get(ValueId(4)), Some(&DisplayType::Ptr("Node".into())));
        assert_eq!(prop_c.get(ValueId(5)), None);

        // Strided struct-array note preserves Native and MIPS O32 SignExtended semantics.
        let arr_body = parse(
            "fn @arr(%idx: bv64) -> bv64 {
            entry:
                %base: bv64 = read_reg[3, bv64]
                ret %base
            }"
        )?;
        let prop_a = PropagatedTypes::compute(
            entry, &arr_body, &Cfg::new(&arr_body), &Values::new(&arr_body), &aliases, &strided, &node_values, &TestOverlay, Width::B64, Width::B64, None,
            |inst, _| if let Op::ReadReg(r, _) = inst.op { Some(r) } else { None },
            |r| format!("r{}", r.0),
        );
        let dummy_node = Node(42);
        let mut nv = HashMap::new();
        nv.insert(dummy_node, vec![ValueId(1)]);
        let native_sa = StridedAccess {
            base: dummy_node,
            constant_base: None,
            offset: 0x10,
            arithmetic: AddressArithmetic::Native,
            stride: 0x2c,
            index: ValueId(0),
            index_kind: IndexKind::Value,
            count_bound: None,
            symbolic_bound: None,
            field: ir_analysis::Field { offset: 0x10, width: Width::B16, access: ir_analysis::AccessKind::Load, big_endian: false },
            payload: Node(43),
        };
        let note = prop_a.strided_note(&TestOverlay, &native_sa, &nv, Access { width: Width::B16, endian: Endian::Little, align: 1 })
            .expect("native array note");
        assert!(note.contains("Item[%0 * 0x2c].hp"), "{note}");

        let o32_sa = StridedAccess {
            arithmetic: AddressArithmetic::SignExtended { word: Width::B32, outer_offset: 8 },
            offset: 8,
            ..native_sa
        };
        let o32_note = prop_a.strided_note(&TestOverlay, &o32_sa, &nv, Access { width: Width::B16, endian: Endian::Big, align: 1 })
            .expect("o32 array note");
        assert!(o32_note.contains("Item[%0 * 0x2c sext].hp"), "{o32_note}");
        // Inline array syntax validation rejects multi-dimensional, zero, empty, and symbolic lengths.
        assert_eq!(DisplayType::parse("struct Item[4]", &TestOverlay), Some(DisplayType::ArrayPtr { elem: "Item".into(), stride: 0x2c }));
        assert_eq!(DisplayType::parse("struct Item * *", &TestOverlay), Some(DisplayType::PtrPtr("Item".into())));
        assert_eq!(DisplayType::parse("struct Item **", &TestOverlay), Some(DisplayType::PtrPtr("Item".into())));
        assert_eq!(DisplayType::parse("struct Item ***", &TestOverlay), None);
        for bad in ["struct Item[4][4]", "struct Item[0]", "struct Item[]", "struct Item[N]", "struct Item * * *"] {
            assert_eq!(DisplayType::parse(bad, &TestOverlay), None, "{bad}");
        }
        assert!(!DisplayType::ArrayPtr { elem: "Item".into(), stride: 0x2c }.is_pointer());
        assert!(!DisplayType::PtrPtr("Item".into()).is_pointer());
        assert_eq!(DisplayType::PtrPtr("Item".into()).struct_target(), None);
        // Double-pointer `struct Root **` resolves to `Root*` only via exact pointer-width load at offset 0.
        struct PtrPtrOv;
        impl PresentationOverlay for PtrPtrOv {
            fn param_type(&self, _e: Address, r: &str) -> Option<&str> { (r == "r0").then_some("struct Root **") }
            fn has_struct(&self, h: &str) -> bool { matches!(h, "Root" | "Child") }
            fn struct_access(&self, h: &str, o: i64, b: u16, _e: Endian) -> Option<FieldMatch<'_>> {
                (h == "Root" && o == 0 && b == 64).then_some(FieldMatch::Exact(FieldCandidate {
                    name: "child", offset: 0, width_bits: 64, type_hint: Some("struct Child *"),
                }))
            }
        }
        let pp_body = parse(
            "fn @pp() -> bv64 {
            entry:
                %pp: bv64 = read_reg[0, bv64]
                %p: bv64 = read_mem[bv64, le, align=8] %pp
                %c: bv64 = read_mem[bv64, le, align=8] %p
                %part: bv32 = read_mem[bv32, le, align=4] %pp
                %off_addr: bv64 = add %pp, 8:bv64
                %off: bv64 = read_mem[bv64, le, align=8] %off_addr
                ret %c
            }"
        )?;
        let prop_pp = PropagatedTypes::compute(
            entry, &pp_body, &Cfg::new(&pp_body), &Values::new(&pp_body), &aliases, &strided, &node_values, &PtrPtrOv, Width::B64, Width::B64, None,
            |inst, _| if let Op::ReadReg(r, _) = inst.op { Some(r) } else { None },
            |r| format!("r{}", r.0),
        );
        assert_eq!(prop_pp.get(ValueId(0)), None, "Foo** must not expose struct_target directly");
        assert_eq!(prop_pp.get(ValueId(1)), Some(&DisplayType::Ptr("Root".into())));
        assert_eq!(prop_pp.get(ValueId(2)), Some(&DisplayType::Ptr("Child".into())));
        assert_eq!(prop_pp.get(ValueId(3)), None, "partial-width load from Foo** must not promote");
        assert_eq!(prop_pp.get(ValueId(5)), None, "non-zero offset load from Foo** must not promote");
        // O32 pointer storage width (bv32 load followed by sext bv64) propagates cleanly.
        let o32_body = parse(
            "fn @o32() -> bv64 {
            entry:
                %p: bv64 = read_reg[2, bv64]
                %raw: bv32 = read_mem[bv32, be, align=4] %p
                %next: bv64 = sext[bv64] %raw
                ret %next
            }"
        )?;
        struct O32Ov;
        impl PresentationOverlay for O32Ov {
            fn param_type(&self, _e: Address, r: &str) -> Option<&str> { (r == "r2").then_some("struct Node *") }
            fn has_struct(&self, h: &str) -> bool { h == "Node" }
            fn struct_access(&self, h: &str, o: i64, b: u16, _e: Endian) -> Option<FieldMatch<'_>> {
                (h == "Node" && o == 0 && b == 32).then_some(FieldMatch::Exact(FieldCandidate {
                    name: "next", offset: 0, width_bits: 32, type_hint: Some("struct Node *"),
                }))
            }
        }
        let prop_o32 = PropagatedTypes::compute(
            entry, &o32_body, &Cfg::new(&o32_body), &Values::new(&o32_body), &aliases, &strided, &node_values, &O32Ov, Width::B64, Width::B32, None,
            |inst, _| if let Op::ReadReg(r, _) = inst.op { Some(r) } else { None },
            |r| format!("r{}", r.0),
        );
        assert_eq!(prop_o32.get(ValueId(2)), Some(&DisplayType::Ptr("Node".into())));
        assert_eq!(prop_o32.get(ValueId(1)), None, "unextended bv32 load must not escape as bv64 pointer");
        // Unextended bv32 load must NOT seed a subsequent plain load on O32.
        let o32_bad_chain = parse(
            "fn @o32_bad() -> bv64 {
            entry:
                %p: bv64 = read_reg[2, bv64]
                %a: bv32 = read_mem[bv32, be, align=4] %p
                %b: bv32 = read_mem[bv32, be, align=4] %a
                %q: bv64 = sext[bv64] %b
                ret %q
            }"
        )?;
        let prop_o32_bad = PropagatedTypes::compute(
            entry, &o32_bad_chain, &Cfg::new(&o32_bad_chain), &Values::new(&o32_bad_chain), &aliases, &strided, &node_values, &O32Ov, Width::B64, Width::B32, None,
            |inst, _| if let Op::ReadReg(r, _) = inst.op { Some(r) } else { None },
            |r| format!("r{}", r.0),
        );
        assert_eq!(prop_o32_bad.get(ValueId(3)), None, "unextended bv32 base must not propagate through next load");
        Ok(())
    }
}
