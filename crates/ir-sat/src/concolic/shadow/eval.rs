//! Check the symbolic path, dispatch, and returns against concrete seeds.
use std::collections::HashMap;

use ir_core::ast::{Bits, Operand};
use ir_core::provenance::Address;
use sat_smt::{BvVal, Term as SmtTerm, Terms};

use super::{Shadow, symbol};
use crate::word;

impl Shadow<'_> {
    pub(super) fn verify_consistency(
        &mut self,
        indirect_addr: Option<Address>,
        returns: &[(&Operand, &Bits)],
    ) -> Result<(), String> {
        let Some(analysis) = &self.analysis else {
            return Ok(());
        };
        if analysis.over_term_limit() {
            return Err("concolic solver term limit exceeded".into());
        }
        let seeds = &self.seeds;
        let path = &analysis.path;
        let dispatch = analysis.dispatch;
        let values = self.current_values();
        let ret_terms: Vec<(SmtTerm, BvVal)> = returns
            .iter()
            .filter_map(|(operand, bits)| symbol(values, operand).map(|term| (term, word::bv_of(bits))))
            .collect();
        let mut check_roots: Vec<SmtTerm> = Vec::with_capacity(path.len() + ret_terms.len() + 2);
        check_roots.extend_from_slice(path);
        if let Some(d) = dispatch {
            if let Some(c) = d.context {
                check_roots.push(c);
            }
            if let Some(p) = d.target {
                check_roots.push(p);
            }
        }
        for &(term, _) in &ret_terms {
            check_roots.push(term);
        }
        if check_roots.is_empty() {
            return Ok(());
        }
        // Evaluate concrete seed assignments without mutating or growing the term store,
        // so consistency checking is strictly bounded by `terms.len()`. Any root containing
        // unevaluated operators (e.g. `Kind::Fp`, arrays, UF) is counted explicitly so it
        // never masquerades as a verified consistency check or a sound `not_reached`.
        let (path_ok, dispatch_ok, ret_ok, unevaluated) = analysis.with_terms(|t| {
            let folded = eval_under_seeds(t, &check_roots, seeds);
            let mut idx = 0;
            let mut path_ok = true;
            let mut unevaluated = 0u64;
            for _ in path {
                match &folded[idx] {
                    Some(EvalVal::Bool(false)) => path_ok = false,
                    Some(_) => {}
                    None => unevaluated = unevaluated.saturating_add(1),
                }
                idx += 1;
            }
            let mut dispatch_ok = true;
            if let (Some(d), Some(observed)) = (dispatch, indirect_addr) {
                if d.context.is_some() {
                    match &folded[idx] {
                        Some(EvalVal::Bv(val)) if val.low_u64() as u32 != observed.context.0 => {
                            dispatch_ok = false;
                        }
                        Some(_) => {}
                        None => unevaluated = unevaluated.saturating_add(1),
                    }
                    idx += 1;
                }
                if d.target.is_some() {
                    match &folded[idx] {
                        Some(EvalVal::Bv(val)) if val.low_u64() != observed.pc => {
                            dispatch_ok = false;
                        }
                        Some(_) => {}
                        None => unevaluated = unevaluated.saturating_add(1),
                    }
                    idx += 1;
                }
            }
            let mut ret_ok = true;
            for (_, expected) in &ret_terms {
                match &folded[idx] {
                    Some(EvalVal::Bv(val)) if val != expected => ret_ok = false,
                    Some(_) => {}
                    None => unevaluated = unevaluated.saturating_add(1),
                }
                idx += 1;
            }
            (path_ok, dispatch_ok, ret_ok, unevaluated)
        });
        self.consistency_unevaluated = self.consistency_unevaluated.saturating_add(unevaluated);
        if !path_ok {
            return Err("symbolic path disagrees with concrete execution".into());
        }
        if !dispatch_ok {
            return Err("symbolic indirect target disagrees with concrete execution".into());
        }
        if !ret_ok {
            return Err("symbolic return disagrees with concrete execution".into());
        }
        Ok(())
    }
}

#[derive(Clone)]
enum EvalVal {
    Bool(bool),
    Bv(BvVal),
}

impl EvalVal {
    fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            Self::Bv(_) => None,
        }
    }

    fn as_bv(&self) -> Option<&BvVal> {
        match self {
            Self::Bv(v) => Some(v),
            Self::Bool(_) => None,
        }
    }
}

fn eval_under_seeds(
    terms: &Terms,
    roots: &[SmtTerm],
    seeds: &[(SmtTerm, SmtTerm)],
) -> Vec<Option<EvalVal>> {
    let mut memo: HashMap<SmtTerm, Option<EvalVal>> =
        HashMap::with_capacity(seeds.len() + roots.len());
    for &(var, val) in seeds {
        if let Some(b) = terms.bool_value(val) {
            memo.insert(var, Some(EvalVal::Bool(b)));
        } else if let Some(bv) = terms.bv_value(val) {
            memo.insert(var, Some(EvalVal::Bv(bv.clone())));
        }
    }
    let mut stack = Vec::new();
    for &root in roots {
        if memo.contains_key(&root) {
            continue;
        }
        stack.push((root, false));
        while let Some((node, ready)) = stack.pop() {
            if memo.contains_key(&node) {
                continue;
            }
            if !ready {
                stack.push((node, true));
                for &arg in terms.args(node).iter().rev() {
                    if !memo.contains_key(&arg) {
                        stack.push((arg, false));
                    }
                }
                continue;
            }
            let val = eval_node(terms, node, &memo);
            memo.insert(node, val);
        }
    }
    roots
        .iter()
        .map(|r| memo.get(r).cloned().flatten())
        .collect()
}

fn eval_node(
    terms: &Terms,
    node: SmtTerm,
    memo: &HashMap<SmtTerm, Option<EvalVal>>,
) -> Option<EvalVal> {
    use sat_smt::Kind;
    let args = terms.args(node);
    let bool_arg = |i: usize| memo.get(&args[i]).and_then(Option::as_ref)?.as_bool();
    let bv_arg = |i: usize| memo.get(&args[i]).and_then(Option::as_ref)?.as_bv();
    match terms.kind(node) {
        Kind::Bool(b) => Some(EvalVal::Bool(b)),
        Kind::Const(_) => terms.bv_value(node).cloned().map(EvalVal::Bv),
        Kind::Var(_) => None,
        Kind::Not => Some(EvalVal::Bool(!bool_arg(0)?)),
        Kind::And => {
            let mut unknown = false;
            for &a in args {
                match memo
                    .get(&a)
                    .and_then(Option::as_ref)
                    .and_then(EvalVal::as_bool)
                {
                    Some(false) => return Some(EvalVal::Bool(false)),
                    Some(true) => {}
                    None => unknown = true,
                }
            }
            (!unknown).then_some(EvalVal::Bool(true))
        }
        Kind::Or => {
            let mut unknown = false;
            for &a in args {
                match memo
                    .get(&a)
                    .and_then(Option::as_ref)
                    .and_then(EvalVal::as_bool)
                {
                    Some(true) => return Some(EvalVal::Bool(true)),
                    Some(false) => {}
                    None => unknown = true,
                }
            }
            (!unknown).then_some(EvalVal::Bool(false))
        }
        Kind::Xor => {
            let mut acc = false;
            for i in 0..args.len() {
                acc ^= bool_arg(i)?;
            }
            Some(EvalVal::Bool(acc))
        }
        Kind::Ite => {
            let cond = bool_arg(0)?;
            let branch = if cond { args[1] } else { args[2] };
            memo.get(&branch)?.clone()
        }
        Kind::Eq => {
            let a = memo.get(&args[0])?.as_ref()?;
            let b = memo.get(&args[1])?.as_ref()?;
            let eq = match (a, b) {
                (EvalVal::Bool(x), EvalVal::Bool(y)) => x == y,
                (EvalVal::Bv(x), EvalVal::Bv(y)) => x == y,
                (EvalVal::Bool(_), EvalVal::Bv(_)) | (EvalVal::Bv(_), EvalVal::Bool(_)) => {
                    return None;
                }
            };
            Some(EvalVal::Bool(eq))
        }
        Kind::BvNot => Some(EvalVal::Bv(bv_arg(0)?.not())),
        Kind::BvNeg => Some(EvalVal::Bv(bv_arg(0)?.neg())),
        Kind::BvAnd => {
            let mut acc = bv_arg(0)?.clone();
            for i in 1..args.len() {
                acc = acc.and(bv_arg(i)?);
            }
            Some(EvalVal::Bv(acc))
        }
        Kind::BvOr => {
            let mut acc = bv_arg(0)?.clone();
            for i in 1..args.len() {
                acc = acc.or(bv_arg(i)?);
            }
            Some(EvalVal::Bv(acc))
        }
        Kind::BvXor => {
            let mut acc = bv_arg(0)?.clone();
            for i in 1..args.len() {
                acc = acc.xor(bv_arg(i)?);
            }
            Some(EvalVal::Bv(acc))
        }
        Kind::BvAdd => {
            let mut acc = bv_arg(0)?.clone();
            for i in 1..args.len() {
                acc = acc.add(bv_arg(i)?);
            }
            Some(EvalVal::Bv(acc))
        }
        Kind::BvSub => Some(EvalVal::Bv(bv_arg(0)?.sub(bv_arg(1)?))),
        Kind::BvMul => {
            let mut acc = bv_arg(0)?.clone();
            for i in 1..args.len() {
                acc = acc.mul(bv_arg(i)?);
            }
            Some(EvalVal::Bv(acc))
        }
        Kind::BvUdiv => Some(EvalVal::Bv(bv_arg(0)?.udiv(bv_arg(1)?))),
        Kind::BvUrem => Some(EvalVal::Bv(bv_arg(0)?.urem(bv_arg(1)?))),
        Kind::BvSdiv => Some(EvalVal::Bv(bv_arg(0)?.sdiv(bv_arg(1)?))),
        Kind::BvSrem => Some(EvalVal::Bv(bv_arg(0)?.srem(bv_arg(1)?))),
        Kind::BvSmod => Some(EvalVal::Bv(bv_arg(0)?.smod(bv_arg(1)?))),
        Kind::BvShl => Some(EvalVal::Bv(bv_arg(0)?.shl(bv_arg(1)?))),
        Kind::BvLshr => Some(EvalVal::Bv(bv_arg(0)?.lshr(bv_arg(1)?))),
        Kind::BvAshr => Some(EvalVal::Bv(bv_arg(0)?.ashr(bv_arg(1)?))),
        Kind::BvRol => Some(EvalVal::Bv(bv_arg(0)?.rotate_left(bv_arg(1)?))),
        Kind::BvRor => Some(EvalVal::Bv(bv_arg(0)?.rotate_right(bv_arg(1)?))),
        Kind::BvUlt => Some(EvalVal::Bool(bv_arg(0)?.ult(bv_arg(1)?))),
        Kind::BvSlt => Some(EvalVal::Bool(bv_arg(0)?.slt(bv_arg(1)?))),
        Kind::Extract { hi, lo } => Some(EvalVal::Bv(bv_arg(0)?.extract(hi, lo))),
        Kind::Concat => {
            let mut acc = bv_arg(0)?.clone();
            for i in 1..args.len() {
                acc = acc.concat(bv_arg(i)?);
            }
            Some(EvalVal::Bv(acc))
        }
        Kind::SignExt(extra) => Some(EvalVal::Bv(bv_arg(0)?.sign_extend(extra))),
        Kind::RomRead { rom, bytes, endian } => {
            let addr = bv_arg(0)?;
            let aw = addr.width();
            if aw > 64 {
                return None;
            }
            let mask = if aw == 64 { u64::MAX } else { (1u64 << aw) - 1 };
            let base = addr.low_u64() & mask;
            let table = terms.rom(rom);
            let mut raw = Vec::with_capacity(bytes as usize);
            for k in 0..u64::from(bytes) {
                raw.push(table.byte(base.wrapping_add(k) & mask));
            }
            if endian == sat_smt::Endian::Big {
                raw.reverse();
            }
            Some(EvalVal::Bv(BvVal::from_le_bytes(&raw, bytes * 8)))
        }
        Kind::Select
        | Kind::Store
        | Kind::ConstArray
        | Kind::RomArray { .. }
        | Kind::Apply(_)
        | Kind::Fp(_) => None,
    }
}
