use crate::{AnalysisView, GP, LONG, RIP};
use iced_x86::{Instruction, OpKind, Register};
use ir_core::ast::*;
#[derive(Clone, Copy)]
pub(crate) enum Val {
    Imm(Width, u64),
    Ssa(Binding),
}
pub(crate) fn lit(w: Width, v: u64) -> Val {
    Val::Imm(w, v)
}
impl Val {
    pub(crate) fn width(self) -> Width {
        match self {
            Self::Imm(w, _) => w,
            Self::Ssa(b) => b.width,
        }
    }
    fn operand(self) -> Operand {
        match self {
            Self::Imm(w, v) => Operand::Imm(Bits::from_u64(w, v)),
            Self::Ssa(b) => Operand::Value(b.id),
        }
    }
}
enum Target {
    Sequential(Val),
    Transfer(Val),
}

pub(crate) struct Builder {
    pub(crate) assumptions: AnalysisView,
    next: u32,
    blocks: Vec<Block>,
    insts: Vec<Inst>,
    target: Option<Target>,
    fallthrough: Option<BlockId>,
    ea: Option<Val>,
    checked: Option<(Val, Width)>,
}
impl Builder {
    pub(crate) fn new(next_ip: u64, assumptions: AnalysisView) -> Self {
        Self {
            assumptions,
            next: 0,
            blocks: vec![],
            insts: vec![],
            target: Some(Target::Sequential(lit(Width::B64, next_ip))),
            fallthrough: None,
            ea: None,
            checked: None,
        }
    }
    pub(crate) fn current_block(&self) -> BlockId {
        BlockId(self.blocks.len() as u32)
    }
    fn bind(&mut self, width: Width) -> Binding {
        let id = ValueId(self.next);
        self.next += 1;
        Binding { id, width }
    }
    pub(crate) fn emit(&mut self, op: Op, w: Width, args: &[Val]) -> Val {
        let b = self.bind(w);
        self.insts.push(Inst {
            op,
            results: vec![b],
            args: args.iter().map(|x| x.operand()).collect(),
        });
        Val::Ssa(b)
    }
    fn multi<const K: usize>(&mut self, op: Op, widths: [Width; K], args: &[Val]) -> [Val; K] {
        let r = widths.map(|w| self.bind(w));
        self.insts.push(Inst {
            op,
            results: r.to_vec(),
            args: args.iter().map(|x| x.operand()).collect(),
        });
        r.map(Val::Ssa)
    }
    pub(crate) fn fp(&mut self, i: FpInst, args: &[Val]) -> (Val, Val) {
        let [r, f] = self.multi(Op::Fp(i), [i.result_width(), Width::B5], args);
        (r, f)
    }
    pub(crate) fn carry(&mut self, sub: bool, a: Val, b: Val, c: Val) -> [Val; 3] {
        self.multi(
            if sub { Op::Sbb } else { Op::Adc },
            [a.width(), Width::B1, Width::B1],
            &[a, b, c],
        )
    }
    pub(crate) fn bin(&mut self, k: Binary, a: Val, b: Val) -> Val {
        self.emit(
            Op::Binary(k),
            if k.is_comparison() {
                Width::B1
            } else {
                a.width()
            },
            &[a, b],
        )
    }
    pub(crate) fn un(&mut self, k: Unary, v: Val) -> Val {
        self.emit(Op::Unary(k), v.width(), &[v])
    }
    pub(crate) fn extract(&mut self, v: Val, lo: u16, w: Width) -> Val {
        if lo == 0 && w == v.width() {
            v
        } else {
            self.emit(Op::Extract { lo, width: w }, w, &[v])
        }
    }
    pub(crate) fn concat(&mut self, hi: Val, lo: Val) -> Val {
        let w = Width::new(hi.width().bits() + lo.width().bits()).expect("x86 register width");
        self.emit(Op::Concat, w, &[hi, lo])
    }
    pub(crate) fn read(&mut self, r: RegId, w: Width) -> Val {
        self.emit(Op::ReadReg(r, w), w, &[])
    }
    pub(crate) fn write(&mut self, r: RegId, v: Val) {
        self.insts.push(Inst {
            op: Op::WriteReg(r, v.width()),
            results: vec![],
            args: vec![v.operand()],
        });
    }
    pub(crate) fn barrier(&mut self, reason: BarrierReason) {
        self.insts.push(Inst {
            op: Op::Barrier(reason),
            results: vec![],
            args: vec![],
        });
    }
    pub(crate) fn const_bits(&mut self, bits: Bits) -> Val {
        let w = bits.width();
        self.emit(Op::Const(bits), w, &[])
    }
    fn end(&mut self, term: Term) {
        self.blocks.push(Block {
            params: vec![],
            insts: std::mem::take(&mut self.insts),
            term,
        });
    }
    pub(crate) fn trap(reason: TrapReason) -> Block {
        Block {
            params: vec![],
            insts: vec![Inst {
                op: Op::Trap(reason),
                args: vec![],
                results: vec![],
            }],
            term: Term::TrapExit(reason),
        }
    }

    pub(crate) fn terminate(&mut self, reason: TrapReason) {
        self.blocks.push(Self::trap(reason));
        self.target = None;
    }
    pub(crate) fn require(&mut self, cond: Val, reason: TrapReason) {
        let n = self.blocks.len() as u32;
        let edge = |i| Edge {
            block: BlockId(i),
            args: vec![],
        };
        self.end(Term::BranchIf {
            cond: cond.operand(),
            yes: edge(n + 2),
            no: edge(n + 1),
        });
        self.blocks.push(Self::trap(reason));
    }
    fn exit(&mut self, t: Val) {
        self.write(RIP, t);
        self.end(Term::IndirectJump {
            context: lit(Width::B32, LONG.0.into()).operand(),
            target: t.operand(),
        });
    }
    fn sequential_exit(&mut self, next: Val) {
        self.fallthrough = Some(self.current_block());
        self.exit(next);
    }
    pub(crate) fn finish(mut self) -> (Vec<Block>, Option<BlockId>) {
        match self.target.take() {
            Some(Target::Sequential(next)) => self.sequential_exit(next),
            Some(Target::Transfer(dst)) => self.exit(dst),
            None => {}
        }
        (self.blocks, self.fallthrough)
    }
    pub(crate) fn relative_branch(&mut self, cond: Val, yes: u64, no: u64) {
        let n = self.blocks.len() as u32;
        let edge = |i| Edge {
            block: BlockId(i),
            args: vec![],
        };
        self.end(Term::BranchIf {
            cond: cond.operand(),
            yes: edge(n + 1),
            no: edge(n + 2),
        });
        if crate::canonical(yes) {
            self.exit(lit(Width::B64, yes));
        } else {
            self.blocks.push(Self::trap(GP));
        }
        self.sequential_exit(lit(Width::B64, no));
        self.target = None;
    }

    pub(crate) fn conditional(
        &mut self,
        cond: Val,
        yes: impl FnOnce(&mut Self) -> Result<(), String>,
        no: impl FnOnce(&mut Self) -> Result<(), String>,
    ) -> Result<(), String> {
        let edge = |i| Edge {
            block: BlockId(i as u32),
            args: vec![],
        };
        let branch = self.blocks.len();
        let yes_start = branch + 1;
        // The size of either arm is only known once it has been built.
        self.end(Term::Jump(edge(yes_start)));
        let memory = (self.ea, self.checked);
        yes(self)?;
        let yes_end = self.blocks.len();
        let no_start = yes_end + 1;
        self.end(Term::Jump(edge(no_start)));
        (self.ea, self.checked) = memory;
        no(self)?;
        if self.blocks.len() != no_start || !self.insts.is_empty() {
            let join = self.blocks.len() + 1;
            self.end(Term::Jump(edge(join)));
            self.blocks[yes_end].term = Term::Jump(edge(join));
        }
        // Only checks and addresses from before the branch dominate the join.
        (self.ea, self.checked) = memory;
        self.blocks[branch].term = Term::BranchIf {
            cond: cond.operand(),
            yes: edge(yes_start),
            no: edge(no_start),
        };
        Ok(())
    }
    pub(crate) fn repeat_counted(
        &mut self,
        count: Val,
        body: impl FnOnce(&mut Self, Val) -> Result<Val, String>,
    ) -> Result<(), String> {
        let entry = self.blocks.len();
        let body_start = entry + 1;
        let loop_edge = |v: Val| Edge {
            block: BlockId(body_start as u32),
            args: vec![v.operand()],
        };
        let nonzero = self.bin(Binary::Ne, count, lit(count.width(), 0));
        self.end(Term::Jump(loop_edge(count)));
        let param = self.bind(count.width());
        let next = body(self, Val::Ssa(param))?;
        let again = self.bin(Binary::Ne, next, lit(next.width(), 0));
        let done = Edge { block: BlockId(self.blocks.len() as u32 + 1), args: vec![] };
        self.end(Term::BranchIf { cond: again.operand(), yes: loop_edge(next), no: done.clone() });
        self.blocks[body_start].params.push(param);
        self.blocks[entry].term = Term::BranchIf {
            cond: nonzero.operand(),
            yes: loop_edge(count),
            no: done,
        };
        Ok(())
    }
    pub(crate) fn repeat_while<T>(
        &mut self,
        count: Val,
        body: impl FnOnce(&mut Self, Val) -> Result<(Val, Val, T), String>,
        on_complete: impl FnOnce(&mut Self, T) -> Result<(), String>,
    ) -> Result<(), String> {
        let saved = (self.ea, self.checked);
        let entry = self.blocks.len();
        let body_start = entry + 1;
        let loop_edge = |v: Val| Edge {
            block: BlockId(body_start as u32),
            args: vec![v.operand()],
        };
        let nonzero = self.bin(Binary::Ne, count, lit(count.width(), 0));
        self.end(Term::Jump(loop_edge(count)));
        let param = self.bind(count.width());
        let (next, keep_going, final_state) = body(self, Val::Ssa(param))?;
        let nonzero_next = self.bin(Binary::Ne, next, lit(next.width(), 0));
        let again = self.bin(Binary::And, nonzero_next, keep_going);
        let commit_block = BlockId(self.blocks.len() as u32 + 1);
        self.end(Term::BranchIf {
            cond: again.operand(),
            yes: loop_edge(next),
            no: Edge { block: commit_block, args: vec![] },
        });
        self.blocks[body_start].params.push(param);
        // Commit final-iteration state (e.g. SCAS flags) only after the loop exits
        // without faulting; a count==0 entry skips straight to `done`.
        on_complete(self, final_state)?;
        let done = Edge { block: BlockId(self.blocks.len() as u32 + 1), args: vec![] };
        self.end(Term::Jump(done.clone()));
        self.blocks[entry].term = Term::BranchIf {
            cond: nonzero.operand(),
            yes: loop_edge(count),
            no: done,
        };
        (self.ea, self.checked) = saved;
        Ok(())
    }
    fn canonical(&mut self, v: Val, reason: TrapReason) {
        if let Val::Imm(_, x) = v
            && crate::canonical(x)
        {
            return;
        }
        let low = self.extract(v, 0, Width::new(48).expect("48 bits"));
        let full = self.emit(Op::SExt(Width::B64), Width::B64, &[low]);
        let ok = self.bin(Binary::Eq, full, v);
        self.require(ok, reason);
    }
    pub(crate) fn jump(&mut self, v: Val) {
        if !self.assumptions.canonical_control_targets || matches!(v, Val::Imm(..)) {
            self.canonical(v, GP);
        }
        self.target = Some(Target::Transfer(v));
    }
    pub(crate) fn gpr(&mut self, r: Register) -> Result<Val, String> {
        if !r.is_gpr() {
            return Err("not a general-purpose register".into());
        }
        let full = self.read(RegId(r.full_register().number() as u16), Width::B64);
        let lo = if matches!(r, Register::AH | Register::CH | Register::DH | Register::BH) {
            8
        } else {
            0
        };
        Ok(self.extract(full, lo, reg_width(r)?))
    }
    pub(crate) fn address(&mut self, i: &Instruction) -> Result<Val, String> {
        self.address_with_rsp(i, None)
    }
    pub(crate) fn offset_address(&mut self, i: &Instruction, offset: Val) -> Result<(), String> {
        let address = self.address(i)?;
        let width = address_width(i);
        let offset = self.extend(offset, width, true);
        let address = self.extract(address, 0, width);
        let address = self.bin(Binary::Add, address, offset);
        self.ea = Some(self.extend(address, Width::B64, false));
        Ok(())
    }

    pub(crate) fn extend(&mut self, value: Val, width: Width, signed: bool) -> Val {
        if width.bits() < value.width().bits() {
            self.extract(value, 0, width)
        } else if width == value.width() {
            value
        } else {
            self.emit(if signed { Op::SExt(width) } else { Op::ZExt(width) }, width, &[value])
        }
    }
    // POP [RSP+disp] evaluates its explicit destination with the incremented
    // SP, without committing RSP until the possibly faulting store succeeds.
    fn address_with_rsp(&mut self, i: &Instruction, rsp: Option<Val>) -> Result<Val, String> {
        if let Some(v) = self.ea {
            return Ok(v);
        }
        if i.is_ip_rel_memory_operand() {
            let v = lit(Width::B64, i.ip_rel_memory_address());
            self.ea = Some(v);
            return Ok(v);
        }
        let r = i.memory_base();
        let idx = i.memory_index();
        let w = address_width(i);
        let disp = i.memory_displacement64();
        let mut base = if r == Register::None {
            None
        } else if let Some(sp) = rsp
            && r.full_register() == Register::RSP
        {
            Some(self.extract(sp, 0, w))
        } else {
            Some(self.gpr(r)?)
        };
        if idx != Register::None {
            let mut val = self.gpr(idx)?;
            let scale = i.memory_index_scale();
            if scale != 1 {
                val = self.bin(Binary::Shl, val, lit(w, scale.trailing_zeros().into()));
            }
            base = Some(if let Some(prev) = base {
                self.bin(Binary::Add, prev, val)
            } else {
                val
            });
        }
        let base = match base {
            Some(v) if disp != 0 => self.bin(Binary::Add, v, lit(w, disp)),
            Some(v) => v,
            None => lit(w, disp),
        };
        let value = if w == Width::B32 {
            self.emit(Op::ZExt(Width::B64), Width::B64, &[base])
        } else {
            base
        };
        self.ea = Some(value);
        Ok(value)
    }
    fn memory(&mut self, i: &Instruction, w: Width) -> Result<(Val, Access), String> {
        self.memory_with_rsp(i, w, None)
    }
    pub(crate) fn require_aligned_xmm(&mut self, i: &Instruction) -> Result<(), String> {
        self.require_aligned_vector(i, Width::new(128).expect("XMM width"))
    }

    pub(crate) fn require_aligned_vector(&mut self, i: &Instruction, width: Width) -> Result<(), String> {
        let align_bits = match width.bits() {
            128 => 4,
            256 => 5,
            _ => return Err("unsupported vector alignment width".into()),
        };
        let (addr, _) = self.memory(i, width)?;
        let low = self.extract(addr, 0, Width::new(align_bits).expect("alignment bits"));
        let aligned = self.bin(Binary::Eq, low, lit(low.width(), 0));
        self.require(aligned, GP);
        Ok(())
    }
    pub(crate) fn segment_base(&mut self, segment: Register) -> Option<Val> {
        if segment == Register::FS {
            Some(self.read(crate::FS_BASE, Width::B64))
        } else if segment == Register::GS {
            Some(self.read(crate::GS_BASE, Width::B64))
        } else {
            None
        }
    }

    pub(crate) fn memory_with_rsp(
        &mut self,
        i: &Instruction,
        w: Width,
        rsp: Option<Val>,
    ) -> Result<(Val, Access), String> {
        let access = Access { width: w, endian: Endian::Little, align: 1 };
        if let Some((addr, checked_width)) = self.checked && checked_width == w {
            return Ok((addr, access));
        }
        let offset = self.address_with_rsp(i, rsp)?;
        let segment_base = self.segment_base(i.memory_segment());
        // The address-size calculation wraps before adding the full segment base.
        // Long mode ignores CS/DS/ES/SS overrides; the default stack base selects
        // #SS unless FS or GS actually supplies a segment base instead.
        let (addr, reason) = if let Some(base) = segment_base {
            (self.bin(Binary::Add, base, offset), GP)
        } else if matches!(
            i.memory_base(),
            Register::RSP | Register::RBP | Register::ESP | Register::EBP
        ) {
            (offset, crate::SS)
        } else {
            (offset, GP)
        };
        self.check_access(addr, w, reason);
        self.checked = Some((addr, w));
        Ok((addr, access))
    }
    pub(crate) fn check_access(&mut self, addr: Val, w: Width, reason: TrapReason) {
        let count = u64::from(w.bits() / 8);
        if self.assumptions.canonical_memory {
            let omit = match addr {
                Val::Imm(_, first) => {
                    crate::canonical(first)
                        && (count <= 1 || crate::canonical(first.wrapping_add(count - 1)))
                }
                Val::Ssa(_) => true,
            };
            if omit {
                return;
            }
        }
        self.canonical(addr, reason);
        if count > 1 {
            let last = self.bin(Binary::Add, addr, lit(Width::B64, count - 1));
            self.canonical(last, reason);
        }
    }
    pub(crate) fn write_mem(&mut self, addr: Val, access: Access, value: Val) {
        self.insts.push(Inst {
            op: Op::WriteMem(access),
            args: vec![addr.operand(), value.operand()],
            results: vec![],
        });
    }
    pub(crate) fn operand(&mut self, i: &Instruction, n: u32, w: Width) -> Result<Val, String> {
        if i.op_kind(n) == OpKind::Register {
            let r = i.op_register(n);
            let v = if r.is_xmm() && r.number() < 16 {
                self.read(RegId(32 + r.number() as u16), reg_width(r)?)
            } else if r.is_ymm() && r.number() < 16 {
                let xmm_w = Width::new(128).expect("XMM width");
                let lo = self.read(RegId(32 + r.number() as u16), xmm_w);
                let hi = self.read(RegId(48 + r.number() as u16), xmm_w);
                self.concat(hi, lo)
            } else {
                self.gpr(r)?
            };
            if v.width() != w {
                return Err("unsupported register width".into());
            }
            Ok(v)
        } else if i.op_kind(n) == OpKind::Memory {
            let (a, m) = self.memory(i, w)?;
            Ok(self.emit(Op::ReadMem(m), w, &[a]))
        } else {
            Ok(lit(w, i.try_immediate(n).map_err(|e| e.to_string())?))
        }
    }
    pub(crate) fn store(&mut self, i: &Instruction, n: u32, v: Val) -> Result<(), String> {
        if i.op_kind(n) == OpKind::Memory {
            let (addr, m) = self.memory(i, v.width())?;
            self.write_mem(addr, m, v);
            return Ok(());
        }
        if i.op_kind(n) != OpKind::Register {
            return Err("not a destination operand".into());
        }
        self.store_register(i.op_register(n), v)
    }
    pub(crate) fn store_register(&mut self, r: Register, v: Val) -> Result<(), String> {
        if reg_width(r)? != v.width() {
            return Err("incorrect destination width".into());
        }
        if r.is_xmm() && r.number() < 16 {
            self.write(RegId(32 + r.number() as u16), v);
            return Ok(());
        }
        if r.is_ymm() && r.number() < 16 {
            let xmm_w = Width::new(128).expect("XMM width");
            let lo = self.extract(v, 0, xmm_w);
            let hi = self.extract(v, 128, xmm_w);
            self.write(RegId(32 + r.number() as u16), lo);
            self.write(RegId(48 + r.number() as u16), hi);
            return Ok(());
        }
        if !r.is_gpr() {
            return Err("unsupported destination register".into());
        }
        let id = RegId(r.full_register().number() as u16);
        let w = v.width();
        let value = if w == Width::B64 {
            v
        } else if w == Width::B32 {
            self.emit(Op::ZExt(Width::B64), Width::B64, &[v])
        } else {
            let high = matches!(r, Register::AH | Register::CH | Register::DH | Register::BH);
            let start = if high { 8 } else { 0 };
            let end = start + w.bits();
            let old = self.read(id, Width::B64);
            let upper = self.extract(
                old,
                end,
                Width::new(64 - end).expect("remaining register bits"),
            );
            let combined = self.concat(upper, v);
            if high {
                let low = self.extract(old, 0, Width::B8);
                self.concat(combined, low)
            } else {
                combined
            }
        };
        self.write(id, value);
        Ok(())
    }
}

fn address_width(i: &Instruction) -> Width {
    let r = i.memory_base();
    let idx = i.memory_index();
    if r.is_gpr32()
        || r == Register::EIP
        || idx.is_gpr32()
        || (r == Register::None && idx == Register::None && i.memory_displ_size() == 4)
    {
        Width::B32
    } else {
        Width::B64
    }
}
fn reg_width(r: Register) -> Result<Width, String> {
    Width::new((r.size() * 8) as u16).ok_or_else(|| "register has no bit width".into())
}
pub(crate) fn width_of(i: &Instruction, n: u32) -> Result<Width, String> {
    if i.op_kind(n) == OpKind::Register {
        reg_width(i.op_register(n))
    } else if i.op_kind(n) == OpKind::Memory {
        Width::new((i.memory_size().size() * 8) as u16).ok_or_else(|| "unknown memory width".into())
    } else {
        Err("size cannot be inferred from this operand".into())
    }
}
