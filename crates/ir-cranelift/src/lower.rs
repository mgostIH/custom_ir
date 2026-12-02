use std::{collections::HashMap, ops::Range};

use cranelift_codegen::{
    ir::{
        self, AbiParam, Block, BlockArg, InstBuilder, MemFlagsData, SigRef, Signature, Value,
        types::{I32, I64},
    },
    isa::TargetIsa,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch};
use ir_core::ast::{
    Binding, Bits, Block as IrBlock, Function, Inst, Op, Operand, Term, ValueId, Width,
};

use crate::{CompileOptions, FAILED, FUEL, Layout, ops};

mod memory;
use self::memory::{FastAccess, FastMemory};

pub(crate) fn lower(
    f: &Function,
    layout: &Layout<'_>,
    isa: &dyn TargetIsa,
    options: CompileOptions,
) -> Result<ir::Function, String> {
    let pointer = AbiParam::new(isa.pointer_type());
    let mut uint = AbiParam::new(I32);
    if isa.pointer_bits() > 32 {
        uint.extension = isa.default_argument_extension();
    }
    let mut signature = Signature::new(isa.default_call_conv());
    signature.params.extend([pointer, pointer, pointer, uint]);
    if options.fast_regions != 0 {
        signature.params.push(pointer);
    }
    signature.returns.push(uint);
    let mut callback_signature = Signature::new(isa.default_call_conv());
    callback_signature.params.extend([pointer, uint, uint]);
    callback_signature.returns.push(uint);

    let mut native = ir::Function::with_name_signature(ir::UserFuncName::user(0, 0), signature);
    let mut builder_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut native, &mut builder_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    let &[cells, context, callback, selector, ref rest @ ..] = b.block_params(entry) else {
        unreachable!("native entry signature has four or five parameters");
    };
    let descriptors = rest.first().copied();
    let callback_signature = b.import_signature(callback_signature);
    let (failed, exhausted) = (b.create_block(), b.create_block());
    b.set_cold_block(failed);
    b.set_cold_block(exhausted);
    let mut blocks = Vec::with_capacity(f.blocks.len());
    for (index, block) in f.blocks.iter().enumerate() {
        let count = block
            .params
            .iter()
            .map(|param| limbs(param.width))
            .sum::<usize>();
        if count > usize::from(u16::MAX) {
            return Err(format!(
                "bb{index} has too many block parameter limbs for Cranelift"
            ));
        }
        let header = b.create_block();
        blocks.push(header);
        for _ in 0..count {
            b.append_block_param(header, I64);
        }
        b.append_block_param(header, I64); // Remaining fuel, before this block's charge.
    }

    b.switch_to_block(entry);
    let fast =
        descriptors.and_then(|ptr| FastMemory::load(&mut b, f, isa, ptr, options.fast_regions));
    let frame = Frame { layout, cells };
    let initial_fuel = frame.load(&mut b, 0);
    let mut lowering = Lowering {
        frame,
        fast,
        context,
        callback,
        callback_signature,
        failed,
        exhausted,
        blocks,
        uses: using_blocks(f),
        cache: Cache::default(),
        widths: Vec::new(),
        inputs: Vec::new(),
        yes: Vec::new(),
        no: Vec::new(),
    };
    lowering.emit_entry(&mut b, f, selector, initial_fuel);
    for (index, block) in f.blocks.iter().enumerate() {
        lowering.emit_block(&mut b, f, index, block);
    }
    b.switch_to_block(failed);
    // The invalid selector and a failed callback both leave the frame's fuel
    // authoritative, including any fuel change made by the callback.
    return_code(&mut b, FAILED);
    b.switch_to_block(exhausted);
    let zero = b.ins().iconst(I64, 0);
    lowering.frame.store(&mut b, 0, zero);
    return_code(&mut b, FUEL);
    b.seal_all_blocks();
    b.finalize(isa.frontend_config());
    Ok(native)
}

fn limbs(width: Width) -> usize {
    usize::from(width.bits().div_ceil(64))
}

fn code_value(b: &mut FunctionBuilder<'_>, code: u32) -> Value {
    b.ins().iconst(I32, i64::from(code as i32))
}

fn return_code(b: &mut FunctionBuilder<'_>, code: u32) {
    let code = code_value(b, code);
    b.ins().return_(&[code]);
}

// Track the sole using block, or the sentinel for uses in multiple blocks. If a
// definition has a use in a different block, that use may execute after a resume
// on a path which bypasses the definition's CLIF block.
fn using_blocks(f: &Function) -> HashMap<ValueId, usize> {
    let mut uses = HashMap::new();
    for (index, block) in f.blocks.iter().enumerate() {
        let mut visit = |arg: &Operand| {
            if let Operand::Value(id) = *arg {
                let prior = uses.entry(id).or_insert(index);
                if *prior != index {
                    *prior = usize::MAX;
                }
            }
        };
        for inst in &block.insts {
            inst.args.iter().for_each(&mut visit);
        }
        block.term.visit_operands(visit);
    }
    uses
}

struct Frame<'a, 'f> {
    layout: &'a Layout<'f>,
    cells: Value,
}

impl Frame<'_, '_> {
    fn load(&self, b: &mut FunctionBuilder<'_>, slot: usize) -> Value {
        b.ins().load(
            I64,
            MemFlagsData::new().with_notrap(),
            self.cells,
            (slot * 8) as i32,
        )
    }

    fn store(&self, b: &mut FunctionBuilder<'_>, slot: usize, value: Value) {
        b.ins().store(
            MemFlagsData::new().with_notrap(),
            value,
            self.cells,
            (slot * 8) as i32,
        );
    }

    fn load_binding<T: From<Value>>(
        &self,
        b: &mut FunctionBuilder<'_>,
        id: ValueId,
        width: Width,
        out: &mut Vec<T>,
    ) {
        let first = self.layout.slot(id);
        out.extend((first..first + limbs(width)).map(|slot| T::from(self.load(b, slot))));
    }

    fn store_binding(&self, b: &mut FunctionBuilder<'_>, id: ValueId, values: &[Value]) {
        let first = self.layout.slot(id);
        for (limb, &value) in values.iter().enumerate() {
            self.store(b, first + limb, value);
        }
    }
}

// CLIF values cached for one IR block (which may span several CLIF blocks). A
// cached frame load, callback result, or rematerialized literal needs no spill.
#[derive(Default)]
struct Cache {
    words: Vec<Value>,
    locals: HashMap<ValueId, Local>,
}

struct Local {
    words: Range<usize>,
    needs_spill: bool,
}

impl Cache {
    fn read<'a>(
        &'a mut self,
        b: &mut FunctionBuilder<'_>,
        frame: &Frame<'_, '_>,
        id: ValueId,
    ) -> &'a [Value] {
        let local = self.locals.entry(id).or_insert_with(|| {
            let first = self.words.len();
            if let Some(bits) = frame.layout.constant(id) {
                literal(b, bits, &mut self.words);
            } else {
                frame.load_binding(b, id, frame.layout.width(id), &mut self.words);
            }
            Local {
                words: first..self.words.len(),
                needs_spill: false,
            }
        });
        &self.words[local.words.clone()]
    }

    fn spill(
        &mut self,
        b: &mut FunctionBuilder<'_>,
        frame: &Frame<'_, '_>,
        id: ValueId,
        always: bool,
    ) {
        if let Some(local) = self.locals.get_mut(&id)
            && local.needs_spill
        {
            frame.store_binding(b, id, &self.words[local.words.clone()]);
            // A cold-only spill does not initialize the frame on the hit path.
            if always {
                local.needs_spill = false;
            }
        }
    }

    fn remember(&mut self, id: ValueId, words: Range<usize>, needs_spill: bool) {
        self.locals.insert(id, Local { words, needs_spill });
    }

    fn operands<T: From<Value>>(
        &mut self,
        b: &mut FunctionBuilder<'_>,
        frame: &Frame<'_, '_>,
        args: &[Operand],
        out: &mut Vec<T>,
    ) {
        out.clear();
        for arg in args {
            match arg {
                Operand::Imm(bits) => literal(b, bits, out),
                Operand::Value(id) => {
                    out.extend(self.read(b, frame, *id).iter().copied().map(T::from));
                }
            }
        }
    }

    fn scalar(
        &mut self,
        b: &mut FunctionBuilder<'_>,
        frame: &Frame<'_, '_>,
        arg: &Operand,
    ) -> Value {
        match arg {
            Operand::Imm(bits) => b.ins().iconst(I64, bits.low_u64() as i64),
            Operand::Value(id) => self.read(b, frame, *id)[0],
        }
    }
}

fn literal<T: From<Value>>(b: &mut FunctionBuilder<'_>, bits: &Bits, out: &mut Vec<T>) {
    if let Some(big) = bits.as_biguint() {
        let mut digits = big.iter_u64_digits();
        out.extend(
            (0..limbs(bits.width()))
                .map(|_| T::from(b.ins().iconst(I64, digits.next().unwrap_or(0) as i64))),
        );
    } else {
        out.push(b.ins().iconst(I64, bits.low_u64() as i64).into());
    }
}

struct Lowering<'a, 'f> {
    frame: Frame<'a, 'f>,
    fast: Option<FastMemory>,
    context: Value,
    callback: Value,
    callback_signature: SigRef,
    failed: Block,
    exhausted: Block,
    blocks: Vec<Block>,
    uses: HashMap<ValueId, usize>,
    cache: Cache,
    widths: Vec<Width>,
    inputs: Vec<Value>,
    yes: Vec<BlockArg>,
    no: Vec<BlockArg>,
}

impl Lowering<'_, '_> {
    fn emit_entry(
        &mut self,
        b: &mut FunctionBuilder<'_>,
        f: &Function,
        selector: Value,
        fuel: Value,
    ) {
        let mut switch = Switch::new();
        let first = b.create_block();
        switch.set_entry(0, first);
        let mut resumed = Vec::new();
        for block in &f.blocks {
            let Term::Call { continuation, .. } = &block.term else {
                continue;
            };
            let index = continuation.block.0 as usize;
            if switch.entries().contains_key(&(index as u128)) {
                continue;
            }
            let stub = b.create_block();
            resumed.push((stub, index));
            switch.set_entry(index as u128, stub);
        }
        switch.emit(b, selector, self.failed);
        b.switch_to_block(first);
        b.ins().jump(self.blocks[0], &[fuel.into()]);
        for (stub, index) in resumed {
            b.switch_to_block(stub);
            self.yes.clear();
            for param in &f.blocks[index].params {
                self.frame
                    .load_binding(b, param.id, param.width, &mut self.yes);
            }
            self.yes.push(fuel.into());
            b.ins().jump(self.blocks[index], &self.yes);
        }
    }

    fn escapes(&self, block: usize, id: ValueId) -> bool {
        self.uses
            .get(&id)
            .is_some_and(|&use_block| use_block != block)
    }

    fn bind(
        &mut self,
        b: &mut FunctionBuilder<'_>,
        index: usize,
        id: ValueId,
        words: Range<usize>,
    ) {
        let escapes = self.escapes(index, id);
        if escapes {
            self.frame
                .store_binding(b, id, &self.cache.words[words.clone()]);
        }
        self.cache.remember(id, words, !escapes);
    }

    fn emit_block(
        &mut self,
        b: &mut FunctionBuilder<'_>,
        f: &Function,
        index: usize,
        block: &IrBlock,
    ) {
        let header = self.blocks[index];
        b.switch_to_block(header);
        let params = b.block_params(header);
        let (&fuel, params) = params.split_last().expect("blocks have a fuel parameter");
        self.cache.locals.clear();
        self.cache.words.clear();
        self.cache.words.extend_from_slice(params);
        let body = b.create_block();
        b.ins().brif(fuel, body, &[], self.exhausted, &[]);
        b.switch_to_block(body);
        let mut remaining = b.ins().iadd_imm_s(fuel, -1);

        let mut first = 0;
        for param in &block.params {
            let end = first + limbs(param.width);
            self.bind(b, index, param.id, first..end);
            first = end;
        }
        for (ip, inst) in block.insts.iter().enumerate() {
            self.emit_inst(b, index, ip, inst, &mut remaining);
        }
        self.emit_term(b, f, index, &block.term, remaining);
    }

    fn emit_inst(
        &mut self,
        b: &mut FunctionBuilder<'_>,
        block: usize,
        ip: usize,
        inst: &Inst,
        remaining: &mut Value,
    ) {
        if matches!(&inst.op, Op::Const(_)) {
            return;
        }
        if self.fast.is_some()
            && let Some(access) = FastAccess::of(&inst.op)
        {
            *remaining = self.emit_fast(b, block, ip, inst, access, *remaining);
            return;
        }
        self.widths.clear();
        self.widths.extend(inst.args.iter().map(|arg| match arg {
            Operand::Imm(bits) => bits.width(),
            Operand::Value(id) => self.frame.layout.width(*id),
        }));
        if ops::native(&inst.op, &self.widths, &inst.results) {
            self.cache
                .operands(b, &self.frame, &inst.args, &mut self.inputs);
            let mut first = self.cache.words.len();
            ops::emit(
                b,
                &inst.op,
                &self.inputs,
                &self.widths,
                &mut self.cache.words,
            );
            for result in &inst.results {
                let end = first + limbs(result.width);
                self.bind(b, block, result.id, first..end);
                first = end;
            }
            debug_assert_eq!(first, self.cache.words.len());
        } else {
            *remaining = self.emit_callback(b, block, ip, inst, *remaining, false);
            // Results are already in the frame and are loaded on first CLIF use.
        }
    }

    fn emit_callback(
        &mut self,
        b: &mut FunctionBuilder<'_>,
        block: usize,
        ip: usize,
        inst: &Inst,
        remaining: Value,
        conditional: bool,
    ) -> Value {
        for (i, arg) in inst.args.iter().enumerate() {
            if let Operand::Value(id) = *arg
                && (!conditional || !inst.args[..i].contains(arg))
            {
                self.cache.spill(b, &self.frame, id, !conditional);
            }
        }
        self.frame.store(b, 0, remaining);
        let block = code_value(b, block as u32);
        let ip = code_value(b, ip as u32);
        let call = b.ins().call_indirect(
            self.callback_signature,
            self.callback,
            &[self.context, block, ip],
        );
        let status = b.inst_results(call)[0];
        // AOT callbacks may read and replace the budget via the ABI fuel cell.
        let remaining = self.frame.load(b, 0);
        let ok = b.create_block();
        if conditional {
            b.set_cold_block(ok);
        }
        b.ins().brif(status, self.failed, &[], ok, &[]);
        b.switch_to_block(ok);
        remaining
    }

    fn emit_fast(
        &mut self,
        b: &mut FunctionBuilder<'_>,
        block: usize,
        ip: usize,
        inst: &Inst,
        access: FastAccess,
        remaining: Value,
    ) -> Value {
        // Populate the shared cache before branching; entries defined on only
        // one of the paths would not dominate later uses.
        let address = self.cache.scalar(b, &self.frame, &inst.args[0]);
        let payload = access
            .write
            .then(|| self.cache.scalar(b, &self.frame, &inst.args[1]));
        let miss = b.create_block();
        b.set_cold_block(miss);
        let join = b.create_block();
        let next_fuel = b.append_block_param(join, I64);
        let result = inst.results.first().map(|result| {
            let word = b.append_block_param(join, I64);
            (result.id, word, self.escapes(block, result.id))
        });

        let memory = self
            .fast
            .as_ref()
            .expect("fast accesses require descriptors");
        let host = memory.guard(b, access, address, miss);
        if let Some(payload) = payload {
            memory.write(b, access, host, payload);
            b.ins().jump(join, &[remaining.into()]);
        } else {
            let value = memory.read(b, access, host);
            let (id, _, escapes) = result.expect("a memory read has a result");
            if escapes {
                self.frame.store(b, self.frame.layout.slot(id), value);
            }
            b.ins().jump(join, &[remaining.into(), value.into()]);
        }

        b.switch_to_block(miss);
        let remaining = self.emit_callback(b, block, ip, inst, remaining, true);
        if let Some((id, word, escapes)) = result {
            let value = self.frame.load(b, self.frame.layout.slot(id));
            b.ins().jump(join, &[remaining.into(), value.into()]);
            let first = self.cache.words.len();
            self.cache.words.push(word);
            self.cache.remember(id, first..first + 1, !escapes);
        } else {
            b.ins().jump(join, &[remaining.into()]);
        }
        b.switch_to_block(join);
        next_fuel
    }

    fn emit_term(
        &mut self,
        b: &mut FunctionBuilder<'_>,
        f: &Function,
        index: usize,
        term: &Term,
        remaining: Value,
    ) {
        match term {
            Term::Jump(edge) => {
                self.cache
                    .operands(b, &self.frame, &edge.args, &mut self.yes);
                self.yes.push(remaining.into());
                b.ins().jump(self.blocks[edge.block.0 as usize], &self.yes);
                return;
            }
            Term::BranchIf { cond, yes, no } => {
                let cond = self.cache.scalar(b, &self.frame, cond);
                self.cache
                    .operands(b, &self.frame, &yes.args, &mut self.yes);
                self.cache.operands(b, &self.frame, &no.args, &mut self.no);
                self.yes.push(remaining.into());
                self.no.push(remaining.into());
                b.ins().brif(
                    cond,
                    self.blocks[yes.block.0 as usize],
                    &self.yes,
                    self.blocks[no.block.0 as usize],
                    &self.no,
                );
                return;
            }
            Term::IndirectJump { context, target }
            | Term::Call {
                context, target, ..
            } => {
                let context = self.cache.scalar(b, &self.frame, context);
                let target = self.cache.scalar(b, &self.frame, target);
                if let Term::Call { continuation, .. } = term {
                    // A continuation can rebind its own parameters. Read all
                    // inputs first so neither the address nor another argument
                    // observes any of the new parameter assignments.
                    self.cache
                        .operands(b, &self.frame, &continuation.args, &mut self.inputs);
                    let mut first = 0;
                    for Binding { id, width } in &f.blocks[continuation.block.0 as usize].params {
                        let end = first + limbs(*width);
                        self.frame.store_binding(b, *id, &self.inputs[first..end]);
                        first = end;
                    }
                }
                self.frame.store(b, 1, context);
                self.frame.store(b, 2, target);
            }
            Term::Return(args) => {
                for arg in args {
                    if let Operand::Value(id) = *arg {
                        self.cache.spill(b, &self.frame, id, true);
                    }
                }
            }
            Term::TrapExit(_) => {}
        }
        self.frame.store(b, 0, remaining);
        return_code(b, index as u32);
    }
}
