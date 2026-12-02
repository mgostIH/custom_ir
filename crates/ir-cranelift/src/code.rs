use cranelift_codegen::{
    Context,
    control::ControlPlane,
    isa::OwnedTargetIsa,
    settings::{self, Configurable},
};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use dynasmrt::{
    cache_control::synchronize_icache,
    mmap::{ExecutableBuffer, MutableBuffer},
};
use ir_core::ast::Function;

use crate::{Layout, lower::lower};

fn host() -> Result<OwnedTargetIsa, String> {
    let mut flags = settings::builder();
    flags.set("opt_level", "speed").map_err(|e| e.to_string())?;
    flags
        .set("enable_verifier", "true")
        .map_err(|e| e.to_string())?;
    cranelift_native::builder()
        .map_err(str::to_owned)?
        .finish(settings::Flags::new(flags))
        .map_err(|e| e.to_string())
}

pub(crate) fn jit(f: &Function, layout: &Layout<'_>) -> Result<ExecutableBuffer, String> {
    let isa = host()?;
    let mut ctx = Context::for_function(lower(f, layout, &*isa)?);
    let compiled = ctx
        .compile(&*isa, &mut ControlPlane::default())
        .map_err(|e| format!("Cranelift: {}", e.inner))?;
    // All host callbacks are indirect through the C ABI. Never execute an
    // unresolved relocation (e.g. a libcall introduced by a different ISA).
    if !compiled.buffer.relocs().is_empty() {
        return Err("native JIT body requires unresolved relocations".into());
    }
    let bytes = compiled.code_buffer();
    if bytes.is_empty() {
        return Err("Cranelift emitted an empty body".into());
    }
    let mut buffer = MutableBuffer::new(bytes.len()).map_err(|e| e.to_string())?;
    buffer.set_len(bytes.len());
    buffer.copy_from_slice(bytes);
    synchronize_icache(&buffer);
    buffer.make_exec().map_err(|e| e.to_string())
}

/// Emit a relocatable host object exporting `ir_entry` with C ABI:
/// `uint32_t ir_entry(uint64_t *cells, void *ctx, callback cb, uint32_t entry_block)`.
/// Callback: `uint32_t cb(void *ctx,uint32_t block,uint32_t instruction)`.
/// A zero callback status continues; a nonzero status returns [`crate::FAILED`].
/// Callers allocate and initialize the [`Layout`], implement the indexed IR
/// operations under the same host contract, and interpret the returned block's
/// terminator. On `Call`, resume at that block's continuation. Object files are
/// targeted to the compiling host's ISA, including its enabled CPU features.
pub fn compile_object(f: &Function) -> Result<Vec<u8>, String> {
    let layout = Layout::new(f)?;
    let isa = host()?;
    let clif = lower(f, &layout, &*isa)?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "l1", default_libcall_names()).map_err(|e| e.to_string())?,
    );
    let id = module
        .declare_function("ir_entry", Linkage::Export, &clif.signature)
        .map_err(|e| e.to_string())?;
    let mut ctx = Context::for_function(clif);
    module
        .define_function(id, &mut ctx)
        .map_err(|e| e.to_string())?;
    module.finish().emit().map_err(|e| e.to_string())
}
