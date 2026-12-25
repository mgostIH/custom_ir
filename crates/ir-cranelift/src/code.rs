use std::sync::OnceLock;
use cranelift_codegen::{
    Context,
    control::ControlPlane,
    isa::OwnedTargetIsa,
    settings::{self, Configurable},
};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use dynasmrt::{
    cache_control::{prepare_for_execution, synchronize_icache},
    mmap::{ExecutableBuffer, MutableBuffer},
};
use ir_core::ast::Function;

use crate::{CompileOptions, Layout, lower::lower};

fn host() -> Result<OwnedTargetIsa, String> {
    static HOST_ISA: OnceLock<Result<OwnedTargetIsa, String>> = OnceLock::new();
    HOST_ISA
        .get_or_init(|| {
            let mut flags = settings::builder();
            flags.set("opt_level", "speed").map_err(|e| e.to_string())?;
            flags
                .set("enable_verifier", "true")
                .map_err(|e| e.to_string())?;
            // Large native frames touch every guard page in order; inline probes keep
            // the JIT body free of a `__cranelift_probestack` relocation.
            flags
                .set("enable_probestack", "true")
                .map_err(|e| e.to_string())?;
            flags
                .set("probestack_strategy", "inline")
                .map_err(|e| e.to_string())?;
            cranelift_native::builder()
                .map_err(str::to_owned)?
                .finish(settings::Flags::new(flags))
                .map_err(|e| e.to_string())
        })
        .clone()
}

pub(crate) fn jit(
    f: &Function,
    layout: &Layout<'_>,
    options: CompileOptions,
) -> Result<ExecutableBuffer, String> {
    let isa = host()?;
    let mut ctx = Context::for_function(lower(f, layout, &*isa, options)?);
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
    let exec = buffer.make_exec().map_err(|e| e.to_string())?;
    prepare_for_execution(&exec);
    Ok(exec)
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
    compile_object_with(f, CompileOptions::default())
}

/// Like [`compile_object`]. With `fast_regions > 0`, `ir_entry` requires a
/// fifth C argument, `const struct ir_region *regions`, with this native layout:
/// ```c
/// struct ir_region {
///     uint64_t guest_base, byte_len;
///     const uint8_t *host_ptr;
///     uint32_t flags; /* bit 0: writable; bit 1: require natural guest alignment */
/// };
/// ```
/// The caller supplies exactly `fast_regions` initialized descriptors in an
/// immutable, aligned array, including during callbacks. `byte_len == 0`
/// disables a slot (`host_ptr` may be null). Other slots must map disjoint,
/// nonwrapping guest ranges onto live flat buffers of at most `PTRDIFF_MAX`
/// bytes, writable when flagged. Do not map the frame, descriptors, MMIO,
/// or anything requiring observable callbacks. Supply all-empty slots while
/// recording. On return and at callbacks `cells[0]` holds the remaining fuel.
pub fn compile_object_with(f: &Function, options: CompileOptions) -> Result<Vec<u8>, String> {
    options.validate()?;
    let layout = Layout::new(f)?;
    let isa = host()?;
    let clif = lower(f, &layout, &*isa, options)?;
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
