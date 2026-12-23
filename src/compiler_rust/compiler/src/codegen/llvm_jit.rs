//! LLVM JIT compiler using inkwell's ExecutionEngine.
//!
//! Reuses the existing `LlvmBackend` + `LlvmEmitter` for compilation,
//! but instead of emitting object files, creates an in-memory JIT
//! execution engine for direct function invocation.
//!
//! Requires the `llvm` feature flag.

use std::collections::HashMap;

use inkwell::context::Context;
use inkwell::execution_engine::ExecutionEngine;
use inkwell::targets::InitializationConfig;
use inkwell::OptimizationLevel;

use crate::mir::{MirFunction, MirModule};

use super::llvm::LlvmBackend;

/// LLVM JIT compiler for Simple functions.
///
/// Uses inkwell's MCJIT execution engine to compile MIR functions
/// to native code for direct in-process execution.
pub struct LlvmJitCompiler {
    // Fields that borrow from an LLVM context MUST be declared before that
    // context so Rust's drop order (declaration order) destroys them first.
    execution_engine: Option<ExecutionEngine<'static>>,
    /// The backend whose `Context` owns the module currently inside
    /// `execution_engine`.
    ///
    /// This field exists because it is the ONLY thing keeping that context
    /// alive. `compile_module` builds the module in a `LlvmBackend`'s context
    /// and hands the module to `create_jit_execution_engine`; MCJIT then OWNS
    /// the module. When the backend was a plain local, its `Box<Context>` was
    /// freed at the end of `compile_module` while MCJIT still held the module,
    /// so dropping the engine later ran `~Module` against a freed
    /// `LLVMContext` and segfaulted inside
    /// `llvm::LLVMContext::removeModule` — the crash `test_llvm_jit_basic`
    /// hit on teardown, after its `assert_eq!(result, 42)` had already passed.
    ///
    /// Declared AFTER `execution_engine` on purpose: the engine must be
    /// destroyed while this context is still valid.
    jit_backend: Option<LlvmBackend>,
    compiled_funcs: HashMap<String, u64>,
    target: simple_common::target::Target,
    /// Owned LLVM context – dropped LAST so borrowing fields are valid.
    ///
    /// NOTE: this is NOT the context the JIT module lives in; modules are
    /// created inside `jit_backend`'s context. It is kept because it is what
    /// makes the `'static` lifetimes on this struct sound for any future field
    /// that borrows from the compiler's own context.
    context: Box<Context>,
}

// Safety: LlvmJitCompiler owns its data and function pointers are valid
// while the compiler is alive.
unsafe impl Send for LlvmJitCompiler {}

#[allow(dead_code)]
fn missing_llvm_target(name: &str) -> String {
    format!(
        "LLVM target {} is not available: the linked LLVM was built without it (llvm-config --targets-built)",
        name
    )
}

impl LlvmJitCompiler {
    /// Create a new LLVM JIT compiler targeting the host.
    pub fn new() -> Result<Self, String> {
        Self::new_for_target(simple_common::target::Target::host())
    }

    /// Create an LLVM JIT compiler for a specific target.
    /// Initializes the appropriate LLVM target backend.
    pub fn new_for_target(target: simple_common::target::Target) -> Result<Self, String> {
        use simple_common::target::TargetArch;
        match target.arch {
            // FreeBSD bootstrap LLVM is RISCV-only (see compiler/Cargo.toml),
            // so inkwell there lacks the x86/arm/aarch64 initializer symbols;
            // those arches fall through to the native initializer instead.
            #[cfg(not(target_os = "freebsd"))]
            TargetArch::X86 | TargetArch::X86_64 => {
                #[cfg(llvm_has_x86)]
                inkwell::targets::Target::initialize_x86(&InitializationConfig::default());
                #[cfg(not(llvm_has_x86))]
                return Err(missing_llvm_target("X86"));
            }
            #[cfg(not(target_os = "freebsd"))]
            TargetArch::Aarch64 => {
                #[cfg(llvm_has_aarch64)]
                inkwell::targets::Target::initialize_aarch64(&InitializationConfig::default());
                #[cfg(not(llvm_has_aarch64))]
                return Err(missing_llvm_target("AArch64"));
            }
            #[cfg(not(target_os = "freebsd"))]
            TargetArch::Arm => {
                #[cfg(llvm_has_arm)]
                inkwell::targets::Target::initialize_arm(&InitializationConfig::default());
                #[cfg(not(llvm_has_arm))]
                return Err(missing_llvm_target("ARM"));
            }
            TargetArch::Riscv32 | TargetArch::Riscv64 => {
                #[cfg(llvm_has_riscv)]
                inkwell::targets::Target::initialize_riscv(&InitializationConfig::default());
                #[cfg(not(llvm_has_riscv))]
                return Err(missing_llvm_target("RISCV"));
            }
            _ => {
                inkwell::targets::Target::initialize_native(&InitializationConfig::default())
                    .map_err(|e| format!("LLVM native init: {}", e))?;
            }
        }

        let context = Box::new(Context::create());
        // Safety: the raw pointer is valid for the lifetime of the struct because
        // `context` (Box<Context>) is the LAST field and therefore dropped LAST,
        // after all borrowing fields (execution_engine, etc.) are already gone.
        let _ctx_ref: &'static Context = unsafe { &*(context.as_ref() as *const Context) };

        Ok(Self {
            execution_engine: None,
            jit_backend: None,
            compiled_funcs: HashMap::new(),
            target,
            context,
        })
    }

    /// Compile a MIR module, making functions available for execution.
    pub fn compile_module(&mut self, mir: &MirModule) -> Result<(), String> {
        let module_name = mir.name.as_deref().unwrap_or("jit_module");

        // Set up the LLVM backend for compilation
        let mut backend = LlvmBackend::new(self.target.clone()).map_err(|e| format!("LLVM backend init: {}", e))?;
        backend.jit_runtime_errors = true;

        // Initialize the backend's internal module and builder
        backend
            .create_module(module_name)
            .map_err(|e| format!("LLVM JIT create module: {}", e))?;

        // Forward-declare all function signatures via the backend
        for func in &mir.functions {
            let param_types: Vec<_> = func.params.iter().map(|p| p.ty).collect();
            backend
                .create_function_signature(&func.name, &param_types, &func.return_type)
                .map_err(|e| format!("LLVM JIT declare '{}': {}", func.name, e))?;
        }

        // Compile function bodies using the backend
        compile_functions_into_module(&backend, &mir.functions)?;

        // Take the module from the backend to create the JIT execution engine
        let module = backend
            .take_module()
            .ok_or_else(|| "LLVM JIT: failed to take module from backend".to_string())?;

        // Create JIT execution engine from the compiled module
        let ee = module
            .create_jit_execution_engine(OptimizationLevel::Default)
            .map_err(|e| format!("LLVM JIT engine: {}", e))?;

        // Collect function addresses
        for func in &mir.functions {
            if !func.blocks.is_empty() {
                if let Ok(addr) = ee.get_function_address(&func.name) {
                    if addr != 0 {
                        self.compiled_funcs.insert(func.name.clone(), addr as u64);
                    }
                }
            }
        }

        // Retire the PREVIOUS engine before its backend's context goes away,
        // then store the new pair. Assigning `jit_backend` first would free the
        // old context while the old engine still owned a module in it — the
        // very use-after-free this pairing exists to prevent.
        self.execution_engine = None;
        self.jit_backend = None;
        self.execution_engine = Some(ee);
        self.jit_backend = Some(backend);
        Ok(())
    }

    /// Execute a compiled function by name with i64 arguments.
    pub fn execute(&self, name: &str, args: &[i64]) -> Result<i64, String> {
        let addr = self
            .compiled_funcs
            .get(name)
            .copied()
            .ok_or_else(|| format!("LLVM JIT: function '{}' not found", name))?;

        unsafe {
            match args.len() {
                0 => {
                    let func: fn() -> i64 = std::mem::transmute(addr as *const u8);
                    Ok(func())
                }
                1 => {
                    let func: fn(i64) -> i64 = std::mem::transmute(addr as *const u8);
                    Ok(func(args[0]))
                }
                2 => {
                    let func: fn(i64, i64) -> i64 = std::mem::transmute(addr as *const u8);
                    Ok(func(args[0], args[1]))
                }
                3 => {
                    let func: fn(i64, i64, i64) -> i64 = std::mem::transmute(addr as *const u8);
                    Ok(func(args[0], args[1], args[2]))
                }
                n => Err(format!("LLVM JIT: unsupported argument count {} for '{}'", n, name)),
            }
        }
    }

    /// Check if a function is compiled and available.
    pub fn has_function(&self, name: &str) -> bool {
        self.compiled_funcs.contains_key(name)
    }
}

/// Compile function bodies using the backend's internal module.
///
/// This is a simplified compilation path. For full feature support,
/// functions are compiled through the LlvmBackend's emitter pipeline.
fn compile_functions_into_module(backend: &LlvmBackend, functions: &[MirFunction]) -> Result<(), String> {
    for func in functions {
        if !func.blocks.is_empty() {
            backend
                .compile_function(func)
                .map_err(|e| format!("LLVM JIT compile '{}': {}", func.name, e))?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod target_availability_tests {
    use super::*;
    use simple_common::target::{Target, TargetArch};

    // On a host LLVM built without RISCV, requesting it must be a clear error.
    #[cfg(not(llvm_has_riscv))]
    #[test]
    fn missing_riscv_target_is_clear_error() {
        let mut t = Target::host();
        t.arch = TargetArch::Riscv64;
        let err = LlvmJitCompiler::new_for_target(t).err().expect("must fail");
        assert!(err.contains("LLVM target RISCV is not available"), "{err}");
    }

    #[cfg(not(llvm_has_arm))]
    #[test]
    fn missing_arm_target_is_clear_error() {
        let mut t = Target::host();
        t.arch = TargetArch::Arm;
        let err = LlvmJitCompiler::new_for_target(t).err().expect("must fail");
        assert!(err.contains("LLVM target ARM is not available"), "{err}");
    }
}
