//! JIT (Just-In-Time) compilation using Cranelift with JITModule.
//!
//! This module provides JIT compilation for Simple functions, allowing
//! the interpreter to compile hot paths to native code at runtime.

use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;

use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::Module;

pub(crate) use super::jit_dlsym::{dlsym_lookup, dlsym_resolves};

use crate::mir::{MirInst, MirModule};

use super::common_backend::{
    create_isa_and_flags, referenced_call_names, BackendError, BackendResult, BackendSettings, CodegenBackend,
};

// Re-export error types for backwards compatibility
pub use super::common_backend::BackendError as JitError;
pub type JitResult<T> = BackendResult<T>;

// Re-export provider types for convenience
pub use simple_native_loader::{default_runtime_provider, static_provider, RuntimeLoadMode, RuntimeSymbolProvider};

/// JIT compiler for Simple functions.
///
/// Compiles MIR functions to native code that can be executed directly.
pub struct JitCompiler {
    backend: CodegenBackend<JITModule>,
    /// Map of function names to their native function pointers
    compiled_funcs: HashMap<String, *const u8>,
    /// Host-callable compiled functions (uniform I64 ABI, no implicit local slots)
    /// exposed to nested `rt_jit_sandbox_invoke` callbacks during hybrid `simple run`.
    host_callable_fns: HashMap<String, super::jit_sandbox::HostJitFnEntry>,
    /// Runtime symbol provider (kept alive for the lifetime of the compiler;
    /// also queried by `unresolved_imports_called` to detect NULL-jump imports).
    provider: Arc<dyn RuntimeSymbolProvider>,
    /// Heap-backed global initialization runs once before the first JIT entry call.
    module_init_ran: AtomicBool,
    /// Number of globals in the most recently compiled module, retained only
    /// for the opt-in module-initializer stage trace.
    module_global_count: usize,
    /// True for `new_sandboxed`: every import resolves by construction (to an
    /// allowed symbol or the denied stub), so the NULL-slot guard is skipped.
    sandboxed: bool,
}

// Safety: The compiled function pointers are only valid while JitCompiler is alive
// and we don't share them across threads without synchronization.
unsafe impl Send for JitCompiler {}

impl JitCompiler {
    /// Create a new JIT compiler with the default runtime provider.
    ///
    /// Uses `default_runtime_provider()` which:
    /// - In debug builds: tries dynamic loading first, falls back to static
    /// - In release builds: uses static linking
    pub fn new() -> JitResult<Self> {
        Self::with_provider(default_runtime_provider())
    }

    /// Create a new JIT compiler with a specific runtime symbol provider.
    ///
    /// This allows customizing how runtime SFFI symbols are resolved:
    /// - `StaticSymbolProvider`: Zero-cost, compiled-in symbols
    /// - `DynamicSymbolProvider`: Load from shared library
    /// - `ChainedProvider`: Multiple libraries, first match wins
    pub fn with_provider(provider: Arc<dyn RuntimeSymbolProvider>) -> JitResult<Self> {
        let settings = BackendSettings::jit();
        let (_flags, isa) = create_isa_and_flags(&settings)?;

        let mut builder = JITBuilder::with_isa(isa.clone(), cranelift_module::default_libcall_names());

        // Register runtime SFFI symbols from the provider
        let symbols = seed_jit_runtime_symbol_table(provider.as_ref());
        let trusted_closure_runtime = super::fresh_closure_factory::trusted_runtime(&symbols);
        let trusted_reader_disposal = super::fresh_closure_factory::trusted_disposal_runtime(&symbols);
        let trusted_reader_copy = super::fresh_closure_factory::trusted_copy_runtime(&symbols);
        let trusted_reader_free = super::fresh_closure_factory::trusted_free_runtime(&symbols);
        register_seed_jit_runtime_symbols(&mut builder, &symbols);
        // Then every elf_utils name, at the address `jit_import_resolves` vouched
        // for. Without this a seed linked without --export-dynamic spliced calls
        // to the 81 elf_utils-only externs (rt_cranelift_*, spl_cranelift_*_v2, ...)
        // through the interpreter. Only the seed's own JIT gets it:
        // cranelift_sffi modules keep their runtime-table-only import contract.
        builder.symbol_lookup_fn(Box::new(|name| {
            crate::elf_utils::resolve_runtime_symbol(name).map(|addr| addr as *const u8)
        }));
        #[cfg(windows)]
        builder.symbol_lookup_fn(Box::new(|name| dlsym_lookup(name)));

        let module = JITModule::new(builder);
        let mut backend = CodegenBackend::with_module(module)?;
        backend.codegen_isa = Some(isa);
        backend.codegen_workers = jit_codegen_workers();
        backend.jit_runtime_errors = true;
        backend.trusted_closure_runtime = trusted_closure_runtime;
        backend.trusted_reader_disposal = trusted_reader_disposal;
        backend.trusted_reader_copy = trusted_reader_copy;
        backend.trusted_reader_free = trusted_reader_free;
        backend.trusted_reader_runtime = super::fresh_closure_factory::trusted_reader_runtime(&symbols);

        Ok(Self {
            backend,
            compiled_funcs: HashMap::new(),
            host_callable_fns: HashMap::new(),
            provider,
            module_init_ran: AtomicBool::new(false),
            module_global_count: 0,
            sandboxed: false,
        })
    }

    /// Create a JIT compiler for a sandboxed module (codegen/jit_sandbox.rs).
    ///
    /// Imports resolve ONLY to: a runtime-table symbol that `native_allowed`
    /// accepts, one of `host_symbols`, or a Cranelift libcall. Every other
    /// name binds to `denied`, which leaves the sandbox when called, so no
    /// lowering path can reach an unlisted process symbol. The `dlsym`
    /// fallback of the ordinary JIT is never consulted.
    pub fn new_sandboxed(
        provider: Arc<dyn RuntimeSymbolProvider>,
        native_allowed: &dyn Fn(&str) -> bool,
        host_symbols: &[(String, *const u8)],
        denied: *const u8,
        state_addr: i64,
    ) -> JitResult<Self> {
        let settings = BackendSettings::jit();
        let (_flags, isa) = create_isa_and_flags(&settings)?;
        let mut builder = JITBuilder::with_isa(isa.clone(), cranelift_module::default_libcall_names());
        for (name, ptr) in seed_jit_runtime_symbol_table(provider.as_ref()) {
            if native_allowed(name) {
                // Through a thunk where the ABI allows, so the deadline is read
                // when the call returns (codegen/jit_sandbox.rs).
                let linked = super::jit_sandbox::runtime_thunk_for(name, ptr).unwrap_or(ptr);
                builder.symbol(name, linked);
            }
        }
        for (name, ptr) in host_symbols {
            builder.symbol(name.as_str(), *ptr);
        }
        let denied_addr = denied as usize;
        // Lookup functions are tried last-registered first, so this one
        // answers every name the explicit symbols above do not.
        builder.symbol_lookup_fn(Box::new(move |name| {
            if SANDBOX_LIBCALLS.contains(&name) {
                if let Some(ptr) = dlsym_lookup(name) {
                    return Some(ptr);
                }
            }
            Some(denied_addr as *const u8)
        }));

        let module = JITModule::new(builder);
        let mut backend = CodegenBackend::with_module(module)?;
        backend.codegen_isa = Some(isa);
        backend.codegen_workers = jit_codegen_workers();
        backend.jit_runtime_errors = true;
        backend.sandbox_state_addr = Some(state_addr);

        Ok(Self {
            backend,
            compiled_funcs: HashMap::new(),
            host_callable_fns: HashMap::new(),
            provider,
            module_init_ran: AtomicBool::new(false),
            module_global_count: 0,
            sandboxed: true,
        })
    }

    /// Names of every function and data object the compiled module imports.
    pub fn imported_names(&self) -> (Vec<String>, Vec<String>) {
        use cranelift_module::{Linkage, Module};
        let decls = self.backend.module.declarations();
        let functions = decls
            .get_functions()
            .filter(|(_, decl)| decl.linkage == Linkage::Import)
            .filter_map(|(_, decl)| decl.name.clone())
            .collect();
        let data = decls
            .get_data_objects()
            .filter(|(_, decl)| decl.linkage == Linkage::Import)
            .filter_map(|(_, decl)| decl.name.clone())
            .collect();
        (functions, data)
    }

    /// Create a new JIT compiler with static symbol resolution only.
    ///
    /// This is the most efficient option with zero runtime lookup cost.
    pub fn new_static() -> JitResult<Self> {
        Self::with_provider(static_provider())
    }

    /// Body-loop counters of the most recent `compile_module`.
    pub fn body_loop_stats(&self) -> super::common_backend::BodyLoopStats {
        self.backend.body_loop_stats.clone()
    }

    /// Record every defined body (name, final CLIF, machine code) from now on.
    pub fn capture_compiled_code(&mut self) {
        self.backend.capture_code = Some(Vec::new());
    }

    /// The bodies recorded since `capture_compiled_code`, in define order.
    pub fn take_captured_code(&mut self) -> Vec<super::common_backend::CapturedFunction> {
        self.backend.capture_code.take().unwrap_or_default()
    }

    /// Compile a MIR module and return function pointers.
    pub fn compile_module(&mut self, mir: &MirModule) -> JitResult<()> {
        self.compile_module_inner(mir, None)
    }

    /// Compile a MIR module while consuming its function list and releasing
    /// CodegenBackend scratch tables once executable pointers are finalized.
    pub fn compile_module_consuming(&mut self, mut mir: MirModule) -> JitResult<()> {
        // SIMPLE_JIT_XLATE_VERIFY=1: compile this module's bodies again in a
        // fresh serial JIT (same process, same MIR) and report every body whose
        // name, final CLIF or machine code differs from the ones defined here.
        let verify = std::env::var_os("SIMPLE_JIT_XLATE_VERIFY").is_some() && self.backend.capture_code.is_none();
        if verify {
            let res = self.compile_module(&mir);
            drop(mir);
            if res.is_ok() {
                self.release_compile_state();
            }
            return res;
        }
        let directly_called = Self::collect_directly_called_names(&mir.functions);
        self.validate_mir_before_compile(&mir)?;
        let stage_trace = std::env::var_os("SIMPLE_JIT_STAGE_TRACE").is_some_and(|value| value != "0");
        self.module_global_count = mir.globals.len();
        if stage_trace {
            eprintln!(
                "[jit-stage] compile_all:start functions={} globals={}",
                mir.functions.len(),
                mir.globals.len()
            );
        }
        let functions = self.backend.compile_all_functions_consuming(&mut mir)?;
        if stage_trace {
            eprintln!("[jit-stage] compile_all:done compiled={}", functions.len());
            eprintln!("[jit-stage] body_loop {:?}", self.backend.body_loop_stats);
        }
        if !self.sandboxed {
            let unresolved = self.unresolved_imports_for_calls(&directly_called);
            if !unresolved.is_empty() {
                return self.reject_unresolved_imports(&functions, &mir.extern_fn_names, &unresolved);
            }
        }
        self.finalize_and_publish(&functions, stage_trace)?;
        drop(functions);
        drop(mir);
        self.release_compile_state();
        Ok(())
    }

    /// Free CodegenBackend IR/symbol scratch tables after `finalize_definitions`
    /// has published executable code addresses into `compiled_funcs`.
    pub fn release_compile_state(&mut self) {
        self.backend.release_compile_tables();
    }

    /// Reclaim finalized `JITModule` memory regions (`code`, `readonly`, `writable`).
    ///
    /// # Safety
    /// No function compiled into this `JitCompiler` may be executing or called afterwards.
    pub unsafe fn free_memory(self) {
        self.backend.into_module().free_memory();
    }

    /// Directory of host-callable compiled functions published by this `JitCompiler`.
    pub fn host_callable_fns(&self) -> &HashMap<String, super::jit_sandbox::HostJitFnEntry> {
        &self.host_callable_fns
    }

    fn validate_mir_before_compile(&self, mir: &MirModule) -> JitResult<()> {
        if let Some((name, why)) = Self::first_unsupported_lambda(mir) {
            return Err(BackendError::ModuleError(format!(
                "function '{name}' creates a lambda/closure the JIT closure ABI cannot \
                 compile ({why}); JIT would return wrong values or crash; \
                 deferring to interpreter"
            )));
        }
        // Guard for Defect 2 (named-fn-as-value silent miscompile), see
        // doc/08_tracking/bug/jit_closure_abi_refuses_lambdas_and_miscompiles_fn_refs_2026-08-06.md.
        //
        // `emit_global_load`'s "static method reference" fallback
        // (cranelift_emitter.rs) treats any `GlobalLoad` whose name is not a
        // declared global variable as a function reference, and emits a bare
        // `func_addr` with no closure object, no `HeapHeader`, and no
        // tag-boxing. `compile_indirect_call` then unconditionally treats
        // that raw code address as a pointer to a closure struct and derefs
        // it, calling garbage. There is no fix at `compile_indirect_call`
        // alone (no provenance is carried through the vreg), so refuse the
        // whole module here, matching Defect 1's fallback shape, whenever a
        // `GlobalLoad` name resolves to a function rather than a global.
        if let Some(name) = Self::first_named_fn_value_load(mir) {
            return Err(BackendError::ModuleError(format!(
                "function '{name}' loads a named function as a callable value; the JIT \
                 closure ABI has no tag-boxed representation for a bare function pointer \
                 (compile_indirect_call would deref the raw code address as a closure struct \
                 and call garbage); deferring to interpreter"
            )));
        }
        Ok(())
    }

    fn compile_module_inner(&mut self, mir: &MirModule, _unused: Option<()>) -> JitResult<()> {
        let stage_trace = std::env::var_os("SIMPLE_JIT_STAGE_TRACE").is_some_and(|value| value != "0");
        self.module_global_count = mir.globals.len();
        self.validate_mir_before_compile(mir)?;

        if stage_trace {
            eprintln!(
                "[jit-stage] compile_all:start functions={} globals={}",
                mir.functions.len(),
                mir.globals.len()
            );
        }
        // SIMPLE_JIT_XLATE_VERIFY=1: compile this module's bodies again in a
        // fresh serial JIT (same process, same MIR) and report every body whose
        // name, final CLIF or machine code differs from the ones defined here.
        let verify = std::env::var_os("SIMPLE_JIT_XLATE_VERIFY").is_some() && self.backend.capture_code.is_none();
        if verify {
            self.backend.capture_code = Some(Vec::new());
        }
        let functions = self.backend.compile_all_functions(mir)?;
        if verify {
            let ours = self.backend.capture_code.take().unwrap_or_default();
            let mut serial = Self::with_provider(self.provider.clone())?;
            serial.backend.codegen_workers = 1;
            serial.backend.capture_code = Some(Vec::new());
            serial.backend.compile_all_functions(mir)?;
            let theirs = serial.backend.capture_code.take().unwrap_or_default();
            let mut mismatches = 0usize;
            for (i, (a, b)) in ours.iter().zip(&theirs).enumerate() {
                if a != b {
                    mismatches += 1;
                    if mismatches == 1 {
                        eprintln!("[jit-xlate-verify] OURS\n{}\n[jit-xlate-verify] SERIAL\n{}", a.clif, b.clif);
                    }
                    if mismatches <= 5 {
                        eprintln!(
                            "[jit-xlate-verify] #{i} {} vs serial {}: name={} clif={} code={}",
                            a.name,
                            b.name,
                            a.name == b.name,
                            a.clif == b.clif,
                            a.code == b.code
                        );
                    }
                }
            }
            eprintln!(
                "[jit-xlate-verify] bodies={} serial_bodies={} mismatches={}",
                ours.len(),
                theirs.len(),
                mismatches
            );
        }
        if stage_trace {
            eprintln!("[jit-stage] compile_all:done compiled={}", functions.len());
            eprintln!("[jit-stage] body_loop {:?}", self.backend.body_loop_stats);
        }

        // Pre-finalize guard against NULL-jump crashes.
        //
        // cranelift-jit fills the GOT slot of an undefined `Linkage::Import`
        // with `lookup_symbol(name).unwrap_or(std::ptr::null())`
        // (vendor/cranelift-jit/src/backend.rs `declare_function`). An import
        // that resolves to neither a registered runtime symbol nor a dlsym
        // entry therefore finalizes to a NULL slot and SIGSEGVs when called.
        // This happens for cross-module Simple method symbols (e.g.
        // `Type_dot_new`) pulled in by a non-flattening `use` import: AOT
        // reports these as a clean "undefined symbol" relocation error, but
        // JIT would crash. Detect them here and fail the JIT compile so the
        // driver's interpreter fallback runs instead (matching AOT behaviour).
        let unresolved = if self.sandboxed {
            Vec::new()
        } else {
            self.unresolved_imports_called(mir)
        };
        if !unresolved.is_empty() {
            return self.reject_unresolved_imports(&mir.functions, &mir.extern_fn_names, &unresolved);
        }

        self.finalize_and_publish(&functions, stage_trace)
    }

    fn finalize_and_publish(&mut self, functions: &[crate::mir::MirFunction], stage_trace: bool) -> JitResult<()> {
        // Finalize all functions (make them executable)
        if stage_trace {
            eprintln!("[jit-stage] finalize:start");
        }
        self.backend
            .module
            .finalize_definitions()
            .map_err(|e| BackendError::ModuleError(e.to_string()))?;
        if stage_trace {
            eprintln!("[jit-stage] finalize:done");
        }

        // Only local definitions have compiled code to publish. A runtime
        // declaration can remain in the list with a Cranelift import ID.
        for func in functions.iter().filter(|f| !f.blocks.is_empty()) {
            if let Some(&func_id) = self.backend.func_ids.get(&func.name) {
                let ptr = self.backend.module.get_finalized_function(func_id);
                if std::env::var("SIMPLE_JIT_TRACE_ADDR").is_ok() {
                    eprintln!("[jit-addr] {} {:p}", func.name, ptr);
                }
                self.compiled_funcs.insert(func.name.clone(), ptr);
                if !self.sandboxed
                    && !crate::codegen::shared::returns_c_int_exit_code(&func.name)
                    && !func.name.starts_with("__")
                    && crate::codegen::shared::implicit_local_param_slots(func) == 0
                {
                    self.host_callable_fns.insert(
                        func.name.clone(),
                        super::jit_sandbox::HostJitFnEntry {
                            ptr: ptr as usize,
                            params: func
                                .params
                                .iter()
                                .map(|p| super::jit_sandbox::HostJitArgKind::from_type_id(p.ty))
                                .collect(),
                            ret: super::jit_sandbox::HostJitArgKind::from_type_id(func.return_type),
                        },
                    );
                }
            }
        }
        if let Some(&func_id) = self.backend.func_ids.get("__module_init") {
            let ptr = self.backend.module.get_finalized_function(func_id);
            if std::env::var("SIMPLE_JIT_TRACE_ADDR").is_ok() {
                eprintln!("[jit-addr] __module_init {:p}", ptr);
            }
            self.compiled_funcs.insert("__module_init".to_string(), ptr);
            self.module_init_ran.store(false, Ordering::SeqCst);
        }

        Ok(())
    }

    fn reject_unresolved_imports(
        &self,
        functions: &[crate::mir::MirFunction],
        extern_fn_names: &std::collections::HashSet<String>,
        unresolved: &[String],
    ) -> JitResult<()> {
        // Make the de-JIT LOUD. A silent whole-module drop to the
        // interpreter is a proven catastrophic-cost defect class here: one
        // unresolvable name cost ~1000x (parse_html 3.56s -> 19.4ms,
        // compute_styles >10min -> 369ms once fixed, 365a643236b). Worse,
        // de-JITted code is *correct but slow*, so it silently hides real
        // miscompiles until someone makes it fast. Always emit a greppable
        // marker naming EVERY symbol: naming only the first hid caret's
        // three smux imports behind each other.
        let name = &unresolved[0];
        for each in unresolved {
            eprintln!(
                "[jit-fallback] unresolved external symbol '{each}' ({}): \
                 whole module dropped to the interpreter (expect ~100-1000x slowdown). \
                 Set SIMPLE_JIT_STRICT=1 to turn this into a hard error.",
                unresolved_import_kind(each)
            );
        }
        let kind = unresolved_import_kind(name);
        let rest = if unresolved.len() > 1 {
            let others: Vec<String> = unresolved[1..]
                .iter()
                .map(|other| format!("'{other}' ({})", unresolved_import_kind(other)))
                .collect();
            format!("; {} more unresolved: {}", others.len(), others.join(", "))
        } else {
            String::new()
        };
        if jit_fallback_is_strict() {
            for each in unresolved {
                self.emit_unresolved_symbol_trace_in(functions, extern_fn_names, each);
            }
            return Err(BackendError::ModuleError(format!(
                "SIMPLE_JIT_STRICT: unresolved external symbol '{name}' ({kind}) would NULL-jump in JIT{rest}; \
                 refusing to fall back to the interpreter"
            )));
        }
        Err(BackendError::ModuleError(format!(
            "unresolved external symbol '{name}' ({kind}) would NULL-jump in JIT{rest}; deferring to interpreter"
        )))
    }

    /// Name the first function with an unsupported closure boundary.
    pub(crate) fn first_lambda_function_impl(mir: &MirModule) -> Option<String> {
        Self::first_unsupported_lambda(mir).map(|(name, _)| name)
    }

    /// Return the first function whose lambda usage the closure ABI cannot
    /// compile, with the reason.
    ///
    /// ClosureCreate produces a runtime closure with a boxed entry. Direct
    /// returns forward its tagged handle, including through an ANY slot.
    /// Reject scalar boxing of handles and indirect calls whose argument or
    /// result representation is unknown. An explicitly declared ANY uses
    /// the tagged ABI, unlike a missing signature inferred as ANY.
    fn first_unsupported_lambda(mir: &MirModule) -> Option<(String, String)> {
        use crate::mir::MirInst;

        // A closure built in one function is called back in ANOTHER
        // (`fn call_once(f): return f(10)` fed `_1 + 1`): that callee has no
        // `ClosureCreate`, but its `IndirectCall` boundary is just as
        // untyped. Skipping it let `call_once(_1 + 1)` return the tagged 11
        // (88) as a raw int. So once ANY function in the module builds a
        // closure, every function's indirect-call boundary is checked.
        let module_has_closure = mir
            .functions
            .iter()
            .any(|f| !crate::mir::closure_call_types::closure_value_regs(f).is_empty());
        if !module_has_closure {
            return None;
        }
        for func in &mir.functions {
            // Registers holding a closure built in THIS function.
            let closure_regs = crate::mir::closure_call_types::closure_value_regs(func);

            // Check every indirect call, even in functions with no local
            // closure construction. A factory or a parameter can supply it.
            for block in &func.blocks {
                for inst in &block.instructions {
                    // Scalar boxing can shift a handle and destroy the
                    // pointer later consumed by rt_closure_func_ptr.
                    if let MirInst::BoxInt { value, .. } | MirInst::BoxFloat { value, .. } = inst {
                        if closure_regs.contains(value) {
                            return Some((
                                func.name.clone(),
                                "the closure handle is scalar-boxed (an `any`-typed slot), which \
                                 shifts the pointer and corrupts it"
                                    .to_string(),
                            ));
                        }
                    }
                    if let MirInst::IndirectCall {
                        callee,
                        param_types,
                        return_type,
                        signature_declared,
                        ..
                    } = inst
                    {
                        let _ = callee;
                        // An `ANY` slot of a DECLARED signature (`fn(T) -> T`,
                        // `fn(any) -> any`) is a tagged `RuntimeValue` word:
                        // MIR lowering coerced every argument into its declared
                        // slot, the boxed entry answers a tagged word, and both
                        // sides carry an `ANY` word verbatim. Only an `ANY`
                        // that is a mere guess (no declared function type)
                        // has no correct encoding and stays refused.
                        let slot_ok = |ty: crate::hir::TypeId| {
                            crate::codegen::jit_closure_abi_supports(ty)
                                || (*signature_declared && ty == crate::hir::TypeId::ANY)
                        };
                        // A VOID result carries no value, so no encoding can be
                        // wrong for it: `block()` on a `fn()` (every std.spec
                        // `describe`/`it`/`skip_if` body) is carryable.
                        // BOOL is likewise carryable as a call RESULT: the boxed
                        // entry boxes it full-width and `unbox_from_closure_boundary`
                        // compares it against 0. (The documented BOOL defect is the
                        // outlined BODY declared as `i8`, which shared.rs avoids by
                        // keeping such bodies I64.) skip_if's `condition()` is this.
                        let return_ok = *return_type == crate::hir::TypeId::VOID
                            || *return_type == crate::hir::TypeId::BOOL
                            || slot_ok(*return_type);
                        // A narrow integer PARAMETER is carryable too: the call
                        // site widens it (by signedness) and boxes it, and the
                        // boxed entry decodes and narrows it to the type the
                        // body declares (`fn(text, i32)`). A narrow RESULT is not
                        // admitted: the outlined body is declared I64 for it.
                        let param_ok = |ty: crate::hir::TypeId| {
                            use crate::hir::TypeId;
                            slot_ok(ty)
                                || matches!(
                                    ty,
                                    TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::U8 | TypeId::U16 | TypeId::U32
                                )
                        };
                        if !(return_ok && param_types.iter().all(|ty| param_ok(*ty))) {
                            return Some((
                                func.name.clone(),
                                format!(
                                    "the call boundary types {param_types:?} -> {return_type:?} \
                                     are not carryable across the closure ABI (ANY means no \
                                     encoding is correct for both an integer and a float)"
                                ),
                            ));
                        }
                    }
                }
                // A direct ClosureCreate result is already a tagged heap
                // handle. Return(Some(reg)) forwards that word unchanged,
                // even through an ANY slot. Keep rejecting indirect flows
                // and the scalar boxing instructions checked above.
                if let crate::mir::Terminator::Return(Some(reg)) = &block.terminator {
                    if func.return_type == crate::hir::TypeId::ANY
                        && closure_regs.contains(reg)
                        && !block.instructions.iter().any(|inst| {
                            matches!(inst, MirInst::ClosureCreate { dest, .. } if dest == reg)
                        })
                    {
                        return Some((
                            func.name.clone(),
                            "the closure is returned from the function, whose return slot boxes \
                             the handle and corrupts it"
                                .to_string(),
                        ));
                    }
                }
            }
        }
        None
    }

    /// Return the name of the first MIR function that loads a *named function*
    /// as a callable value (a `GlobalLoad` whose name is not a declared
    /// global variable — see `emit_global_load`'s "static method reference"
    /// fallback), if any. This is Defect 2 from
    /// doc/08_tracking/bug/jit_closure_abi_refuses_lambdas_and_miscompiles_fn_refs_2026-08-06.md:
    /// unlike `ClosureCreate` (Defect 1, guarded above), this lowering path
    /// emits no closure object at all, just a bare function-pointer value,
    /// and currently sails through undetected into a miscompile.
    fn first_named_fn_value_load(mir: &MirModule) -> Option<String> {
        // `Node::Extern` handling (hir/lower/stmt_lowering.rs) inserts every
        // extern fn's name into `hir.globals` (with the function's RETURN
        // type, not a function-pointer type) specifically so the name is
        // loadable via `GlobalLoad` when referenced as a value — that insert
        // is what makes an extern fn nameable as a first-class value at all,
        // and it flows straight through into `mir.globals` unfiltered. That
        // means an extern fn's name is ALSO a `global_names` entry, so the
        // original `!global_names.contains(name) && func_names.contains(name)`
        // guard below always short-circuited false on `!global_names.contains`
        // for extern fn names, regardless of whether `func_names` also listed
        // them — the same closure-ABI miscompile this guard exists to catch
        // (see the defined-fn case docs) reached compile_indirect_call
        // silently for an extern fn name. Excluding extern fn names from the
        // "safe global" set routes them into the `func_names` check instead.
        let global_names: std::collections::HashSet<&str> = mir
            .globals
            .iter()
            .map(|(name, _, _)| name.as_str())
            .filter(|name| !mir.extern_fn_names.contains(*name))
            .collect();
        let func_names: std::collections::HashSet<&str> = mir
            .functions
            .iter()
            .filter(|f| f.blocks.is_empty())
            .map(|f| f.name.as_str())
            .chain(mir.extern_fn_names.iter().map(String::as_str))
            .collect();
        for func in &mir.functions {
            for block in &func.blocks {
                for inst in &block.instructions {
                    if let crate::mir::MirInst::GlobalLoad { global_name, .. } = inst {
                        let name = global_name.as_str();
                        if !global_names.contains(name) && func_names.contains(name) {
                            return Some(func.name.clone());
                        }
                    }
                }
            }
        }
        None
    }

    /// Every declared `Linkage::Import` function that will not resolve to a
    /// real address at finalize time AND is directly called from compiled
    /// code, in declaration order (empty when all resolve).
    ///
    /// Mirrors cranelift-jit's own `lookup_symbol` (registered runtime symbols
    /// plus a `dlsym(RTLD_DEFAULT)` fallback). An import that neither resolves
    /// would be bound to a NULL GOT slot; see `compile_module`.
    ///
    /// The guard is deliberately scoped to imports that are DIRECTLY called
    /// from compiled code (`MirInst::Call`). The hybrid transform
    /// (mir/hybrid.rs) rewrites calls to unresolvable externs into InterpCall
    /// bridges resolved by name through the interpreter's extern table at
    /// runtime — a bridged name still appears as a declared import, but its
    /// NULL slot is never jumped to, so rejecting it dropped whole modules to
    /// the interpreter for no safety gain (measured: every GPU/showcase run
    /// de-JITed on spl_thread_current_id even though the call bridged fine).
    fn collect_directly_called_names(functions: &[crate::mir::MirFunction]) -> std::collections::HashSet<String> {
        let mut directly_called = std::collections::HashSet::new();
        for func in functions {
            for block in &func.blocks {
                for inst in &block.instructions {
                    if let crate::mir::MirInst::Call { target, .. } = inst {
                        let raw = target.name();
                        directly_called.insert(raw.to_string());
                        // Mirror the alias expansion in referenced_call_names
                        // (common_backend.rs): a Call to `rt_file_delete` also
                        // needs `rt_file_remove` declared/resolved.
                        let base = super::instr::calls::strip_call_module_prefix(raw);
                        if let Some(alias) = super::instr::calls::sffi_alias_target(base) {
                            directly_called.insert(alias.to_string());
                        }
                        // Dotted targets are DECLARED as imports under their
                        // sanitized spelling (`Thing.create` -> `Thing_dot_create`,
                        // see the cross-module arms of compile_call and
                        // compile_method_call_static). Without the sanitized
                        // spelling here the declaration-name match below never
                        // fires, the import finalizes to a NULL GOT slot, and the
                        // call SIGSEGVs -- the block-scoped `use` of a class whose
                        // static method is called hits exactly that
                        // (doc/08_tracking/bug/jit_block_use_same_name_class_segv_2026-11-27).
                        if raw.contains('.') {
                            directly_called.insert(raw.replace('.', "_dot_"));
                        }
                    }
                }
            }
        }
        directly_called
    }

    fn unresolved_imports_for_calls(&self, directly_called: &std::collections::HashSet<String>) -> Vec<String> {
        use cranelift_module::{Linkage, Module};
        let mut unresolved = Vec::new();
        for (_id, decl) in self.backend.module.declarations().get_functions() {
            if decl.linkage != Linkage::Import {
                continue;
            }
            if let Some(name) = decl.name.as_deref() {
                // A declared byte/word accessor is always lowered inline by
                // compile_call, so its import slot is never jumped through.
                if super::instr::calls::is_inline_lowered_byte_accessor(name) {
                    continue;
                }
                if directly_called.contains(name) && !jit_import_resolves(self.provider.as_ref(), name) {
                    unresolved.push(name.to_string());
                }
            }
        }
        unresolved
    }

    fn unresolved_imports_called(&self, mir: &MirModule) -> Vec<String> {
        let directly_called = Self::collect_directly_called_names(&mir.functions);
        self.unresolved_imports_for_calls(&directly_called)
    }

    /// Emit bounded ownership evidence for a strict unresolved JIT import.
    ///
    /// This is intentionally diagnostic-only: it runs only after codegen has
    /// already found an unresolved `Linkage::Import`, only when both strict
    /// failure and `SIMPLE_JIT_SYMBOL_TRACE=1` are enabled, and never changes
    /// symbol lookup, declaration, or fallback policy.
    fn emit_unresolved_symbol_trace_in(
        &self,
        functions: &[crate::mir::MirFunction],
        extern_fn_names: &std::collections::HashSet<String>,
        requested: &str,
    ) {
        if !jit_symbol_trace_enabled() {
            return;
        }

        let raw_calls: Vec<String> = functions
            .iter()
            .flat_map(|function| {
                function.blocks.iter().flat_map(move |block| {
                    block
                        .instructions
                        .iter()
                        .filter_map(move |instruction| match instruction {
                            MirInst::Call { target, .. } if jit_symbol_trace_matches(requested, target.name()) => {
                                Some(format!("{} -> {}", function.name, target.name()))
                            }
                            _ => None,
                        })
                })
            })
            .collect();
        let referenced: Vec<String> = referenced_call_names(functions)
            .into_iter()
            .filter(|name| jit_symbol_trace_matches(requested, name))
            .collect();
        let mir_functions: Vec<String> = functions
            .iter()
            .filter(|function| jit_symbol_trace_matches(requested, &function.name))
            .map(|function| format!("{} body={}", function.name, !function.blocks.is_empty()))
            .collect();
        let mir_externs: Vec<String> = extern_fn_names
            .iter()
            .filter(|name| jit_symbol_trace_matches(requested, name))
            .cloned()
            .collect();
        let declarations: Vec<String> = self
            .backend
            .module
            .declarations()
            .get_functions()
            .filter_map(|(_, declaration)| {
                let name = declaration.name.as_deref()?;
                jit_symbol_trace_matches(requested, name).then(|| format!("{} linkage={:?}", name, declaration.linkage))
            })
            .collect();

        eprintln!(
            "[jit-symbol] unresolved requested={requested} raw_calls={raw_calls:?} \
             mir_references={referenced:?} mir_functions={mir_functions:?} \
             mir_externs={mir_externs:?} declared_near={declarations:?}"
        );
    }

    /// Get the native function pointer for a compiled function.
    ///
    /// # Safety
    /// The caller must ensure the function signature matches the expected type.
    pub fn get_function_ptr(&self, name: &str) -> Option<*const u8> {
        self.compiled_funcs.get(name).copied()
    }

    unsafe fn run_module_init_once(&self) -> JitResult<()> {
        if self.module_init_ran.load(Ordering::SeqCst) {
            return Ok(());
        }
        let Some(ptr) = self.get_function_ptr("__module_init") else {
            self.module_init_ran.store(true, Ordering::SeqCst);
            return Ok(());
        };
        if self
            .module_init_ran
            .compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
        {
            let stage_trace = std::env::var_os("SIMPLE_JIT_STAGE_TRACE").is_some_and(|value| value != "0");
            if stage_trace {
                eprintln!("[jit-stage] module_init:start globals={}", self.module_global_count);
            }
            let init: fn() = std::mem::transmute(ptr);
            init();
            if stage_trace {
                eprintln!("[jit-stage] module_init:done globals={}", self.module_global_count);
            }
        }
        Ok(())
    }

    /// Call a compiled function that takes no arguments and returns i64.
    ///
    /// # Safety
    /// The function must have been compiled with the correct signature.
    pub unsafe fn call_i64_void(&self, name: &str) -> JitResult<i64> {
        if name != "__module_init" {
            self.run_module_init_once()?;
        }
        let ptr = self
            .get_function_ptr(name)
            .ok_or_else(|| BackendError::UnknownFunction(name.to_string()))?;

        let stage_trace = std::env::var_os("SIMPLE_JIT_STAGE_TRACE").is_some_and(|value| value != "0");
        if stage_trace {
            eprintln!("[jit-stage] entry_call:start name={name}");
        }
        // `main` is compiled with a C `int` return (`build_mir_signature`):
        // reading it as `fn() -> i64` took undefined upper bits, so `main`
        // returning -6 read as 4294967290 (todo 1135). Read the i32 and
        // sign-extend it.
        let result = if crate::codegen::shared::returns_c_int_exit_code(name) {
            let func: fn() -> i32 = std::mem::transmute(ptr);
            i64::from(func())
        } else {
            let func: fn() -> i64 = std::mem::transmute(ptr);
            func()
        };
        if stage_trace {
            eprintln!("[jit-stage] entry_call:done name={name} result={result}");
        }
        Ok(result)
    }

    /// Call a compiled function that takes one i64 argument and returns i64.
    ///
    /// # Safety
    /// The function must have been compiled with the correct signature.
    pub unsafe fn call_i64_i64(&self, name: &str, arg: i64) -> JitResult<i64> {
        self.run_module_init_once()?;
        let ptr = self
            .get_function_ptr(name)
            .ok_or_else(|| BackendError::UnknownFunction(name.to_string()))?;

        if crate::codegen::shared::returns_c_int_exit_code(name) {
            let func: fn(i64) -> i32 = std::mem::transmute(ptr);
            return Ok(i64::from(func(arg)));
        }
        let func: fn(i64) -> i64 = std::mem::transmute(ptr);
        Ok(func(arg))
    }

    /// Call a compiled function that takes two i64 arguments and returns i64.
    ///
    /// # Safety
    /// The function must have been compiled with the correct signature.
    pub unsafe fn call_i64_i64_i64(&self, name: &str, arg1: i64, arg2: i64) -> JitResult<i64> {
        self.run_module_init_once()?;
        let ptr = self
            .get_function_ptr(name)
            .ok_or_else(|| BackendError::UnknownFunction(name.to_string()))?;

        if crate::codegen::shared::returns_c_int_exit_code(name) {
            let func: fn(i64, i64) -> i32 = std::mem::transmute(ptr);
            return Ok(i64::from(func(arg1, arg2)));
        }
        let func: fn(i64, i64) -> i64 = std::mem::transmute(ptr);
        Ok(func(arg1, arg2))
    }
}

/// Cranelift libcalls a sandboxed module may link (`default_libcall_names`).
const SANDBOX_LIBCALLS: &[&str] = &[
    "memcpy", "memset", "memmove", "memcmp", "ceil", "ceilf", "floor", "floorf", "trunc", "truncf", "nearbyint",
    "nearbyintf", "fma", "fmaf", "__cranelift_probestack",
];

fn jit_symbol_trace_enabled() -> bool {
    std::env::var_os("SIMPLE_JIT_SYMBOL_TRACE").is_some_and(|value| value != "0")
}

/// Match an exact symbol, its ABI-leading-underscore variant, or a normal
/// `prefix__name` declaration.  This is presentation-only trace grouping;
/// actual JIT resolution always uses the exact requested declaration name.
fn jit_symbol_trace_matches(requested: &str, candidate: &str) -> bool {
    fn bare(name: &str) -> &str {
        name.rsplit_once("__").map(|(_, suffix)| suffix).unwrap_or(name)
    }

    let requested = bare(requested).trim_start_matches('_');
    let candidate = bare(candidate).trim_start_matches('_');
    requested == candidate
}

impl Default for JitCompiler {
    fn default() -> Self {
        Self::new().expect("Failed to create JIT compiler")
    }
}

/// The runtime symbol table every seed JIT builder registers: each runtime SFFI
/// symbol the provider (static or dynamic) or the ELF fallback resolves, then
/// the compiler-owned symbols, as `(name, address)` pairs.
///
/// This is the ONE source for both JIT builders in the seed: `JitCompiler`
/// (the seed's own JIT) and the `rt_cranelift_*` provider that pure-Simple
/// code drives (`cranelift_sffi::rt_cranelift_new_module_impl`). Signatures
/// for these names come from `runtime_sffi::RUNTIME_FUNCS`.
pub(crate) fn seed_jit_runtime_symbol_table(provider: &dyn RuntimeSymbolProvider) -> Vec<(&'static str, *const u8)> {
    use simple_native_loader::RUNTIME_SYMBOL_NAMES;

    let mut table = Vec::with_capacity(RUNTIME_SYMBOL_NAMES.len() + COMPILER_OWNED_RUNTIME_SYMBOLS.len());
    for &name in RUNTIME_SYMBOL_NAMES {
        if let Some(ptr) = provider.get_symbol(name) {
            table.push((name, ptr));
        } else if let Some(addr) = crate::elf_utils::resolve_runtime_symbol(name) {
            table.push((name, addr as *const u8));
        }
    }
    for &name in COMPILER_OWNED_RUNTIME_SYMBOLS {
        if let Some(ptr) = compiler_owned_symbol(name) {
            table.push((name, ptr));
        }
    }
    table
}

/// Register a [`seed_jit_runtime_symbol_table`] with a `JITBuilder`.
pub(crate) fn register_seed_jit_runtime_symbols(builder: &mut JITBuilder, table: &[(&'static str, *const u8)]) {
    for &(name, ptr) in table {
        builder.symbol(name, ptr);
    }
}

/// Runtime-ABI symbols whose bodies live in THIS crate rather than in
/// `simple-runtime`, and which therefore never appear in `RUNTIME_SYMBOL_NAMES`
/// (that list is generated from the runtime crate plus the C runtime sources).
///
/// Without this table the JIT has no way to reach them: the static provider does
/// not know them, and `dlsym(RTLD_DEFAULT)` misses because a Rust `bin` does not
/// put its `#[no_mangle]` symbols in the dynamic symbol table. The import would
/// be bound to a NULL GOT slot, so `first_unresolved_import` correctly refuses
/// and de-JITs the whole module — which is exactly what happened to stage1 on
/// `rt_native_build`.
///
/// Every entry here is a REAL function address. This is a registration of an
/// existing definition, never a stub: a stub that returned nil would be the
/// unbacked-extern defect class (see
/// `doc/08_tracking/bug/unregistered_extern_silent_nil_2026-08-01.md`).
fn compiler_owned_symbol(name: &str) -> Option<*const u8> {
    use crate::codegen::jit_sffi_bridges::*;
    match name {
        "rt_native_build" => Some(crate::native_build_sffi::rt_native_build as *const u8),
        "rt_http_request" => Some(jit_rt_http_request as *const u8),
        "rt_http_request_v2" => Some(jit_rt_http_request_v2 as *const u8),
        "rt_win_https_stream_open_v1" => Some(simple_runtime::value::rt_win_https_stream_open_v1 as *const u8),
        "rt_win_https_stream_read_v1" => Some(simple_runtime::value::rt_win_https_stream_read_v1 as *const u8),
        "rt_win_https_stream_close_v1" => Some(simple_runtime::value::rt_win_https_stream_close_v1 as *const u8),
        "rt_process_spawn_piped" => Some(jit_rt_process_spawn_piped as *const u8),
        "rt_process_read_stdout" => Some(jit_rt_process_read_stdout as *const u8),
        "rt_process_write_stdin_some" => Some(jit_rt_process_write_stdin_some as *const u8),
        "rt_process_is_alive" => Some(jit_rt_process_is_alive as *const u8),
        "rt_process_close_piped" => Some(jit_rt_process_close_piped as *const u8),
        "rt_process_stdout_state" => Some(jit_rt_process_stdout_state as *const u8),
        "rt_process_piped_exit_status_value" => Some(jit_rt_process_piped_exit_status_value as *const u8),
        "rt_process_spawn_piped_generation_v1" => Some(jit_rt_process_spawn_piped_generation_v1 as *const u8),
        "rt_process_spawn_piped_split_v1" => Some(jit_rt_process_spawn_piped_split_v1 as *const u8),
        "rt_process_read_stdout_bytes_v1" => Some(jit_rt_process_read_stdout_bytes_v1 as *const u8),
        "rt_process_read_stderr_bytes_v1" => Some(jit_rt_process_read_stderr_bytes_v1 as *const u8),
        "rt_process_read_stderr" => Some(jit_rt_process_read_stderr as *const u8),
        "rt_process_stderr_state_v1" => Some(jit_rt_process_stderr_state_v1 as *const u8),
        "rt_process_write_stdin_bytes_some_v1" => Some(jit_rt_process_write_stdin_bytes_some_v1 as *const u8),
        "rt_process_close_stdin_v1" => Some(jit_rt_process_close_stdin_v1 as *const u8),
        "rt_process_piped_pid_for_generation_v1" => Some(jit_rt_process_piped_pid_for_generation_v1 as *const u8),
        "rt_process_spawn_piped_environment_v1" => Some(jit_rt_process_spawn_piped_environment_v1 as *const u8),
        "rt_process_wait_readable_v1" => Some(jit_rt_process_wait_readable_v1 as *const u8),
        "rt_process_read_stdout_ref_v1" => Some(jit_rt_process_read_stdout_ref_v1 as *const u8),
        "rt_process_stdout_state_ref_v1" => Some(jit_rt_process_stdout_state_ref_v1 as *const u8),
        "rt_process_validate_piped_ref_v1" => Some(jit_rt_process_validate_piped_ref_v1 as *const u8),
        "rt_process_write_stdin_some_ref_v1" => Some(jit_rt_process_write_stdin_some_ref_v1 as *const u8),
        "rt_process_is_piped_alive_ref_v1" => Some(jit_rt_process_is_piped_alive_ref_v1 as *const u8),
        "rt_process_close_piped_ref_v1" => Some(jit_rt_process_close_piped_ref_v1 as *const u8),
        "rt_local_unix_connect_v1" => Some(jit_rt_local_unix_connect_v1 as *const u8),
        "rt_local_unix_read_v1" => Some(jit_rt_local_unix_read_v1 as *const u8),
        "rt_local_unix_write_some_v1" => Some(jit_rt_local_unix_write_some_v1 as *const u8),
        "rt_local_unix_write_some_admitted_v1" => Some(jit_rt_local_unix_write_some_admitted_v1 as *const u8),
        "rt_local_unix_close_v1" => Some(jit_rt_local_unix_close_v1 as *const u8),
        "rt_retained_private_credential_open_v1" => Some(jit_rt_retained_private_credential_open_v1 as *const u8),
        "rt_retained_private_credential_state_v1" => Some(jit_rt_retained_private_credential_state_v1 as *const u8),
        "rt_retained_private_credential_error_v1" => Some(jit_rt_retained_private_credential_error_v1 as *const u8),
        "rt_retained_private_credential_read_v1" => Some(jit_rt_retained_private_credential_read_v1 as *const u8),
        "rt_retained_private_credential_publish_v1" => Some(jit_rt_retained_private_credential_publish_v1 as *const u8),
        "rt_retained_private_credential_close_v1" => Some(jit_rt_retained_private_credential_close_v1 as *const u8),
        "rt_process_stream_reserve_v2" => Some(jit_rt_process_stream_reserve_v2 as *const u8),
        "rt_process_stream_bind_v2" => Some(jit_rt_process_stream_bind_v2 as *const u8),
        "rt_process_stream_abandon_unlaunched_v2" => Some(jit_rt_process_stream_abandon_unlaunched_v2 as *const u8),
        "rt_process_stream_pid_v2" => Some(jit_rt_process_stream_pid_v2 as *const u8),
        "rt_process_stream_retire_v2" => Some(jit_rt_process_stream_retire_v2 as *const u8),
        "rt_process_read_stdout_owned_v2" => Some(jit_rt_process_read_stdout_owned_v2 as *const u8),
        "rt_process_stdout_state_owned_v2" => Some(jit_rt_process_stdout_state_owned_v2 as *const u8),
        "rt_process_validate_piped_owned_v2" => Some(jit_rt_process_validate_piped_owned_v2 as *const u8),
        "rt_process_write_stdin_some_owned_v2" => Some(jit_rt_process_write_stdin_some_owned_v2 as *const u8),
        "rt_process_input_enable_v1" => Some(jit_rt_process_input_enable_v1 as *const u8),
        "rt_process_input_install_v1" => Some(jit_rt_process_input_install_v1 as *const u8),
        "rt_process_input_revoke_v1" => Some(jit_rt_process_input_revoke_v1 as *const u8),
        "rt_process_input_state_v1" => Some(jit_rt_process_input_state_v1 as *const u8),
        "rt_process_input_write_some_v1" => Some(jit_rt_process_input_write_some_v1 as *const u8),
        "rt_linux_group_stream_admit_v2" => Some(jit_rt_linux_group_stream_admit_v2 as *const u8),
        "rt_linux_group_launch_stream_broker_v2" => Some(jit_rt_linux_group_launch_stream_broker_v2 as *const u8),
        "rt_linux_group_stream_admit_profiled_v3" => Some(jit_rt_linux_group_stream_admit_profiled_v3 as *const u8),
        "rt_linux_group_launch_stream_broker_profiled_v3" => {
            Some(jit_rt_linux_group_launch_stream_broker_profiled_v3 as *const u8)
        }
        "rt_process_spawn_session_value" => Some(jit_rt_process_spawn_session_value as *const u8),
        "spl_thread_sleep" => Some(simple_runtime::executor::rt_thread_sleep as *const u8),
        _ => None,
    }
}

/// The names `compiler_owned_symbol` answers for. Kept beside it so a test can
/// assert the two agree and neither can silently empty out.
pub const COMPILER_OWNED_RUNTIME_SYMBOLS: &[&str] = &[
    "rt_native_build",
    "rt_http_request",
    "rt_http_request_v2",
    "rt_win_https_stream_open_v1",
    "rt_win_https_stream_read_v1",
    "rt_win_https_stream_close_v1",
    "rt_process_spawn_piped",
    "rt_process_read_stdout",
    "rt_process_write_stdin_some",
    "rt_process_is_alive",
    "rt_process_close_piped",
    "rt_process_stdout_state",
    "rt_process_piped_exit_status_value",
    "rt_process_spawn_piped_generation_v1",
    "rt_process_spawn_piped_split_v1",
    "rt_process_read_stdout_bytes_v1",
    "rt_process_read_stderr_bytes_v1",
    "rt_process_read_stderr",
    "rt_process_stderr_state_v1",
    "rt_process_write_stdin_bytes_some_v1",
    "rt_process_close_stdin_v1",
    "rt_process_piped_pid_for_generation_v1",
    "rt_process_spawn_piped_environment_v1",
    "rt_process_wait_readable_v1",
    "rt_process_read_stdout_ref_v1",
    "rt_process_stdout_state_ref_v1",
    "rt_process_validate_piped_ref_v1",
    "rt_process_write_stdin_some_ref_v1",
    "rt_process_is_piped_alive_ref_v1",
    "rt_process_close_piped_ref_v1",
    "rt_local_unix_connect_v1",
    "rt_local_unix_read_v1",
    "rt_local_unix_write_some_v1",
    "rt_local_unix_write_some_admitted_v1",
    "rt_local_unix_close_v1",
    "rt_retained_private_credential_open_v1",
    "rt_retained_private_credential_state_v1",
    "rt_retained_private_credential_error_v1",
    "rt_retained_private_credential_read_v1",
    "rt_retained_private_credential_publish_v1",
    "rt_retained_private_credential_close_v1",
    "rt_process_stream_reserve_v2",
    "rt_process_stream_bind_v2",
    "rt_process_stream_abandon_unlaunched_v2",
    "rt_process_stream_pid_v2",
    "rt_process_stream_retire_v2",
    "rt_process_read_stdout_owned_v2",
    "rt_process_stdout_state_owned_v2",
    "rt_process_validate_piped_owned_v2",
    "rt_process_write_stdin_some_owned_v2",
    "rt_process_input_enable_v1",
    "rt_process_input_install_v1",
    "rt_process_input_revoke_v1",
    "rt_process_input_state_v1",
    "rt_process_input_write_some_v1",
    "rt_linux_group_stream_admit_v2",
    "rt_linux_group_launch_stream_broker_v2",
    "rt_linux_group_stream_admit_profiled_v3",
    "rt_linux_group_launch_stream_broker_profiled_v3",
    "rt_process_spawn_session_value",
    "spl_thread_sleep",
];

/// True if `name` is resolvable purely through the compiler-owned table.
/// Exposed so the regression gate can check the same predicate the JIT uses.
pub fn compiler_owned_symbol_resolves(name: &str) -> bool {
    compiler_owned_symbol(name).is_some()
}

/// True if a `Linkage::Import` symbol named `name` will resolve to a real
/// address at JIT finalize time — i.e. it is registered by
/// [`seed_jit_runtime_symbol_table`], bound by `with_provider`'s elf_utils
/// lookup fn, or is `dlsym`-resolvable in the current process. This must match
/// what `JitCompiler::with_provider` actually hands to `JITBuilder`: accepting
/// an elf_utils name the builder did not bind made `rt_process_run_bounded_bytes`
/// finalize to a NULL GOT slot and SIGSEGV on Windows (b52cbe7a2b7); the lookup
/// fn now binds every elf_utils name, so accepting them is truthful again.
/// True for interpreter-only JIT sandbox / JIR externs (`rt_jit_sandbox_*` and
/// the four `rt_jit_*` JIR sandbox entrypoints). In a seed linked with
/// `--export-dynamic`, `dlsym` would otherwise find the refusing C-lane twins in
/// `simple_runtime::jit_sandbox_twins` instead of splicing through `rt_interp_call`
/// to `interpreter_extern::jit_sandbox_native`.
pub fn is_interpreter_only_jit_sandbox_extern(name: &str) -> bool {
    name.starts_with("rt_jit_sandbox_")
        || matches!(
            name,
            "rt_jit_compile_ir" | "rt_jit_ir_function_count" | "rt_jit_call_desc" | "rt_jit_entry_count"
        )
}

pub fn jit_import_resolves(provider: &dyn RuntimeSymbolProvider, name: &str) -> bool {
    if is_interpreter_only_jit_sandbox_extern(name) {
        return false;
    }
    jit_import_resolves_without_dlsym(provider, name) || dlsym_resolves(name)
}

/// [`jit_import_resolves`] minus the `dlsym` leg: what resolves even in a seed
/// linked without `--export-dynamic` (a `RUSTFLAGS` env override drops the
/// `.cargo/config.toml` rustflags that add it).
pub fn jit_import_resolves_without_dlsym(provider: &dyn RuntimeSymbolProvider, name: &str) -> bool {
    if compiler_owned_symbol(name).is_some() {
        return true;
    }
    // `with_provider` binds RUNTIME_SYMBOL_NAMES entries from the provider and
    // every other import through its elf_utils lookup fn, so both legs here are
    // exactly what JITBuilder resolves at finalize.
    (simple_native_loader::RUNTIME_SYMBOL_NAMES.contains(&name) && provider.get_symbol(name).is_some())
        || crate::elf_utils::resolve_runtime_symbol(name).is_some()
}

/// Whether a JIT fallback must fail the current process. `STRICT_ALL` is the
/// diagnostic superset used by contained bootstrap workers; it must apply at
/// this lower boundary too, before the driver has a chance to interpret.
fn jit_fallback_is_strict() -> bool {
    jit_fallback_is_strict_for(
        std::env::var_os("SIMPLE_JIT_STRICT").is_some_and(|value| value != "0"),
        std::env::var_os("SIMPLE_JIT_STRICT_ALL").is_some_and(|value| value != "0"),
    )
}

fn jit_fallback_is_strict_for(strict: bool, strict_all: bool) -> bool {
    strict || strict_all
}

#[cfg(test)]
#[path = "jit_tests.rs"]
mod tests;

/// Classify an unresolved JIT import for the de-JIT diagnostic.
///
/// Runtime/SFFI externs (`rt_*`, `spl_*`) lack a registered runtime symbol; any
/// other name is a Simple function defined in ANOTHER module, which the
/// per-module JIT does not compile or link (it is declared as an undefined
/// `Linkage::Import` with no provider).
fn unresolved_import_kind(name: &str) -> &'static str {
    if name.starts_with("rt_") || name.starts_with("spl_") {
        "runtime extern with no JIT-resolvable backing"
    } else {
        "cross-module Simple function; per-module JIT does not link imported Simple functions"
    }
}

/// Codegen worker threads for the JIT (`CodegenBackend::codegen_workers`):
/// `SIMPLE_JIT_CODEGEN_THREADS` (0 or 1 = serial), else up to 8. Workers
/// translate and compile (modules of >= 64 bodies); tab-bar 1x idle-host sweep
/// 2026-11-24: 4 -> 3.2-3.3 s, 8 -> 2.9 s, 12-16 -> 2.8-2.9 s.
fn jit_codegen_workers() -> usize {
    if let Some(n) = std::env::var("SIMPLE_JIT_CODEGEN_THREADS")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
    {
        return n;
    }
    std::thread::available_parallelism().map_or(1, |n| n.get()).min(8)
}
