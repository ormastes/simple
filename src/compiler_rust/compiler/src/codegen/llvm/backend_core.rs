/// LLVM backend core - struct definition, constructors, and basic accessors
use crate::codegen::backend_trait::NativeBackend;
use crate::error::CompileError;
use crate::hir::TypeId;
use crate::mir::{MirFunction, MirModule};
use crate::optimizations::NativeOptimizationLevel;
use simple_common::target::{Target, TargetArch, TargetCpu, TargetOS};
use std::cell::RefCell;
use std::sync::OnceLock;

#[cfg(feature = "llvm")]
use inkwell::attributes::{Attribute, AttributeLoc};
#[cfg(feature = "llvm")]
use inkwell::builder::Builder;
#[cfg(feature = "llvm")]
use inkwell::context::Context;
#[cfg(feature = "llvm")]
use inkwell::module::Module;
#[cfg(feature = "llvm")]
use inkwell::passes::PassBuilderOptions;
#[cfg(feature = "llvm")]
use inkwell::targets::{CodeModel, FileType, InitializationConfig, RelocMode, Target as LlvmTarget, TargetMachine};
#[cfg(feature = "llvm")]
use inkwell::types::BasicTypeEnum;
#[cfg(feature = "llvm")]
use inkwell::values::{BasicMetadataValueEnum, FunctionValue};
#[cfg(feature = "llvm")]
use inkwell::OptimizationLevel;

/// LLVM-based code generator
///
/// # Drop order
/// Rust drops struct fields in declaration order.  `module` and `builder`
/// borrow from `context`, so they **must** be dropped first.  We therefore
/// declare them before `context` (which is an owned `Box<Context>`).
pub struct LlvmBackend {
    pub(super) target: Target,
    pub(super) opt_level: NativeOptimizationLevel,
    pub(super) cpu: TargetCpu,
    /// Enable coverage instrumentation
    pub(super) coverage_enabled: bool,
    /// Set by the in-process JIT (`LlvmJitCompiler`) only, like Cranelift's
    /// `CodegenBackend::jit_runtime_errors`: `a[i] = v` outside the array is a
    /// runtime error. Objects keep the writer's false.
    pub(in crate::codegen) jit_runtime_errors: bool,
    /// Memory-order mode of the function currently being compiled, set from
    /// its `@volatile` / `@no_reorder` attributes at the top of
    /// `compile_function` (design A.2, `asm_embedded_hal_and_dual_run.md`):
    /// bit 0 = every Load/Store is `volatile`; bit 1 = a
    /// `fence syncscope("singlethread") seq_cst` follows every Load/Store and
    /// inline-asm call (compiler barrier only — no hardware fence).
    pub(super) mem_order_mode: std::cell::Cell<u8>,
    // --- borrowing fields first (dropped before context) ---
    #[cfg(feature = "llvm")]
    pub(super) module: RefCell<Option<Module<'static>>>,
    #[cfg(feature = "llvm")]
    pub(super) builder: RefCell<Option<Builder<'static>>>,
    /// Counter for coverage basic blocks
    #[cfg(feature = "llvm")]
    pub(super) coverage_counter: RefCell<u32>,
    // --- owned context last (dropped after module/builder) ---
    #[cfg(feature = "llvm")]
    pub(super) context: Box<Context>,
    /// Import map: raw function name → mangled name for cross-module resolution
    pub(super) import_map: std::sync::Arc<std::collections::HashMap<String, String>>,
    /// Exact arity for imported functions, keyed by canonical mangled symbol.
    pub(super) fn_arities: std::sync::Arc<std::collections::HashMap<String, usize>>,
    /// Mangled module-level data exports, used to distinguish imported data
    /// from imported function symbols when a GlobalLoad references a symbol
    /// that was not present in the importing module's `mir.globals`.
    pub(super) data_exports: std::sync::Arc<std::collections::HashSet<String>>,
    /// Native Simple definitions whose unqualified names also denote C runtime symbols.
    pub(super) runtime_shadow_exports: std::sync::Arc<std::collections::HashSet<String>>,
    /// Per-module use map from `use` statements
    pub(super) use_map: std::collections::HashMap<String, String>,
    /// Result types of the functions this module calls but does not declare,
    /// keyed by the names its calls use after mangling.
    pub(super) imported_return_types: std::collections::HashMap<String, crate::hir::TypeId>,
    /// Return types for functions declared in or imported by the current MIR module.
    pub(super) function_return_types: RefCell<std::collections::HashMap<String, crate::hir::TypeId>>,
    /// Integer literals of the function being compiled, see `literal_int_vregs`.
    pub(super) literal_vregs: RefCell<std::collections::HashSet<crate::mir::VReg>>,
    /// Functions that have an actual MIR body in the current module.
    pub(super) bodied_functions: RefCell<std::collections::HashSet<String>>,
    /// `@abi("system")` externs declared stdcall on Windows x86: name -> return TypeId
    /// (used to pick sext/zext when widening narrow integer returns).
    pub(super) system_abi_rets: RefCell<std::collections::HashMap<String, crate::hir::TypeId>>,
    /// Module symbol prefix, used to name the per-module `__module_init_<prefix>`
    /// function so the linker's init-caller aggregator can discover it. Mirrors
    /// the cranelift backend's `module_prefix` (common_backend.rs).
    pub(super) module_prefix: Option<String>,
    /// Trait-qualified vtable redirects: trait name -> [(header_sym, trait_sym)]
    /// populated by `emit_vtables` from same-module `vtable_impls` plus
    /// project-wide `global_vtable_trait_redirects`.
    pub(super) vtable_trait_redirects: RefCell<std::collections::BTreeMap<String, Vec<(String, String)>>>,
    /// Project-wide trait-qualified vtable redirects supplied by `native_project`
    /// for split-unit builds (`impl Trait2 for S` in another compilation unit).
    pub(super) global_vtable_trait_redirects:
        std::sync::Arc<std::collections::BTreeMap<String, Vec<(String, String)>>>,
    /// Declaration kind per named aggregate (`true` = value `struct`, `false` = `class`).
    pub(super) type_value_kinds: RefCell<std::collections::HashMap<String, bool>>,
    /// Snapshot of the MIR module's HIR type registry for value-struct field layout packing.
    pub(super) type_registry: RefCell<crate::hir::TypeRegistry>,
    /// True when the current module explicitly tests runtime struct/class type IDs.
    pub(super) module_tests_struct_types: std::cell::Cell<bool>,
}

// M4 (LLVM mem-infra lane): `SIMPLE_MEM_ASAN=1` gate for AddressSanitizer
// instrumentation of LLVM-backend native builds. Cached once via `OnceLock`,
// matching the `SIMPLE_MEM_GUARD_RATE` idiom in
// `interpreter_extern/mem_guard.rs` — zero overhead (one relaxed load) when
// unset, per the campaign's zero-overhead-when-off rule. Set by
// `--mem-infra=asan` / `--sanitize` via `NativeBuildConfig::sanitize`
// (`pipeline/native_project/mod.rs`), which exports this env var before the
// LLVM backend compiles. See `doc/05_design/compiler/backend/m4_llvm_mem_infra_design.md`.
#[cfg(feature = "llvm")]
static LLVM_ASAN_ENABLED: OnceLock<bool> = OnceLock::new();

#[cfg(feature = "llvm")]
pub(super) fn llvm_asan_enabled() -> bool {
    *LLVM_ASAN_ENABLED.get_or_init(|| std::env::var("SIMPLE_MEM_ASAN").map(|v| v == "1").unwrap_or(false))
}

// M4 (LLVM mem-infra lane): `SIMPLE_MEM_MEMPROF=1` gate for LLVM's
// MemProfiler heap-allocation-profiling instrumentation (`-fmemory-profile`
// in clang). Same `OnceLock`-cached env-gate idiom as `llvm_asan_enabled`
// above. Set by `--mem-infra=memprof` via `NativeBuildConfig::memprof`
// (`pipeline/native_project/mod.rs`). Unlike asan, MemProfiler needs no
// per-function `sanitize_*` attribute — empirically verified with
// `opt -passes=memprof` on an unattributed function: it instruments
// unconditionally. See
// `doc/05_design/compiler/backend/m4_llvm_mem_infra_design.md` §3.
#[cfg(feature = "llvm")]
static LLVM_MEMPROF_ENABLED: OnceLock<bool> = OnceLock::new();

#[cfg(feature = "llvm")]
pub(super) fn llvm_memprof_enabled() -> bool {
    *LLVM_MEMPROF_ENABLED.get_or_init(|| std::env::var("SIMPLE_MEM_MEMPROF").map(|v| v == "1").unwrap_or(false))
}
/// LLVM OS/env triple suffix for a Windows target.
///
/// The env component must follow the target's linker flavor: a `-msvc` triple
/// makes LLVM emit references to the MSVC CRT float marker `_fltused` in any
/// function that touches floating point, which the mingw CRT does not define,
/// so gnu-lane (ld.lld + llvm-mingw) links failed with `undefined symbol: _fltused`.
fn windows_os_suffix(target: Target) -> &'static str {
    match target.linker_flavor() {
        simple_common::target::LinkerFlavor::Gnu => "pc-windows-gnu",
        _ => "pc-windows-msvc",
    }
}


// Manual Debug implementation since Context/Module/Builder don't implement Debug

/// Default x86-64 CPU profile for LLVM codegen: always the `x86-64` (v1)
/// baseline, so the base binary runs on any x86_64 machine. Wider code
/// (x86-64-v2..v4) ships as CPU-tier artifacts selected at runtime
/// (doc/05_design/compiler/simd/cpu_tier_multibuild.md), never by widening
/// from the builder's CPUID, which proves nothing about the target machine.
///
/// `SIMPLE_X86_64_DEFAULT_CPU` overrides the choice outright (each level name
/// maps to itself; unknown values fall back to the baseline).
fn default_x86_64_cpu_name(triple: &str) -> &'static str {
    const BASELINE: &str = "x86-64";

    // Return the default x86_64 baseline (v1, 2003+) for maximum compatibility.
    // Under the CPU tier design, v2-v4 builds come from tier artifacts via
    // native cache scope tier canonicalization, not host feature detection.
    // Explicit SIMPLE_X86_64_DEFAULT_CPU env var overrides allow per-build selection.
    if let Ok(forced) = std::env::var("SIMPLE_X86_64_DEFAULT_CPU") {
        return match forced.trim() {
            "x86-64-v4" => "x86-64-v4",
            "x86-64-v3" => "x86-64-v3",
            "x86-64-v2" => "x86-64-v2",
            "x86-64" | "x86-64-v1" => "x86-64",
            _ => BASELINE,
        };
    }

    let _ = triple;
    BASELINE
}

impl std::fmt::Debug for LlvmBackend {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LlvmBackend")
            .field("target", &self.target)
            .field("coverage_enabled", &self.coverage_enabled)
            .field("has_module", &cfg!(feature = "llvm"))
            .finish()
    }
}

impl LlvmBackend {
    /// Return a `&'static Context` reference from the owned `Box<Context>`.
    ///
    /// # Safety
    /// This is safe because:
    /// - The `Box<Context>` lives as long as `self`.
    /// - `module` and `builder` (which borrow from `Context`) are declared
    ///   before `context` in the struct, so Rust drops them first.
    /// - No `Module` or `Builder` escapes `self` with a `'static` lifetime
    ///   that could outlive the struct.
    #[cfg(feature = "llvm")]
    pub(super) fn context_ref(&self) -> &'static Context {
        unsafe { &*(self.context.as_ref() as *const Context) }
    }

    #[cfg(feature = "llvm")]
    fn apply_function_optimization_attrs(&self, func: FunctionValue<'static>, attrs: &[String]) {
        let wants_inline = attrs
            .iter()
            .any(|attr| attr == "inline" || attr == "always_inline" || attr == "force_inline");
        if wants_inline {
            let kind = Attribute::get_named_enum_kind_id("alwaysinline");
            let always_inline = self.context_ref().create_enum_attribute(kind, 0);
            func.add_attribute(AttributeLoc::Function, always_inline);
        }
        self.apply_asm_placement_attrs(func, attrs);
        // M4: mark every defined function `sanitize_address` when the ASan
        // lane is on, mirroring what clang's `-fsanitize=address` does — the
        // `asan` module pass (run in `optimize_module_ir`) only instruments
        // functions carrying this attribute.
        if llvm_asan_enabled() {
            let kind = Attribute::get_named_enum_kind_id("sanitize_address");
            let asan_attr = self.context_ref().create_enum_attribute(kind, 0);
            func.add_attribute(AttributeLoc::Function, asan_attr);
        }
    }

    /// Asm-embedding contract (design A.2): `@naked` -> LLVM `naked` +
    /// `noinline` + `nounwind`; `@section("name")` -> `section "name"`;
    /// `@align(n)` -> `align n`; `@global` -> external linkage (the
    /// unmangled name is kept by `mangle.rs`, which treats `global` like
    /// `export`). Attribute arguments arrive encoded as `section=<name>` /
    /// `align=<n>` (see `append_asm_placement_attribute_metadata`).
    #[cfg(feature = "llvm")]
    fn apply_asm_placement_attrs(&self, func: FunctionValue<'static>, attrs: &[String]) {
        for attr in attrs {
            match attr.as_str() {
                "naked" => {
                    for name in ["naked", "noinline", "nounwind"] {
                        let kind = Attribute::get_named_enum_kind_id(name);
                        func.add_attribute(
                            AttributeLoc::Function,
                            self.context_ref().create_enum_attribute(kind, 0),
                        );
                    }
                }
                "global" => func.set_linkage(inkwell::module::Linkage::External),
                _ => {
                    if let Some(section) = attr.strip_prefix("section=") {
                        func.set_section(Some(section));
                    } else if let Some(align) = attr.strip_prefix("align=") {
                        if let Ok(n) = align.parse::<u32>() {
                            if n.is_power_of_two() && n <= 4096 {
                                func.as_global_value().set_alignment(n);
                            }
                        }
                    }
                }
            }
        }
    }

    #[cfg(feature = "llvm")]
    fn llvm_optimization_level(&self) -> OptimizationLevel {
        match self.opt_level {
            NativeOptimizationLevel::None => OptimizationLevel::None,
            NativeOptimizationLevel::Basic => OptimizationLevel::Less,
            NativeOptimizationLevel::Standard => OptimizationLevel::Default,
            NativeOptimizationLevel::Aggressive => OptimizationLevel::Aggressive,
        }
    }

    #[cfg(feature = "llvm")]
    fn optimize_module_ir(&self, module: &Module<'static>, target_machine: &TargetMachine) -> Result<(), CompileError> {
        let asan = llvm_asan_enabled();
        let memprof = llvm_memprof_enabled();
        // M4: `memprof` is a bare FunctionPass name plus a separate
        // `memprof-module` ModulePass — unlike `asan`, which resolves as a
        // full module-level pipeline alias on its own. Empirically confirmed
        // via `opt -print-pipeline-passes -passes=memprof` (resolves to
        // `function(memprof),verify,print` — function-scoped only) and via
        // `opt -passes=memprof` alone never emitting `memprof.module_ctor`.
        // The correctly-scoped combination that gets BOTH the inline
        // shadow-memory access counters AND the ctor/`__memprof_init` is
        // `function(memprof),module(memprof-module)` — verified against a
        // real `clang -fmemory-profile` reference compile.
        const MEMPROF_PIPELINE: &str = "function(memprof),module(memprof-module)";

        if matches!(self.opt_level, NativeOptimizationLevel::None) {
            if !asan && !memprof {
                return Ok(());
            }
            // M4: at -O0 there is no optimization pipeline to append to, but
            // the instrumentation passes must still run — see
            // `llvm_asan_enabled`/`llvm_memprof_enabled`.
            let pipeline = match (asan, memprof) {
                (true, true) => format!("asan,{MEMPROF_PIPELINE}"),
                (true, false) => "asan".to_string(),
                (false, true) => MEMPROF_PIPELINE.to_string(),
                (false, false) => unreachable!("handled by the early return above"),
            };
            let options = PassBuilderOptions::create();
            return module.run_passes(&pipeline, target_machine, options).map_err(|e| {
                crate::error::factory::llvm_build_failed("run LLVM mem-infra instrumentation passes", &e.to_string())
            });
        }

        let options = PassBuilderOptions::create();
        options.set_verify_each(false);
        options.set_loop_interleaving(true);
        options.set_loop_vectorization(true);
        options.set_loop_slp_vectorization(true);
        options.set_loop_unrolling(matches!(self.opt_level, NativeOptimizationLevel::Aggressive));
        if matches!(self.opt_level, NativeOptimizationLevel::Aggressive) {
            options.set_merge_functions(true);
        }

        let base_pipeline = match self.opt_level {
            NativeOptimizationLevel::None => unreachable!("handled above"),
            NativeOptimizationLevel::Basic => "default<O1>",
            NativeOptimizationLevel::Standard => "default<O2>",
            NativeOptimizationLevel::Aggressive => "default<O3>",
        };
        // M4: `asan` must run AFTER the optimization pipeline, not before —
        // measured empirically with `opt -passes=`: `asan,default<O1>` left
        // only 2 of 24 redzone checks standing (the optimizer treats
        // unoptimized ASan's own control flow as foldable), while
        // `default<O1>,asan` preserved all of them. This matches clang's own
        // pipeline placement (ASan runs near the end, on already-optimized
        // IR) so instrumentation targets the code that is actually emitted.
        //
        // `memprof` does not share that constraint — empirically both
        // `default<O1>,function(memprof),module(memprof-module)` and the
        // reverse ordering preserve the instrumented heap-access counters
        // (unlike asan's redzone checks, memprof's shadow-memory bump has
        // real side effects the optimizer can't fold away once inserted).
        // Appended after, same slot as asan, purely to keep one pipeline
        // shape rather than a second empirically-unnecessary special case.
        let mut pipeline = base_pipeline.to_string();
        if asan {
            pipeline = format!("{pipeline},asan");
        }
        if memprof {
            pipeline = format!("{pipeline},{MEMPROF_PIPELINE}");
        }
        module
            .run_passes(&pipeline, target_machine, options)
            .map_err(|e| crate::error::factory::llvm_build_failed("run LLVM optimization passes", &e.to_string()))
    }

    /// Create a new LLVM backend for the given target
    pub fn new(target: Target) -> Result<Self, CompileError> {
        Self::new_with_opt_level(target, NativeOptimizationLevel::Standard)
    }

    /// Create a new LLVM backend for the given target and optimization profile.
    pub fn new_with_opt_level(target: Target, opt_level: NativeOptimizationLevel) -> Result<Self, CompileError> {
        Self::new_with_opt_level_and_cpu(target, opt_level, TargetCpu::portable_artifact_default_for_arch(target.arch))
    }

    pub fn new_with_opt_level_and_cpu(
        target: Target,
        opt_level: NativeOptimizationLevel,
        cpu: TargetCpu,
    ) -> Result<Self, CompileError> {
        #[cfg(not(feature = "llvm"))]
        {
            let _ = (target, opt_level, cpu); // Suppress unused warning when feature disabled
            Err(crate::error::factory::llvm_feature_required())
        }

        #[cfg(feature = "llvm")]
        {
            let context = Box::new(Context::create());
            Ok(Self {
                target,
                opt_level,
                cpu,
                coverage_enabled: false,
                jit_runtime_errors: false,
                mem_order_mode: std::cell::Cell::new(0),
                module: RefCell::new(None),
                builder: RefCell::new(None),
                coverage_counter: RefCell::new(0),
                context,
                import_map: std::sync::Arc::new(std::collections::HashMap::new()),
                fn_arities: std::sync::Arc::new(std::collections::HashMap::new()),
                data_exports: std::sync::Arc::new(std::collections::HashSet::new()),
                runtime_shadow_exports: Default::default(),
                use_map: std::collections::HashMap::new(),
                imported_return_types: std::collections::HashMap::new(),
                function_return_types: RefCell::new(std::collections::HashMap::new()),
                literal_vregs: RefCell::new(std::collections::HashSet::new()),
                bodied_functions: RefCell::new(std::collections::HashSet::new()),
                system_abi_rets: RefCell::new(std::collections::HashMap::new()),
                module_prefix: None,
                vtable_trait_redirects: RefCell::new(std::collections::BTreeMap::new()),
                global_vtable_trait_redirects: std::sync::Arc::new(std::collections::BTreeMap::new()),
                type_value_kinds: RefCell::new(std::collections::HashMap::new()),
                type_registry: RefCell::new(crate::hir::TypeRegistry::new()),
                module_tests_struct_types: std::cell::Cell::new(false),
            })
        }
    }

    /// Set the import map for cross-module function resolution
    pub fn set_import_map(&mut self, map: std::sync::Arc<std::collections::HashMap<String, String>>) {
        self.import_map = map;
    }

    /// Result types of imported functions, the counterpart of Cranelift's
    /// `set_function_return_types`. Local declarations remain authoritative.
    pub fn set_function_return_types(&mut self, types: std::collections::HashMap<String, crate::hir::TypeId>) {
        self.imported_return_types = types;
    }

    pub fn set_fn_arities(&mut self, arities: std::sync::Arc<std::collections::HashMap<String, usize>>) {
        self.fn_arities = arities;
    }

    /// Set the project-wide data export set for cross-module global references.
    pub fn set_data_exports(&mut self, exports: std::sync::Arc<std::collections::HashSet<String>>) {
        self.data_exports = exports;
    }

    pub fn set_runtime_shadow_exports(&mut self, exports: std::sync::Arc<std::collections::HashSet<String>>) {
        self.runtime_shadow_exports = exports;
    }

    /// Set the per-module use map from `use` statements
    pub fn set_use_map(&mut self, map: std::collections::HashMap<String, String>) {
        self.use_map = map;
    }

    /// Set the module symbol prefix used to name `__module_init_<prefix>`.
    /// Mirrors the cranelift backend so heap-typed module globals get a runtime
    /// initializer discoverable by the linker's init-caller aggregator.
    pub fn set_module_prefix(&mut self, prefix: String) {
        self.module_prefix = Some(prefix);
    }

    /// Set project-wide trait-qualified vtable redirects for cross-unit dispatch.
    pub fn set_vtable_trait_redirects(
        &mut self,
        redirects: std::sync::Arc<std::collections::BTreeMap<String, Vec<(String, String)>>>,
    ) {
        self.global_vtable_trait_redirects = redirects;
    }

    /// Enable coverage instrumentation
    pub fn with_coverage(mut self, enabled: bool) -> Self {
        self.coverage_enabled = enabled;
        self
    }

    /// Check if coverage is enabled
    pub fn coverage_enabled(&self) -> bool {
        self.coverage_enabled
    }

    /// Get the target for this backend
    pub fn target(&self) -> &Target {
        &self.target
    }

    pub fn cpu(&self) -> &TargetCpu {
        &self.cpu
    }

    /// Design A.5 data items: emit each `@section/@align/@global`
    /// `const`/`static` as a placed LLVM constant array (raw byte image).
    /// `zeroed()` items get `zeroinitializer` so a `.bss`-named section stays
    /// NOBITS-eligible; `@global` gives external linkage under the unmangled
    /// name; without it the symbol is internal.
    #[cfg(feature = "llvm")]
    fn declare_raw_data_items(&self, module_ir: &MirModule) {
        use inkwell::values::BasicValue;
        let m = self.module.borrow();
        let Some(m) = m.as_ref() else {
            return;
        };
        let ctx = self.context_ref();
        for item in &module_ir.raw_data_items {
            let elem_ty = match item.element_bits {
                8 => ctx.i8_type(),
                16 => ctx.i16_type(),
                32 => ctx.i32_type(),
                _ => ctx.i64_type(),
            };
            let array_ty = elem_ty.array_type(item.count as u32);
            let global = m.add_global(array_ty, None, &item.name);
            if item.zeroed {
                global.set_initializer(&array_ty.const_zero());
            } else {
                let values: Vec<inkwell::values::IntValue> = item
                    .values
                    .iter()
                    .map(|v| elem_ty.const_int(*v as u64, false))
                    .collect();
                global.set_initializer(&elem_ty.const_array(&values).as_basic_value_enum());
            }
            if let Some(section) = &item.section {
                global.set_section(Some(section));
            }
            if item.align > 0 {
                global.set_alignment(item.align);
            }
            global.set_constant(item.is_const && !item.zeroed);
            global.set_linkage(if item.is_global {
                inkwell::module::Linkage::External
            } else {
                inkwell::module::Linkage::Internal
            });
        }
    }

    /// True when `@abi("system")` means stdcall: Windows on 32-bit x86.
    /// Everywhere else `system` is plain C and nothing changes.
    pub(super) fn system_abi_is_stdcall(&self) -> bool {
        self.target.os == TargetOS::Windows && self.target.arch == TargetArch::X86
    }

    /// Call a stdcall (`@abi("system")`) function: coerce every argument to its
    /// declared parameter type (word -> i32 truncation etc.), refuse any arity
    /// mismatch (a stdcall callee pops its declared byte count, so a call built
    /// from the actual argument types would corrupt the stack), and put the
    /// callee's convention on the call site.
    #[cfg(feature = "llvm")]
    pub(super) fn build_system_abi_call(
        &self,
        func: inkwell::values::FunctionValue<'static>,
        args: &[inkwell::values::BasicMetadataValueEnum<'static>],
        builder: &Builder<'static>,
        label: &str,
    ) -> Result<inkwell::values::CallSiteValue<'static>, CompileError> {
        let declared = func.get_type().get_param_types();
        let name = func.get_name().to_string_lossy().into_owned();
        if declared.len() != args.len() {
            return Err(CompileError::semantic(format!(
                "stdcall extern `{name}` (@abi(\"system\")) expects {} argument(s) ({declared:?}) but the call passes {}",
                declared.len(),
                args.len()
            )));
        }
        let mut coerced = Vec::with_capacity(args.len());
        for (arg, ty) in args.iter().zip(declared) {
            let value = inkwell::values::BasicValueEnum::try_from(*arg)
                .map_err(|_| CompileError::semantic("metadata value used as a stdcall call argument"))?;
            let ty = inkwell::types::BasicTypeEnum::try_from(ty)
                .map_err(|_| CompileError::semantic("metadata type used as a stdcall call parameter"))?;
            coerced.push(self.coerce_value_to_type(value, Some(ty), builder)?.into());
        }
        let call = builder
            .build_call(func, &coerced, label)
            .map_err(|e| crate::error::factory::llvm_build_failed("stdcall call", &e))?;
        call.set_call_convention(func.get_call_conventions());
        Ok(call)
    }

    /// Widen a narrow integer return of a stdcall `@abi("system")` extern to
    /// the runtime word (sext for signed Simple types, zext otherwise). Any
    /// other callee/value is returned unchanged.
    #[cfg(feature = "llvm")]
    pub(super) fn widen_system_abi_return(
        &self,
        callee: &inkwell::values::FunctionValue<'static>,
        ret_val: inkwell::values::BasicValueEnum<'static>,
        builder: &Builder<'static>,
    ) -> Result<inkwell::values::BasicValueEnum<'static>, CompileError> {
        use crate::hir::TypeId as T;
        let inkwell::values::BasicValueEnum::IntValue(iv) = ret_val else {
            return Ok(ret_val);
        };
        let word = self.runtime_int_type();
        if callee.get_call_conventions() != 64 || iv.get_type().get_bit_width() >= word.get_bit_width() {
            return Ok(ret_val);
        }
        let name = callee.get_name().to_string_lossy().into_owned();
        let signed = matches!(
            self.system_abi_rets.borrow().get(&name),
            Some(&T::I8) | Some(&T::I16) | Some(&T::I32)
        );
        let wide = if signed {
            builder.build_int_s_extend(iv, word, "sys_ret_sext")
        } else {
            builder.build_int_z_extend(iv, word, "sys_ret_zext")
        }
        .map_err(|e| crate::error::factory::llvm_build_failed("widen system abi return", &e))?;
        Ok(wide.into())
    }

    /// Declare every `@abi("system")` extern up front with its real parameter
    /// and return types and the LLVM `X86_StdCall` convention (64), so the COFF
    /// x86 mangler emits `_Name@N`. Must run before anything can `add_function`
    /// the same name (LLVM would rename ours to `Name.1`). No-op off Windows x86.
    #[cfg(feature = "llvm")]
    pub(super) fn declare_system_abi_externs(&self, module_ir: &MirModule) -> Result<(), CompileError> {
        use inkwell::types::{BasicMetadataTypeEnum, BasicType};
        use crate::hir::TypeId as T;
        if !self.system_abi_is_stdcall() || module_ir.extern_system_abi.is_empty() {
            return Ok(());
        }
        let m = self.module.borrow();
        let Some(m) = m.as_ref() else { return Ok(()) };
        let ctx = self.context_ref();
        // Only primitive scalars have a C layout. Anything else (`text`,
        // structs, `Any`, ...) is a runtime word, not a C buffer/struct.
        let to_basic = |ty: T| -> Option<inkwell::types::BasicTypeEnum<'static>> {
            Some(match ty {
                T::BOOL | T::I8 | T::U8 => ctx.i8_type().into(),
                T::I16 | T::U16 => ctx.i16_type().into(),
                T::I32 | T::U32 | T::CHAR => ctx.i32_type().into(),
                T::I64 | T::U64 => ctx.i64_type().into(),
                T::F32 => ctx.f32_type().into(),
                T::F64 => ctx.f64_type().into(),
                _ => return None,
            })
        };
        let mut names: Vec<&String> = module_ir.extern_system_abi.keys().collect();
        names.sort();
        for name in names {
            let (params, ret) = &module_ir.extern_system_abi[name];
            let mut param_types: Vec<BasicMetadataTypeEnum> = Vec::with_capacity(params.len());
            for (i, p) in params.iter().enumerate() {
                let ty = to_basic(*p).ok_or_else(|| {
                    CompileError::semantic(format!(
                        "@abi(\"system\") extern `{name}`: parameter {i} has type {p:?}, which has no C layout; use bool, i8-i64, u8-u64, char, f32 or f64"
                    ))
                })?;
                param_types.push(ty.into());
            }
            let fn_type = if *ret == T::VOID {
                ctx.void_type().fn_type(&param_types, false)
            } else {
                to_basic(*ret)
                    .ok_or_else(|| {
                        CompileError::semantic(format!(
                            "@abi(\"system\") extern `{name}`: return type {ret:?} has no C layout; use void, bool, i8-i64, u8-u64, char, f32 or f64"
                        ))
                    })?
                    .fn_type(&param_types, false)
            };
            if m.get_function(name).is_some() {
                continue;
            }
            let f = m.add_function(name, fn_type, None);
            f.set_linkage(inkwell::module::Linkage::External);
            // LLVMX86_StdCall
            f.set_call_conventions(64);
            self.system_abi_rets.borrow_mut().insert(name.clone(), *ret);
        }
        Ok(())
    }

    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn declare_globals(&self, module_ir: &MirModule) {
        // HIR records an f32 initializer as f32 bits in the low half. A word of
        // this backend carries an f32 as the bits of its f64 value (see
        // `coerce_value_to_type`), so raw f32 bits read back as 0.0.
        // doc/08_tracking/bug/float_slot_assign_width_mismatch_2026-12-22.md
        let global_init_word = |ty: crate::hir::TypeId, raw: i64| -> u64 {
            if ty == crate::hir::TypeId::F32 {
                f64::from(f32::from_bits(raw as u32)).to_bits()
            } else {
                raw as u64
            }
        };
        let m = self.module.borrow();
        let Some(m) = m.as_ref() else {
            return;
        };
        let rv_type = self.runtime_int_type();

        let function_names: std::collections::HashSet<&str> =
            module_ir.functions.iter().map(|f| f.name.as_str()).collect();

        // A global with a heap-typed runtime initializer (string/array/struct/fn)
        // must be emitted WRITABLE: `__module_init` stores the freshly-built handle
        // into it at startup. An immutable `val X = "..."` would otherwise land in
        // .rodata and fault on that store. The init-map keys are post-mangle for
        // strings/arrays/functions; struct keys are not remapped by mangle_mir, so
        // also probe the de-prefixed tail.
        let has_runtime_init = |name: &str| -> bool {
            if module_ir.global_init_strings.contains_key(name)
                || module_ir.global_init_arrays.contains_key(name)
                || module_ir.global_init_functions.contains_key(name)
                || module_ir.global_init_structs.contains_key(name)
                || module_ir.dynamic_init_globals.contains(name)
            {
                return true;
            }
            // struct fallback: `prefix__bare` global vs unmangled `bare` key
            if let Some((_, bare)) = name.rsplit_once("__") {
                if module_ir.global_init_structs.contains_key(bare) {
                    return true;
                }
            }
            false
        };

        for (name, ty, is_mutable) in &module_ir.globals {
            // Extern/runtime functions are modeled as globals in MIR so GlobalLoad
            // can treat them as values, but they must not become LLVM data globals.
            // A same-named data global makes later call lowering add suffixed
            // function decls like `rt_mmio_write_u64.1`, which then fail to link.
            if module_ir.extern_fn_names.contains(name) {
                continue;
            }
            if function_names.contains(name.as_str()) {
                continue;
            }
            if m.get_global(name).is_some() {
                continue;
            }
            if m.get_function(name).is_some() {
                continue;
            }

            let global = m.add_global(rv_type, None, name);
            // Init-backed globals are written at startup by `__module_init`, so they
            // cannot be constant even if declared `val`.
            global.set_constant(!*is_mutable && !has_runtime_init(name));

            if module_ir.local_globals.contains(name) {
                let init = module_ir
                    .global_init_values
                    .get(name)
                    .map(|v| rv_type.const_int(global_init_word(*ty, *v), true))
                    .unwrap_or_else(|| rv_type.const_zero());
                global.set_initializer(&init);
                global.set_linkage(inkwell::module::Linkage::External);
            } else {
                global.set_linkage(inkwell::module::Linkage::External);
            }
        }

        for func in &module_ir.functions {
            for block in &func.blocks {
                for inst in &block.instructions {
                    if let crate::mir::MirInst::GlobalLoad { global_name, .. } = inst {
                        if !self.data_exports.contains(global_name) {
                            if let Some(&arity) = self.fn_arities.get(global_name) {
                                if m.get_function(global_name).is_none() && m.get_global(global_name).is_none() {
                                    let params: Vec<inkwell::types::BasicMetadataTypeEnum> =
                                        std::iter::repeat_n(rv_type.into(), arity).collect();
                                    let function = m.add_function(global_name, rv_type.fn_type(&params, false), None);
                                    function.set_linkage(inkwell::module::Linkage::External);
                                }
                                continue;
                            }
                        }
                    }
                    let (name, ty, is_store) = match inst {
                        crate::mir::MirInst::GlobalLoad { global_name, ty, .. } => (global_name, *ty, false),
                        crate::mir::MirInst::GlobalStore { global_name, ty, .. } => (global_name, *ty, true),
                        _ => continue,
                    };
                    if module_ir.extern_fn_names.contains(name) {
                        continue;
                    }
                    let local_init = module_ir.global_init_values.get(name);
                    if !self.data_exports.contains(name)
                        && !module_ir.local_globals.contains(name)
                        && local_init.is_none()
                    {
                        continue;
                    }
                    if m.get_global(name).is_some() || m.get_function(name).is_some() {
                        continue;
                    }
                    let global = m.add_global(rv_type, None, name);
                    global.set_constant(!is_store);
                    if let Some(value) = local_init {
                        global.set_initializer(&rv_type.const_int(global_init_word(ty, *value), true));
                    }
                    global.set_linkage(inkwell::module::Linkage::External);
                }
            }
        }
    }

    #[cfg(feature = "llvm")]
    fn emit_vtables(&self, module_ir: &MirModule) {
        let module_ref = self.module.borrow();
        let module = module_ref.as_ref().unwrap();
        let ptr_type = self.context_ref().ptr_type(inkwell::AddressSpace::default());

        let mut first_vtable_by_struct: std::collections::HashMap<String, String> = std::collections::HashMap::new();
        let mut per_trait_tables: Vec<(String, String, String)> = Vec::new();
        for (_, struct_name, symbol, methods, export) in &module_ir.vtable_impls {
            let entries: Vec<_> = methods
                .iter()
                .map(|method| {
                    method
                        .as_ref()
                        .and_then(|name| {
                            module
                                .get_function(name)
                                .or_else(|| module.get_function(&name.replace('.', "_dot_")))
                                .or_else(|| {
                                    let suffix = format!("__{}", name.replace('.', "_dot_"));
                                    module.get_functions().find(|f| {
                                        f.get_name()
                                            .to_str()
                                            .is_ok_and(|candidate| candidate.ends_with(&suffix))
                                    })
                                })
                        })
                        .map(|f| f.as_global_value().as_pointer_value())
                        .unwrap_or_else(|| ptr_type.const_null())
                })
                .chain((methods.is_empty()).then(|| ptr_type.const_null()))
                .collect();
            let initializer = ptr_type.const_array(&entries);
            let global = module.add_global(initializer.get_type(), None, symbol);
            global.set_initializer(&initializer);
            global.set_constant(true);
            global.set_linkage(if *export {
                inkwell::module::Linkage::External
            } else {
                inkwell::module::Linkage::Internal
            });
            first_vtable_by_struct
                .entry(struct_name.clone())
                .or_insert_with(|| symbol.clone());
            if let Some((_, trait_name)) = symbol.rsplit_once("__for__") {
                per_trait_tables.push((struct_name.clone(), trait_name.to_string(), symbol.clone()));
            }
        }
        let mut redirects = self.vtable_trait_redirects.borrow_mut();
        redirects.clear();
        for (trait_name, pairs) in self.global_vtable_trait_redirects.as_ref() {
            let entry = redirects.entry(trait_name.clone()).or_default();
            for pair in pairs {
                if !entry.contains(pair) {
                    entry.push(pair.clone());
                }
            }
        }
        for (struct_name, trait_name, trait_sym) in per_trait_tables {
            let Some(header_sym) = first_vtable_by_struct.get(&struct_name) else {
                continue;
            };
            if header_sym != &trait_sym {
                let entry = redirects.entry(trait_name).or_default();
                let pair = (header_sym.clone(), trait_sym);
                if !entry.contains(&pair) {
                    entry.push(pair);
                }
            }
        }
    }

    /// Generate a `__module_init_<prefix>` function that initializes heap-backed
    /// module globals at startup. Mirrors the cranelift backend's
    /// `generate_module_init` (common_backend.rs): for each entry in
    /// `global_init_strings / _arrays / _functions / _structs`, build the heap
    /// object via `rt_string_new` / `rt_array_new`(+push) / `rt_byte_array_new`
    /// (+`rt_typed_bytes_u8_push`) / `rt_alloc`, and store the handle into the
    /// global. The linker's `generate_init_caller` discovers `__module_init_*` and
    /// aggregates them into `__simple_call_module_inits`.
    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn generate_module_init(&self, module_ir: &MirModule) -> Result<(), CompileError> {
        use inkwell::AddressSpace;

        if std::env::var("SIMPLE_DEBUG_MODINIT").is_ok() {
            eprintln!(
                "[modinit] prefix={:?} strings={} arrays={} fns={} structs={} globals={}",
                self.module_prefix,
                module_ir.global_init_strings.len(),
                module_ir.global_init_arrays.len(),
                module_ir.global_init_functions.len(),
                module_ir.global_init_structs.len(),
                module_ir.globals.len(),
            );
        }

        let m = self.module.borrow();
        let Some(m) = m.as_ref() else {
            return Ok(());
        };
        let init_name = crate::codegen::common_backend::module_init_symbol(self.module_prefix.as_deref());

        // Collect defined 0-arg `__module_init_*_dynamic` helpers already emitted
        // into this LLVM module so the owner `__module_init_<prefix>` calls them
        // (matching Cranelift's `find_dynamic_init_func_ids` and the linker's
        // deduplication in `order_module_init_symbols`).
        let is_callable_dynamic_init = |name: &str, f: &inkwell::values::FunctionValue<'static>| -> bool {
            name != init_name && f.count_basic_blocks() > 0 && f.count_params() == 0
        };
        let mut dynamic_init_fns: Vec<inkwell::values::FunctionValue<'static>> = Vec::new();
        let mut seen_dyn_names: std::collections::HashSet<String> = std::collections::HashSet::new();
        if let Some(mod_name) = module_ir.name.as_deref() {
            let entry_dyn = crate::codegen::common_backend::make_module_init_dynamic_name(mod_name);
            if let Some(f) = m.get_function(&entry_dyn) {
                if is_callable_dynamic_init(&entry_dyn, &f) && seen_dyn_names.insert(entry_dyn) {
                    dynamic_init_fns.push(f);
                }
            }
        }
        if let Some(f) = m.get_function("__module_init_dynamic") {
            if is_callable_dynamic_init("__module_init_dynamic", &f)
                && seen_dyn_names.insert("__module_init_dynamic".to_string())
            {
                dynamic_init_fns.push(f);
            }
        }
        let mut other_dyn_names: Vec<String> = Vec::new();
        let mut func_opt = m.get_first_function();
        while let Some(f) = func_opt {
            if let Ok(name) = f.get_name().to_str() {
                if name.starts_with("__module_init_")
                    && name.ends_with("_dynamic")
                    && name != init_name
                    && !name.contains("_dynamic_optional_")
                    && !seen_dyn_names.contains(name)
                    && is_callable_dynamic_init(name, &f)
                {
                    other_dyn_names.push(name.to_string());
                }
            }
            func_opt = f.get_next_function();
        }
        other_dyn_names.sort();
        for name in other_dyn_names {
            if seen_dyn_names.insert(name.clone()) {
                if let Some(f) = m.get_function(&name) {
                    dynamic_init_fns.push(f);
                }
            }
        }

        if module_ir.global_init_strings.is_empty()
            && module_ir.global_init_arrays.is_empty()
            && module_ir.global_init_functions.is_empty()
            && module_ir.global_init_structs.is_empty()
            && dynamic_init_fns.is_empty()
        {
            return Ok(());
        }

        let ctx = self.context_ref();
        let builder = ctx.create_builder();
        let i64_type = self.runtime_int_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let void_type = ctx.void_type();
        let fn_type = void_type.fn_type(&[], false);
        let init_fn = m.add_function(&init_name, fn_type, None);
        // External so the linker's `starts_with("__module_init_")` symbol scan can
        // find it (an internal symbol would stay invisible → silent null globals).
        init_fn.set_linkage(inkwell::module::Linkage::External);
        let entry = ctx.append_basic_block(init_fn, "entry");
        builder.position_at_end(entry);

        // --- runtime helper declarations (lazy) ---
        let get_rt = |name: &str, nargs: usize| -> inkwell::values::FunctionValue<'static> {
            m.get_function(name).unwrap_or_else(|| {
                let params: Vec<inkwell::types::BasicMetadataTypeEnum> =
                    std::iter::repeat_n(i64_type.into(), nargs).collect();
                let ft = i64_type.fn_type(&params, false);
                let f = m.add_function(name, ft, None);
                f.set_linkage(inkwell::module::Linkage::External);
                f
            })
        };

        // Build a static i8 data global for `bytes`, return its pointer.
        let mut str_const_counter: u32 = 0;
        let make_str_ptr =
            |bytes: &[u8], counter: &mut u32| -> Result<inkwell::values::PointerValue<'static>, CompileError> {
                let cval = ctx.const_string(bytes, false);
                let name = format!("{}.str.{}", init_name, *counter);
                *counter += 1;
                let g = m.add_global(cval.get_type(), None, &name);
                g.set_initializer(&cval);
                g.set_constant(true);
                g.set_linkage(inkwell::module::Linkage::Private);
                builder
                    .build_pointer_cast(g.as_pointer_value(), ptr_type, "str_p")
                    .map_err(|e| crate::error::factory::llvm_build_failed("str ptr cast", &e))
            };
        // rt_string_new(bytes: ptr, len) — the pointer is never ptrtoint'd.
        let call_string_new = |ptr: inkwell::values::PointerValue<'static>,
                               len: inkwell::values::IntValue<'static>,
                               tag: &str|
         -> Result<inkwell::values::IntValue<'static>, CompileError> {
            let f = self.declare_rt_string_new(m);
            f.set_linkage(inkwell::module::Linkage::External);
            let cs = builder
                .build_call(f, &[ptr.into(), len.into()], tag)
                .map_err(|e| crate::error::factory::llvm_build_failed(tag, &e))?;
            Ok(cs
                .try_as_basic_value()
                .basic()
                .map(|v| v.into_int_value())
                .unwrap_or_else(|| i64_type.const_int(0, false)))
        };

        // Resolve the global symbol for `global_name`, trying the direct key then
        // the `<prefix>__<name>` mangled form (struct keys are not pre-mangled).
        let resolve_global = |global_name: &str| -> Option<inkwell::values::GlobalValue<'static>> {
            if let Some(g) = m.get_global(global_name) {
                return Some(g);
            }
            if let Some(prefix) = &self.module_prefix {
                let mangled = format!("{}__{}", prefix, global_name);
                if let Some(g) = m.get_global(&mangled) {
                    return Some(g);
                }
            }
            None
        };

        let store_to_global =
            |global_name: &str, val: inkwell::values::IntValue<'static>| -> Result<(), CompileError> {
                if let Some(g) = resolve_global(global_name) {
                    builder
                        .build_store(g.as_pointer_value(), val)
                        .map_err(|e| crate::error::factory::llvm_build_failed("init store", &e))?;
                }
                // If not found, the global lives in another module (cross-module) — skip.
                Ok(())
            };

        let call_i64 = |f: inkwell::values::FunctionValue<'static>,
                        args: &[inkwell::values::IntValue<'static>],
                        tag: &str|
         -> Result<inkwell::values::IntValue<'static>, CompileError> {
            let metas: Vec<inkwell::values::BasicMetadataValueEnum> = args.iter().map(|a| (*a).into()).collect();
            let cs = builder
                .build_call(f, &metas, tag)
                .map_err(|e| crate::error::factory::llvm_build_failed(tag, &e))?;
            Ok(cs
                .try_as_basic_value()
                .basic()
                .map(|v| v.into_int_value())
                .unwrap_or_else(|| i64_type.const_int(0, false)))
        };

        // Emit a compact runtime fill loop `for i in 0..count { push(array, 0) }`
        // instead of `count` unrolled push calls. Used for all-zero array
        // initializers ([0; N]), where N unrolled calls previously produced
        // megabytes of dead .text (fd_table's seven [T; 65536] arrays = 8.5 MB,
        // pipe_compat's [u8; 262144] = 5 MB in the merged kernel). Semantics are
        // identical: the array handle is still created and filled to length N;
        // only the code size drops from O(N) to O(1).
        let emit_zero_fill_loop = |push_fn: inkwell::values::FunctionValue<'static>,
                                   array: inkwell::values::IntValue<'static>,
                                   count: inkwell::values::IntValue<'static>,
                                   tag: &str,
                                   thread_push_result: bool|
         -> Result<inkwell::values::IntValue<'static>, CompileError> {
            let preheader = builder
                .get_insert_block()
                .ok_or_else(|| CompileError::Codegen("zero-fill loop: no insert block".to_string()))?;
            let cond_bb = ctx.append_basic_block(init_fn, &format!("{tag}_cond"));
            let body_bb = ctx.append_basic_block(init_fn, &format!("{tag}_body"));
            let exit_bb = ctx.append_basic_block(init_fn, &format!("{tag}_exit"));
            builder
                .build_unconditional_branch(cond_bb)
                .map_err(|e| crate::error::factory::llvm_build_failed("zfill br cond", &e))?;
            builder.position_at_end(cond_bb);
            let phi = builder
                .build_phi(i64_type, &format!("{tag}_i"))
                .map_err(|e| crate::error::factory::llvm_build_failed("zfill phi", &e))?;
            // FAM freestanding push ABI: carry the possibly realloc-moved
            // header around the loop as a second phi and return it as the
            // final array handle.
            let arr_phi = if thread_push_result {
                let p = builder
                    .build_phi(i64_type, &format!("{tag}_arr"))
                    .map_err(|e| crate::error::factory::llvm_build_failed("zfill arr phi", &e))?;
                p.add_incoming(&[(&array, preheader)]);
                Some(p)
            } else {
                None
            };
            let zero_idx = i64_type.const_int(0, false);
            phi.add_incoming(&[(&zero_idx, preheader)]);
            let idx = phi.as_basic_value().into_int_value();
            let cmp = builder
                .build_int_compare(inkwell::IntPredicate::SLT, idx, count, &format!("{tag}_cmp"))
                .map_err(|e| crate::error::factory::llvm_build_failed("zfill cmp", &e))?;
            builder
                .build_conditional_branch(cmp, body_bb, exit_bb)
                .map_err(|e| crate::error::factory::llvm_build_failed("zfill condbr", &e))?;
            builder.position_at_end(body_bb);
            let zero_elem = i64_type.const_int(0, false);
            let push_target = arr_phi
                .map(|p| p.as_basic_value().into_int_value())
                .unwrap_or(array);
            let pushed = call_i64(push_fn, &[push_target, zero_elem], tag)?;
            if let Some(p) = arr_phi {
                p.add_incoming(&[(&pushed, body_bb)]);
            }
            let next = builder
                .build_int_add(idx, i64_type.const_int(1, false), &format!("{tag}_next"))
                .map_err(|e| crate::error::factory::llvm_build_failed("zfill add", &e))?;
            phi.add_incoming(&[(&next, body_bb)]);
            builder
                .build_unconditional_branch(cond_bb)
                .map_err(|e| crate::error::factory::llvm_build_failed("zfill br back", &e))?;
            builder.position_at_end(exit_bb);
            Ok(arr_phi
                .map(|p| p.as_basic_value().into_int_value())
                .unwrap_or(array))
        };

        // --- strings ---
        let mut sorted_strings: Vec<_> = module_ir.global_init_strings.iter().collect();
        sorted_strings.sort_by_key(|(name, _)| (*name).clone());
        if !sorted_strings.is_empty() {
            for (global_name, string_val) in sorted_strings {
                let bytes = string_val.as_bytes();
                let ptr = make_str_ptr(bytes, &mut str_const_counter)?;
                let len = i64_type.const_int(bytes.len() as u64, false);
                let rv = call_string_new(ptr, len, "init_str")?;
                store_to_global(global_name, rv)?;
            }
        }

        // --- arrays ---
        let mut sorted_arrays: Vec<_> = module_ir.global_init_arrays.iter().collect();
        sorted_arrays.sort_by_key(|(name, _)| (*name).clone());
        for (global_name, init) in sorted_arrays {
            // All-zero initializers ([0; N]) get a compact fill loop instead of
            // N unrolled push calls (code size O(1) instead of O(N)).
            let all_zero =
                init.string_values.is_none() && !init.values.is_empty() && init.values.iter().all(|&v| v == 0);
            let element_count = init
                .string_values
                .as_ref()
                .map(|s| s.len())
                .unwrap_or(init.values.len());
            let capacity = i64_type.const_int(element_count as u64, false);
            // FAM freestanding push ABI: the push returns the possibly
            // realloc-moved header — thread it through every fill so the
            // global store publishes the post-grow handle.
            let fam_push = self.target.array_push_returns_header();
            let array_rv = if let Some(strings) = &init.string_values {
                let array_new = get_rt("rt_array_new", 1);
                let array_push = get_rt("rt_array_push", 2);
                let mut array = call_i64(array_new, &[capacity], "init_arr")?;
                for string_val in strings {
                    let bytes = string_val.as_bytes();
                    let ptr = make_str_ptr(bytes, &mut str_const_counter)?;
                    let len = i64_type.const_int(bytes.len() as u64, false);
                    let s = call_string_new(ptr, len, "init_arr_str")?;
                    let pushed = call_i64(array_push, &[array, s], "init_arr_push")?;
                    if fam_push {
                        array = pushed;
                    }
                }
                array
            } else if init.element_type == crate::hir::TypeId::U8 {
                let byte_array_new = get_rt("rt_byte_array_new", 1);
                let byte_push = get_rt("rt_typed_bytes_u8_push", 2);
                let mut array = call_i64(byte_array_new, &[capacity], "init_barr")?;
                if all_zero {
                    array = emit_zero_fill_loop(byte_push, array, capacity, "init_barr_zfill", fam_push)?;
                } else {
                    for value in &init.values {
                        let byte = i64_type.const_int((*value & 0xff) as u64, false);
                        let pushed = call_i64(byte_push, &[array, byte], "init_barr_push")?;
                        if fam_push {
                            array = pushed;
                        }
                    }
                }
                array
            } else if init.element_type == crate::hir::TypeId::BOOL {
                let array_new = get_rt("rt_array_new", 1);
                let array_push = get_rt("rt_array_push", 2);
                let value_bool = get_rt("rt_value_bool", 1);
                let mut array = call_i64(array_new, &[capacity], "init_bool_arr")?;
                for value in &init.values {
                    let raw = i64_type.const_int(u64::from(*value != 0), false);
                    let boxed = call_i64(value_bool, &[raw], "init_bool")?;
                    let pushed = call_i64(array_push, &[array, boxed], "init_bool_arr_push")?;
                    if fam_push {
                        array = pushed;
                    }
                }
                array
            } else {
                let array_new = get_rt("rt_array_new", 1);
                let array_push = get_rt("rt_array_push", 2);
                let mut array = call_i64(array_new, &[capacity], "init_iarr")?;
                if all_zero {
                    // Boxed zero is `0 << 3` == 0, so pushing raw 0 is identical.
                    array = emit_zero_fill_loop(array_push, array, capacity, "init_iarr_zfill", fam_push)?;
                } else {
                    let value_int = get_rt("rt_value_int", 1);
                    for value in &init.values {
                        // Box ints via runtime helper so wide (>61-bit signed) values
                        // are heap-boxed instead of truncated by `raw << 3`.
                        let raw = i64_type.const_int(*value as u64, true);
                        let boxed = call_i64(value_int, &[raw], "init_int")?;
                        let pushed = call_i64(array_push, &[array, boxed], "init_iarr_push")?;
                        if fam_push {
                            array = pushed;
                        }
                    }
                }
                array
            };
            store_to_global(global_name, array_rv)?;
        }

        // --- function-closure globals ---
        let mut sorted_functions: Vec<_> = module_ir.global_init_functions.iter().collect();
        sorted_functions.sort_by_key(|(name, _)| (*name).clone());
        if !sorted_functions.is_empty() {
            for (global_name, func_name) in sorted_functions {
                let is_extern = module_ir.extern_fn_names.contains(func_name.as_str());
                let boxed_fn = if is_extern {
                    None
                } else {
                    let boxed_name = crate::codegen::boxed_entry_name(func_name);
                    let sanitized_boxed = crate::codegen::boxed_entry_name(&func_name.replace('.', "_dot_"));
                    m.get_function(&boxed_name).or_else(|| m.get_function(&sanitized_boxed))
                };
                if let Some(boxed_fn) = boxed_fn {
                    let closure_rv = self.build_zero_capture_boxed_closure(boxed_fn, &builder, m)?;
                    let closure_int = self
                        .coerce_value_to_type(closure_rv, Some(i64_type.into()), &builder)?
                        .into_int_value();
                    store_to_global(global_name, closure_int)?;
                } else {
                    let alloc = get_rt("rt_alloc", 1);
                    let callee = m
                        .get_function(func_name)
                        .or_else(|| {
                            let sanitized = func_name.replace('.', "_dot_");
                            m.get_function(&sanitized)
                        })
                        .or_else(|| {
                            // Imported and named only by this initializer: declare
                            // the import with the uniform all-`i64` user-function
                            // signature, its arity from the global's function type.
                            let arity = module_ir
                                .globals
                                .iter()
                                .find(|(name, _, _)| name == global_name)
                                .and_then(|(_, ty, _)| match module_ir.type_registry.get(*ty) {
                                    Some(crate::hir::HirType::Function { params, .. }) => Some(params.len()),
                                    _ => None,
                                })?;
                            let params: Vec<inkwell::types::BasicMetadataTypeEnum> =
                                (0..arity).map(|_| i64_type.into()).collect();
                            let sanitized = func_name.replace('.', "_dot_");
                            Some(m.add_function(
                                &sanitized,
                                i64_type.fn_type(&params, false),
                                Some(inkwell::module::Linkage::External),
                            ))
                        })
                        .ok_or_else(|| {
                            CompileError::Codegen(format!(
                                "function global initializer '{}' references unknown function '{}'",
                                global_name, func_name
                            ))
                        })?;
                    let closure_size = i64_type.const_int(16, false);
                    let closure_pi = call_i64(alloc, &[closure_size], "init_closure")?;
                    let closure_ptr = builder
                        .build_int_to_ptr(closure_pi, ptr_type, "closure_ptr")
                        .map_err(|e| crate::error::factory::llvm_build_failed("closure inttoptr", &e))?;
                    let fn_addr = callee.as_global_value().as_pointer_value();
                    let fn_addr_i = builder
                        .build_ptr_to_int(fn_addr, i64_type, "fn_addr")
                        .map_err(|e| crate::error::factory::llvm_build_failed("fn ptrtoint", &e))?;
                    let direct_marker = i64_type.const_int(0x5344_4952_4543_5446, false);
                    builder
                        .build_store(closure_ptr, fn_addr_i)
                        .map_err(|e| crate::error::factory::llvm_build_failed("closure store fn", &e))?;
                    let marker_slot = unsafe {
                        builder
                            .build_gep(
                                ctx.i8_type(),
                                closure_ptr,
                                &[ctx.i32_type().const_int(8, false)],
                                "marker_slot",
                            )
                            .map_err(|e| crate::error::factory::llvm_build_failed("closure gep", &e))?
                    };
                    builder
                        .build_store(marker_slot, direct_marker)
                        .map_err(|e| crate::error::factory::llvm_build_failed("closure store marker", &e))?;
                    store_to_global(global_name, closure_pi)?;
                }
            }
        }

        // --- struct-literal globals ---
        let mut sorted_structs: Vec<_> = module_ir.global_init_structs.iter().collect();
        sorted_structs.sort_by_key(|(name, _)| (*name).clone());
        if !sorted_structs.is_empty() {
            let mut first_vtable_by_struct: std::collections::HashMap<&str, &str> =
                std::collections::HashMap::new();
            for (_, struct_name, symbol, _, _) in &module_ir.vtable_impls {
                first_vtable_by_struct
                    .entry(struct_name.as_str())
                    .or_insert(symbol.as_str());
            }
            let module_tests_struct_types = self.module_tests_struct_types.get()
                || m.get_function("rt_struct_check_type").is_some();
            let alloc = get_rt("rt_alloc", 1);
            for (global_name, init) in sorted_structs {
                let vtable_symbol = init
                    .struct_name
                    .as_deref()
                    .and_then(|n| first_vtable_by_struct.get(n).copied());
                let header_bytes: u64 = if vtable_symbol.is_some() { 8 } else { 0 };
                let size = ((init.fields.len() * 8) as u64 + header_bytes).max(8);
                let is_val_struct = init.struct_name.as_deref().is_some_and(|n| {
                    crate::codegen::shared::is_value_struct_name(&self.type_value_kinds.borrow(), n)
                });
                let emit_typed = !self.target.is_baremetal() && (is_val_struct || module_tests_struct_types);
                let struct_pi = if let (Some(name), true) = (init.struct_name.as_deref(), emit_typed) {
                    let alloc_typed = get_rt("rt_struct_alloc_typed", 2);
                    let tid = i64_type.const_int(
                        crate::codegen::shared::struct_alloc_flags(Some(name), is_val_struct) as u64,
                        false,
                    );
                    let cs = builder
                        .build_call(
                            alloc_typed,
                            &[i64_type.const_int(size, false).into(), tid.into()],
                            "init_struct_typed",
                        )
                        .map_err(|e| crate::error::factory::llvm_build_failed("init_struct_typed", &e))?;
                    match cs.try_as_basic_value().basic() {
                        Some(v) => self.ptr_result_to_word(v, &builder)?.into_int_value(),
                        None => i64_type.const_int(0, false),
                    }
                } else {
                    call_i64(alloc, &[i64_type.const_int(size, false)], "init_struct")?
                };
                let struct_ptr = builder
                    .build_int_to_ptr(struct_pi, ptr_type, "struct_ptr")
                    .map_err(|e| crate::error::factory::llvm_build_failed("struct inttoptr", &e))?;
                if let Some(symbol) = vtable_symbol {
                    let vtable = m.get_global(symbol).unwrap_or_else(|| {
                        let array_type = ptr_type.array_type(1);
                        let global = m.add_global(array_type, None, symbol);
                        global.set_linkage(inkwell::module::Linkage::External);
                        global
                    });
                    builder
                        .build_store(struct_ptr, vtable.as_pointer_value())
                        .map_err(|e| crate::error::factory::llvm_build_failed("struct store vtable", &e))?;
                }
                for (idx, field) in init.fields.iter().enumerate() {
                    let field_val = match field {
                        crate::hir::HirGlobalFieldInit::Value(v) => i64_type.const_int(*v as u64, true),
                        crate::hir::HirGlobalFieldInit::Str(string_val) => {
                            let bytes = string_val.as_bytes();
                            let ptr = make_str_ptr(bytes, &mut str_const_counter)?;
                            let len = i64_type.const_int(bytes.len() as u64, false);
                            call_string_new(ptr, len, "init_struct_str")?
                        }
                        crate::hir::HirGlobalFieldInit::EmptyArray => {
                            let array_new = get_rt("rt_array_new", 1);
                            call_i64(array_new, &[i64_type.const_int(0, false)], "init_struct_arr")?
                        }
                    };
                    let slot = unsafe {
                        builder
                            .build_gep(
                                ctx.i8_type(),
                                struct_ptr,
                                &[ctx.i32_type().const_int(header_bytes + (idx * 8) as u64, false)],
                                "field_slot",
                            )
                            .map_err(|e| crate::error::factory::llvm_build_failed("struct gep", &e))?
                    };
                    builder
                        .build_store(slot, field_val)
                        .map_err(|e| crate::error::factory::llvm_build_failed("struct store", &e))?;
                }
                let tagged_struct = builder
                    .build_or(struct_pi, i64_type.const_int(1, false), "struct_tagged")
                    .map_err(|e| crate::error::factory::llvm_build_failed("or struct tag", &e))?;
                store_to_global(global_name, tagged_struct)?;
            }
        }

        for dyn_fn in &dynamic_init_fns {
            // Pass empty call name "" — LLVM rejects non-empty names on void-returning calls.
            builder
                .build_call(*dyn_fn, &[], "")
                .map_err(|e| crate::error::factory::llvm_build_failed("call dynamic module init", &e))?;
        }

        builder
            .build_return(None)
            .map_err(|e| crate::error::factory::llvm_build_failed("init return", &e))?;

        Ok(())
    }

    #[cfg(feature = "llvm")]
    fn declare_dot_aliases_for_methods(&self) {
        let m = self.module.borrow();
        let Some(m) = m.as_ref() else {
            return;
        };
        let mut originals: Vec<FunctionValue<'static>> = Vec::new();
        let mut func_opt = m.get_first_function();
        while let Some(f) = func_opt {
            originals.push(f);
            func_opt = f.get_next_function();
        }
        let _ = m;

        let m = self.module.borrow();
        let Some(m) = m.as_ref() else {
            return;
        };
        for f in originals {
            let Ok(name) = f.get_name().to_str() else {
                continue;
            };
            if !name.contains('.') || name.contains("_dot_") {
                continue;
            }
            let alias_name = name.replace('.', "_dot_");
            if m.get_function(&alias_name).is_none() {
                let alias = m.add_function(&alias_name, f.get_type(), None);
                // Cross-module callers can still reference the sanitized `_dot_`
                // spelling, so this alias must remain externally visible.
                alias.set_linkage(inkwell::module::Linkage::External);
            }
        }
    }

    #[cfg(feature = "llvm")]
    fn define_dot_alias_bodies(&self) -> Result<(), CompileError> {
        let m = self.module.borrow();
        let Some(m) = m.as_ref() else {
            return Ok(());
        };
        let mut aliases: Vec<FunctionValue<'static>> = Vec::new();
        let mut func_opt = m.get_first_function();
        while let Some(f) = func_opt {
            if f.count_basic_blocks() == 0 {
                if let Ok(name) = f.get_name().to_str() {
                    if name.contains("_dot_") {
                        aliases.push(f);
                    }
                }
            }
            func_opt = f.get_next_function();
        }
        let _ = m;

        let m = self.module.borrow();
        let Some(m) = m.as_ref() else {
            return Ok(());
        };
        for alias in aliases {
            let alias_name = alias
                .get_name()
                .to_str()
                .map_err(|_| CompileError::semantic("invalid alias function name"))?;
            let target_name = alias_name.replace("_dot_", ".");
            let Some(target) = m.get_function(&target_name) else {
                continue;
            };
            let builder = self.context_ref().create_builder();
            let entry = self.context_ref().append_basic_block(alias, "entry");
            builder.position_at_end(entry);
            let args: Vec<BasicMetadataValueEnum<'static>> = alias.get_param_iter().map(Into::into).collect();
            let call = builder
                .build_call(target, &args, "dot_alias")
                .map_err(|e| crate::error::factory::llvm_build_failed("dot alias call", &e))?;
            if alias.get_type().get_return_type().is_some() {
                let ret = call
                    .try_as_basic_value()
                    .basic()
                    .ok_or_else(|| CompileError::semantic(format!("alias `{alias_name}` missing return value")))?;
                builder
                    .build_return(Some(&ret))
                    .map_err(|e| crate::error::factory::llvm_build_failed("dot alias return", &e))?;
            } else {
                builder
                    .build_return(None)
                    .map_err(|e| crate::error::factory::llvm_build_failed("dot alias return", &e))?;
            }
        }
        Ok(())
    }

    /// Get the LLVM target triple string for this target
    pub fn get_target_triple(&self) -> String {
        use simple_common::target::WasmRuntime;

        let arch_str = match self.target.arch {
            TargetArch::X86_64 => "x86_64",
            TargetArch::Aarch64 => "aarch64",
            TargetArch::X86 => "i686",
            TargetArch::Arm => "armv7",
            TargetArch::Riscv64 => "riscv64",
            TargetArch::Riscv32 => "riscv32",
            TargetArch::Wasm32 => "wasm32",
            TargetArch::Wasm64 => "wasm64",
        };

        // WASM targets use runtime-specific triples
        if matches!(self.target.arch, TargetArch::Wasm32 | TargetArch::Wasm64) {
            let runtime_str = match self.target.wasm_runtime {
                Some(WasmRuntime::Wasi) => "wasi",
                Some(WasmRuntime::Emscripten) => "unknown-emscripten",
                Some(WasmRuntime::Browser) | Some(WasmRuntime::Standalone) | None => "unknown-unknown",
            };
            return format!("{}-{}", arch_str, runtime_str);
        }

        let os_str = match self.target.os {
            TargetOS::Linux => "unknown-linux-gnu",
            TargetOS::MacOS => "apple-darwin",
            TargetOS::Windows => windows_os_suffix(self.target),
            TargetOS::FreeBSD => "unknown-freebsd",
            TargetOS::SimpleOS => "unknown-none-elf",
            TargetOS::Any | TargetOS::None => "unknown-unknown",
        };

        format!("{}-{}", arch_str, os_str)
    }

    /// Get pointer width (32 or 64 bits)
    pub fn pointer_width(&self) -> u32 {
        use simple_common::target::TargetArch;
        match self.target.arch {
            TargetArch::X86 | TargetArch::Arm | TargetArch::Riscv32 | TargetArch::Wasm32 => 32,
            TargetArch::X86_64 | TargetArch::Aarch64 | TargetArch::Riscv64 | TargetArch::Wasm64 => 64,
        }
    }

    /// Get the LLVM integer type used for RuntimeValue on this target.
    ///
    /// - Freestanding / bare-metal 32-bit targets (`x86_32`, `arm32`, `riscv32`
    ///   with `TargetOS::SimpleOS | TargetOS::None`) use `i32` to match their
    ///   32-bit bare-metal C stubs (`typedef int32_t RuntimeValue` / `intptr_t`)
    ///   and pure-Simple kernel value shims.
    /// - Hosted 32-bit targets (`i686` Windows/Linux, `armv7` Linux, `wasm32`)
    ///   and all 64-bit targets link the standard runtime (`typedef uint64_t
    ///   RuntimeValue` in `src/runtime/runtime_value.h` / `RuntimeValue(u64)`)
    ///   and therefore use `i64`.
    #[cfg(feature = "llvm")]
    pub fn runtime_int_type(&self) -> inkwell::types::IntType<'static> {
        use simple_common::target::{TargetArch, TargetOS};
        if matches!(
            (self.target.arch, self.target.os),
            (
                TargetArch::X86 | TargetArch::Arm | TargetArch::Riscv32,
                TargetOS::SimpleOS | TargetOS::None
            )
        ) {
            self.context_ref().i32_type()
        } else {
            self.context_ref().i64_type()
        }
    }

    /// Get or declare `rt_interp_call` with the C runtime prototype
    /// (`src/runtime/runtime.h`): `int64_t rt_interp_call(const uint8_t* name,
    /// uint64_t len, int64_t argc, const uint64_t* argv)`, matching the Rust
    /// runtime's `argv: *const RuntimeValue`. `name` and `argv` are real C
    /// pointers (pointer-width on 32-bit targets). The pre-declare pass in
    /// `compile()` and both InterpCall emitters share this so the declaration
    /// and the call sites cannot disagree.
    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn declare_rt_interp_call(
        &self,
        module: &inkwell::module::Module<'static>,
    ) -> inkwell::values::FunctionValue<'static> {
        module.get_function("rt_interp_call").unwrap_or_else(|| {
            let word = self.runtime_int_type();
            let ptr = self.context_ref().ptr_type(inkwell::AddressSpace::default());
            let fn_type = word.fn_type(&[ptr.into(), word.into(), word.into(), ptr.into()], false);
            module.add_function("rt_interp_call", fn_type, None)
        })
    }

    /// Get or declare `rt_string_data(string: RuntimeValue) -> *const u8`.
    /// The return is a real pointer: declaring it as a 64-bit word makes an
    /// i686 caller read the garbage EDX half of the return.
    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn declare_rt_string_data(
        &self,
        module: &inkwell::module::Module<'static>,
    ) -> inkwell::values::FunctionValue<'static> {
        module.get_function("rt_string_data").unwrap_or_else(|| {
            let ptr = self.context_ref().ptr_type(inkwell::AddressSpace::default());
            let fn_type = ptr.fn_type(&[self.runtime_int_type().into()], false);
            module.add_function("rt_string_data", fn_type, None)
        })
    }

    /// Get or declare `rt_string_new(bytes: *const u8, len: u64) -> RuntimeValue`.
    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn declare_rt_string_new(
        &self,
        module: &inkwell::module::Module<'static>,
    ) -> inkwell::values::FunctionValue<'static> {
        module.get_function("rt_string_new").unwrap_or_else(|| {
            let word = self.runtime_int_type();
            let ptr = self.context_ref().ptr_type(inkwell::AddressSpace::default());
            let fn_type = word.fn_type(&[ptr.into(), word.into()], false);
            module.add_function("rt_string_new", fn_type, None)
        })
    }

    /// Free the boxed text copies made for a call whose callee keeps no
    /// reference to them (`boxed_text_copy_freed_after_call`). Mirrors the
    /// cranelift lane (`instr/calls.rs`): `rt_string_builder_push` copies the
    /// bytes, so each copy has no other holder (todo 878). `rt_string_free`
    /// leaves shared strings (the len <= 1 cache) alone.
    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn free_boxed_text_copies(
        &self,
        module: &inkwell::module::Module<'static>,
        builder: &inkwell::builder::Builder<'static>,
        copies: &[inkwell::values::BasicValueEnum<'static>],
    ) -> Result<(), crate::error::CompileError> {
        if copies.is_empty() {
            return Ok(());
        }
        let word = self.runtime_int_type();
        let free_fn = module
            .get_function("rt_string_free")
            .unwrap_or_else(|| module.add_function("rt_string_free", word.fn_type(&[word.into()], false), None));
        for copy in copies {
            builder
                .build_call(free_fn, &[(*copy).into()], "boxed_text_free")
                .map_err(|e| crate::error::factory::llvm_build_failed("rt_string_free", &e))?;
        }
        Ok(())
    }

    /// Function type for calling a runtime symbol with exactly `args`: return
    /// type from `ret_from`, params from the args' own types. Used when a text
    /// argument expanded to a real `ptr` but the symbol was declared from the
    /// all-word Cranelift spec, so the pointer is not widened to 8 bytes.
    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn call_type_from_args(
        &self,
        ret_from: inkwell::types::FunctionType<'static>,
        args: &[inkwell::values::BasicMetadataValueEnum<'static>],
    ) -> inkwell::types::FunctionType<'static> {
        use inkwell::types::BasicType;
        let params: Vec<inkwell::types::BasicMetadataTypeEnum<'static>> = args
            .iter()
            .map(|a| match inkwell::values::BasicValueEnum::try_from(*a) {
                Ok(v) => v.get_type().into(),
                Err(_) => self.runtime_int_type().into(),
            })
            .collect();
        match ret_from.get_return_type() {
            Some(ret) => ret.fn_type(&params, false),
            None => self.context_ref().void_type().fn_type(&params, false),
        }
    }

    /// True when some `args[i]` is a pointer but the declared param is not.
    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn ptr_arg_needs_typed_call(
        declared: &[inkwell::types::BasicMetadataTypeEnum<'static>],
        args: &[inkwell::values::BasicMetadataValueEnum<'static>],
    ) -> bool {
        args.iter()
            .zip(declared)
            .any(|(a, t)| a.is_pointer_value() && !t.is_pointer_type())
    }

    /// `inttoptr` any word arg sitting in a declared `ptr` param slot (a Simple
    /// extern call to e.g. `rt_string_new` hands the pointer over as a word).
    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn words_to_declared_ptrs(
        &self,
        declared: &[inkwell::types::BasicMetadataTypeEnum<'static>],
        args: &mut [inkwell::values::BasicMetadataValueEnum<'static>],
        builder: &inkwell::builder::Builder<'static>,
    ) -> Result<(), CompileError> {
        for (a, t) in args.iter_mut().zip(declared) {
            if t.is_pointer_type() && a.is_int_value() {
                let p = builder
                    .build_int_to_ptr(a.into_int_value(), t.into_pointer_type(), "word_to_ptr")
                    .map_err(|e| crate::error::factory::llvm_build_failed("word inttoptr", &e))?;
                *a = p.into();
            }
        }
        Ok(())
    }

    /// A runtime `ptr` return stored into a vreg becomes a word.
    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn ptr_result_to_word(
        &self,
        v: inkwell::values::BasicValueEnum<'static>,
        builder: &inkwell::builder::Builder<'static>,
    ) -> Result<inkwell::values::BasicValueEnum<'static>, CompileError> {
        if !v.is_pointer_value() {
            return Ok(v);
        }
        Ok(builder
            .build_ptr_to_int(v.into_pointer_value(), self.runtime_int_type(), "ptr_ret_word")
            .map_err(|e| crate::error::factory::llvm_build_failed("ptr return ptrtoint", &e))?
            .into())
    }

    /// Get or declare `rt_string_new_literal` with the runtime prototype
    /// `rt_string_new_literal(bytes: *const u8, len: u64) -> RuntimeValue`.
    /// `bytes` is a real pointer: passing it as a 64-bit word shifts `len`
    /// on 32-bit targets (i686 printed an empty string).
    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn declare_rt_string_new_literal(
        &self,
        module: &inkwell::module::Module<'static>,
    ) -> inkwell::values::FunctionValue<'static> {
        module.get_function("rt_string_new_literal").unwrap_or_else(|| {
            let word = self.runtime_int_type();
            let ptr = self.context_ref().ptr_type(inkwell::AddressSpace::default());
            let fn_type = word.fn_type(&[ptr.into(), word.into()], false);
            module.add_function("rt_string_new_literal", fn_type, None)
        })
    }

    #[cfg(feature = "llvm")]
    fn target_machine_for_module(
        &self,
        target_triple: &inkwell::targets::TargetTriple,
    ) -> Result<TargetMachine, CompileError> {
        use simple_common::target::{TargetArch, TargetOS};

        let triple = target_triple.as_str().to_string_lossy();
        let target = LlvmTarget::from_triple(target_triple)
            .map_err(|e| crate::error::factory::llvm_target_failed(&triple, &e))?;

        let is_freestanding = matches!(self.target.os, TargetOS::SimpleOS | TargetOS::None);
        let reloc_mode = if triple.contains("wasm") || is_freestanding {
            RelocMode::Static
        } else {
            RelocMode::PIC
        };

        let is_riscv = matches!(self.target.arch, TargetArch::Riscv32 | TargetArch::Riscv64);
        let code_model = if is_freestanding && is_riscv {
            CodeModel::Medium
        } else {
            CodeModel::Default
        };

        let freestanding_riscv32_features = std::env::var("SIMPLE_RISCV32_LLVM_FEATURES").ok();
        let features = match self.target.arch {
            TargetArch::Riscv32 if is_freestanding => freestanding_riscv32_features.as_deref().unwrap_or("+m,+a,+c"),
            TargetArch::Riscv32 => "+m,+a,+c",
            TargetArch::Riscv64 => "+m,+a,+c",
            _ => "",
        };

        let host_cpu_name;
        let cpu_name = if matches!(self.cpu, TargetCpu::Native) {
            host_cpu_name = TargetMachine::get_host_cpu_name().to_string();
            host_cpu_name.as_str()
        } else {
            self.cpu
                .llvm_cpu_name(self.target.arch)
                .unwrap_or(match self.target.arch {
                    TargetArch::X86_64 => default_x86_64_cpu_name(&triple),
                    TargetArch::Aarch64 => "generic",
                    TargetArch::X86 => "i686",
                    TargetArch::Arm => "generic",
                    TargetArch::Riscv64 => "generic-rv64",
                    TargetArch::Riscv32 => "generic-rv32",
                    TargetArch::Wasm32 | TargetArch::Wasm64 => "generic",
                })
        };

        target
            .create_target_machine(
                target_triple,
                cpu_name,
                features,
                self.llvm_optimization_level(),
                reloc_mode,
                code_model,
            )
            .ok_or_else(crate::error::factory::llvm_target_machine_failed)
    }

    /// Create an LLVM module (feature-gated)
    #[cfg(feature = "llvm")]
    pub fn create_module(&self, name: &str) -> Result<(), CompileError> {
        use simple_common::target::{TargetArch, WasmRuntime};

        LlvmTarget::initialize_all(&InitializationConfig::default());

        // Create module with the context
        let module = self.context_ref().create_module(name);

        // Set target triple
        let triple = self.get_target_triple();
        let target_triple = inkwell::targets::TargetTriple::create(&triple);
        module.set_triple(&target_triple);

        let target_machine = self.target_machine_for_module(&target_triple)?;
        module.set_data_layout(&target_machine.get_target_data().get_data_layout());

        // Declare WASI imports for wasm32-wasi / wasm64-wasi targets
        if matches!(self.target.arch, TargetArch::Wasm32 | TargetArch::Wasm64) {
            if matches!(self.target.wasm_runtime, Some(WasmRuntime::Wasi)) {
                #[cfg(feature = "wasm-wasi")]
                crate::codegen::llvm::wasm_imports::declare_wasi_imports(&module)?;
            }
        }

        *self.module.borrow_mut() = Some(module);

        // Create builder
        let builder = self.context_ref().create_builder();
        *self.builder.borrow_mut() = Some(builder);

        Ok(())
    }

    #[cfg(not(feature = "llvm"))]
    pub fn create_module(&self, _name: &str) -> Result<(), CompileError> {
        Err(crate::error::factory::llvm_feature_not_enabled())
    }

    /// Create LLVM function signature (feature-gated)
    #[cfg(feature = "llvm")]
    pub fn create_function_signature(
        &self,
        name: &str,
        param_types: &[TypeId],
        return_type: &TypeId,
    ) -> Result<FunctionValue<'static>, CompileError> {
        let module = self.module.borrow();
        let module = module
            .as_ref()
            .ok_or_else(crate::error::factory::llvm_module_not_created)?;

        // Map parameter types
        let param_llvm: Result<Vec<_>, _> = param_types
            .iter()
            .map(|ty| self.llvm_type(ty).map(|t| t.into()))
            .collect();
        let param_llvm = param_llvm?;

        // Map return type
        let ret_llvm = self.llvm_type(return_type)?;

        // Create function type
        let fn_type = match ret_llvm {
            BasicTypeEnum::IntType(t) => t.fn_type(&param_llvm, false),
            BasicTypeEnum::FloatType(t) => t.fn_type(&param_llvm, false),
            BasicTypeEnum::PointerType(t) => t.fn_type(&param_llvm, false),
            _ => return Err(crate::error::factory::unsupported_return_type()),
        };

        // Check for existing declaration to avoid creating duplicates with suffixed names.
        // When a function was already pre-declared (e.g., by runtime function loop), reuse it.
        if let Some(existing) = module.get_function(name) {
            return Ok(existing);
        }
        Ok(module.add_function(name, fn_type, None))
    }

    #[cfg(not(feature = "llvm"))]
    pub fn create_function_signature(
        &self,
        _name: &str,
        _param_types: &[TypeId],
        _return_type: &TypeId,
    ) -> Result<(), CompileError> {
        Err(crate::error::factory::llvm_feature_not_enabled())
    }

    /// Declare a function with appropriate linkage.
    /// Functions with bodies get WeakAny linkage (like Cranelift's Preemptible) to avoid
    /// duplicate symbol errors in multi-file builds with --no-mangle.
    /// Functions without bodies (extern declarations) get External linkage.
    #[cfg(feature = "llvm")]
    pub fn declare_function_with_linkage(
        &self,
        name: &str,
        param_types: &[TypeId],
        return_type: &TypeId,
        has_body: bool,
    ) -> Result<(), CompileError> {
        let func = self.create_function_signature(name, param_types, return_type)?;
        if has_body {
            // Module-qualified names (containing "__") use External linkage so they
            // override weak stubs.  Bare names use WeakAny to avoid duplicate-symbol
            // errors when the same bare name appears in multiple modules.
            // The linker uses --allow-multiple-definition to handle the rare case of
            // genuinely duplicated mangled names across modules.
            if name.contains("__") || name == "spl_main" {
                func.set_linkage(inkwell::module::Linkage::External);
            } else {
                func.set_linkage(inkwell::module::Linkage::WeakAny);
            }
        } else {
            func.set_linkage(inkwell::module::Linkage::External);
        }
        Ok(())
    }

    #[cfg(not(feature = "llvm"))]
    pub fn declare_function_with_linkage(
        &self,
        _name: &str,
        _param_types: &[TypeId],
        _return_type: &TypeId,
        _has_body: bool,
    ) -> Result<(), CompileError> {
        Err(crate::error::factory::llvm_feature_not_enabled())
    }

    /// Get LLVM IR as string (feature-gated)
    #[cfg(feature = "llvm")]
    pub fn get_ir(&self) -> Result<String, CompileError> {
        let module = self.module.borrow();
        let module = module
            .as_ref()
            .ok_or_else(crate::error::factory::llvm_module_not_created)?;
        Ok(module.print_to_string().to_string())
    }

    /// Persist the current module as LLVM bitcode for offline verification.
    #[cfg(feature = "llvm")]
    pub fn write_bitcode_to_path(&self, path: &std::path::Path) -> Result<(), CompileError> {
        let module = self.module.borrow();
        let module = module
            .as_ref()
            .ok_or_else(crate::error::factory::llvm_module_not_created)?;
        if module.write_bitcode_to_path(path) {
            Ok(())
        } else {
            Err(crate::error::factory::llvm_build_failed(
                "write LLVM bitcode",
                &path.display().to_string(),
            ))
        }
    }

    #[cfg(not(feature = "llvm"))]
    pub fn get_ir(&self) -> Result<String, CompileError> {
        Err(crate::error::factory::llvm_feature_not_enabled())
    }

    #[cfg(not(feature = "llvm"))]
    pub fn write_bitcode_to_path(&self, _path: &std::path::Path) -> Result<(), CompileError> {
        Err(crate::error::factory::llvm_feature_not_enabled())
    }

    /// Verify the module (feature-gated)
    #[cfg(feature = "llvm")]
    pub fn verify(&self) -> Result<(), CompileError> {
        let module = self.module.borrow();
        let module = module
            .as_ref()
            .ok_or_else(crate::error::factory::llvm_module_not_created)?;

        module
            .verify()
            .map_err(|e| crate::error::factory::llvm_verification_failed(&e))?;
        Ok(())
    }

    #[cfg(not(feature = "llvm"))]
    pub fn verify(&self) -> Result<(), CompileError> {
        Err(crate::error::factory::llvm_feature_not_enabled())
    }

    /// Take ownership of the LLVM module (for JIT execution engine creation).
    #[cfg(feature = "llvm")]
    pub fn take_module(&self) -> Option<Module<'static>> {
        self.module.borrow_mut().take()
    }

    /// Emit object code from the module (feature-gated)
    #[cfg(feature = "llvm")]
    pub fn emit_object(&self, _module: &MirModule) -> Result<Vec<u8>, CompileError> {
        self.emit_object_inner()
    }

    #[cfg(feature = "llvm")]
    fn emit_object_inner(&self) -> Result<Vec<u8>, CompileError> {
        // Initialize LLVM targets
        LlvmTarget::initialize_all(&InitializationConfig::default());

        let module = self.module.borrow();
        let module = module
            .as_ref()
            .ok_or_else(crate::error::factory::llvm_module_not_created)?;

        // Get target triple
        let triple = self.get_target_triple();
        let target_triple = inkwell::targets::TargetTriple::create(&triple);

        let target_machine = self.target_machine_for_module(&target_triple)?;
        module.set_data_layout(&target_machine.get_target_data().get_data_layout());

        self.optimize_module_ir(module, &target_machine)?;

        // Emit object file to memory buffer
        let buffer = target_machine
            .write_to_memory_buffer(module, FileType::Object)
            .map_err(|e| crate::error::factory::llvm_emit_failed("object file", &e))?;

        Ok(buffer.as_slice().to_vec())
    }

    #[cfg(not(feature = "llvm"))]
    pub fn emit_object(&self, _module: &MirModule) -> Result<Vec<u8>, CompileError> {
        self.emit_object_inner()
    }

    #[cfg(not(feature = "llvm"))]
    fn emit_object_inner(&self) -> Result<Vec<u8>, CompileError> {
        Err(crate::error::factory::llvm_feature_not_enabled())
    }

    /// M4 (LLVM mem-infra lane) sabotage fixture: builds one function,
    /// `oob_store`, doing a genuine out-of-bounds stack write —
    /// `alloca [4 x i8]`, `getelementptr inbounds` to index 5 (one past the
    /// end), `store i8 42`, load it back, `sext` to i32, return — entirely
    /// in raw LLVM IR the way the LLVM backend itself emits locals
    /// (`LocalAddr`/GEP), independent of any Simple-source-level bounds
    /// check. This is the exact instruction pattern independently verified
    /// against `opt -passes=asan` (see
    /// `doc/05_design/compiler/backend/m4_llvm_mem_infra_design.md` §2 and
    /// the M4 lane report) to produce a real `__asan_report_store1` shadow
    /// check when the function carries `sanitize_address` — used by
    /// `codegen/llvm_test_utils/m4_asan_probe.rs` (an ad-hoc `cargo run
    /// --example`, not a `#[test]`, because `llvm_asan_enabled()`'s
    /// `OnceLock` is cached once per process and a single test binary
    /// running many LLVM tests would race on which one initializes it).
    #[cfg(feature = "llvm")]
    pub fn build_m4_asan_probe_function(&self, name: &str) -> Result<(), CompileError> {
        self.create_module("m4_asan_probe")?;
        let module = self.module.borrow();
        let module = module
            .as_ref()
            .ok_or_else(crate::error::factory::llvm_module_not_created)?;
        let builder = self.builder.borrow();
        let builder = builder
            .as_ref()
            .ok_or_else(crate::error::factory::llvm_module_not_created)?;
        let ctx = self.context_ref();

        let i8t = ctx.i8_type();
        let i32t = ctx.i32_type();
        let i64t = ctx.i64_type();
        let arr_t = i8t.array_type(4);
        let fn_type = i32t.fn_type(&[], false);
        let function = module.add_function(name, fn_type, None);

        // Mirrors `apply_function_optimization_attrs`'s asan-attribute logic
        // exactly, so this fixture exercises the SAME env-gated production
        // code path (`llvm_asan_enabled`), not a reimplementation of it.
        if llvm_asan_enabled() {
            let kind = Attribute::get_named_enum_kind_id("sanitize_address");
            let attr = ctx.create_enum_attribute(kind, 0);
            function.add_attribute(AttributeLoc::Function, attr);
        }

        let entry = ctx.append_basic_block(function, "entry");
        builder.position_at_end(entry);
        let buf = builder
            .build_alloca(arr_t, "buf")
            .map_err(|e| crate::error::factory::llvm_build_failed("alloca", &e))?;
        let idx0 = i64t.const_int(0, false);
        let idx5 = i64t.const_int(5, false); // one past the 4-byte buffer
        let gep = unsafe {
            builder
                .build_in_bounds_gep(arr_t, buf, &[idx0, idx5], "p")
                .map_err(|e| crate::error::factory::llvm_build_failed("gep", &e))?
        };
        let val = i8t.const_int(42, false);
        builder
            .build_store(gep, val)
            .map_err(|e| crate::error::factory::llvm_build_failed("store", &e))?;
        let loaded = builder
            .build_load(i8t, gep, "v")
            .map_err(|e| crate::error::factory::llvm_build_failed("load", &e))?;
        let ext = builder
            .build_int_s_extend(loaded.into_int_value(), i32t, "ext")
            .map_err(|e| crate::error::factory::llvm_build_failed("sext", &e))?;
        builder
            .build_return(Some(&ext))
            .map_err(|e| crate::error::factory::llvm_build_failed("return", &e))?;

        Ok(())
    }

    /// M4 (LLVM mem-infra lane) memprof fixture: builds one function,
    /// `heap_touch`, that `malloc`s a 4-byte block, writes through the
    /// returned pointer, reads it back, and `free`s it — a genuine heap
    /// allocation/access pattern (not a bug fixture like
    /// `build_m4_asan_probe_function`'s OOB write; MemProfiler is a
    /// *profiler*, not a bug detector, so there is nothing to "catch"). The
    /// call-then-store-then-load-then-free sequence through the malloc'd
    /// pointer is exactly the shape independently verified (via
    /// `opt -passes="function(memprof),module(memprof-module)"` on
    /// hand-written IR of this same shape, see
    /// `doc/05_design/compiler/backend/m4_llvm_mem_infra_design.md` §3) to
    /// produce real inline shadow-memory access-count instrumentation
    /// around the load/store through the returned pointer, plus the
    /// module-level `memprof.module_ctor`/`__memprof_init` — used by
    /// `codegen/llvm_test_utils/m4_memprof_probe.rs` (an ad-hoc `cargo run
    /// --example`, not a `#[test]`, for the same `OnceLock`-process-global
    /// reason `m4_asan_probe.rs` documents).
    #[cfg(feature = "llvm")]
    pub fn build_m4_memprof_probe_function(&self, name: &str) -> Result<(), CompileError> {
        self.create_module("m4_memprof_probe")?;
        let module = self.module.borrow();
        let module = module
            .as_ref()
            .ok_or_else(crate::error::factory::llvm_module_not_created)?;
        let builder = self.builder.borrow();
        let builder = builder
            .as_ref()
            .ok_or_else(crate::error::factory::llvm_module_not_created)?;
        let ctx = self.context_ref();

        let i32t = ctx.i32_type();
        let i64t = ctx.i64_type();
        let void_t = ctx.void_type();
        let ptr_t = ctx.ptr_type(inkwell::AddressSpace::default());

        // declare ptr @malloc(i64) / declare void @free(ptr) — external
        // declarations only, no body, mirroring how the real backend
        // resolves runtime/libc calls it doesn't define itself.
        let malloc_fn = module.add_function("malloc", ptr_t.fn_type(&[i64t.into()], false), None);
        let free_fn = module.add_function("free", void_t.fn_type(&[ptr_t.into()], false), None);

        let fn_type = i32t.fn_type(&[], false);
        let function = module.add_function(name, fn_type, None);

        let entry = ctx.append_basic_block(function, "entry");
        builder.position_at_end(entry);
        let size = i64t.const_int(4, false);
        let call = builder
            .build_call(malloc_fn, &[size.into()], "p")
            .map_err(|e| crate::error::factory::llvm_build_failed("call malloc", &e))?;
        let ptr = call
            .try_as_basic_value()
            .basic()
            .ok_or_else(|| crate::error::factory::llvm_build_failed("call malloc", "no return value"))?
            .into_pointer_value();
        let val = i32t.const_int(42, false);
        builder
            .build_store(ptr, val)
            .map_err(|e| crate::error::factory::llvm_build_failed("store", &e))?;
        let loaded = builder
            .build_load(i32t, ptr, "v")
            .map_err(|e| crate::error::factory::llvm_build_failed("load", &e))?;
        builder
            .build_call(free_fn, &[ptr.into()], "")
            .map_err(|e| crate::error::factory::llvm_build_failed("call free", &e))?;
        builder
            .build_return(Some(&loaded))
            .map_err(|e| crate::error::factory::llvm_build_failed("return", &e))?;

        Ok(())
    }
}

#[cfg(all(test, feature = "llvm"))]
mod tests {
    use super::LlvmBackend;
    use crate::codegen::backend_trait::NativeBackend;
    use crate::hir::TypeId;
    use crate::mir::{MirFunction, MirInst, MirModule, Terminator, VReg};
    use simple_common::target::{Target, TargetArch, TargetOS};
    use simple_parser::ast::Visibility;
    use std::collections::HashMap;
    use std::sync::Arc;

    #[test]
    fn create_module_emits_target_triple_and_datalayout() {
        let backend = LlvmBackend::new(Target::new(TargetArch::X86_64, TargetOS::Linux)).unwrap();

        backend.create_module("layout_test").unwrap();
        let ir = backend.get_ir().unwrap();

        assert!(ir.contains("target triple"));
        assert!(ir.contains("x86_64"));
        assert!(ir.contains("target datalayout"));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn llvm_aot_function_sections_allow_strict_dead_reference_gc() {
        use crate::mir::CallTarget;
        use object::{Object, ObjectSection};

        let mut live = MirFunction::new("live".to_string(), TypeId::I64, Visibility::Public);
        live.blocks[0].instructions.push(MirInst::ConstInt {
            dest: VReg(0),
            value: 7,
        });
        live.blocks[0].terminator = Terminator::Return(Some(VReg(0)));

        let mut dead = MirFunction::new("dead".to_string(), TypeId::I64, Visibility::Public);
        dead.blocks[0].instructions.push(MirInst::Call {
            dest: Some(VReg(0)),
            target: CallTarget::Pure("missing_dead_symbol".to_string()),
            args: vec![],
        });
        dead.blocks[0].terminator = Terminator::Return(Some(VReg(0)));

        let mut mir = MirModule::new();
        mir.functions = vec![live, dead];
        let mut backend = LlvmBackend::new(Target::new(TargetArch::host(), TargetOS::Linux)).unwrap();
        let object_bytes = backend.compile(&mir).unwrap();

        let object = object::File::parse(object_bytes.as_slice()).unwrap();
        let function_sections = object
            .sections()
            .filter_map(|section| section.name().ok())
            .filter(|name| name.starts_with(".text.simple."))
            .collect::<Vec<_>>();
        assert!(
            function_sections.len() >= 2,
            "expected distinct LLVM function sections, got {function_sections:?}"
        );

        let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
        if std::process::Command::new(&cc).arg("--version").output().is_err() {
            return;
        }
        let temp = tempfile::tempdir().unwrap();
        let llvm_object = temp.path().join("functions.o");
        std::fs::write(&llvm_object, object_bytes).unwrap();

        for (entry, should_link) in [("live", true), ("dead", false)] {
            let main_source = temp.path().join(format!("main_{entry}.c"));
            let output = temp.path().join(format!("probe_{entry}"));
            std::fs::write(
                &main_source,
                format!("extern long {entry}(void); int main(void) {{ return (int){entry}(); }}\n"),
            )
            .unwrap();
            let link = std::process::Command::new(&cc)
                .arg(&main_source)
                .arg(&llvm_object)
                .arg("-Wl,--gc-sections")
                .arg("-o")
                .arg(&output)
                .output()
                .unwrap();
            assert_eq!(
                link.status.success(),
                should_link,
                "{entry} link status mismatch: {}",
                String::from_utf8_lossy(&link.stderr)
            );
        }
    }

    /// float_slot_assign_width_mismatch_2026-12-22: HIR records an f32 global's
    /// initializer as f32 bits; this backend reads the slot as f64 bits.
    #[test]
    fn f32_global_initializer_is_stored_as_its_f64_word() {
        let mut backend = LlvmBackend::new(Target::new(TargetArch::X86_64, TargetOS::Linux)).unwrap();
        backend.create_module("f32_global").unwrap();
        let mut mir = MirModule::new();
        for (name, ty, bits) in [("G", TypeId::F32, 1.5f32.to_bits() as i64), ("D", TypeId::F64, 2.5f64.to_bits() as i64)] {
            mir.globals.push((name.to_string(), ty, true));
            mir.local_globals.insert(name.to_string());
            mir.global_init_values.insert(name.to_string(), bits);
        }
        backend.declare_globals(&mir);
        let ir = backend.get_ir().unwrap();
        for (name, value) in [("G", 1.5f64), ("D", 2.5f64)] {
            let want = format!("@{name} = global i64 {}", value.to_bits() as i64);
            assert!(ir.contains(&want), "missing `{want}` in {ir}");
        }
    }

    #[test]
    fn global_load_declares_only_exact_known_imported_functions() {
        let mut backend = LlvmBackend::new(Target::new(TargetArch::X86_64, TargetOS::Linux)).unwrap();
        backend.create_module("function_values").unwrap();
        backend.set_fn_arities(Arc::new(HashMap::from([
            ("backend__backend__common__ascii_utils__char_to_ascii".to_string(), 1),
            ("nogc_sync_mut__io__cuda_sffi__cuda_available".to_string(), 0),
        ])));

        let mut caller = MirFunction::new("main".to_string(), TypeId::I64, Visibility::Public);
        caller.blocks[0].instructions.push(MirInst::GlobalLoad {
            dest: VReg(0),
            global_name: "backend__backend__common__ascii_utils__char_to_ascii".to_string(),
            ty: TypeId::I64,
        });
        caller.blocks[0].instructions.push(MirInst::GlobalLoad {
            dest: VReg(1),
            global_name: "nogc_sync_mut__io__cuda_sffi__cuda_available".to_string(),
            ty: TypeId::I64,
        });
        caller.blocks[0].terminator = Terminator::Return(Some(VReg(0)));

        let mut unresolved = MirFunction::new("unresolved".to_string(), TypeId::I64, Visibility::Private);
        unresolved.blocks[0].instructions.push(MirInst::GlobalLoad {
            dest: VReg(0),
            global_name: "self".to_string(),
            ty: TypeId::I64,
        });
        unresolved.blocks[0].terminator = Terminator::Return(Some(VReg(0)));

        let mut mir = MirModule::new();
        mir.functions = vec![caller.clone(), unresolved];
        backend.declare_globals(&mir);
        backend.compile_function(&caller).unwrap();

        let ir = backend.get_ir().unwrap();
        assert!(
            ir.contains("declare i64 @backend__backend__common__ascii_utils__char_to_ascii(i64)"),
            "{ir}"
        );
        assert!(
            ir.contains("declare i64 @nogc_sync_mut__io__cuda_sffi__cuda_available()"),
            "{ir}"
        );
        assert!(!ir.contains("@self"), "{ir}");
        backend.verify().unwrap();
    }
}

impl NativeBackend for LlvmBackend {
    fn target(&self) -> &Target {
        &self.target
    }

    fn compile(&mut self, module: &MirModule) -> Result<Vec<u8>, CompileError> {
        let module_name = module.name.as_deref().unwrap_or("module");
        self.create_module(module_name)?;

        // Outline lambda/generator/future body blocks into standalone
        // top-level MIR functions BEFORE anything else touches
        // `module.functions`. Without this, a MIR function that assigns a
        // lambda to a local (`val f: fn(i64) -> i64 = \x: x * 2`) keeps the
        // lambda's body as an extra, disconnected basic block INSIDE its
        // parent function (confirmed via `SIMPLE_DUMP_IR`: the dumped IR
        // showed `bb1: ; No predecessors!` still inside `@spl_main`, and no
        // `@main_outlined_1` function anywhere in the module) instead of
        // becoming its own callable function. `compile_closure_create`
        // (functions/objects.rs) then does `module.get_function(func_name)`
        // for that never-emitted outlined name, finds nothing, and silently
        // falls back to `i8_ptr_type.const_null()` as the closure's function
        // pointer. Every later indirect call through that closure value then
        // loads and calls a NULL function pointer — measured exit 133
        // (SIGTRAP) for a plain local closure and exit 139 (SIGSEGV) for one
        // read back out of a class field, both fixed by this outlining pass
        // (see doc/08_tracking/bug/native_closure_value_indirect_call_segv_2026-09-07.md).
        // `codegen::common_backend::compile_all_functions` (the Cranelift/JIT
        // path) already calls `expand_with_outlined` for exactly this reason;
        // the LLVM/native backend never did, so a call through a closure
        // VALUE (as opposed to calling a function by its bare name, which
        // never goes through ClosureCreate/IndirectCall) always crashed.
        let outlined_functions = crate::codegen::shared::expand_with_outlined(module);
        let mut owned_module = module.clone();
        owned_module.functions = outlined_functions;
        let module: &MirModule = &owned_module;

        // Pre-declare runtime functions with correct signatures.
        // This prevents compile_call from creating wrong declarations when
        // MIR calls a runtime function with a different number of arguments
        // (e.g., rt_array_new called with 0 args in MIR vs 1 arg actual).
        //
        // Skip functions that the LLVM backend declares manually with ptr types
        // (Cranelift uses i64 for everything, but LLVM distinguishes ptr from i64).
        let referenced_function_names = crate::codegen::common_backend::referenced_call_names(&module.functions);
        #[cfg(feature = "llvm")]
        {
            let m = self.module.borrow();
            if let Some(m) = m.as_ref() {
                let rv_type = self.runtime_int_type();
                let defined_function_names: std::collections::HashSet<&str> = module
                    .functions
                    .iter()
                    .filter(|func| !func.blocks.is_empty())
                    .map(|func| func.name.as_str())
                    .collect();

                for spec in crate::codegen::runtime_sffi::RUNTIME_FUNCS {
                    if !referenced_function_names.contains(spec.name)
                        && !crate::codegen::common_backend::runtime_symbol_is_codegen_root(spec.name)
                    {
                        continue;
                    }
                    if defined_function_names.contains(spec.name) {
                        continue;
                    }
                    // Skip if already declared
                    if m.get_function(spec.name).is_some() {
                        continue;
                    }

                    if spec.name == "rt_interp_call" {
                        // Not an all-word signature: `name` is a real pointer.
                        self.declare_rt_interp_call(m)
                            .set_linkage(inkwell::module::Linkage::External);
                        continue;
                    }

                    if spec.name == "rt_string_new_literal" {
                        // `bytes` is a real pointer, not a RuntimeValue word.
                        self.declare_rt_string_new_literal(m)
                            .set_linkage(inkwell::module::Linkage::External);
                        continue;
                    }
                    if spec.name == "rt_string_data" {
                        self.declare_rt_string_data(m)
                            .set_linkage(inkwell::module::Linkage::External);
                        continue;
                    }
                    if spec.name == "rt_string_new" {
                        self.declare_rt_string_new(m)
                            .set_linkage(inkwell::module::Linkage::External);
                        continue;
                    }

                    if spec.name == "text_dot_from_char_code" {
                        let fn_type = rv_type.fn_type(&[self.context_ref().i64_type().into()], false);
                        let f = m.add_function(spec.name, fn_type, None);
                        f.set_linkage(inkwell::module::Linkage::External);
                        continue;
                    }

                    // Only pre-declare functions with ALL i64 params and i64 return.
                    // (The Cranelift spec uses I64 universally; on 32-bit targets we
                    // map these to the RuntimeValue width via rv_type.)
                    // Functions with i8/i32/f64 params would cause type mismatches
                    // when compile_call passes rv_type args. Those functions will be
                    // declared on-demand by compile_call with matching arg types,
                    // and the indirect call path handles arity mismatches.
                    let all_i64_params = spec.params.iter().all(|ty| *ty == cranelift_codegen::ir::types::I64);
                    let i64_return = spec.returns.len() == 1 && spec.returns[0] == cranelift_codegen::ir::types::I64;
                    let void_return = spec.returns.is_empty();

                    // Only pre-declare functions with ALL i64 params and i64 return.
                    // Skip void-return functions — they may clash with user-defined
                    // functions that return values (e.g. debug_stubs.spl redefines
                    // rt_fault_* to return bool). The arity-mismatch path in
                    // compile_call handles void functions fine.
                    if !all_i64_params || !i64_return {
                        continue;
                    }

                    let params: Vec<inkwell::types::BasicMetadataTypeEnum> =
                        spec.params.iter().map(|_| rv_type.into()).collect();

                    let fn_type = rv_type.fn_type(&params, false);
                    let f = m.add_function(spec.name, fn_type, None);
                    f.set_linkage(inkwell::module::Linkage::External);
                }
            }
        }

        #[cfg(feature = "llvm")]
        self.declare_system_abi_externs(module)?;
        *self.type_value_kinds.borrow_mut() = module.type_value_kinds.clone();
        *self.type_registry.borrow_mut() = module.type_registry.clone();
        self.module_tests_struct_types.set(
            referenced_function_names.contains("rt_struct_check_type")
                || referenced_function_names.contains("rt_struct_type_id"),
        );
        #[cfg(feature = "llvm")]
        self.declare_globals(module);
        #[cfg(feature = "llvm")]
        self.declare_raw_data_items(module);

        // First pass: forward-declare all function signatures
        // This is necessary so that functions can call each other regardless of compilation order
        *self.function_return_types.borrow_mut() = std::mem::take(&mut self.imported_return_types);
        self.bodied_functions.borrow_mut().clear();
        for func in &module.functions {
            let has_body = !func.blocks.is_empty();
            if !has_body && !referenced_function_names.contains(func.name.as_str()) {
                continue;
            }
            let declared_slots = func.params.len() + func.locals.len();
            let mut max_local_index = None;
            for block in &func.blocks {
                for inst in &block.instructions {
                    if let crate::mir::MirInst::LocalAddr { local_index, .. } = inst {
                        max_local_index =
                            Some(max_local_index.map_or(*local_index, |cur: usize| cur.max(*local_index)));
                    }
                }
            }
            let implicit_slots = match max_local_index {
                Some(max_idx) if max_idx + 1 > declared_slots => (max_idx + 1) - declared_slots,
                _ => 0,
            };
            let mut param_types = vec![crate::hir::TypeId::I64; implicit_slots];
            param_types.extend(func.params.iter().map(|p| p.ty));
            // A body already owns its mangled name. Only declarations resolve
            // through project imports; rebinding a body creates duplicate owners.
            let resolved_name = if has_body {
                func.name.as_str()
            } else {
                self.use_map
                    .get(&func.name)
                    .or_else(|| self.import_map.get(&func.name))
                    .map(|s| s.as_str())
                    .unwrap_or(&func.name)
            };
            self.function_return_types
                .borrow_mut()
                .insert(resolved_name.to_string(), func.return_type);
            self.function_return_types
                .borrow_mut()
                .insert(func.name.clone(), func.return_type);
            if has_body {
                self.bodied_functions.borrow_mut().insert(resolved_name.to_string());
            }
            self.declare_function_with_linkage(resolved_name, &param_types, &func.return_type, has_body)?;
            #[cfg(feature = "llvm")]
            if has_body {
                let module_ref = self.module.borrow();
                if let Some(m) = module_ref.as_ref() {
                    if let Some(llvm_func) = m.get_function(resolved_name) {
                        self.apply_function_optimization_attrs(llvm_func, &func.attributes);
                    }
                }
            }
        }
        #[cfg(feature = "llvm")]
        self.declare_dot_aliases_for_methods();
        #[cfg(feature = "llvm")]
        self.emit_vtables(module);
        #[cfg(feature = "llvm")]
        self.emit_boxed_closure_entries(module)?;

        // Second pass: compile all function bodies
        for func in &module.functions {
            self.compile_function(func)?;
        }
        #[cfg(feature = "llvm")]
        self.define_dot_alias_bodies()?;

        // Emit the per-module init function for heap-typed module globals
        // (strings/arrays/structs/closures). The linker aggregates all
        // `__module_init_*` into `__simple_call_module_inits`, run before entry.
        #[cfg(feature = "llvm")]
        self.generate_module_init(module)?;
        // Drop the cloned MirModule before LLVM IR verification, optimization,
        // and object emission so the MIR structures do not stay live alongside
        // LLVM's optimization passes.
        drop(owned_module);

        // Fix linkage after compilation:
        // 1. Declarations (no body) must have External linkage, not WeakAny.
        // 2. spl_main (entry point) must have Global linkage to beat the weak stub.
        #[cfg(feature = "llvm")]
        {
            let m = self.module.borrow();
            if let Some(m) = m.as_ref() {
                let emit_elf_function_sections = matches!(
                    self.target.os,
                    TargetOS::Linux | TargetOS::FreeBSD | TargetOS::SimpleOS | TargetOS::None
                );
                let mut body_section_index = 0usize;
                let mut func_opt = m.get_first_function();
                while let Some(f) = func_opt {
                    if f.count_basic_blocks() == 0 {
                        // No body — must be External
                        f.set_linkage(inkwell::module::Linkage::External);
                    } else {
                        // ELF section GC works at section granularity. Keep every
                        // body in its own section so an unreachable generic/helper
                        // body cannot retain its unresolved imports at final link.
                        // A `@section("...")` body already owns its section
                        // (design A.2); the per-body GC section must not
                        // overwrite it — that is exactly how `.text.boot`
                        // was measured missing (survey §0 Q1 finding 5).
                        if emit_elf_function_sections && f.get_section().is_none() {
                            f.set_section(Some(&format!(".text.simple.{body_section_index}")));
                            body_section_index += 1;
                        }
                        if f.get_name().to_str() == Ok("spl_main") {
                            // Entry point must be a strong (Global) symbol so the linker
                            // prefers it over the weak spl_main in the C main stub.
                            f.set_linkage(inkwell::module::Linkage::External);
                        }
                    }
                    func_opt = f.get_next_function();
                }
            }
        }

        self.verify()?;
        self.emit_object_inner()
    }

    fn name(&self) -> &'static str {
        "llvm"
    }

    fn supports_target(target: &Target) -> bool {
        // LLVM supports all targets including WASM
        use simple_common::target::TargetArch;
        matches!(
            target.arch,
            TargetArch::X86_64
                | TargetArch::Aarch64
                | TargetArch::X86
                | TargetArch::Arm
                | TargetArch::Riscv64
                | TargetArch::Riscv32
                | TargetArch::Wasm32
                | TargetArch::Wasm64
        )
    }
}

#[cfg(test)]
mod default_x86_64_cpu_tests {
    use super::default_x86_64_cpu_name;

    // Serialised because these mutate a process-global env var.
    fn with_forced<T>(value: Option<&str>, f: impl FnOnce() -> T) -> T {
        let key = "SIMPLE_X86_64_DEFAULT_CPU";
        let prev = std::env::var(key).ok();
        match value {
            Some(v) => std::env::set_var(key, v),
            None => std::env::remove_var(key),
        }
        let out = f();
        match prev {
            Some(p) => std::env::set_var(key, p),
            None => std::env::remove_var(key),
        }
        out
    }

    #[test]
    fn cross_compiled_output_is_never_widened_from_the_host() {
        // The builder's CPUID says nothing about the machine the artifact will
        // run on. Widening here produces a binary that faults on its target.
        with_forced(None, || {
            assert_eq!(default_x86_64_cpu_name("aarch64-unknown-linux-gnu"), "x86-64");
            assert_eq!(default_x86_64_cpu_name("riscv64-unknown-elf"), "x86-64");
            assert_eq!(default_x86_64_cpu_name("wasm32-unknown-unknown"), "x86-64");
        });
    }

    #[test]
    fn the_env_override_wins_over_host_detection() {
        // Reproducible builds must not vary with whoever ran the compiler.
        with_forced(Some("x86-64-v3"), || {
            assert_eq!(default_x86_64_cpu_name("x86_64-unknown-linux-gnu"), "x86-64-v3");
        });
        with_forced(Some("x86-64"), || {
            assert_eq!(default_x86_64_cpu_name("x86_64-unknown-linux-gnu"), "x86-64");
        });
        with_forced(Some("x86-64-v4"), || {
            assert_eq!(default_x86_64_cpu_name("aarch64-unknown-linux-gnu"), "x86-64-v4");
        });
    }

    #[test]
    fn an_unrecognised_override_falls_back_to_the_baseline() {
        with_forced(Some("znver9-turbo"), || {
            assert_eq!(default_x86_64_cpu_name("x86_64-unknown-linux-gnu"), "x86-64");
        });
    }
}

#[cfg(test)]
mod windows_triple_env_tests {
    use super::windows_os_suffix;
    use simple_common::target::Target;

    #[test]
    fn gnu_windows_target_emits_gnu_triple() {
        let gnu = Target::parse("x86_64-pc-windows-gnu").unwrap();
        assert_eq!(windows_os_suffix(gnu), "pc-windows-gnu");
    }

    #[test]
    fn msvc_windows_target_keeps_msvc_triple() {
        let msvc = Target::parse("x86_64-pc-windows-msvc").unwrap();
        assert_eq!(windows_os_suffix(msvc), "pc-windows-msvc");
    }
}

#[cfg(all(test, feature = "llvm"))]
mod module_init_layout_tests {
    use super::LlvmBackend;
    use crate::codegen::backend_trait::NativeBackend;
    use crate::hir::{HirGlobalFieldInit, HirGlobalStructInit, TypeId as T};
    use crate::mir::{MirFunction, MirInst, MirModule, Terminator, VReg};
    use simple_common::target::{Target, TargetArch, TargetOS};
    use simple_parser::ast::Visibility;

    #[test]
    fn rv32_module_init_closure_and_struct_slots_use_8_byte_stride() {
        let mut backend = LlvmBackend::new(Target::new(TargetArch::Riscv32, TargetOS::SimpleOS)).unwrap();
        let mut mir = MirModule::new();
        mir.name = Some("rv32_modinit".to_string());

        let mut target_fn = MirFunction::new("my_fn".to_string(), T::I64, Visibility::Public);
        target_fn.blocks[0].instructions.push(MirInst::ConstInt { dest: VReg(0), value: 7 });
        target_fn.blocks[0].terminator = Terminator::Return(Some(VReg(0)));
        mir.functions.push(target_fn);

        mir.globals.push(("G_FN".to_string(), T::ANY, false));
        mir.globals.push(("G_EXT".to_string(), T::ANY, false));
        mir.globals.push(("G_STRUCT".to_string(), T::ANY, false));
        mir.local_globals.insert("G_FN".to_string());
        mir.local_globals.insert("G_EXT".to_string());
        mir.local_globals.insert("G_STRUCT".to_string());
        mir.extern_fn_names.insert("ext_fn".to_string());
        let mut ext_fn = MirFunction::new("ext_fn".to_string(), T::I64, Visibility::Public);
        ext_fn.blocks.clear();
        mir.functions.push(ext_fn);
        mir.global_init_functions.insert("G_FN".to_string(), "my_fn".to_string());
        mir.global_init_functions.insert("G_EXT".to_string(), "ext_fn".to_string());
        mir.global_init_structs.insert(
            "G_STRUCT".to_string(),
            HirGlobalStructInit {
                struct_name: None,
                fields: vec![
                    HirGlobalFieldInit::Value(11),
                    HirGlobalFieldInit::Value(22),
                    HirGlobalFieldInit::Value(33),
                ],
            },
        );

        backend.compile(&mir).unwrap();
        let ir = backend.get_ir().unwrap();
        assert!(
            ir.contains("@rt_closure_new(") && ir.contains("@\"my_fn$boxed\""),
            "user function global initializer must register a RuntimeClosure over $boxed:\n{ir}"
        );
        assert!(
            ir.contains("%marker_slot = getelementptr i8, ptr %closure_ptr, i32 8"),
            "extern direct closure marker slot must be at byte offset 8 on freestanding 32-bit:\n{ir}"
        );
        assert!(
            ir.contains("store i32 11, ptr %struct_ptr")
                && ir.contains("getelementptr i8, ptr %struct_ptr, i32 8")
                && ir.contains("getelementptr i8, ptr %struct_ptr, i32 16"),
            "struct initializer slots must use 8-byte stride on freestanding 32-bit:\n{ir}"
        );
        assert!(!ir.contains("getelementptr i32"), "must not use 4-byte i32 GEP stride:\n{ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn runtime_value_width_distinguishes_hosted_and_freestanding_32bit_targets() {
        for triple in ["i686-pc-windows-gnu", "i686-unknown-linux-gnu", "wasm32-unknown-unknown"] {
            let target = Target::parse(triple).unwrap();
            let backend = LlvmBackend::new(target).unwrap();
            assert_eq!(backend.pointer_width(), 32, "{triple}");
            assert_eq!(backend.runtime_int_type().get_bit_width(), 64, "{triple}");
        }
        for arch in [TargetArch::Riscv32, TargetArch::Arm, TargetArch::X86] {
            for os in [TargetOS::SimpleOS, TargetOS::None] {
                let target = Target::new(arch, os);
                let backend = LlvmBackend::new(target).unwrap();
                assert_eq!(backend.pointer_width(), 32, "{arch}-{os}");
                assert_eq!(backend.runtime_int_type().get_bit_width(), 32, "{arch}-{os}");
            }
        }
        for arch in [TargetArch::Riscv64, TargetArch::Aarch64, TargetArch::X86_64] {
            let target = Target::new(arch, TargetOS::SimpleOS);
            let backend = LlvmBackend::new(target).unwrap();
            assert_eq!(backend.runtime_int_type().get_bit_width(), 64, "{arch}-simpleos");
        }
    }

    #[test]
    fn llvm_module_init_calls_defined_dynamic_init_with_and_without_static_inits() {
        use crate::mir::CallTarget;

        let make_side_effect_dyn_init = |mir: &mut MirModule, name: &str| {
            mir.extern_fn_names.insert("ext_dyn_hook".to_string());
            let mut hook = MirFunction::new("ext_dyn_hook".to_string(), T::I64, Visibility::Public);
            hook.blocks.clear();
            mir.functions.push(hook);
            let mut dyn_fn = MirFunction::new(name.to_string(), T::VOID, Visibility::Public);
            dyn_fn.blocks[0].instructions.push(MirInst::Call {
                dest: Some(VReg(0)),
                target: CallTarget::Pure("ext_dyn_hook".to_string()),
                args: vec![],
            });
            dyn_fn.blocks[0].terminator = Terminator::Return(None);
            mir.functions.push(dyn_fn);
        };

        let owner_init_body = |ir: &str, owner: &str| -> String {
            let header = format!("define void @{owner}()");
            let start = ir.find(&header).unwrap_or_else(|| panic!("missing {header}:\n{ir}"));
            let rest = &ir[start..];
            let end = rest.find("\n}\n").map(|i| i + 3).unwrap_or(rest.len());
            rest[..end].to_string()
        };

        // Case 1: static string init + defined `__module_init_mod_a_dynamic` (the
        // exact pattern left uncalled when linker skips `*_dynamic` under an owner).
        let mut backend = LlvmBackend::new(Target::parse("x86_64-pc-windows-msvc").unwrap()).unwrap();
        backend.module_prefix = Some("mod_a".to_string());
        let mut mir = MirModule::new();
        mir.name = Some("mod_a".to_string());
        mir.globals.push(("G_STR".to_string(), T::ANY, false));
        mir.local_globals.insert("G_STR".to_string());
        mir.global_init_strings.insert("G_STR".to_string(), "hello".to_string());
        make_side_effect_dyn_init(&mut mir, "__module_init_mod_a_dynamic");
        backend.compile(&mir).unwrap();
        let ir = backend.get_ir().unwrap();
        let body = owner_init_body(&ir, "__module_init_mod_a");
        assert!(
            body.contains("@__module_init_mod_a_dynamic()") || body.contains("@ext_dyn_hook()"),
            "owner init must invoke __module_init_mod_a_dynamic (directly or inlined):\n{body}"
        );
        backend.verify().unwrap();

        // Case 2: only `__module_init_mod_b_dynamic` (no static global inits).
        let mut backend2 = LlvmBackend::new(Target::parse("x86_64-pc-windows-msvc").unwrap()).unwrap();
        backend2.module_prefix = Some("mod_b".to_string());
        let mut mir2 = MirModule::new();
        mir2.name = Some("mod_b".to_string());
        make_side_effect_dyn_init(&mut mir2, "__module_init_mod_b_dynamic");
        backend2.compile(&mir2).unwrap();
        let ir2 = backend2.get_ir().unwrap();
        let body2 = owner_init_body(&ir2, "__module_init_mod_b");
        assert!(
            body2.contains("@__module_init_mod_b_dynamic()") || body2.contains("@ext_dyn_hook()"),
            "owner init must invoke __module_init_mod_b_dynamic (directly or inlined):\n{body2}"
        );
        backend2.verify().unwrap();
    }

    #[test]
    fn llvm_module_init_handles_dynamic_suffix_prefix_and_skips_extern_decl() {
        use crate::mir::CallTarget;

        let owner_init_body = |ir: &str, owner: &str| -> String {
            let header = format!("define void @{owner}()");
            let start = ir.find(&header).unwrap_or_else(|| panic!("missing {header}:\n{ir}"));
            let rest = &ir[start..];
            let end = rest.find("\n}\n").map(|i| i + 3).unwrap_or(rest.len());
            rest[..end].to_string()
        };

        // Case 1: module_prefix itself ends with `_dynamic`. Owner init must call
        // `__module_init_doc_coverage_dynamic_dynamic` and MUST NOT call itself.
        let mut backend = LlvmBackend::new(Target::parse("x86_64-pc-windows-msvc").unwrap()).unwrap();
        backend.module_prefix = Some("doc_coverage_dynamic".to_string());
        let mut mir = MirModule::new();
        mir.name = Some("doc_coverage_dynamic".to_string());
        mir.extern_fn_names.insert("ext_dyn_hook".to_string());
        let mut hook = MirFunction::new("ext_dyn_hook".to_string(), T::I64, Visibility::Public);
        hook.blocks.clear();
        mir.functions.push(hook);
        let mut dyn_fn = MirFunction::new(
            "__module_init_doc_coverage_dynamic_dynamic".to_string(),
            T::VOID,
            Visibility::Public,
        );
        dyn_fn.blocks[0].instructions.push(MirInst::Call {
            dest: Some(VReg(0)),
            target: CallTarget::Pure("ext_dyn_hook".to_string()),
            args: vec![],
        });
        dyn_fn.blocks[0].terminator = Terminator::Return(None);
        mir.functions.push(dyn_fn);
        backend.compile(&mir).unwrap();
        let ir = backend.get_ir().unwrap();
        let body = owner_init_body(&ir, "__module_init_doc_coverage_dynamic");
        assert!(
            body.contains("@__module_init_doc_coverage_dynamic_dynamic()") || body.contains("@ext_dyn_hook()"),
            "inner _dynamic_dynamic init must be invoked:\n{body}"
        );
        assert!(
            !body.contains("call i64 @__module_init_doc_coverage_dynamic()")
                && !body.contains("call void @__module_init_doc_coverage_dynamic()"),
            "owner init must not recurse into itself:\n{body}"
        );
        backend.verify().unwrap();

        // Case 2: extern-only declaration (0 basic blocks) must NOT be called.
        let mut backend2 = LlvmBackend::new(Target::parse("x86_64-pc-windows-msvc").unwrap()).unwrap();
        backend2.module_prefix = Some("mod_ext".to_string());
        let mut mir2 = MirModule::new();
        mir2.name = Some("mod_ext".to_string());
        mir2.globals.push(("G_STR".to_string(), T::ANY, false));
        mir2.local_globals.insert("G_STR".to_string());
        mir2.global_init_strings.insert("G_STR".to_string(), "ok".to_string());
        mir2.extern_fn_names.insert("__module_init_other_dynamic".to_string());
        let mut ext_dyn = MirFunction::new("__module_init_other_dynamic".to_string(), T::VOID, Visibility::Public);
        ext_dyn.blocks.clear();
        mir2.functions.push(ext_dyn);
        backend2.compile(&mir2).unwrap();
        let ir2 = backend2.get_ir().unwrap();
        let body2 = owner_init_body(&ir2, "__module_init_mod_ext");
        assert!(
            !body2.contains("@__module_init_other_dynamic()"),
            "extern-only __module_init_*_dynamic declaration must not be called:\n{body2}"
        );
        backend2.verify().unwrap();
    }
}
