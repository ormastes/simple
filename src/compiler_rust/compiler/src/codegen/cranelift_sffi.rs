//! Cranelift SFFI Bindings for Self-Hosting Simple Compiler
//!
//! This module provides SFFI functions that expose Cranelift code generation
//! capabilities to Simple code. This enables the self-hosting compiler
//! (simple/compiler/*.spl) to generate native code via Cranelift.
//!
//! # Architecture
//!
//! Uses a two-registry pattern to handle FunctionBuilder's self-referential lifetime:
//! - BUILDER_BACKINGS: Owns Context + FunctionBuilderContext (Box'd for stable heap addresses)
//! - ACTIVE_BUILDERS: Owns FunctionBuilder (with transmuted 'static lifetime) + value maps
//!
//! The builder is created in begin_function and finalized/dropped in end_function,
//! always BEFORE the backing data is freed (maintaining lifetime safety).
//!
//! # Usage from Simple
//!
//! ```simple
//! extern fn rt_cranelift_new_module(name_ptr: i64, name_len: i64, target: i64) -> i64
//! extern fn rt_cranelift_begin_function(module: i64, name_ptr: i64, name_len: i64, sig: i64) -> i64
//! # ... etc
//! ```

use std::collections::HashMap;
use std::sync::Mutex;

use cranelift_codegen::ir::{
    types, AbiParam, Block, FuncRef, Function, InstBuilder, MemFlags, Signature, StackSlotData, StackSlotKind,
    StackSlot, TrapCode, Value,
};
use cranelift_codegen::isa::CallConv;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_codegen::Context;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module, ModuleError};
use cranelift_object::{ObjectBuilder, ObjectModule};
use target_lexicon::Triple;

use lazy_static::lazy_static;
#[cfg(not(compiler_backfill))]
use simple_runtime::RuntimeValue;
#[cfg(not(compiler_backfill))]
use simple_runtime::value::{rt_string_len, rt_string_data};

// ============================================================================
// Handle Management
// ============================================================================

static HANDLE_COUNTER: std::sync::atomic::AtomicI64 = std::sync::atomic::AtomicI64::new(1);

fn next_handle() -> i64 {
    HANDLE_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

// ============================================================================
// Registry Types
// ============================================================================

/// Context for JIT compilation
struct JITModuleContext {
    module: JITModule,
    func_ids: HashMap<String, FuncId>,
}

/// Context for AOT compilation
struct ObjectModuleContext {
    module: ObjectModule,
    func_ids: HashMap<String, FuncId>,
    // The same ISA Arc passed to ObjectBuilder. V1 modules have no acceptance
    // evidence; only the configured V2 constructor may expose readback.
    configured_isa_v2: Option<std::sync::Arc<dyn cranelift_codegen::isa::TargetIsa>>,
    // Module-scoped mono instances (declared with CRANELIFT_LINKAGE_COMDAT).
    // Each gets its own COMDAT(any) group at emit time so every object that
    // instantiated it may carry a copy and the linker keeps one.
    comdat_funcs: Vec<FuncId>,
}

/// Backing storage for a function being built.
/// Box'd for stable heap address since FunctionBuilder holds references into these.
struct BuilderBacking {
    ctx: Context,
    func_builder_ctx: FunctionBuilderContext,
}

/// Active function builder state.
/// The FunctionBuilder has a transmuted 'static lifetime that actually borrows
/// from the corresponding BuilderBacking (which has a stable heap address via Box).
struct ActiveBuilder {
    builder: Option<FunctionBuilder<'static>>,
    blocks: HashMap<i64, Block>,
    values: HashMap<i64, Value>,
    stack_slots: HashMap<i64, StackSlot>,
    func_refs: HashMap<i64, FuncRef>,
    call_args: Vec<Value>,
    next_block_id: i64,
    next_value_id: i64,
    module_handle: i64,
    is_jit: bool,
    func_name: String,
}

/// Finished function context, ready for define_function.
struct FinishedFunc {
    ctx: Context,
    name: String,
    module_handle: i64,
    is_jit: bool,
}

// ============================================================================
// Global Registries
// ============================================================================

lazy_static! {
    static ref JIT_MODULES: Mutex<HashMap<i64, JITModuleContext>> = Mutex::new(HashMap::new());
    static ref AOT_MODULES: Mutex<HashMap<i64, ObjectModuleContext>> = Mutex::new(HashMap::new());
    static ref SIGNATURES: Mutex<HashMap<i64, Signature>> = Mutex::new(HashMap::new());
    static ref BUILDER_BACKINGS: Mutex<HashMap<i64, Box<BuilderBacking>>> = Mutex::new(HashMap::new());
    static ref ACTIVE_BUILDERS: Mutex<HashMap<i64, ActiveBuilder>> = Mutex::new(HashMap::new());
    static ref FINISHED_FUNCS: Mutex<HashMap<i64, FinishedFunc>> = Mutex::new(HashMap::new());
    static ref DECLARED_FUNCS: Mutex<HashMap<i64, FuncId>> = Mutex::new(HashMap::new());
    /// Declared string/data-constant objects, keyed by a handle (mirrors DECLARED_FUNCS).
    static ref DECLARED_DATA: Mutex<HashMap<i64, DataId>> = Mutex::new(HashMap::new());
    /// Content-addressed dedup cache for string constants: (module, raw bytes) -> data handle.
    static ref STRING_DATA_CACHE: Mutex<HashMap<(i64, Vec<u8>), i64>> = Mutex::new(HashMap::new());
    /// Function/data handles and signatures owned by one module, released by
    /// `rt_cranelift_free_module`. Without this every module's signatures,
    /// declaration handles and string-constant copies stayed in the maps above
    /// for the process lifetime (bug native_codegen_cranelift_registry_leak_2026-10-25).
    static ref MODULE_OWNED: Mutex<HashMap<i64, ModuleOwnedHandles>> = Mutex::new(HashMap::new());
    /// Signature handle -> the one module that consumed it, or SIG_SHARED.
    static ref SIG_OWNER: Mutex<HashMap<i64, i64>> = Mutex::new(HashMap::new());
    /// First provider refusal for a live module. A zero call result is also a
    /// valid void result, so errors must travel independently of value handles.
    static ref MODULE_FAILURES: Mutex<HashMap<i64, Option<String>>> = Mutex::new(HashMap::new());
}

// Module construction registers the slot; arbitrary invalid handles never
// allocate failure state. Independent modules cannot poison one another.
fn record_module_failure(module: i64, reason: String) {
    if let Some(first) = MODULE_FAILURES.lock().unwrap().get_mut(&module) {
        if first.is_none() { *first = Some(reason); }
    }
}

fn module_has_failure(module: i64) -> bool {
    MODULE_FAILURES.lock().unwrap().get(&module).is_some_and(Option::is_some)
}

fn record_builder_failure(ctx: i64, reason: String) {
    let module = ACTIVE_BUILDERS.lock().unwrap().get(&ctx).map(|ab| ab.module_handle);
    if let Some(module) = module { record_module_failure(module, reason); }
}

/// A signature consumed by two modules is never released with either.
const SIG_SHARED: i64 = -1;

#[derive(Default)]
struct ModuleOwnedHandles {
    sigs: Vec<i64>,
    funcs: Vec<i64>,
    data: Vec<i64>,
}

fn own_func_handle(module: i64, handle: i64) {
    MODULE_OWNED.lock().unwrap().entry(module).or_default().funcs.push(handle);
}

fn own_data_handle(module: i64, handle: i64) {
    MODULE_OWNED.lock().unwrap().entry(module).or_default().data.push(handle);
}

fn note_sig_use(sig: i64, module: i64) {
    let mut owners = SIG_OWNER.lock().unwrap();
    match owners.get(&sig).copied() {
        None => {
            owners.insert(sig, module);
            drop(owners);
            MODULE_OWNED.lock().unwrap().entry(module).or_default().sigs.push(sig);
        }
        Some(owner) if owner == module || owner == SIG_SHARED => {}
        Some(_) => {
            owners.insert(sig, SIG_SHARED);
        }
    }
}

/// Drop every handle `module` owns. Its FuncIds/DataIds are meaningless once
/// the module is gone, and its signatures were consumed by it alone.
fn release_module_handles(module: i64) {
    let Some(owned) = MODULE_OWNED.lock().unwrap().remove(&module) else {
        return;
    };
    {
        let mut owners = SIG_OWNER.lock().unwrap();
        let mut sigs = SIGNATURES.lock().unwrap();
        for sig in owned.sigs {
            if owners.get(&sig) == Some(&module) {
                owners.remove(&sig);
                sigs.remove(&sig);
            }
        }
    }
    {
        let mut funcs = DECLARED_FUNCS.lock().unwrap();
        for handle in owned.funcs {
            funcs.remove(&handle);
        }
    }
    {
        let mut data = DECLARED_DATA.lock().unwrap();
        for handle in owned.data {
            data.remove(&handle);
        }
    }
    STRING_DATA_CACHE.lock().unwrap().retain(|(owner, _), _| *owner != module);
}

/// Clear all Cranelift SFFI global registries.
/// Called between test runs to prevent OOM from accumulated state.
pub fn clear_cranelift_registries() {
    // Drop builders BEFORE backings to maintain safety invariant
    {
        let mut active = ACTIVE_BUILDERS.lock().unwrap();
        // Reset is cancellation, not successful completion. Incomplete IR may
        // contain unsealed/unfilled blocks and must never reach finalize().
        active.clear();
    }
    BUILDER_BACKINGS.lock().unwrap().clear();
    FINISHED_FUNCS.lock().unwrap().clear();
    DECLARED_FUNCS.lock().unwrap().clear();
    DECLARED_DATA.lock().unwrap().clear();
    STRING_DATA_CACHE.lock().unwrap().clear();
    SIGNATURES.lock().unwrap().clear();
    MODULE_OWNED.lock().unwrap().clear();
    SIG_OWNER.lock().unwrap().clear();
    MODULE_FAILURES.lock().unwrap().clear();
    JIT_MODULES.lock().unwrap().clear();
    AOT_MODULES.lock().unwrap().clear();
}

// ============================================================================
// Type Constants
// ============================================================================

const CL_TYPE_I8: i64 = 1;
const CL_TYPE_I16: i64 = 2;
const CL_TYPE_I32: i64 = 3;
const CL_TYPE_I64: i64 = 4;
const CL_TYPE_F32: i64 = 5;
const CL_TYPE_F64: i64 = 6;
const CL_TYPE_B1: i64 = 7;
const CL_TYPE_PTR: i64 = 8;
/// Maximum data-object alignment admitted by the compiler provider. One page
/// covers current ABI/static requirements without allowing malformed metadata
/// to request impractically sparse JIT/object layouts.
const CL_STATIC_MAX_ALIGNMENT: u64 = 4096;

const CL_TARGET_X86_64: i64 = 0;
const CL_TARGET_AARCH64: i64 = 1;
const CL_TARGET_RISCV64: i64 = 2;

const CL_CMP_EQ: i64 = 0;
const CL_CMP_NE: i64 = 1;
const CL_CMP_SLT: i64 = 2;
const CL_CMP_SLE: i64 = 3;
const CL_CMP_SGT: i64 = 4;
const CL_CMP_SGE: i64 = 5;
const CL_CMP_ULT: i64 = 6;
const CL_CMP_ULE: i64 = 7;
const CL_CMP_UGT: i64 = 8;
const CL_CMP_UGE: i64 = 9;

fn type_from_code(code: i64) -> types::Type {
    match code {
        CL_TYPE_I8 => types::I8,
        CL_TYPE_I16 => types::I16,
        CL_TYPE_I32 => types::I32,
        CL_TYPE_I64 => types::I64,
        CL_TYPE_F32 => types::F32,
        CL_TYPE_F64 => types::F64,
        CL_TYPE_B1 => types::I8,   // Booleans as i8
        CL_TYPE_PTR => types::I64, // Pointers as i64
        _ => types::I64,
    }
}

fn int_cc_from_code(code: i64) -> cranelift_codegen::ir::condcodes::IntCC {
    use cranelift_codegen::ir::condcodes::IntCC;
    match code {
        CL_CMP_EQ => IntCC::Equal,
        CL_CMP_NE => IntCC::NotEqual,
        CL_CMP_SLT => IntCC::SignedLessThan,
        CL_CMP_SLE => IntCC::SignedLessThanOrEqual,
        CL_CMP_SGT => IntCC::SignedGreaterThan,
        CL_CMP_SGE => IntCC::SignedGreaterThanOrEqual,
        CL_CMP_ULT => IntCC::UnsignedLessThan,
        CL_CMP_ULE => IntCC::UnsignedLessThanOrEqual,
        CL_CMP_UGT => IntCC::UnsignedGreaterThan,
        CL_CMP_UGE => IntCC::UnsignedGreaterThanOrEqual,
        _ => IntCC::Equal,
    }
}

fn float_cc_from_code(code: i64) -> cranelift_codegen::ir::condcodes::FloatCC {
    use cranelift_codegen::ir::condcodes::FloatCC;
    match code {
        0 => FloatCC::Equal,
        1 => FloatCC::NotEqual,
        2 => FloatCC::LessThan,
        3 => FloatCC::LessThanOrEqual,
        4 => FloatCC::GreaterThan,
        5 => FloatCC::GreaterThanOrEqual,
        _ => FloatCC::Equal,
    }
}

/// Function linkage code for a module-scoped mono instance (MIR `is_comdat`):
/// the cranelift analogue of LLVM `linkonce_odr` + `comdat any`.
const CRANELIFT_LINKAGE_COMDAT: i64 = 4;

/// Function linkage code for an import that may bind ONLY through the JIT
/// runtime symbol table (never a process symbol), with exactly its
/// `RuntimeFuncSpec` signature. JIT modules only; an AOT module refuses it.
pub const CRANELIFT_LINKAGE_RUNTIME_IMPORT: i64 = 5;

/// The seed JIT's runtime symbol table (`jit::seed_jit_runtime_symbol_table`),
/// resolved once with the seed JIT's own default provider. The provider is
/// kept alive here: a dynamic provider's addresses die with it.
#[cfg(not(compiler_backfill))]
struct JitRuntimeSymbolTable {
    _provider: std::sync::Arc<dyn super::jit::RuntimeSymbolProvider>,
    symbols: Vec<(&'static str, *const u8)>,
    by_name: HashMap<&'static str, *const u8>,
}

// SAFETY: the addresses are immutable code addresses of runtime functions that
// live as long as the process (or as `_provider`, held here forever); the
// table is built once and never mutated.
#[cfg(not(compiler_backfill))]
unsafe impl Send for JitRuntimeSymbolTable {}
#[cfg(not(compiler_backfill))]
unsafe impl Sync for JitRuntimeSymbolTable {}

#[cfg(not(compiler_backfill))]
lazy_static! {
    static ref JIT_RUNTIME_SYMBOLS: JitRuntimeSymbolTable = {
        let provider = super::jit::default_runtime_provider();
        let symbols = super::jit::seed_jit_runtime_symbol_table(provider.as_ref());
        let by_name = symbols.iter().copied().collect();
        JitRuntimeSymbolTable { _provider: provider, symbols, by_name }
    };
}

/// Every `(name, address)` the provider registers on a JIT module: the seed
/// JIT's runtime symbol table.
#[cfg(not(compiler_backfill))]
pub fn jit_provider_runtime_symbols() -> &'static [(&'static str, *const u8)] {
    &JIT_RUNTIME_SYMBOLS.symbols
}

/// The signature a JIT import of `name` must have to bind through the runtime
/// table: `None` when `name` is not registered, `Some(None)` when it is
/// registered but has no `RuntimeFuncSpec` (its ABI cannot be proven).
#[cfg(not(compiler_backfill))]
fn jit_runtime_import_spec(name: &str) -> Option<Option<&'static super::runtime_sffi::RuntimeFuncSpec>> {
    JIT_RUNTIME_SYMBOLS.by_name.get(name)?;
    Some(super::runtime_sffi::spec_for_target(&simple_common::target::Target::host(), name))
}

/// Admission for a function import into a JIT module, decided at declaration
/// so that finalize never meets a symbol it cannot resolve (cranelift-jit
/// panics there, and a panic cannot cross this `extern "C"` surface).
///   - a runtime-table name binds only with its exact RuntimeFuncSpec signature;
///   - any other name binds only as a plain import (`runtime_only == false`)
///     that the process can resolve.
#[cfg(not(compiler_backfill))]
fn admit_jit_import(name: &str, signature: &Signature, call_conv: CallConv, runtime_only: bool) -> Result<(), String> {
    match jit_runtime_import_spec(name) {
        Some(Some(spec)) => {
            let expected = spec.build_signature(call_conv);
            if *signature == expected {
                Ok(())
            } else {
                Err(format!("runtime symbol signature differs from its RuntimeFuncSpec {expected}"))
            }
        }
        Some(None) => Err("runtime symbol has no RuntimeFuncSpec, so its ABI cannot be proven".to_string()),
        None if runtime_only => Err("not in the JIT runtime symbol table".to_string()),
        None if super::jit_dlsym::dlsym_resolves(name) => Ok(()),
        None => Err("resolves to no runtime symbol and no process symbol".to_string()),
    }
}

/// True when finalize can resolve an import named `name`: a registered runtime
/// symbol, or a process symbol (cranelift-jit's own lookup order).
#[cfg(not(compiler_backfill))]
fn jit_import_resolvable(name: &str) -> bool {
    JIT_RUNTIME_SYMBOLS.by_name.contains_key(name) || super::jit_dlsym::dlsym_resolves(name)
}

// The `simple-compiler-backfill` crate compiles this file without the seed
// JIT's runtime symbol table: that table is built from the seed's runtime
// provider (`simple_native_loader`, `elf_utils`, `runtime_sffi` signatures),
// none of which the backfill archive carries. A backfill JIT module therefore
// registers no runtime symbols, refuses every runtime-table-only import by
// name, and admits a plain import only when the process resolves it.
#[cfg(compiler_backfill)]
fn admit_jit_import(name: &str, _signature: &Signature, _call_conv: CallConv, runtime_only: bool) -> Result<(), String> {
    if runtime_only {
        Err("runtime-table import, but the compiler backfill provider has no JIT runtime symbol table".to_string())
    } else if super::jit_dlsym::dlsym_resolves(name) {
        Ok(())
    } else {
        Err("resolves to no process symbol (the compiler backfill provider has no JIT runtime symbol table)".to_string())
    }
}

#[cfg(compiler_backfill)]
fn jit_import_resolvable(name: &str) -> bool {
    super::jit_dlsym::dlsym_resolves(name)
}

/// Linkage a COMDAT instance is declared with for `format`. ELF: weak inside
/// a COMDAT group (what clang emits for C++ inline). COFF: external inside an
/// IMAGE_COMDAT_SELECT_ANY section -- object 0.36 writes a *defined* weak COFF
/// symbol as a bare WEAK_EXTERNAL without its aux record, so weak is not
/// usable there. Mach-O: object has no COMDAT support, so N_WEAK_DEF alone,
/// which ld64 coalesces. Returns (linkage, needs_comdat_group).
fn comdat_instance_linkage(format: target_lexicon::BinaryFormat) -> (Linkage, bool) {
    match format {
        target_lexicon::BinaryFormat::Coff => (Linkage::Export, true),
        target_lexicon::BinaryFormat::Macho => (Linkage::Preemptible, false),
        _ => (Linkage::Preemptible, true),
    }
}

/// Put a defined COMDAT instance in its own COMDAT(any) group. Relies on
/// `per_function_section(true)`, so the function owns its section.
///
/// COFF: lld (and link.exe) take the COMDAT leader to be the first external
/// symbol *after* the section-definition symbol. cranelift-object creates the
/// function symbol at declare time, long before the section exists, so the
/// leader would precede its section symbol and lld discards every copy
/// ("relocation against symbol in discarded section"). Instead the original
/// symbol -- which this object's relocations already target -- is turned into
/// an undefined reference, and a fresh defined leader of the same name is
/// added after the section symbol. Every caller then binds to whichever copy
/// the linker keeps.
fn add_function_comdat(product: &mut cranelift_object::ObjectProduct, id: FuncId) -> bool {
    let Some((symbol, true)) = product.functions[id] else { return false };
    let object::write::SymbolSection::Section(section) = product.object.symbol(symbol).section else {
        return false;
    };
    let mut leader = symbol;
    if product.object.format() == object::BinaryFormat::Coff {
        let def = product.object.symbol(symbol);
        let defined = object::write::Symbol {
            name: def.name.clone(),
            value: def.value,
            size: def.size,
            kind: def.kind,
            scope: def.scope,
            weak: false,
            section: def.section,
            flags: object::SymbolFlags::None,
        };
        let reference = product.object.symbol_mut(symbol);
        reference.section = object::write::SymbolSection::Undefined;
        reference.value = 0;
        reference.size = 0;
        product.object.section_symbol(section);
        leader = product.object.add_symbol(defined);
    } else {
        product.object.section_symbol(section);
    }
    product.object.add_comdat(object::write::Comdat {
        kind: object::ComdatKind::Any,
        symbol: leader,
        sections: vec![section],
    });
    true
}

fn linkage_from_code(code: i64) -> Linkage {
    match code {
        0 => Linkage::Export,
        1 => Linkage::Import,
        2 => Linkage::Local,
        _ => Linkage::Import,
    }
}

// ============================================================================
// Helper Functions
// ============================================================================

unsafe fn string_from_ptr(ptr: i64, len: i64) -> String {
    if ptr == 0 || len <= 0 {
        return String::new();
    }
    let slice = std::slice::from_raw_parts(ptr as *const u8, len as usize);
    String::from_utf8_lossy(slice).to_string()
}

/// Extract string from RuntimeValue
#[cfg(not(compiler_backfill))]
fn extract_string(val: RuntimeValue) -> Option<String> {
    let len = rt_string_len(val);
    if len <= 0 {
        return None;
    }
    let data = rt_string_data(val);
    if data.is_null() {
        return None;
    }
    unsafe {
        let slice = std::slice::from_raw_parts(data, len as usize);
        Some(String::from_utf8_lossy(slice).to_string())
    }
}

/// Windows grows a thread's committed stack through its guard page. A large
/// frame must touch intervening pages before accessing locals below that page.
/// Use Cranelift's inline probes: the SFFI runtime does not provide the outline
/// `__cranelift_probestack` libcall. Keep other target policies unchanged.
fn configure_target_stack_probes(flags: &mut settings::Builder, triple: &Triple) -> Option<()> {
    if triple.architecture == target_lexicon::Architecture::X86_64
        && triple.operating_system == target_lexicon::OperatingSystem::Windows
    {
        flags.set("enable_probestack", "true").ok()?;
        flags.set("probestack_strategy", "inline").ok()?;
        flags.set("probestack_size_log2", "12").ok()?;
    }
    Some(())
}

fn build_isa_for_triple(triple: Triple) -> Option<(Triple, std::sync::Arc<dyn cranelift_codegen::isa::TargetIsa>)> {
    let mut flag_builder = settings::builder();
    flag_builder.set("opt_level", "speed").ok()?;
    flag_builder.set("is_pic", "true").ok()?;
    configure_target_stack_probes(&mut flag_builder, &triple)?;

    let flags = settings::Flags::new(flag_builder);
    let isa_builder = cranelift_codegen::isa::lookup(triple.clone()).ok()?;
    let isa = isa_builder.finish(flags).ok()?;
    Some((triple, isa))
}

fn triple_for_target(target: i64) -> Triple {
    // When target arch matches host arch, use Triple::host() for correct OS/ABI detection
    // (e.g., windows-gnu vs windows-msvc). Only use explicit triples for cross-compilation.
    match target {
        CL_TARGET_X86_64 if cfg!(target_arch = "x86_64") => Triple::host(),
        CL_TARGET_AARCH64 if cfg!(target_arch = "aarch64") => Triple::host(),
        CL_TARGET_X86_64 => "x86_64-unknown-linux-gnu"
            .parse::<Triple>()
            .unwrap_or_else(|_| Triple::host()),
        CL_TARGET_AARCH64 => "aarch64-unknown-linux-gnu"
            .parse::<Triple>()
            .unwrap_or_else(|_| Triple::host()),
        CL_TARGET_RISCV64 => "riscv64gc-unknown-linux-gnu"
            .parse::<Triple>()
            .unwrap_or_else(|_| Triple::host()),
        _ => Triple::host(),
    }
}

fn build_isa_and_triple(target: i64) -> Option<(Triple, std::sync::Arc<dyn cranelift_codegen::isa::TargetIsa>)> {
    build_isa_for_triple(triple_for_target(target))
}

/// JIT relocation policy is distinct from AOT object emission. The vendored
/// JIT preallocates x86-only PLT entries whenever PIC is enabled, including for
/// libcalls during JITModule::new. Non-x86 hosts therefore require its supported
/// non-PIC path. Preserve AOT PIC and x86 JIT PIC behavior.
fn build_jit_isa_and_triple(target: i64) -> Option<(Triple, std::sync::Arc<dyn cranelift_codegen::isa::TargetIsa>)> {
    let triple = triple_for_target(target);
    // A callable JIT module must match the host; cross targets belong to AOT.
    // Refuse before JITModule::new can invoke architecture-specific machinery.
    if triple.architecture != Triple::host().architecture {
        return None;
    }
    let mut flag_builder = settings::builder();
    flag_builder.set("opt_level", "speed").ok()?;
    // JITBuilder::with_flags requires long-range libcall relocations, notably
    // on AArch64. Its default PIC=true assumes the x86-only PLT implementation;
    // use with_isa to select the supported non-PIC path on other native hosts.
    flag_builder.set("use_colocated_libcalls", "false").ok()?;
    flag_builder.set("is_pic", if cfg!(target_arch = "x86_64") { "true" } else { "false" }).ok()?;
    configure_target_stack_probes(&mut flag_builder, &triple)?;
    let isa = cranelift_codegen::isa::lookup(triple.clone()).ok()?
        .finish(settings::Flags::new(flag_builder)).ok()?;
    Some((triple, isa))
}

fn build_aot_isa_and_triple(target: &str) -> Option<(Triple, std::sync::Arc<dyn cranelift_codegen::isa::TargetIsa>)> {
    let triple = if target.is_empty() {
        Triple::host()
    } else {
        target.parse::<Triple>().ok()?
    };
    build_isa_for_triple(triple)
}

// Cranelift 0.116 x64 lowering tests these effective predicates, not isolated
// has_* bits. A requested feature must include every predicate prerequisite.
fn cranelift_feature_flags(feature: &str) -> Option<&'static [&'static str]> {
    match feature {
        "sse4.1" => Some(&["has_sse41"]),
        "sse4.2" => Some(&["has_sse41", "has_sse42"]),
        "avx" => Some(&["has_avx"]),
        "avx2" => Some(&["has_avx", "has_avx2"]),
        "fma" => Some(&["has_avx", "has_fma"]),
        _ => None,
    }
}

fn isa_has_effective_feature(isa: &dyn cranelift_codegen::isa::TargetIsa, feature: &str) -> bool {
    let required = match cranelift_feature_flags(feature) {
        Some(flags) => flags,
        None => return false,
    };
    let actual = isa.isa_flags();
    required.iter().all(|flag| {
        actual
            .iter()
            .any(|value| value.name == *flag && value.as_bool() == Some(true))
    })
}

// This ABI admits only Cranelift optimization modes with an exact readback.
// O3 has no distinct Cranelift 0.116 mode and must not be reported as accepted.
fn cranelift_opt_setting(level: i64) -> Option<&'static str> {
    match level {
        0 => Some("none"),
        1 => Some("speed_and_size"),
        2 => Some("speed"),
        _ => None,
    }
}

unsafe fn strict_abi_text(ptr: i64, len: i64, max_len: i64) -> Option<String> {
    if len < 0 || len > max_len || (len > 0 && ptr == 0) {
        return None;
    }
    if len == 0 {
        return Some(String::new());
    }
    std::str::from_utf8(std::slice::from_raw_parts(ptr as *const u8, len as usize))
        .ok()
        .map(|text| text.to_owned())
}

// ============================================================================
// Module Management SFFI
// ============================================================================

/// Create a new JIT or AOT module (takes RuntimeValue for name).
#[cfg(not(compiler_backfill))]
#[no_mangle]
pub extern "C" fn rt_cranelift_module_new(name: RuntimeValue, target: i64) -> i64 {
    let name_str = match extract_string(name) {
        Some(s) => s,
        None => return 0,
    };
    unsafe { rt_cranelift_new_module_impl(&name_str, target) }
}

/// Create a new JIT module (low-level with raw pointers).
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_new_module(name_ptr: i64, name_len: i64, target: i64) -> i64 {
    let name = string_from_ptr(name_ptr, name_len);
    rt_cranelift_new_module_impl(&name, target)
}

unsafe fn rt_cranelift_new_module_impl(name: &str, target: i64) -> i64 {
    if name.is_empty() {
        return 0;
    }

    let (_, isa) = match build_jit_isa_and_triple(target) {
        Some(v) => v,
        None => return 0,
    };

    #[cfg_attr(compiler_backfill, allow(unused_mut))]
    let mut builder = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
    #[cfg(not(compiler_backfill))]
    super::jit::register_seed_jit_runtime_symbols(&mut builder, jit_provider_runtime_symbols());
    #[cfg(windows)]
    builder.symbol_lookup_fn(Box::new(|name| super::jit_dlsym::dlsym_lookup(name)));
    let module = JITModule::new(builder);
    let handle = next_handle();

    MODULE_FAILURES.lock().unwrap().insert(handle, None);
    JIT_MODULES.lock().unwrap().insert(
        handle,
        JITModuleContext {
            module,
            func_ids: HashMap::new(),
        },
    );
    handle
}

/// Finalize the module after all functions are defined.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_finalize_module(module: i64) -> i64 {
    if module_has_failure(module) { return 0; }
    let refusal = {
        let mut modules = JIT_MODULES.lock().unwrap();
        if let Some(ctx) = modules.get_mut(&module) {
            // cranelift-jit panics on an import it cannot resolve, and a panic
            // cannot cross this extern "C" surface. Declaration admission
            // already refuses such function imports; this is the backstop for
            // every import, function or data, before finalize can meet one.
            let declarations = ctx.module.declarations();
            let unresolved = declarations
                .get_functions()
                .filter(|(_, decl)| decl.linkage == Linkage::Import)
                .filter_map(|(_, decl)| decl.name.as_deref())
                .chain(
                    declarations
                        .get_data_objects()
                        .filter(|(_, decl)| decl.linkage == Linkage::Import)
                        .filter_map(|(_, decl)| decl.name.as_deref()),
                )
                .find(|name| !jit_import_resolvable(name))
                .map(str::to_owned);
            match unresolved {
                Some(name) => format!("module={module}: import {name:?} resolves to no runtime or process symbol"),
                None => match ctx.module.finalize_definitions() {
                    Ok(()) => return module,
                    Err(error) => format!("module={module}: finalize failed: {}", describe_module_error(&error)),
                },
            }
        } else {
            String::new()
        }
    };
    if !refusal.is_empty() {
        eprintln!("cranelift: finalize_module refused: {refusal}");
        record_module_failure(module, refusal);
        return 0;
    }
    {
        let modules = AOT_MODULES.lock().unwrap();
        if modules.contains_key(&module) {
            return module;
        }
    }
    0
}

/// Free module resources.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_free_module(module: i64) {
    if JIT_MODULES.lock().unwrap().remove(&module).is_none() {
        AOT_MODULES.lock().unwrap().remove(&module);
    }
    release_module_handles(module);
    discard_module_functions(module);
    MODULE_FAILURES.lock().unwrap().remove(&module);
}

// Retain the release/1.0.0 MODULE_OWNED/SIG_OWNER handle lifecycle above;
// discard only this module's function builders and their borrowing backings.
fn discard_module_functions(module: i64) {
    FINISHED_FUNCS.lock().unwrap().retain(|_, function| function.module_handle != module);
    // Detach builders before their backing allocations, as in registry reset.
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let owned: Vec<i64> = active.iter().filter_map(|(&handle, builder)|
        (builder.module_handle == module).then_some(handle)).collect();
    for handle in owned {
        // Drop the borrowing builder before its backing, without requiring
        // the unfinished function to satisfy finalization invariants.
        drop(active.remove(&handle));
        BUILDER_BACKINGS.lock().unwrap().remove(&handle);
    }
}

// ============================================================================
// Signature Building SFFI
// ============================================================================

/// Create a new function signature.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_new_signature(call_conv: i64) -> i64 {
    let cc = match call_conv {
        0 => CallConv::SystemV,
        1 => CallConv::WindowsFastcall,
        2 => CallConv::Fast,
        _ => super::shared::platform_call_conv(),
    };
    let sig = Signature::new(cc);
    let handle = next_handle();
    SIGNATURES.lock().unwrap().insert(handle, sig);
    handle
}

/// Add a parameter to a signature.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_sig_add_param(sig: i64, type_: i64) {
    let mut sigs = SIGNATURES.lock().unwrap();
    if let Some(signature) = sigs.get_mut(&sig) {
        signature.params.push(AbiParam::new(type_from_code(type_)));
    }
}

/// Set the return type of a signature.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_sig_set_return(sig: i64, type_: i64) {
    let mut sigs = SIGNATURES.lock().unwrap();
    if let Some(signature) = sigs.get_mut(&sig) {
        signature.returns.clear();
        signature.returns.push(AbiParam::new(type_from_code(type_)));
    }
}

// ============================================================================
// Function Declaration SFFI
// ============================================================================

/// Declare a function in a module (for forward references and imports).
/// linkage: 0=Export, 1=Import, 2=Local, 4=COMDAT instance (see comdat_instance_linkage),
/// 5=runtime-table import (JIT only, see CRANELIFT_LINKAGE_RUNTIME_IMPORT)
/// Returns a function handle, or 0 on failure. A JIT import is admitted only
/// when finalize can bind it exactly (see admit_jit_import).
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_declare_function(
    module: i64,
    name_ptr: i64,
    name_len: i64,
    sig: i64,
    linkage: i64,
) -> i64 {
    let name = string_from_ptr(name_ptr, name_len);
    match declare_function_checked(module, &name, sig, linkage) {
        Ok(handle) => handle,
        Err(reason) => {
            eprintln!("cranelift: declare_function failed: {reason}");
            record_module_failure(module, reason);
            0
        }
    }
}

fn declare_function_checked(module: i64, name: &str, sig: i64, linkage: i64) -> Result<i64, String> {
    let identity = || format!("module={module} symbol={name:?} signature_handle={sig} linkage={linkage}");
    if name.is_empty() {
        return Err(format!("{}: empty symbol", identity()));
    }
    let signature = SIGNATURES.lock().unwrap().get(&sig).cloned()
        .ok_or_else(|| format!("{}: missing signature", identity()))?;
    let detailed_identity = || format!("{} signature={signature}", identity());
    let mut link = linkage_from_code(linkage);
    if linkage == CRANELIFT_LINKAGE_COMDAT {
        link = Linkage::Export;
    }
    let func_id = {
        let mut jit = JIT_MODULES.lock().unwrap();
        if let Some(mod_ctx) = jit.get_mut(&module) {
            if link == Linkage::Import {
                let call_conv = mod_ctx.module.isa().default_call_conv();
                admit_jit_import(name, &signature, call_conv, linkage == CRANELIFT_LINKAGE_RUNTIME_IMPORT)
                    .map_err(|reason| format!("{}: JIT import refused: {reason}", detailed_identity()))?;
            }
            let id = mod_ctx.module.declare_function(name, link, &signature)
                .map_err(|error| format!("{}: {}", detailed_identity(), describe_module_error(&error)))?;
            mod_ctx.func_ids.insert(name.to_owned(), id);
            id
        } else {
            drop(jit);
            let mut aot = AOT_MODULES.lock().unwrap();
            let mod_ctx = aot.get_mut(&module)
                .ok_or_else(|| format!("{}: missing JIT/AOT module", detailed_identity()))?;
            if linkage == CRANELIFT_LINKAGE_RUNTIME_IMPORT {
                return Err(format!("{}: runtime-table import linkage is JIT-only", detailed_identity()));
            }
            let mut needs_group = false;
            if linkage == CRANELIFT_LINKAGE_COMDAT {
                let (comdat_link, group) =
                    comdat_instance_linkage(mod_ctx.module.isa().triple().binary_format);
                link = comdat_link;
                needs_group = group;
            }
            let id = mod_ctx.module.declare_function(name, link, &signature)
                .map_err(|error| format!("{}: {}", detailed_identity(), describe_module_error(&error)))?;
            mod_ctx.func_ids.insert(name.to_owned(), id);
            if needs_group {
                mod_ctx.comdat_funcs.push(id);
            }
            id
        }
    };
    let handle = next_handle();
    DECLARED_FUNCS.lock().unwrap().insert(handle, func_id);
    own_func_handle(module, handle);
    note_sig_use(sig, module);
    Ok(handle)
}

/// Import a declared function into the current function being built.
/// Returns a func_ref handle for use with call instructions, or 0 on failure.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_import_function(ctx: i64, func_handle: i64) -> i64 {
    match import_function_checked(ctx, func_handle) {
        Ok(handle) => handle,
        Err(reason) => {
            eprintln!("cranelift: import_function failed: {reason}");
            record_builder_failure(ctx, reason);
            0
        }
    }
}

fn import_function_checked(ctx: i64, func_handle: i64) -> Result<i64, String> {
    let identity = || format!("context={ctx} declaration_handle={func_handle}");
    let func_id = DECLARED_FUNCS.lock().unwrap().get(&func_handle).copied()
        .ok_or_else(|| format!("{}: missing declared function", identity()))?;
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let ab = active.get_mut(&ctx)
        .ok_or_else(|| format!("{}: missing active context", identity()))?;
    let module_handle = ab.module_handle;
    let builder = ab.builder.as_mut()
        .ok_or_else(|| format!("{} module={module_handle}: missing function builder", identity()))?;
    let func_ref = if ab.is_jit {
        let mut modules = JIT_MODULES.lock().unwrap();
        let mod_ctx = modules.get_mut(&module_handle)
            .ok_or_else(|| format!("{} module={module_handle}: missing JIT module", identity()))?;
        mod_ctx.module.declare_func_in_func(func_id, builder.func)
    } else {
        let mut modules = AOT_MODULES.lock().unwrap();
        let mod_ctx = modules.get_mut(&module_handle)
            .ok_or_else(|| format!("{} module={module_handle}: missing AOT module", identity()))?;
        mod_ctx.module.declare_func_in_func(func_id, builder.func)
    };
    let id = ab.next_value_id;
    ab.next_value_id += 1;
    ab.func_refs.insert(id, func_ref);
    Ok(id)
}

// ============================================================================
// Data / String Constant SFFI
// ============================================================================
//
// AOT string constants: place the literal's raw UTF-8 bytes in the module's
// rodata as a Cranelift `data` object, then hand the resulting address (+
// length) to the runtime's own `rt_string_new` at the call site (see the
// Simple-side wiring in cranelift_codegen_adapter.spl). That keeps heap
// allocation, the GC header, the content hash, and heap-pointer-registry
// bookkeeping (`register_heap_ptr`, which `rt_string_new` already calls via
// `RuntimeValue::from_heap_ptr`) on the single already-correct runtime path
// instead of hand-rolling a second one here. See
// doc/08_tracking/bug/cranelift_direct_string_constant_null_pointer_2026-07-12.md.

/// Declare (and define) a read-only data object holding the given raw bytes
/// in the module's rodata. Content-addressed per module: identical bytes
/// reuse the same data object. Returns a data handle (0 on failure) for use
/// with `rt_cranelift_data_addr_in_func`.
///
/// # Safety
/// `bytes_ptr` must point to `bytes_len` readable bytes; `bytes_len` may be
/// 0 (empty string), in which case `bytes_ptr` is not read.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_declare_string_data(module: i64, bytes_ptr: i64, bytes_len: i64) -> i64 {
    if bytes_len < 0 || (bytes_len > 0 && bytes_ptr == 0) {
        return 0;
    }
    let content: Vec<u8> = if bytes_len > 0 {
        std::slice::from_raw_parts(bytes_ptr as *const u8, bytes_len as usize).to_vec()
    } else {
        Vec::new()
    };

    let cache_key = (module, content.clone());
    if let Some(&handle) = STRING_DATA_CACHE.lock().unwrap().get(&cache_key) {
        return handle;
    }

    let name = format!("__simple_str_const_{}", next_handle());
    let mut desc = DataDescription::new();
    desc.set_align(8);
    desc.define(content.into_boxed_slice());

    let data_id = {
        let mut jit = JIT_MODULES.lock().unwrap();
        if let Some(mod_ctx) = jit.get_mut(&module) {
            let id = match mod_ctx.module.declare_data(&name, Linkage::Local, false, false) {
                Ok(id) => id,
                Err(_) => return 0,
            };
            if mod_ctx.module.define_data(id, &desc).is_err() {
                return 0;
            }
            id
        } else {
            drop(jit);
            let mut aot = AOT_MODULES.lock().unwrap();
            let Some(mod_ctx) = aot.get_mut(&module) else {
                return 0;
            };
            let id = match mod_ctx.module.declare_data(&name, Linkage::Local, false, false) {
                Ok(id) => id,
                Err(_) => return 0,
            };
            if mod_ctx.module.define_data(id, &desc).is_err() {
                return 0;
            }
            id
        }
    };

    let handle = next_handle();
    DECLARED_DATA.lock().unwrap().insert(handle, data_id);
    STRING_DATA_CACHE.lock().unwrap().insert(cache_key, handle);
    own_data_handle(module, handle);
    handle
}

/// Declare and define a writable scalar data object. `initial_bits` is the
/// target scalar's bit pattern, truncated to `type_code`'s width.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_declare_global_data(
    module: i64,
    name_ptr: i64,
    name_len: i64,
    type_code: i64,
    initial_bits: i64,
) -> i64 {
    rt_cranelift_declare_global_data_v2(module, name_ptr, name_len, type_code, initial_bits, 2, 0)
}

fn cranelift_data_linkage_from_code(code: i64) -> Option<Linkage> {
    match code {
        0 => Some(Linkage::Export),
        1 => Some(Linkage::Import),
        2 => Some(Linkage::Local),
        3 => Some(Linkage::Hidden),
        _ => None,
    }
}

/// Declare writable scalar data with explicit source linkage and alignment.
/// Import linkage (1) declares external storage without defining bytes and
/// requires zero initial_bits. Other linkages define the scalar's bit pattern.
/// An alignment of zero selects the scalar's natural alignment.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_declare_global_data_v2(
    module: i64,
    name_ptr: i64,
    name_len: i64,
    type_code: i64,
    initial_bits: i64,
    linkage_code: i64,
    alignment: i64,
) -> i64 {
    let name = string_from_ptr(name_ptr, name_len);
    if name.is_empty() {
        return 0;
    }
    let bytes: Vec<u8> = match type_code {
        CL_TYPE_I8 | CL_TYPE_B1 => vec![initial_bits as u8],
        CL_TYPE_I16 => (initial_bits as i16).to_le_bytes().to_vec(),
        CL_TYPE_I32 | CL_TYPE_F32 => (initial_bits as i32).to_le_bytes().to_vec(),
        CL_TYPE_I64 | CL_TYPE_F64 | CL_TYPE_PTR => initial_bits.to_le_bytes().to_vec(),
        _ => return 0,
    };
    let Some(linkage) = cranelift_data_linkage_from_code(linkage_code) else {
        return 0;
    };
    if linkage == Linkage::Import && initial_bits != 0 {
        return 0;
    }
    let natural_alignment = bytes.len().min(8) as u64;
    let requested_alignment = if alignment == 0 {
        natural_alignment
    } else if alignment > 0 && (alignment as u64).is_power_of_two() && (alignment as u64) <= CL_STATIC_MAX_ALIGNMENT {
        alignment as u64
    } else {
        return 0;
    };
    let mut desc = DataDescription::new();
    desc.set_align(requested_alignment);
    desc.define(bytes.into_boxed_slice());

    let data_id = {
        let mut jit = JIT_MODULES.lock().unwrap();
        if let Some(mod_ctx) = jit.get_mut(&module) {
            let id = match mod_ctx.module.declare_data(&name, linkage, true, false) {
                Ok(id) => id,
                Err(_) => return 0,
            };
            if linkage != Linkage::Import && mod_ctx.module.define_data(id, &desc).is_err() {
                return 0;
            }
            id
        } else {
            drop(jit);
            let mut aot = AOT_MODULES.lock().unwrap();
            let Some(mod_ctx) = aot.get_mut(&module) else {
                return 0;
            };
            let id = match mod_ctx.module.declare_data(&name, linkage, true, false) {
                Ok(id) => id,
                Err(_) => return 0,
            };
            if linkage != Linkage::Import && mod_ctx.module.define_data(id, &desc).is_err() {
                return 0;
            }
            id
        }
    };

    let handle = next_handle();
    DECLARED_DATA.lock().unwrap().insert(handle, data_id);
    own_data_handle(module, handle);
    handle
}

/// Materialize a previously-declared data object's address as an SSA value
/// inside the function currently being built by `ctx`. Mirrors
/// `rt_cranelift_iconst`'s handle-return convention (the returned handle
/// indexes into the same per-function `values` map).
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_data_addr_in_func(ctx: i64, data_handle: i64) -> i64 {
    let data_id = match DECLARED_DATA.lock().unwrap().get(&data_handle) {
        Some(&id) => id,
        None => return 0,
    };

    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(builder) = ab.builder.as_mut() else { return 0 };

    let gv = if ab.is_jit {
        let modules = JIT_MODULES.lock().unwrap();
        let Some(mod_ctx) = modules.get(&ab.module_handle) else {
            return 0;
        };
        mod_ctx.module.declare_data_in_func(data_id, builder.func)
    } else {
        let modules = AOT_MODULES.lock().unwrap();
        let Some(mod_ctx) = modules.get(&ab.module_handle) else {
            return 0;
        };
        mod_ctx.module.declare_data_in_func(data_id, builder.func)
    };

    let result = builder.ins().global_value(types::I64, gv);
    let id = ab.next_value_id;
    ab.next_value_id += 1;
    ab.values.insert(id, result);
    id
}

// ============================================================================
// Function Building SFFI
// ============================================================================

/// Begin building a function. Creates a FunctionBuilder for emitting instructions.
/// Returns function context handle, or 0 on failure.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_begin_function(module: i64, name_ptr: i64, name_len: i64, sig: i64) -> i64 {
    let name = if name_len == 0 {
        let func_id = {
            let declared = DECLARED_FUNCS.lock().unwrap();
            match declared.get(&name_ptr) {
                Some(&id) => id,
                None => return 0,
            }
        };
        let jit_name = JIT_MODULES.lock().unwrap().get(&module).and_then(|ctx| {
            ctx.func_ids
                .iter()
                .find_map(|(name, &id)| if id == func_id { Some(name.clone()) } else { None })
        });
        match jit_name {
            Some(name) => name,
            None => {
                let aot = AOT_MODULES.lock().unwrap();
                let Some(ctx) = aot.get(&module) else { return 0 };
                match ctx
                    .func_ids
                    .iter()
                    .find_map(|(name, &id)| if id == func_id { Some(name.clone()) } else { None })
                {
                    Some(name) => name,
                    None => return 0,
                }
            }
        }
    } else {
        string_from_ptr(name_ptr, name_len)
    };
    if name.is_empty() {
        return 0;
    }

    let signature = {
        let sigs = SIGNATURES.lock().unwrap();
        match sigs.get(&sig) {
            Some(s) => s.clone(),
            None => return 0,
        }
    };

    // Determine if JIT or AOT module
    let is_jit = JIT_MODULES.lock().unwrap().contains_key(&module);
    let is_aot = AOT_MODULES.lock().unwrap().contains_key(&module);
    if !is_jit && !is_aot {
        return 0;
    }
    note_sig_use(sig, module);

    let handle = next_handle();

    // Create backing storage (Box'd for stable heap address)
    let mut backing = Box::new(BuilderBacking {
        ctx: Context::new(),
        func_builder_ctx: FunctionBuilderContext::new(),
    });

    // Set up function signature and name
    backing.ctx.func.signature = signature.clone();
    backing.ctx.func.name = cranelift_codegen::ir::UserFuncName::user(0, handle as u32);

    // Create FunctionBuilder with transmuted 'static lifetime.
    // SAFETY: backing is Box'd (stable heap address). The builder is always
    // finalized and dropped in end_function BEFORE the backing is freed.
    let builder = {
        let func_ptr: *mut Function = &mut backing.ctx.func;
        let fbc_ptr: *mut FunctionBuilderContext = &mut backing.func_builder_ctx;
        let builder = FunctionBuilder::new(&mut *func_ptr, &mut *fbc_ptr);
        std::mem::transmute::<FunctionBuilder<'_>, FunctionBuilder<'static>>(builder)
    };

    // Store backing and builder in separate registries
    BUILDER_BACKINGS.lock().unwrap().insert(handle, backing);
    ACTIVE_BUILDERS.lock().unwrap().insert(
        handle,
        ActiveBuilder {
            builder: Some(builder),
            blocks: HashMap::new(),
            values: HashMap::new(),
            stack_slots: HashMap::new(),
            func_refs: HashMap::new(),
            call_args: Vec::new(),
            next_block_id: 1,
            next_value_id: 1,
            module_handle: module,
            is_jit,
            func_name: name,
        },
    );

    handle
}

/// End building a function. Finalizes the builder and prepares for define_function.
/// Returns the context handle for use with define_function.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_end_function(ctx: i64) -> i64 {
    // A rejected instruction may leave otherwise valid IR (e.g. only Abort).
    // Do not finalize or publish it. Drop its borrowing builder before backing.
    {
        let mut active = ACTIVE_BUILDERS.lock().unwrap();
        if active.get(&ctx).is_some_and(|ab| module_has_failure(ab.module_handle)) {
            drop(active.remove(&ctx));
            BUILDER_BACKINGS.lock().unwrap().remove(&ctx);
            return 0;
        }
    }
    // Step 1: Finalize builder and extract metadata
    let (name, module_handle, is_jit) = {
        let mut active = ACTIVE_BUILDERS.lock().unwrap();
        let Some(ab) = active.get_mut(&ctx) else { return 0 };
        // Finalize the builder (consumes it, drops borrows into backing)
        if let Some(builder) = ab.builder.take() {
            builder.finalize();
        }
        (ab.func_name.clone(), ab.module_handle, ab.is_jit)
    };

    // Step 2: Move finished Context from backing to FINISHED_FUNCS
    {
        let mut backings = BUILDER_BACKINGS.lock().unwrap();
        if let Some(backing) = backings.remove(&ctx) {
            let backing = *backing; // Unbox
            FINISHED_FUNCS.lock().unwrap().insert(
                ctx,
                FinishedFunc {
                    ctx: backing.ctx,
                    name,
                    module_handle,
                    is_jit,
                },
            );
        }
    }

    // Step 3: Remove active builder entry
    ACTIVE_BUILDERS.lock().unwrap().remove(&ctx);

    ctx
}

/// Describe a `cranelift_module::ModuleError` for diagnostics, surfacing the
/// full per-instruction Cranelift verifier detail instead of the generic
/// "Verifier errors" string that `CodegenError`'s own `Display` impl produces
/// (the `VerifierErrors` payload is discarded there — see
/// vendor/cranelift-codegen/src/result.rs). `VerifierErrors` has a `Display`
/// impl that lists every individual error with its location/context/message,
/// so we match it out explicitly here rather than patching the vendored crate.
fn describe_module_error(err: &ModuleError) -> String {
    match err {
        ModuleError::Compilation(cranelift_codegen::CodegenError::Verifier(errors)) => {
            format!("Verifier errors:\n{}", errors)
        }
        other => other.to_string(),
    }
}

/// Define a function in a JIT module.
/// Returns true on success.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_define_function(module: i64, _func_id: i64, ctx: i64) -> bool {
    let finished = FINISHED_FUNCS.lock().unwrap().remove(&ctx);
    let Some(finished) = finished else { return false };
    if module_has_failure(module) || module_has_failure(finished.module_handle) { return false; }

    let mut modules = JIT_MODULES.lock().unwrap();
    let Some(mod_ctx) = modules.get_mut(&module) else {
        return false;
    };

    let func_id_result = mod_ctx
        .module
        .declare_function(&finished.name, Linkage::Export, &finished.ctx.func.signature);

    match func_id_result {
        Ok(id) => {
            let mut ctx = finished.ctx;
            match super::shared::define_function_aligned(&mut mod_ctx.module, id, &mut ctx) {
                Ok(_) => {
                    mod_ctx.func_ids.insert(finished.name, id);
                    true
                }
                Err(e) => {
                    eprintln!("cranelift: define_function error: {}", describe_module_error(&e));
                    false
                }
            }
        }
        Err(e) => {
            eprintln!("cranelift: declare_function error: {}", e);
            false
        }
    }
}

// ============================================================================
// Block Management SFFI
// ============================================================================

/// Create a new basic block.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_create_block(ctx: i64) -> i64 {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(builder) = ab.builder.as_mut() else { return 0 };

    let block = builder.create_block();
    let block_id = ab.next_block_id;
    ab.next_block_id += 1;
    ab.blocks.insert(block_id, block);
    block_id
}

/// Switch to a basic block for instruction insertion.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_switch_to_block(ctx: i64, block: i64) {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return };
    let Some(builder) = ab.builder.as_mut() else { return };
    let Some(&blk) = ab.blocks.get(&block) else { return };
    builder.switch_to_block(blk);
}

/// Seal a basic block (no more predecessors will be added).
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_seal_block(ctx: i64, block: i64) {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return };
    let Some(builder) = ab.builder.as_mut() else { return };
    let Some(&blk) = ab.blocks.get(&block) else { return };
    builder.seal_block(blk);
}

/// Seal all blocks.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_seal_all_blocks(ctx: i64) {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return };
    let Some(builder) = ab.builder.as_mut() else { return };
    builder.seal_all_blocks();
}

// ============================================================================
// Value Creation SFFI
// ============================================================================

/// Create an integer constant.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_iconst(ctx: i64, type_: i64, value: i64) -> i64 {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(builder) = ab.builder.as_mut() else { return 0 };

    let ty = type_from_code(type_);
    let result = builder.ins().iconst(ty, value);
    let id = ab.next_value_id;
    ab.next_value_id += 1;
    ab.values.insert(id, result);
    id
}

/// Create a float constant.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_fconst(ctx: i64, type_: i64, value: f64) -> i64 {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(builder) = ab.builder.as_mut() else { return 0 };

    let result = match type_ {
        CL_TYPE_F32 => builder.ins().f32const(value as f32),
        _ => builder.ins().f64const(value),
    };
    let id = ab.next_value_id;
    ab.next_value_id += 1;
    ab.values.insert(id, result);
    id
}

/// Create a boolean constant.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_bconst(ctx: i64, value: bool) -> i64 {
    rt_cranelift_iconst(ctx, CL_TYPE_I8, if value { 1 } else { 0 })
}

/// Create a null pointer constant.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_null(ctx: i64, type_: i64) -> i64 {
    rt_cranelift_iconst(ctx, type_, 0)
}

// ============================================================================
// Arithmetic SFFI
// ============================================================================

macro_rules! impl_binop {
    ($name:ident, $method:ident) => {
        #[no_mangle]
        pub unsafe extern "C" fn $name(ctx: i64, a: i64, b: i64) -> i64 {
            let mut active = ACTIVE_BUILDERS.lock().unwrap();
            let Some(ab) = active.get_mut(&ctx) else { return 0 };
            let Some(builder) = ab.builder.as_mut() else {
                return 0;
            };
            let Some(&a_val) = ab.values.get(&a) else { return 0 };
            let Some(&b_val) = ab.values.get(&b) else { return 0 };
            let result = builder.ins().$method(a_val, b_val);
            let id = ab.next_value_id;
            ab.next_value_id += 1;
            ab.values.insert(id, result);
            id
        }
    };
}

impl_binop!(rt_cranelift_iadd, iadd);
impl_binop!(rt_cranelift_isub, isub);
impl_binop!(rt_cranelift_imul, imul);
impl_binop!(rt_cranelift_sdiv, sdiv);
impl_binop!(rt_cranelift_udiv, udiv);
impl_binop!(rt_cranelift_srem, srem);
impl_binop!(rt_cranelift_urem, urem);
impl_binop!(rt_cranelift_fadd, fadd);
impl_binop!(rt_cranelift_fsub, fsub);
impl_binop!(rt_cranelift_fmul, fmul);
impl_binop!(rt_cranelift_fdiv, fdiv);
impl_binop!(rt_cranelift_band, band);
impl_binop!(rt_cranelift_bor, bor);
impl_binop!(rt_cranelift_bxor, bxor);
impl_binop!(rt_cranelift_ishl, ishl);
impl_binop!(rt_cranelift_sshr, sshr);
impl_binop!(rt_cranelift_ushr, ushr);

/// Bitwise NOT (unary).
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_bnot(ctx: i64, a: i64) -> i64 {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(builder) = ab.builder.as_mut() else { return 0 };
    let Some(&a_val) = ab.values.get(&a) else { return 0 };
    let result = builder.ins().bnot(a_val);
    let id = ab.next_value_id;
    ab.next_value_id += 1;
    ab.values.insert(id, result);
    id
}

// ============================================================================
// Comparison SFFI
// ============================================================================

/// Integer comparison.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_icmp(ctx: i64, cond: i64, a: i64, b: i64) -> i64 {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(builder) = ab.builder.as_mut() else { return 0 };
    let Some(&a_val) = ab.values.get(&a) else { return 0 };
    let Some(&b_val) = ab.values.get(&b) else { return 0 };

    let cc = int_cc_from_code(cond);
    let result = builder.ins().icmp(cc, a_val, b_val);
    // Widen to i64: the pure-Simple direct-cranelift adapter treats Bool as
    // uniformly i64 (8-byte slots, i64 slot loads). Cranelift's icmp/fcmp
    // yields a raw i8; storing that to a local's slot emits a 1-byte store,
    // and the i64 reload then reads 7 bytes of stack garbage - a loop
    // condition that never turns false (AOT while-loop runtime hang).
    let result = if builder.func.dfg.value_type(result) != types::I64 {
        builder.ins().uextend(types::I64, result)
    } else {
        result
    };

    let id = ab.next_value_id;
    ab.next_value_id += 1;
    ab.values.insert(id, result);
    id
}

/// Float comparison.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_fcmp(ctx: i64, cond: i64, a: i64, b: i64) -> i64 {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(builder) = ab.builder.as_mut() else { return 0 };
    let Some(&a_val) = ab.values.get(&a) else { return 0 };
    let Some(&b_val) = ab.values.get(&b) else { return 0 };

    let cc = float_cc_from_code(cond);
    let result = builder.ins().fcmp(cc, a_val, b_val);
    // Widen to i64: the pure-Simple direct-cranelift adapter treats Bool as
    // uniformly i64 (8-byte slots, i64 slot loads). Cranelift's icmp/fcmp
    // yields a raw i8; storing that to a local's slot emits a 1-byte store,
    // and the i64 reload then reads 7 bytes of stack garbage - a loop
    // condition that never turns false (AOT while-loop runtime hang).
    let result = if builder.func.dfg.value_type(result) != types::I64 {
        builder.ins().uextend(types::I64, result)
    } else {
        result
    };

    let id = ab.next_value_id;
    ab.next_value_id += 1;
    ab.values.insert(id, result);
    id
}

// ============================================================================
// Memory SFFI
// ============================================================================

/// Load from memory.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_load(ctx: i64, type_: i64, addr: i64, offset: i64) -> i64 {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(builder) = ab.builder.as_mut() else { return 0 };
    let Some(&addr_val) = ab.values.get(&addr) else {
        return 0;
    };

    let ty = type_from_code(type_);
    let result = builder.ins().load(ty, MemFlags::new(), addr_val, offset as i32);
    let id = ab.next_value_id;
    ab.next_value_id += 1;
    ab.values.insert(id, result);
    id
}

/// Store to memory.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_store(ctx: i64, value: i64, addr: i64, offset: i64) {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return };
    let Some(builder) = ab.builder.as_mut() else { return };
    let Some(&val) = ab.values.get(&value) else { return };
    let Some(&addr_val) = ab.values.get(&addr) else { return };

    builder.ins().store(MemFlags::new(), val, addr_val, offset as i32);
}

/// Allocate a stack slot.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_stack_slot(ctx: i64, size: i64, align: i64) -> i64 {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(builder) = ab.builder.as_mut() else { return 0 };

    let slot_data = StackSlotData::new(StackSlotKind::ExplicitSlot, size as u32, align as u8);
    let slot = builder.func.create_sized_stack_slot(slot_data);
    let id = ab.next_value_id;
    ab.next_value_id += 1;
    ab.stack_slots.insert(id, slot);
    id
}

/// Get address of a stack slot.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_stack_addr(ctx: i64, slot_handle: i64, offset: i64) -> i64 {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(builder) = ab.builder.as_mut() else { return 0 };
    let Some(&slot) = ab.stack_slots.get(&slot_handle) else {
        return 0;
    };

    let result = builder.ins().stack_addr(types::I64, slot, offset as i32);
    let id = ab.next_value_id;
    ab.next_value_id += 1;
    ab.values.insert(id, result);
    id
}

// ============================================================================
// Control Flow SFFI
// ============================================================================

/// Unconditional jump.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_jump(ctx: i64, block: i64) {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return };
    let Some(builder) = ab.builder.as_mut() else { return };
    let Some(&blk) = ab.blocks.get(&block) else { return };
    builder.ins().jump(blk, &[]);
}

/// Conditional branch.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_brif(ctx: i64, cond: i64, then_block: i64, else_block: i64) {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return };
    let Some(builder) = ab.builder.as_mut() else { return };
    let Some(&cond_val) = ab.values.get(&cond) else { return };
    let Some(&then_blk) = ab.blocks.get(&then_block) else {
        return;
    };
    let Some(&else_blk) = ab.blocks.get(&else_block) else {
        return;
    };
    builder.ins().brif(cond_val, then_blk, &[], else_blk, &[]);
}

/// Return with value.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_return(ctx: i64, value: i64) {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return };
    let Some(builder) = ab.builder.as_mut() else { return };
    let Some(&val) = ab.values.get(&value) else { return };
    builder.ins().return_(&[val]);
}

/// Return void.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_return_void(ctx: i64) {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return };
    let Some(builder) = ab.builder.as_mut() else { return };
    builder.ins().return_(&[]);
}

/// Trap (unreachable).
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_trap(ctx: i64, code: i64) {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return };
    let Some(builder) = ab.builder.as_mut() else { return };
    let trap_code = TrapCode::user(code as u8).unwrap_or(TrapCode::STACK_OVERFLOW);
    builder.ins().trap(trap_code);
}

// ============================================================================
// Function Call SFFI
// ============================================================================

#[no_mangle]
pub extern "C" fn rt_cranelift_call_args_clear(ctx: i64) {
    if let Some(ab) = ACTIVE_BUILDERS.lock().unwrap().get_mut(&ctx) {
        ab.call_args.clear();
    }
}

/// Diagnostic for a first-probe miss in `rt_cranelift_function_addr_in_func`.
/// A miss is expected for a function value naming a function defined in
/// another module: the caller declares the import and retries, so the miss is
/// recovered and stays silent unless SIMPLE_CRANELIFT_SFFI_DEBUG=1 is set
/// (doc/08_tracking/bug/cranelift_function_addr_probe_miss_diagnostic_2026-11-06.md).
fn report_function_addr_probe_miss(name: &str) {
    if std::env::var_os("SIMPLE_CRANELIFT_SFFI_DEBUG").is_some() {
        eprintln!("cranelift: function address missing declaration {name}");
    }
}

#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_function_addr_in_func(ctx: i64, name_ptr: i64, name_len: i64) -> i64 {
    let name = string_from_ptr(name_ptr, name_len);
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(builder) = ab.builder.as_mut() else { return 0 };
    let func_ref = if ab.is_jit {
        let mut modules = JIT_MODULES.lock().unwrap();
        let Some(module) = modules.get_mut(&ab.module_handle) else {
            return 0;
        };
        let Some(&func_id) = module.func_ids.get(&name) else {
            report_function_addr_probe_miss(&name);
            return 0;
        };
        module.module.declare_func_in_func(func_id, builder.func)
    } else {
        let mut modules = AOT_MODULES.lock().unwrap();
        let Some(module) = modules.get_mut(&ab.module_handle) else {
            return 0;
        };
        let Some(&func_id) = module.func_ids.get(&name) else {
            report_function_addr_probe_miss(&name);
            return 0;
        };
        module.module.declare_func_in_func(func_id, builder.func)
    };
    let value = builder.ins().func_addr(types::I64, func_ref);
    let id = ab.next_value_id;
    ab.next_value_id += 1;
    ab.values.insert(id, value);
    id
}

#[no_mangle]
pub extern "C" fn rt_cranelift_call_arg(ctx: i64, value_handle: i64) -> bool {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return false };
    let Some(&value) = ab.values.get(&value_handle) else {
        return false;
    };
    ab.call_args.push(value);
    true
}

/// Direct function call via FuncRef handle (from import_function).
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_call(ctx: i64, func_ref_handle: i64, args_ptr: i64, args_len: i64) -> i64 {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(&func_ref) = ab.func_refs.get(&func_ref_handle) else {
        let reason = format!("call missing func-ref handle {func_ref_handle} in {}", ab.func_name);
        eprintln!("cranelift: {reason}");
        record_module_failure(ab.module_handle, reason);
        return 0;
    };

    let mut args = if args_ptr == 0 {
        std::mem::take(&mut ab.call_args)
    } else {
        Vec::new()
    };
    if args_ptr != 0 && args_len > 0 {
        let arg_handles = std::slice::from_raw_parts(args_ptr as *const i64, args_len as usize);
        for &h in arg_handles {
            let Some(&val) = ab.values.get(&h) else {
                let reason = format!("call missing value handle {h} in {}", ab.func_name);
                eprintln!("cranelift: {reason}");
                record_module_failure(ab.module_handle, reason);
                return 0;
            };
            args.push(val);
        }
    }
    let Some(builder) = ab.builder.as_mut() else { return 0 };

    let inst = builder.ins().call(func_ref, &args);
    let results = builder.inst_results(inst);
    if results.is_empty() {
        0
    } else {
        let result = results[0];
        let id = ab.next_value_id;
        ab.next_value_id += 1;
        ab.values.insert(id, result);
        id
    }
}

/// Indirect function call through a pointer.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_call_indirect(
    ctx: i64,
    sig: i64,
    addr: i64,
    args_ptr: i64,
    args_len: i64,
) -> i64 {
    // Get signature first (separate lock)
    let signature = {
        let sigs = SIGNATURES.lock().unwrap();
        match sigs.get(&sig) {
            Some(s) => s.clone(),
            None => return 0,
        }
    };
    let owner = ACTIVE_BUILDERS.lock().unwrap().get(&ctx).map(|ab| ab.module_handle);
    if let Some(module) = owner {
        note_sig_use(sig, module);
    }

    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(&addr_val) = ab.values.get(&addr) else {
        return 0;
    };
    let mut args = if args_ptr == 0 {
        std::mem::take(&mut ab.call_args)
    } else {
        Vec::new()
    };
    if args_ptr != 0 && args_len > 0 {
        let arg_handles = std::slice::from_raw_parts(args_ptr as *const i64, args_len as usize);
        for &h in arg_handles {
            let Some(&val) = ab.values.get(&h) else { return 0 };
            args.push(val);
        }
    }
    let Some(builder) = ab.builder.as_mut() else { return 0 };
    let sig_ref = builder.import_signature(signature);

    let inst = builder.ins().call_indirect(sig_ref, addr_val, &args);
    let results = builder.inst_results(inst);
    if results.is_empty() {
        0
    } else {
        let result = results[0];
        let id = ab.next_value_id;
        ab.next_value_id += 1;
        ab.values.insert(id, result);
        id
    }
}

// ============================================================================
// Type Conversion SFFI
// ============================================================================

macro_rules! impl_conv {
    ($name:ident, $method:ident) => {
        #[no_mangle]
        pub unsafe extern "C" fn $name(ctx: i64, to_type: i64, value: i64) -> i64 {
            let mut active = ACTIVE_BUILDERS.lock().unwrap();
            let Some(ab) = active.get_mut(&ctx) else { return 0 };
            let Some(builder) = ab.builder.as_mut() else {
                return 0;
            };
            let Some(&val) = ab.values.get(&value) else {
                return 0;
            };
            let ty = type_from_code(to_type);
            let result = builder.ins().$method(ty, val);
            let id = ab.next_value_id;
            ab.next_value_id += 1;
            ab.values.insert(id, result);
            id
        }
    };
}

impl_conv!(rt_cranelift_sextend, sextend);
// Hand-written (not impl_conv!): idempotent on already-target-width values.
// The pure-Simple adapter widens cmp results with an unconditional uextend,
// and rt_cranelift_icmp/fcmp also widen internally — without this guard the
// second widen hits the verifier's same-width uextend rejection.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_uextend(ctx: i64, to_type: i64, value: i64) -> i64 {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(builder) = ab.builder.as_mut() else {
        return 0;
    };
    let Some(&val) = ab.values.get(&value) else {
        return 0;
    };
    let ty = type_from_code(to_type);
    if builder.func.dfg.value_type(val) == ty {
        return value;
    }
    let result = builder.ins().uextend(ty, val);
    let id = ab.next_value_id;
    ab.next_value_id += 1;
    ab.values.insert(id, result);
    id
}
impl_conv!(rt_cranelift_ireduce, ireduce);
impl_conv!(rt_cranelift_fcvt_to_sint, fcvt_to_sint);
impl_conv!(rt_cranelift_fcvt_to_uint, fcvt_to_uint);
impl_conv!(rt_cranelift_fcvt_from_sint, fcvt_from_sint);
impl_conv!(rt_cranelift_fcvt_from_uint, fcvt_from_uint);
impl_conv!(rt_cranelift_fpromote, fpromote);
impl_conv!(rt_cranelift_fdemote, fdemote);

/// Bitcast (reinterpret bits).
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_bitcast(ctx: i64, to_type: i64, value: i64) -> i64 {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(builder) = ab.builder.as_mut() else { return 0 };
    let Some(&val) = ab.values.get(&value) else { return 0 };
    let ty = type_from_code(to_type);
    let result = builder.ins().bitcast(ty, MemFlags::new(), val);
    let id = ab.next_value_id;
    ab.next_value_id += 1;
    ab.values.insert(id, result);
    id
}

// ============================================================================
// Block Parameters SFFI
// ============================================================================

/// Append a block parameter.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_append_block_param(ctx: i64, block: i64, type_: i64) -> i64 {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(builder) = ab.builder.as_mut() else { return 0 };
    let Some(&blk) = ab.blocks.get(&block) else { return 0 };

    let ty = type_from_code(type_);
    let value = builder.func.dfg.append_block_param(blk, ty);
    let id = ab.next_value_id;
    ab.next_value_id += 1;
    ab.values.insert(id, value);
    id
}

/// Get a block parameter value.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_block_param(ctx: i64, block: i64, index: i64) -> i64 {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return 0 };
    let Some(builder) = ab.builder.as_mut() else { return 0 };
    let Some(&blk) = ab.blocks.get(&block) else { return 0 };

    let params = builder.block_params(blk);
    if (index as usize) >= params.len() {
        return 0;
    }
    let value = params[index as usize];
    let id = ab.next_value_id;
    ab.next_value_id += 1;
    ab.values.insert(id, value);
    id
}

/// Append function parameters as block parameters to the entry block.
/// Convenience wrapper for append_block_params_for_function_params.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_append_func_params(ctx: i64, block: i64) {
    let mut active = ACTIVE_BUILDERS.lock().unwrap();
    let Some(ab) = active.get_mut(&ctx) else { return };
    let Some(builder) = ab.builder.as_mut() else { return };
    let Some(&blk) = ab.blocks.get(&block) else { return };
    builder.append_block_params_for_function_params(blk);
}

// ============================================================================
// JIT Execution SFFI
// ============================================================================

/// Get a function pointer from a JIT module.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_get_function_ptr(module: i64, name_ptr: i64, name_len: i64) -> i64 {
    if module_has_failure(module) { return 0; }
    let name = string_from_ptr(name_ptr, name_len);
    if name.is_empty() {
        return 0;
    }

    let modules = JIT_MODULES.lock().unwrap();
    if let Some(ctx) = modules.get(&module) {
        if let Some(&func_id) = ctx.func_ids.get(&name) {
            ctx.module.get_finalized_function(func_id) as i64
        } else {
            0
        }
    } else {
        0
    }
}

/// Call a JIT function pointer.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_call_function_ptr(ptr: i64, _args_ptr: i64, _args_len: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    // Simplified: assumes no-arg, i64-returning function
    let func: extern "C" fn() -> i64 = std::mem::transmute(ptr as *const ());
    func()
}

// ============================================================================
// Object File Generation SFFI
// ============================================================================

/// Create a new AOT (Object) module for ahead-of-time compilation.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_new_aot_module(name_ptr: i64, name_len: i64, target: i64) -> i64 {
    let name = string_from_ptr(name_ptr, name_len);
    if name.is_empty() {
        return 0;
    }

    let (_, isa) = match build_isa_and_triple(target) {
        Some(v) => v,
        None => return 0,
    };

    rt_cranelift_new_aot_module_impl(name, isa, false)
}

/// Create a new AOT module for an exact target triple.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_new_aot_module_triple(
    name_ptr: i64,
    name_len: i64,
    target_ptr: i64,
    target_len: i64,
) -> i64 {
    let name = string_from_ptr(name_ptr, name_len);
    if name.is_empty() || target_len < 0 || (target_len > 0 && target_ptr == 0) {
        return 0;
    }
    let target = string_from_ptr(target_ptr, target_len);
    let (_, isa) = match build_aot_isa_and_triple(&target) {
        Some(v) => v,
        None => return 0,
    };

    rt_cranelift_new_aot_module_impl(name, isa, false)
}

/// V2 constructor: comma-separated canonical positive features, generic CPU,
/// and an exact Cranelift optimization mode. Returns zero on any substitution.
#[no_mangle]
pub unsafe extern "C" fn spl_cranelift_new_aot_module_config_v2(
    name_ptr: i64,
    name_len: i64,
    target_ptr: i64,
    target_len: i64,
    cpu_ptr: i64,
    cpu_len: i64,
    opt_level: i64,
    features_ptr: i64,
    features_len: i64,
) -> i64 {
    let (name, target, cpu, features) = match (
        strict_abi_text(name_ptr, name_len, 256),
        strict_abi_text(target_ptr, target_len, 256),
        strict_abi_text(cpu_ptr, cpu_len, 64),
        strict_abi_text(features_ptr, features_len, 512),
    ) {
        (Some(name), Some(target), Some(cpu), Some(features)) => (name, target, cpu, features),
        _ => return 0,
    };
    if name.is_empty() || target.is_empty() || cpu != "generic" {
        return 0;
    }
    let opt = match cranelift_opt_setting(opt_level) {
        Some(opt) => opt,
        None => return 0,
    };
    let triple = match target.parse::<Triple>() {
        Ok(triple) if triple.to_string() == target => triple,
        _ => return 0,
    };
    let mut flags = settings::builder();
    if flags.set("opt_level", opt).is_err() || flags.set("is_pic", "true").is_err() {
        return 0;
    }
    if configure_target_stack_probes(&mut flags, &triple).is_none() {
        return 0;
    }
    let mut builder = match cranelift_codegen::isa::lookup(triple.clone()) {
        Ok(builder) => builder,
        Err(_) => return 0,
    };
    let mut requested_features = Vec::new();
    let mut enabled_flags = Vec::new();
    if !features.is_empty() {
        if triple.architecture != target_lexicon::Architecture::X86_64 {
            return 0;
        }
        for feature in features.split(',') {
            let flags = match cranelift_feature_flags(feature) {
                Some(flags) if !requested_features.contains(&feature) => flags,
                _ => return 0,
            };
            for flag in flags {
                if !enabled_flags.contains(flag) {
                    if builder.enable(flag).is_err() {
                        return 0;
                    }
                    enabled_flags.push(*flag);
                }
            }
            requested_features.push(feature);
        }
    }
    let isa = match builder.finish(settings::Flags::new(flags)) {
        Ok(isa) => isa,
        Err(_) => return 0,
    };
    if requested_features
        .iter()
        .any(|feature| !isa_has_effective_feature(isa.as_ref(), feature))
    {
        return 0;
    }
    rt_cranelift_new_aot_module_impl(name, isa, true)
}

/// Readback from the exact ISA retained by the live V2 object module.
/// 1=enabled, 0=disabled, -1=invalid feature or stale/V1 handle.
#[no_mangle]
pub unsafe extern "C" fn spl_cranelift_aot_isa_feature_v2(module: i64, feature_ptr: i64, feature_len: i64) -> i64 {
    let feature = match strict_abi_text(feature_ptr, feature_len, 32) {
        Some(feature) => feature,
        None => return -1,
    };
    if cranelift_feature_flags(&feature).is_none() {
        return -1;
    }
    let modules = AOT_MODULES.lock().unwrap();
    match modules
        .get(&module)
        .and_then(|context| context.configured_isa_v2.as_ref())
    {
        Some(isa) => i64::from(isa_has_effective_feature(isa.as_ref(), &feature)),
        None => -1,
    }
}

/// Readback of the exact optimization mode used to build a live V2 module.
#[no_mangle]
pub unsafe extern "C" fn spl_cranelift_aot_opt_level_v2(module: i64) -> i64 {
    let modules = AOT_MODULES.lock().unwrap();
    match modules
        .get(&module)
        .and_then(|context| context.configured_isa_v2.as_ref())
    {
        Some(isa) => match isa.flags().opt_level() {
            settings::OptLevel::None => 0,
            settings::OptLevel::SpeedAndSize => 1,
            settings::OptLevel::Speed => 2,
        },
        None => -1,
    }
}

fn rt_cranelift_new_aot_module_impl(
    name: String,
    isa: std::sync::Arc<dyn cranelift_codegen::isa::TargetIsa>,
    configured_v2: bool,
) -> i64 {
    let configured_isa_v2 = if configured_v2 { Some(isa.clone()) } else { None };
    let mut builder = match ObjectBuilder::new(isa, name, cranelift_module::default_libcall_names()) {
        Ok(b) => b,
        Err(_) => return 0,
    };
    builder.per_function_section(true).per_data_object_section(true);

    let module = ObjectModule::new(builder);
    let handle = next_handle();

    MODULE_FAILURES.lock().unwrap().insert(handle, None);
    AOT_MODULES.lock().unwrap().insert(
        handle,
        ObjectModuleContext {
            module,
            func_ids: HashMap::new(),
            configured_isa_v2,
            comdat_funcs: Vec::new(),
        },
    );
    handle
}

/// Emit an object file from an AOT module.
#[cfg(not(compiler_backfill))]
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_emit_object(module: i64, path: RuntimeValue) -> bool {
    let path_str = match extract_string(path) {
        Some(s) => s,
        None => return false,
    };

    rt_cranelift_emit_object_impl(module, &path_str)
}

/// Emit an object file from an AOT module using a raw string slice.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_emit_object_raw(module: i64, path_ptr: i64, path_len: i64) -> bool {
    let path = string_from_ptr(path_ptr, path_len);
    if path.is_empty() {
        return false;
    }

    rt_cranelift_emit_object_impl(module, &path)
}

fn rt_cranelift_emit_object_impl(module: i64, path: &str) -> bool {
    // Refuse before consuming the module or touching a pre-existing output.
    if module_has_failure(module) { return false; }
    let mut aot_modules = AOT_MODULES.lock().unwrap();
    if let Some(ctx) = aot_modules.remove(&module) {
        let comdat_funcs = ctx.comdat_funcs;
        let mut product = ctx.module.finish();
        for id in comdat_funcs {
            if !add_function_comdat(&mut product, id) {
                return false;
            }
        }
        let bytes = product.emit().unwrap_or_default();
        if bytes.is_empty() {
            return false;
        }
        std::fs::write(path, bytes).is_ok()
    } else {
        false
    }
}

/// Define a function in an AOT module.
#[no_mangle]
pub unsafe extern "C" fn rt_cranelift_aot_define_function(
    module: i64,
    _name_ptr: i64,
    _name_len: i64,
    ctx: i64,
) -> bool {
    let finished = FINISHED_FUNCS.lock().unwrap().remove(&ctx);
    let Some(finished) = finished else { return false };
    if module_has_failure(module) || module_has_failure(finished.module_handle) { return false; }
    let name = finished.name;

    let mut modules = AOT_MODULES.lock().unwrap();
    let Some(mod_ctx) = modules.get_mut(&module) else {
        return false;
    };

    let func_id_result = mod_ctx
        .module
        .declare_function(&name, Linkage::Export, &finished.ctx.func.signature);

    match func_id_result {
        Ok(id) => {
            let mut ctx = finished.ctx;
            match super::shared::define_function_aligned(&mut mod_ctx.module, id, &mut ctx) {
                Ok(_) => {
                    mod_ctx.func_ids.insert(name, id);
                    true
                }
                Err(e) => {
                    eprintln!("cranelift: AOT define_function error: {}", describe_module_error(&e));
                    false
                }
            }
        }
        Err(e) => {
            eprintln!("cranelift: AOT declare_function error: {}", e);
            false
        }
    }
}

// ============================================================================
// Module Registration
// ============================================================================

/// Register all Cranelift SFFI functions with the JIT module.
/// Symbol names match the Simple `extern fn` declarations in src/lib/nogc_sync_mut/ffi/codegen.spl.
/// Some use `rt_` prefix (with Simple wrappers), some use bare `cranelift_` names (direct extern).
pub fn register_cranelift_sffi_functions(builder: &mut JITBuilder) {
    // Module management (rt_ prefix — have Simple wrappers)
    builder.symbol("rt_cranelift_new_module", rt_cranelift_new_module as *const u8);
    builder.symbol("rt_cranelift_new_aot_module", rt_cranelift_new_aot_module as *const u8);
    builder.symbol(
        "rt_cranelift_new_aot_module_triple",
        rt_cranelift_new_aot_module_triple as *const u8,
    );
    builder.symbol(
        "spl_cranelift_new_aot_module_config_v2",
        spl_cranelift_new_aot_module_config_v2 as *const u8,
    );
    builder.symbol(
        "spl_cranelift_aot_isa_feature_v2",
        spl_cranelift_aot_isa_feature_v2 as *const u8,
    );
    builder.symbol(
        "spl_cranelift_aot_opt_level_v2",
        spl_cranelift_aot_opt_level_v2 as *const u8,
    );
    builder.symbol(
        "rt_cranelift_finalize_module",
        rt_cranelift_finalize_module as *const u8,
    );
    builder.symbol("cranelift_free_module", rt_cranelift_free_module as *const u8);

    // Signature building (bare names — direct extern in Simple)
    builder.symbol("cranelift_new_signature", rt_cranelift_new_signature as *const u8);
    builder.symbol("cranelift_sig_add_param", rt_cranelift_sig_add_param as *const u8);
    builder.symbol("cranelift_sig_set_return", rt_cranelift_sig_set_return as *const u8);

    // Function declaration (rt_ prefix — new functions with Simple wrappers)
    builder.symbol(
        "rt_cranelift_declare_function",
        rt_cranelift_declare_function as *const u8,
    );
    builder.symbol(
        "rt_cranelift_import_function",
        rt_cranelift_import_function as *const u8,
    );

    // Function building (rt_ prefix — Simple has wrapper for text→ptr/len)
    builder.symbol("rt_cranelift_begin_function", rt_cranelift_begin_function as *const u8);
    builder.symbol("cranelift_end_function", rt_cranelift_end_function as *const u8);
    builder.symbol("cranelift_define_function", rt_cranelift_define_function as *const u8);

    // Block management (bare names — direct extern in Simple)
    builder.symbol("cranelift_create_block", rt_cranelift_create_block as *const u8);
    builder.symbol("cranelift_switch_to_block", rt_cranelift_switch_to_block as *const u8);
    builder.symbol("cranelift_seal_block", rt_cranelift_seal_block as *const u8);
    builder.symbol("cranelift_seal_all_blocks", rt_cranelift_seal_all_blocks as *const u8);

    // Values (bare names except rt_cranelift_null)
    builder.symbol("cranelift_iconst", rt_cranelift_iconst as *const u8);
    builder.symbol("cranelift_fconst", rt_cranelift_fconst as *const u8);
    builder.symbol("cranelift_bconst", rt_cranelift_bconst as *const u8);
    builder.symbol("rt_cranelift_null", rt_cranelift_null as *const u8);

    // Integer arithmetic (bare names except rt_ prefixed ones)
    builder.symbol("cranelift_iadd", rt_cranelift_iadd as *const u8);
    builder.symbol("cranelift_isub", rt_cranelift_isub as *const u8);
    builder.symbol("cranelift_imul", rt_cranelift_imul as *const u8);
    builder.symbol("cranelift_sdiv", rt_cranelift_sdiv as *const u8);
    builder.symbol("rt_cranelift_udiv", rt_cranelift_udiv as *const u8);
    builder.symbol("cranelift_srem", rt_cranelift_srem as *const u8);
    builder.symbol("rt_cranelift_urem", rt_cranelift_urem as *const u8);

    // Float arithmetic (rt_ prefix — have Simple wrappers)
    builder.symbol("rt_cranelift_fadd", rt_cranelift_fadd as *const u8);
    builder.symbol("rt_cranelift_fsub", rt_cranelift_fsub as *const u8);
    builder.symbol("rt_cranelift_fmul", rt_cranelift_fmul as *const u8);
    builder.symbol("rt_cranelift_fdiv", rt_cranelift_fdiv as *const u8);

    // Bitwise (bare names except rt_cranelift_ushr)
    builder.symbol("cranelift_band", rt_cranelift_band as *const u8);
    builder.symbol("cranelift_bor", rt_cranelift_bor as *const u8);
    builder.symbol("cranelift_bxor", rt_cranelift_bxor as *const u8);
    builder.symbol("cranelift_bnot", rt_cranelift_bnot as *const u8);
    builder.symbol("cranelift_ishl", rt_cranelift_ishl as *const u8);
    builder.symbol("cranelift_sshr", rt_cranelift_sshr as *const u8);
    builder.symbol("rt_cranelift_ushr", rt_cranelift_ushr as *const u8);

    // Comparison (bare cranelift_icmp, rt_ for fcmp)
    builder.symbol("cranelift_icmp", rt_cranelift_icmp as *const u8);
    builder.symbol("rt_cranelift_fcmp", rt_cranelift_fcmp as *const u8);

    // Memory (bare names)
    builder.symbol("cranelift_load", rt_cranelift_load as *const u8);
    builder.symbol("cranelift_store", rt_cranelift_store as *const u8);
    builder.symbol("cranelift_stack_slot", rt_cranelift_stack_slot as *const u8);
    builder.symbol("cranelift_stack_addr", rt_cranelift_stack_addr as *const u8);

    // Control flow (bare jump/return/return_void, rt_ for brif/trap)
    builder.symbol("cranelift_jump", rt_cranelift_jump as *const u8);
    builder.symbol("rt_cranelift_brif", rt_cranelift_brif as *const u8);
    builder.symbol("cranelift_return", rt_cranelift_return as *const u8);
    builder.symbol("cranelift_return_void", rt_cranelift_return_void as *const u8);
    builder.symbol("rt_cranelift_trap", rt_cranelift_trap as *const u8);

    // Function calls (bare names)
    builder.symbol(
        "rt_cranelift_call_args_clear",
        rt_cranelift_call_args_clear as *const u8,
    );
    builder.symbol("rt_cranelift_call_arg", rt_cranelift_call_arg as *const u8);
    builder.symbol("cranelift_call", rt_cranelift_call as *const u8);
    builder.symbol("cranelift_call_indirect", rt_cranelift_call_indirect as *const u8);

    // Type conversion (rt_ prefix — have Simple wrappers)
    builder.symbol("rt_cranelift_sextend", rt_cranelift_sextend as *const u8);
    builder.symbol("rt_cranelift_uextend", rt_cranelift_uextend as *const u8);
    builder.symbol("rt_cranelift_ireduce", rt_cranelift_ireduce as *const u8);
    builder.symbol("rt_cranelift_fcvt_to_sint", rt_cranelift_fcvt_to_sint as *const u8);
    builder.symbol("rt_cranelift_fcvt_to_uint", rt_cranelift_fcvt_to_uint as *const u8);
    builder.symbol("rt_cranelift_fcvt_from_sint", rt_cranelift_fcvt_from_sint as *const u8);
    builder.symbol("rt_cranelift_fcvt_from_uint", rt_cranelift_fcvt_from_uint as *const u8);
    builder.symbol("rt_cranelift_fpromote", rt_cranelift_fpromote as *const u8);
    builder.symbol("rt_cranelift_fdemote", rt_cranelift_fdemote as *const u8);
    builder.symbol("cranelift_bitcast", rt_cranelift_bitcast as *const u8);

    // Block parameters (rt_ for append_block_param, bare for block_param)
    builder.symbol(
        "rt_cranelift_append_block_param",
        rt_cranelift_append_block_param as *const u8,
    );
    builder.symbol("cranelift_block_param", rt_cranelift_block_param as *const u8);
    builder.symbol(
        "rt_cranelift_append_func_params",
        rt_cranelift_append_func_params as *const u8,
    );

    // JIT execution (rt_ for get_function_ptr, bare for call_function_ptr)
    builder.symbol(
        "rt_cranelift_get_function_ptr",
        rt_cranelift_get_function_ptr as *const u8,
    );
    builder.symbol(
        "cranelift_call_function_ptr",
        rt_cranelift_call_function_ptr as *const u8,
    );

    // Object file generation / AOT compilation
    #[cfg(not(compiler_backfill))]
    builder.symbol("rt_cranelift_emit_object", rt_cranelift_emit_object as *const u8);
    builder.symbol(
        "rt_cranelift_emit_object_raw",
        rt_cranelift_emit_object_raw as *const u8,
    );
    builder.symbol(
        "rt_cranelift_aot_define_function",
        rt_cranelift_aot_define_function as *const u8,
    );

    // Data / string constants (rt_ prefix — have Simple wrappers)
    builder.symbol(
        "rt_cranelift_declare_string_data",
        rt_cranelift_declare_string_data as *const u8,
    );
    builder.symbol(
        "rt_cranelift_declare_global_data",
        rt_cranelift_declare_global_data as *const u8,
    );
    builder.symbol(
        "rt_cranelift_declare_global_data_v2",
        rt_cranelift_declare_global_data_v2 as *const u8,
    );
    builder.symbol(
        "rt_cranelift_data_addr_in_func",
        rt_cranelift_data_addr_in_func as *const u8,
    );
    builder.symbol(
        "rt_cranelift_function_addr_in_func",
        rt_cranelift_function_addr_in_func as *const u8,
    );
}

#[cfg(test)]
#[path = "cranelift_stack_probe_tests.rs"]
mod stack_probe_tests;

#[cfg(all(test, any(target_arch = "x86_64", target_arch = "aarch64")))]
mod tests {
    use super::*;

    // JIT modules must match the host ISA (build_jit_isa_and_triple refuses
    // cross targets); AOT tests below keep their explicit x86_64 target.
    #[cfg(target_arch = "x86_64")]
    const JIT_HOST_TARGET: i64 = CL_TARGET_X86_64;
    #[cfg(target_arch = "aarch64")]
    const JIT_HOST_TARGET: i64 = CL_TARGET_AARCH64;

    #[test]
    fn test_create_and_free_module() {
        unsafe {
            let name = "test_module";
            let handle = rt_cranelift_new_module(name.as_ptr() as i64, name.len() as i64, JIT_HOST_TARGET);
            assert!(handle > 0);
            rt_cranelift_free_module(handle);
        }
    }

    #[test]
    fn test_create_signature() {
        unsafe {
            let handle = rt_cranelift_new_signature(0);
            assert!(handle > 0);
            rt_cranelift_sig_add_param(handle, CL_TYPE_I64);
            rt_cranelift_sig_set_return(handle, CL_TYPE_I64);
        }
    }

    #[test]
    fn test_build_simple_function() {
        unsafe {
            // Create module
            let mod_name = "test_build";
            let module = rt_cranelift_new_module(mod_name.as_ptr() as i64, mod_name.len() as i64, JIT_HOST_TARGET);
            assert!(module > 0);

            // Create signature: () -> i64
            let sig = rt_cranelift_new_signature(0); // SystemV
            rt_cranelift_sig_set_return(sig, CL_TYPE_I64);

            // Begin function
            let fname = "test_fn";
            let ctx = rt_cranelift_begin_function(module, fname.as_ptr() as i64, fname.len() as i64, sig);
            assert!(ctx > 0);

            // Create entry block
            let entry = rt_cranelift_create_block(ctx);
            assert!(entry > 0);
            rt_cranelift_switch_to_block(ctx, entry);
            rt_cranelift_seal_block(ctx, entry);

            // Return constant 42
            let val = rt_cranelift_iconst(ctx, CL_TYPE_I64, 42);
            assert!(val > 0);
            rt_cranelift_return(ctx, val);

            // End and define
            let func_id = rt_cranelift_end_function(ctx);
            assert!(func_id > 0);
            let ok = rt_cranelift_define_function(module, func_id, ctx);
            assert!(ok);

            // Finalize module
            rt_cranelift_finalize_module(module);

            // Get function pointer and call it
            let fptr = rt_cranelift_get_function_ptr(module, fname.as_ptr() as i64, fname.len() as i64);
            assert!(fptr != 0);
            let func: extern "C" fn() -> i64 = std::mem::transmute(fptr as *const ());
            assert_eq!(func(), 42);

            rt_cranelift_free_module(module);
        }
    }

    #[test]
    fn test_aot_module() {
        unsafe {
            let name = "test_aot";
            let handle = rt_cranelift_new_aot_module(name.as_ptr() as i64, name.len() as i64, CL_TARGET_X86_64);
            assert!(handle > 0);
            rt_cranelift_free_module(handle);
        }
    }

    #[test]
    fn test_configured_aot_isa_readback_is_bound_to_emitted_object() {
        use object::Object;

        unsafe {
            let name = "configured_aot";
            let target = "x86_64-unknown-linux-gnu";
            let cpu = "generic";
            let features = "avx2";
            let create = |features: &str, cpu: &str, opt: i64| {
                spl_cranelift_new_aot_module_config_v2(
                    name.as_ptr() as i64,
                    name.len() as i64,
                    target.as_ptr() as i64,
                    target.len() as i64,
                    cpu.as_ptr() as i64,
                    cpu.len() as i64,
                    opt,
                    features.as_ptr() as i64,
                    features.len() as i64,
                )
            };
            // A raw has_* bit alone is insufficient for Cranelift's use_*
            // predicates. This is the regression the provider readback guards.
            for (feature, lone_flag) in [("avx2", "has_avx2"), ("fma", "has_fma"), ("sse4.2", "has_sse42")] {
                let mut builder = cranelift_codegen::isa::lookup(target.parse::<Triple>().unwrap()).unwrap();
                builder.enable(lone_flag).unwrap();
                let isa = builder.finish(settings::Flags::new(settings::builder())).unwrap();
                assert!(!isa_has_effective_feature(isa.as_ref(), feature));
            }
            assert_eq!(create("unknown", cpu, 2), 0);
            assert_eq!(create("avx2,avx2", cpu, 2), 0);
            assert_eq!(create(features, "native", 2), 0);
            assert_eq!(create(features, cpu, 3), 0);

            let v1 = rt_cranelift_new_aot_module_triple(
                name.as_ptr() as i64,
                name.len() as i64,
                target.as_ptr() as i64,
                target.len() as i64,
            );
            assert!(v1 > 0);
            assert_eq!(
                spl_cranelift_aot_isa_feature_v2(v1, features.as_ptr() as i64, features.len() as i64),
                -1
            );
            rt_cranelift_free_module(v1);

            let module = create(features, cpu, 2);
            assert!(module > 0);
            assert_eq!(
                spl_cranelift_aot_isa_feature_v2(module, features.as_ptr() as i64, features.len() as i64),
                1
            );
            let avx = "avx";
            assert_eq!(
                spl_cranelift_aot_isa_feature_v2(module, avx.as_ptr() as i64, avx.len() as i64),
                1
            );
            assert_eq!(spl_cranelift_aot_opt_level_v2(module), 2);
            let temp_dir = tempfile::tempdir().unwrap();
            let path = temp_dir.path().join("configured.o");
            let path = path.to_string_lossy();
            assert!(rt_cranelift_emit_object_raw(
                module,
                path.as_ptr() as i64,
                path.len() as i64
            ));
            let bytes = std::fs::read(path.as_ref()).unwrap();
            let object = object::File::parse(bytes.as_slice()).unwrap();
            assert_eq!(object.architecture(), object::Architecture::X86_64);
            assert_eq!(object.format(), object::BinaryFormat::Elf);
            assert_eq!(
                spl_cranelift_aot_isa_feature_v2(module, features.as_ptr() as i64, features.len() as i64),
                -1
            );
            assert_eq!(spl_cranelift_aot_opt_level_v2(module), -1);
        }
    }

    #[test]
    fn test_configured_fma_isa_lowers_a_real_function() {
        use object::{Object, ObjectSection, ObjectSymbol};

        for enabled in [true, false] {
            unsafe {
                let name = "configured_fma";
                let target = "x86_64-unknown-linux-gnu";
                let cpu = "generic";
                let feature = if enabled { "fma" } else { "" };
                let queried_feature = "fma";
                let module = spl_cranelift_new_aot_module_config_v2(
                    name.as_ptr() as i64,
                    name.len() as i64,
                    target.as_ptr() as i64,
                    target.len() as i64,
                    cpu.as_ptr() as i64,
                    cpu.len() as i64,
                    2,
                    feature.as_ptr() as i64,
                    feature.len() as i64,
                );
                assert!(module > 0);
                assert_eq!(
                    spl_cranelift_aot_isa_feature_v2(module, queried_feature.as_ptr() as i64, queried_feature.len() as i64),
                    i64::from(enabled)
                );
                {
                    let mut modules = AOT_MODULES.lock().unwrap();
                    let object_module = &mut modules.get_mut(&module).unwrap().module;
                    let mut signature = object_module.make_signature();
                    for _ in 0..3 {
                        signature.params.push(AbiParam::new(types::F64));
                    }
                    signature.returns.push(AbiParam::new(types::F64));
                    let func_id = object_module
                        .declare_function("fma_probe", Linkage::Export, &signature)
                        .unwrap();
                    let mut context = object_module.make_context();
                    context.func.signature = signature;
                    let mut builder_context = FunctionBuilderContext::new();
                    let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
                    let entry = builder.create_block();
                    builder.append_block_params_for_function_params(entry);
                    builder.switch_to_block(entry);
                    builder.seal_block(entry);
                    let arg0 = builder.block_params(entry)[0];
                    let arg1 = builder.block_params(entry)[1];
                    let arg2 = builder.block_params(entry)[2];
                    let result = builder.ins().fma(arg0, arg1, arg2);
                    builder.ins().return_(&[result]);
                    builder.finalize();
                    object_module.define_function(func_id, &mut context).unwrap();
                    object_module.clear_context(&mut context);
                }
                let temp_dir = tempfile::tempdir().unwrap();
                let path = temp_dir.path().join("fma.o");
                let path = path.to_string_lossy();
                assert!(rt_cranelift_emit_object_raw(
                    module,
                    path.as_ptr() as i64,
                    path.len() as i64
                ));
                let bytes = std::fs::read(path.as_ref()).unwrap();
                let object = object::File::parse(bytes.as_slice()).unwrap();
                assert_eq!(object.architecture(), object::Architecture::X86_64);
                assert_eq!(object.format(), object::BinaryFormat::Elf);
                // ObjectModule may combine functions in .text. The function symbol,
                // its section and its byte range define the contract, not a section name.
                let symbol = object
                    .symbols()
                    .find(|symbol| symbol.name() == Ok("fma_probe"))
                    .unwrap();
                assert!(symbol.is_definition());
                assert_eq!(symbol.kind(), object::SymbolKind::Text);
                assert!(symbol.size() > 0);
                let section = object.section_by_index(symbol.section_index().unwrap()).unwrap();
                assert_eq!(section.kind(), object::SectionKind::Text);
                let start = symbol.address().checked_sub(section.address()).unwrap();
                let end = start.checked_add(symbol.size()).unwrap();
                let code = section
                    .data()
                    .unwrap()
                    .get(usize::try_from(start).unwrap()..usize::try_from(end).unwrap())
                    .unwrap();
                // VEX.128.66.0F38.W1 VFMADD{132,213,231}SD, including ModRM.
                let native_fma = code.windows(5).any(|bytes| {
                    bytes[0] == 0xc4
                        && bytes[1] & 0x1f == 2
                        && bytes[2] & 0x87 == 0x81
                        && matches!(bytes[3], 0x99 | 0xa9 | 0xb9)
                });
                assert_eq!(
                    native_fma, enabled,
                    "feature request must control emitted FMA instructions"
                );
                let fma_libcall = section.relocations().any(|(offset, relocation)| {
                    if !(start..end).contains(&offset) {
                        return false;
                    }
                    let object::RelocationTarget::Symbol(index) = relocation.target() else {
                        return false;
                    };
                    object.symbol_by_index(index).unwrap().name() == Ok("fma")
                });
                assert_eq!(
                    fma_libcall, !enabled,
                    "generic ISA must retain the fused-operation libcall"
                );
            }
        }
    }

    /// Regression for doc/08_tracking/bug/cranelift_aot_functions_byte_aligned_2026-11-07.md:
    /// every AOT function must land at a 16-byte-aligned address (its per-function
    /// text section must carry >= 16 alignment, and the symbol offset inside it
    /// must be 16-aligned). Before the fix x86_64 sections were 1-byte aligned
    /// (`IMAGE_SCN_ALIGN_1BYTES` on COFF).
    #[test]
    fn test_aot_functions_are_16_byte_aligned() {
        use object::{Object, ObjectSection, ObjectSymbol, SymbolSection};

        for target in ["x86_64-unknown-linux-gnu", "x86_64-pc-windows-gnu", "aarch64-unknown-linux-gnu"] {
            unsafe {
                let name = "fn_align_probe";
                let cpu = "generic";
                let module = spl_cranelift_new_aot_module_config_v2(
                    name.as_ptr() as i64,
                    name.len() as i64,
                    target.as_ptr() as i64,
                    target.len() as i64,
                    cpu.as_ptr() as i64,
                    cpu.len() as i64,
                    2,
                    0,
                    0,
                );
                assert!(module > 0, "{target}: module");
                // Different immediates give different body lengths, so an
                // unaligned layout cannot be aligned by accident.
                let values: [i64; 5] = [1, 0x1234_5678_9abc, -7, 300, 0x7fff_ffff_ffff];
                for (i, value) in values.iter().enumerate() {
                    let fname = format!("fnalign_{i}");
                    let sig = rt_cranelift_new_signature(0);
                    rt_cranelift_sig_set_return(sig, CL_TYPE_I64);
                    let ctx = rt_cranelift_begin_function(module, fname.as_ptr() as i64, fname.len() as i64, sig);
                    assert!(ctx > 0, "{target}: begin {fname}");
                    let block = rt_cranelift_create_block(ctx);
                    rt_cranelift_switch_to_block(ctx, block);
                    rt_cranelift_seal_block(ctx, block);
                    let v = rt_cranelift_iconst(ctx, CL_TYPE_I64, *value);
                    rt_cranelift_return(ctx, v);
                    let finished = rt_cranelift_end_function(ctx);
                    assert!(finished > 0, "{target}: end {fname}");
                    assert!(rt_cranelift_aot_define_function(module, 0, 0, finished), "{target}: define {fname}");
                }
                let temp_dir = tempfile::tempdir().unwrap();
                let path = temp_dir.path().join("fnalign.o");
                let path = path.to_string_lossy();
                assert!(rt_cranelift_emit_object_raw(module, path.as_ptr() as i64, path.len() as i64));
                let bytes = std::fs::read(path.as_ref()).unwrap();
                let object = object::File::parse(bytes.as_slice()).unwrap();
                let mut checked = 0;
                for symbol in object.symbols() {
                    let sym_name = symbol.name().unwrap_or("");
                    if !sym_name.trim_start_matches('_').starts_with("fnalign_") {
                        continue;
                    }
                    let SymbolSection::Section(index) = symbol.section() else {
                        panic!("{target}: {sym_name} not defined in a section");
                    };
                    let section = object.section_by_index(index).unwrap();
                    assert!(
                        section.align() >= 16,
                        "{target}: section of {sym_name} has alignment {}",
                        section.align()
                    );
                    assert_eq!(symbol.address() % 16, 0, "{target}: {sym_name} at {:#x}", symbol.address());
                    checked += 1;
                }
                assert_eq!(checked, values.len(), "{target}: checked symbols");
                rt_cranelift_free_module(module);
            }
        }
    }

    #[test]
    fn test_emit_object_raw() {
        unsafe {
            let name = "test_emit_object_raw";
            let module = rt_cranelift_new_aot_module(name.as_ptr() as i64, name.len() as i64, CL_TARGET_X86_64);
            assert!(module > 0);

            let temp_dir = tempfile::tempdir().unwrap();
            let path = temp_dir.path().join("test.o");
            let path = path.to_string_lossy();
            assert!(rt_cranelift_emit_object_raw(
                module,
                path.as_ptr() as i64,
                path.len() as i64,
            ));
            assert!(!std::fs::read(path.as_ref()).unwrap().is_empty());
        }
    }

    #[test]
    fn test_aot_sffi_emits_discardable_function_sections() {
        use object::{Object, ObjectSection};

        unsafe {
            let module_name = "test_aot_sections";
            let module =
                rt_cranelift_new_aot_module(module_name.as_ptr() as i64, module_name.len() as i64, CL_TARGET_X86_64);
            assert!(module > 0);

            for (name, value) in [("first", 1), ("second", 2)] {
                let sig = rt_cranelift_new_signature(0);
                rt_cranelift_sig_set_return(sig, CL_TYPE_I64);
                let ctx = rt_cranelift_begin_function(module, name.as_ptr() as i64, name.len() as i64, sig);
                let entry = rt_cranelift_create_block(ctx);
                rt_cranelift_switch_to_block(ctx, entry);
                rt_cranelift_seal_block(ctx, entry);
                let result = rt_cranelift_iconst(ctx, CL_TYPE_I64, value);
                rt_cranelift_return(ctx, result);
                assert!(rt_cranelift_end_function(ctx) > 0);
                assert!(rt_cranelift_aot_define_function(
                    module,
                    name.as_ptr() as i64,
                    name.len() as i64,
                    ctx
                ));
            }

            let temp_dir = tempfile::tempdir().unwrap();
            let path = temp_dir.path().join("sections.o");
            let path = path.to_string_lossy();
            assert!(rt_cranelift_emit_object_raw(
                module,
                path.as_ptr() as i64,
                path.len() as i64,
            ));
            let bytes = std::fs::read(path.as_ref()).unwrap();
            let file = object::File::parse(bytes.as_slice()).unwrap();
            let text_sections = file
                .sections()
                .filter(|section| section.name().unwrap_or("").starts_with(".text"))
                .count();
            assert!(text_sections >= 2, "expected one discardable text section per function");
        }
    }

    #[test]
    fn test_aot_target_triple_controls_object_format() {
        use object::Object;

        unsafe {
            let name = "target_triple";
            let temp_dir = tempfile::tempdir().unwrap();

            for (target, file_name, format, architecture) in [
                (
                    "aarch64-pc-windows-msvc",
                    "windows_arm64.obj",
                    object::BinaryFormat::Coff,
                    object::Architecture::Aarch64,
                ),
                (
                    "aarch64-unknown-linux-gnu",
                    "linux_aarch64.o",
                    object::BinaryFormat::Elf,
                    object::Architecture::Aarch64,
                ),
                (
                    "aarch64-unknown-none-elf",
                    "simpleos_aarch64.o",
                    object::BinaryFormat::Elf,
                    object::Architecture::Aarch64,
                ),
                (
                    "riscv64gc-unknown-none-elf",
                    "simpleos_riscv64.o",
                    object::BinaryFormat::Elf,
                    object::Architecture::Riscv64,
                ),
            ] {
                let module = rt_cranelift_new_aot_module_triple(
                    name.as_ptr() as i64,
                    name.len() as i64,
                    target.as_ptr() as i64,
                    target.len() as i64,
                );
                assert!(module > 0, "target rejected: {target}");
                let path = temp_dir.path().join(file_name);
                let path = path.to_string_lossy();
                assert!(rt_cranelift_emit_object_raw(
                    module,
                    path.as_ptr() as i64,
                    path.len() as i64,
                ));
                let bytes = std::fs::read(path.as_ref()).unwrap();
                let file = object::File::parse(bytes.as_slice()).unwrap();
                assert_eq!(file.format(), format);
                assert_eq!(file.architecture(), architecture);
                if format == object::BinaryFormat::Coff {
                    assert_eq!(u16::from_le_bytes([bytes[0], bytes[1]]), 0xaa64);
                } else {
                    assert_eq!(bytes[4], 2);
                    assert_eq!(u16::from_le_bytes([bytes[16], bytes[17]]), 1);
                }
            }

            assert_eq!(
                rt_cranelift_new_aot_module_triple(name.as_ptr() as i64, name.len() as i64, 0, 1),
                0,
            );
            assert_eq!(
                rt_cranelift_new_aot_module_triple(name.as_ptr() as i64, name.len() as i64, 0, -1),
                0,
            );
            let invalid = "not-a-target-triple";
            assert_eq!(
                rt_cranelift_new_aot_module_triple(
                    name.as_ptr() as i64,
                    name.len() as i64,
                    invalid.as_ptr() as i64,
                    invalid.len() as i64,
                ),
                0,
            );
        }
    }

    /// Direct mechanism test for the string-constant data-object SFFI
    /// (rt_cranelift_declare_string_data + rt_cranelift_data_addr_in_func),
    /// independent of the Simple-side adapter/seed pipeline. Builds a
    /// JIT-compiled `() -> i64` function that returns the address of a
    /// declared "hello" data object, calls it, and reads the bytes back
    /// through the *returned pointer* -- not just asserting the handle is
    /// nonzero, which wouldn't catch a wrong/garbage data-reloc (the
    /// documented failure mode for this bug).
    #[test]
    fn test_string_data_constant_roundtrip() {
        unsafe {
            let mod_name = "test_str_const";
            let module = rt_cranelift_new_module(mod_name.as_ptr() as i64, mod_name.len() as i64, JIT_HOST_TARGET);
            assert!(module > 0);

            let content = b"hello";
            let data_id = rt_cranelift_declare_string_data(module, content.as_ptr() as i64, content.len() as i64);
            assert!(data_id > 0, "declare_string_data should return a nonzero handle");

            // Dedup check: declaring identical content again must return the same handle.
            let data_id2 = rt_cranelift_declare_string_data(module, content.as_ptr() as i64, content.len() as i64);
            assert_eq!(
                data_id, data_id2,
                "identical content should be content-addressed/deduped"
            );

            let sig = rt_cranelift_new_signature(0); // SystemV
            rt_cranelift_sig_set_return(sig, CL_TYPE_I64);

            let fname = "get_str_addr";
            let ctx = rt_cranelift_begin_function(module, fname.as_ptr() as i64, fname.len() as i64, sig);
            assert!(ctx > 0);

            let entry = rt_cranelift_create_block(ctx);
            rt_cranelift_switch_to_block(ctx, entry);
            rt_cranelift_seal_block(ctx, entry);

            let addr_val = rt_cranelift_data_addr_in_func(ctx, data_id);
            assert!(addr_val > 0, "data_addr_in_func should return a nonzero value handle");
            rt_cranelift_return(ctx, addr_val);

            let func_id = rt_cranelift_end_function(ctx);
            assert!(func_id > 0);
            let ok = rt_cranelift_define_function(module, func_id, ctx);
            assert!(ok);

            rt_cranelift_finalize_module(module);

            let fptr = rt_cranelift_get_function_ptr(module, fname.as_ptr() as i64, fname.len() as i64);
            assert!(fptr != 0);
            let func: extern "C" fn() -> i64 = std::mem::transmute(fptr as *const ());
            let returned_addr = func();
            assert_ne!(returned_addr, 0, "returned data address must not be null");

            // Dereference the *actual returned pointer* and verify the real bytes,
            // not just that some nonzero handle came back.
            let bytes = std::slice::from_raw_parts(returned_addr as *const u8, content.len());
            assert_eq!(
                bytes, content,
                "data at the returned address must be the exact declared bytes"
            );

            rt_cranelift_free_module(module);
        }
    }

    #[test]
    fn test_mutable_global_data_roundtrip() {
        unsafe {
            let module_name = "test_mutable_global";
            let module =
                rt_cranelift_new_module(module_name.as_ptr() as i64, module_name.len() as i64, JIT_HOST_TARGET);
            assert!(module > 0);

            let data_name = "counter";
            let data = rt_cranelift_declare_global_data(
                module,
                data_name.as_ptr() as i64,
                data_name.len() as i64,
                CL_TYPE_I64,
                17,
            );
            assert!(data > 0);

            let sig = rt_cranelift_new_signature(0);
            rt_cranelift_sig_set_return(sig, CL_TYPE_I64);
            let fname = "increment";
            let ctx = rt_cranelift_begin_function(module, fname.as_ptr() as i64, fname.len() as i64, sig);
            let entry = rt_cranelift_create_block(ctx);
            rt_cranelift_switch_to_block(ctx, entry);
            rt_cranelift_seal_block(ctx, entry);

            let addr = rt_cranelift_data_addr_in_func(ctx, data);
            let current = rt_cranelift_load(ctx, CL_TYPE_I64, addr, 0);
            let five = rt_cranelift_iconst(ctx, CL_TYPE_I64, 5);
            let next = rt_cranelift_iadd(ctx, current, five);
            rt_cranelift_store(ctx, next, addr, 0);
            rt_cranelift_return(ctx, next);

            let func_id = rt_cranelift_end_function(ctx);
            assert!(rt_cranelift_define_function(module, func_id, ctx));
            rt_cranelift_finalize_module(module);

            let fptr = rt_cranelift_get_function_ptr(module, fname.as_ptr() as i64, fname.len() as i64);
            let func: extern "C" fn() -> i64 = std::mem::transmute(fptr as *const ());
            assert_eq!(func(), 22);
            assert_eq!(func(), 27);
            rt_cranelift_free_module(module);
        }
    }

    /// Emit an object defining COMDAT instance `Box__get__i64` (and, with
    /// `entry`, an exported caller of it) exactly as the AOT path does.
    fn emit_comdat_instance_object(triple: &str, entry: Option<&str>) -> Vec<u8> {
        let isa = cranelift_codegen::isa::lookup(triple.parse::<Triple>().unwrap())
            .unwrap()
            .finish(settings::Flags::new(settings::builder()))
            .unwrap();
        let format = isa.triple().binary_format;
        let mut builder =
            ObjectBuilder::new(isa, "comdat_probe", cranelift_module::default_libcall_names()).unwrap();
        builder.per_function_section(true).per_data_object_section(true);
        let mut module = ObjectModule::new(builder);
        let mut sig = module.make_signature();
        sig.returns.push(AbiParam::new(types::I64));
        let (link, group) = comdat_instance_linkage(format);
        let inst = module.declare_function("Box__get__i64", link, &sig).unwrap();
        let mut fbc = FunctionBuilderContext::new();
        let mut ctx = module.make_context();
        ctx.func.signature = sig.clone();
        {
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbc);
            let blk = b.create_block();
            b.switch_to_block(blk);
            b.seal_block(blk);
            let v = b.ins().iconst(types::I64, 42);
            b.ins().return_(&[v]);
            b.finalize();
        }
        module.define_function(inst, &mut ctx).unwrap();
        if let Some(entry) = entry {
            let e = module.declare_function(entry, Linkage::Export, &sig).unwrap();
            let mut ctx = module.make_context();
            ctx.func.signature = sig.clone();
            let callee = module.declare_func_in_func(inst, &mut ctx.func);
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbc);
            let blk = b.create_block();
            b.switch_to_block(blk);
            b.seal_block(blk);
            let call = b.ins().call(callee, &[]);
            let r = b.inst_results(call)[0];
            b.ins().return_(&[r]);
            b.finalize();
            module.define_function(e, &mut ctx).unwrap();
        }
        let mut product = module.finish();
        if group {
            assert!(add_function_comdat(&mut product, inst));
        }
        product.emit().unwrap()
    }

    #[test]
    fn test_comdat_instance_is_grouped_on_elf_and_coff_and_weak_on_macho() {
        use object::{Object, ObjectComdat, ObjectSymbol};

        for triple in ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu", "x86_64-pc-windows-gnu", "x86_64-pc-windows-msvc"] {
            let bytes = emit_comdat_instance_object(triple, Some("entry_main"));
            let file = object::File::parse(bytes.as_slice()).unwrap();
            let comdats: Vec<_> = file.comdats().collect();
            assert_eq!(comdats.len(), 1, "{triple}: one COMDAT group");
            assert_eq!(comdats[0].kind(), object::ComdatKind::Any, "{triple}");
            let leader = file.symbol_by_index(comdats[0].symbol()).unwrap();
            assert_eq!(leader.name().unwrap(), "Box__get__i64", "{triple}");
            assert!(leader.is_definition(), "{triple}: leader is the definition");
        }
        // COFF: the leader must FOLLOW its section-definition symbol, or lld
        // discards every copy of the section.
        let bytes = emit_comdat_instance_object("x86_64-pc-windows-msvc", None);
        let file = object::File::parse(bytes.as_slice()).unwrap();
        let comdat = file.comdats().next().unwrap();
        let leader_index = comdat.symbol().0;
        let section_symbol_index = file
            .symbols()
            .find(|s| s.kind() == object::SymbolKind::Section && s.section_index() == file.symbol_by_index(comdat.symbol()).unwrap().section_index())
            .unwrap()
            .index()
            .0;
        assert!(section_symbol_index < leader_index);

        let bytes = emit_comdat_instance_object("x86_64-apple-darwin", None);
        let file = object::File::parse(bytes.as_slice()).unwrap();
        assert_eq!(file.comdats().count(), 0);
        let inst = file.symbols().find(|s| s.name() == Ok("_Box__get__i64")).unwrap();
        assert!(inst.is_weak(), "Mach-O: N_WEAK_DEF");
    }

    #[test]
    fn test_global_data_v2_address_identity_alignment_and_linkage_mapping() {
        unsafe {
            assert_eq!(cranelift_data_linkage_from_code(0), Some(Linkage::Export));
            assert_eq!(cranelift_data_linkage_from_code(2), Some(Linkage::Local));
            assert_eq!(cranelift_data_linkage_from_code(3), Some(Linkage::Hidden));
            assert_eq!(cranelift_data_linkage_from_code(1), Some(Linkage::Import));

            let module_name = "test_global_addr_v2";
            let module =
                rt_cranelift_new_module(module_name.as_ptr() as i64, module_name.len() as i64, JIT_HOST_TARGET);
            assert!(module > 0);
            let data_name = "aligned_counter";
            let data = rt_cranelift_declare_global_data_v2(
                module,
                data_name.as_ptr() as i64,
                data_name.len() as i64,
                CL_TYPE_I64,
                41,
                0,
                32,
            );
            assert!(data > 0);

            let sig = rt_cranelift_new_signature(0);
            rt_cranelift_sig_set_return(sig, CL_TYPE_I64);
            let fname = "global_address";
            let ctx = rt_cranelift_begin_function(module, fname.as_ptr() as i64, fname.len() as i64, sig);
            let entry = rt_cranelift_create_block(ctx);
            rt_cranelift_switch_to_block(ctx, entry);
            rt_cranelift_seal_block(ctx, entry);
            let address = rt_cranelift_data_addr_in_func(ctx, data);
            rt_cranelift_return(ctx, address);
            let func_id = rt_cranelift_end_function(ctx);
            assert!(rt_cranelift_define_function(module, func_id, ctx));
            rt_cranelift_finalize_module(module);

            let fptr = rt_cranelift_get_function_ptr(module, fname.as_ptr() as i64, fname.len() as i64);
            let function: extern "C" fn() -> i64 = std::mem::transmute(fptr as *const ());
            let first = function();
            let second = function();
            assert_eq!(first, second, "GlobalAddr must preserve data identity");
            assert_eq!(first & 31, 0, "explicit 32-byte alignment must hold");
            assert_eq!(*(first as *const i64), 41, "address must load canonical storage");
            *(first as *mut i64) = 73;
            assert_eq!(*(second as *const i64), 73, "store must update the same storage");
            rt_cranelift_free_module(module);
        }
    }

    #[test]
    fn test_global_data_v2_rejects_invalid_metadata_decisions() {
        unsafe {
            let module_name = "test_global_addr_v2_invalid";
            let module =
                rt_cranelift_new_module(module_name.as_ptr() as i64, module_name.len() as i64, JIT_HOST_TARGET);
            let name = "invalid";
            assert_eq!(
                rt_cranelift_declare_global_data_v2(
                    module,
                    name.as_ptr() as i64,
                    name.len() as i64,
                    CL_TYPE_I64,
                    0,
                    99,
                    8
                ),
                0
            );
            assert_eq!(
                rt_cranelift_declare_global_data_v2(
                    module,
                    name.as_ptr() as i64,
                    name.len() as i64,
                    CL_TYPE_I64,
                    0,
                    2,
                    -1
                ),
                0
            );
            assert_eq!(
                rt_cranelift_declare_global_data_v2(
                    module,
                    name.as_ptr() as i64,
                    name.len() as i64,
                    CL_TYPE_I64,
                    0,
                    2,
                    3
                ),
                0
            );
            assert_eq!(
                rt_cranelift_declare_global_data_v2(
                    module,
                    name.as_ptr() as i64,
                    name.len() as i64,
                    CL_TYPE_I64,
                    0,
                    2,
                    8192
                ),
                0
            );
            rt_cranelift_free_module(module);
        }
    }
}

// Not arch-gated: AOT object modules for x86_64 build on every host.
#[cfg(test)]
mod owned_handle_tests {
    use super::*;

    #[test]
    fn test_free_module_releases_owned_handles() {
        unsafe {
            let name = "owned_handles";
            let a = rt_cranelift_new_aot_module(name.as_ptr() as i64, name.len() as i64, CL_TARGET_X86_64);
            let b = rt_cranelift_new_aot_module(name.as_ptr() as i64, name.len() as i64, CL_TARGET_X86_64);
            assert!(a > 0 && b > 0);
            let own_sig = rt_cranelift_new_signature(0);
            rt_cranelift_sig_set_return(own_sig, CL_TYPE_I64);
            let shared_sig = rt_cranelift_new_signature(0);
            let fname = "rt_owned_handle_probe";
            let func = rt_cranelift_declare_function(a, fname.as_ptr() as i64, fname.len() as i64, own_sig, 1);
            assert!(func > 0);
            let other = "rt_owned_handle_other";
            assert!(rt_cranelift_declare_function(a, other.as_ptr() as i64, other.len() as i64, shared_sig, 1) > 0);
            assert!(rt_cranelift_declare_function(b, other.as_ptr() as i64, other.len() as i64, shared_sig, 1) > 0);
            let text = b"owned string constant";
            let data = rt_cranelift_declare_string_data(a, text.as_ptr() as i64, text.len() as i64);
            assert!(data > 0);
            assert_eq!(rt_cranelift_declare_string_data(a, text.as_ptr() as i64, text.len() as i64), data);

            rt_cranelift_free_module(a);
            assert!(!SIGNATURES.lock().unwrap().contains_key(&own_sig), "module-owned signature released");
            assert!(!DECLARED_FUNCS.lock().unwrap().contains_key(&func), "function handle released");
            assert!(!DECLARED_DATA.lock().unwrap().contains_key(&data), "data handle released");
            assert!(!STRING_DATA_CACHE
                .lock()
                .unwrap()
                .contains_key(&(a, text.to_vec())), "string cache entry released");
            assert!(SIGNATURES.lock().unwrap().contains_key(&shared_sig), "shared signature kept");
            // b still declares through the shared signature.
            let late = "rt_owned_handle_late";
            assert!(rt_cranelift_declare_function(b, late.as_ptr() as i64, late.len() as i64, shared_sig, 1) > 0);
            rt_cranelift_free_module(b);
            assert!(!MODULE_OWNED.lock().unwrap().contains_key(&a));
            assert!(!MODULE_OWNED.lock().unwrap().contains_key(&b));
        }
    }
}

#[cfg(test)]
mod function_handle_diagnostic_tests {
    use super::*;

    #[test]
    fn conflicting_declaration_retains_symbol_signatures_and_valid_original() {
        unsafe {
            let name = "handle_diagnostic_conflict";
            let module = rt_cranelift_new_aot_module(name.as_ptr() as i64, name.len() as i64, CL_TARGET_X86_64);
            assert!(module > 0);
            let original = rt_cranelift_new_signature(0);
            rt_cranelift_sig_set_return(original, CL_TYPE_I64);
            let conflicting = rt_cranelift_new_signature(0);
            rt_cranelift_sig_set_return(conflicting, CL_TYPE_F64);
            let symbol = "diagnostic_callee";
            let declared = declare_function_checked(module, symbol, original, 1).unwrap();
            let reason = declare_function_checked(module, symbol, conflicting, 1).unwrap_err();
            assert!(reason.contains(&format!("module={module}")), "{reason}");
            assert!(reason.contains("symbol=\"diagnostic_callee\""), "{reason}");
            assert!(reason.contains("incompatible with previous declaration"), "{reason}");
            assert!(reason.contains("types::I64") && reason.contains("types::F64"), "{reason}");
            assert_eq!(rt_cranelift_declare_function(module, symbol.as_ptr() as i64,
                symbol.len() as i64, conflicting, 1), 0);
            // A rejected redeclaration must not erase the valid original.
            let caller = "diagnostic_caller";
            let ctx = rt_cranelift_begin_function(module, caller.as_ptr() as i64, caller.len() as i64, original);
            assert!(ctx > 0);
            assert!(import_function_checked(ctx, declared).unwrap() > 0);
            rt_cranelift_free_module(module);
            SIGNATURES.lock().unwrap().remove(&conflicting);
        }
    }

    #[test]
    fn invalid_import_distinguishes_declaration_from_context() {
        unsafe {
            let name = "handle_diagnostic_import";
            let module = rt_cranelift_new_aot_module(name.as_ptr() as i64, name.len() as i64, CL_TARGET_X86_64);
            assert!(module > 0);
            let sig = rt_cranelift_new_signature(0);
            let declared = declare_function_checked(module, "valid_callee", sig, 1).unwrap();
            let absent_declaration = import_function_checked(0, 0).unwrap_err();
            assert!(absent_declaration.contains("missing declared function"));
            let absent_context = import_function_checked(0, declared).unwrap_err();
            assert!(absent_context.contains("missing active context"));
            assert!(absent_context.contains(&format!("declaration_handle={declared}")));
            assert_eq!(rt_cranelift_import_function(0, declared), 0);
            assert!(declare_function_checked(module, "valid_callee", sig, 1).is_ok());
            rt_cranelift_free_module(module);
        }
    }

    #[test]
    fn declaration_distinguishes_missing_signature_from_missing_module() {
        unsafe {
            let missing_signature = declare_function_checked(0, "probe", 0, 1).unwrap_err();
            assert!(missing_signature.contains("missing signature"));
            let sig = rt_cranelift_new_signature(0);
            let missing_module = declare_function_checked(0, "probe", sig, 1).unwrap_err();
            assert!(missing_module.contains("missing JIT/AOT module"));
            assert!(missing_module.contains("symbol=\"probe\""));
            SIGNATURES.lock().unwrap().remove(&sig);
        }
    }

    /// Bug `seed_jit_import_resolves_shadows_jit_sandbox_2026-12-24`:
    /// `cranelift_sffi` calls `jit_dlsym::dlsym_resolves` directly from
    /// `admit_jit_import` and `jit_import_resolvable`. All 14 refusing
    /// `rt_jit_*` twins must be refused here as well.
    #[test]
    fn admit_jit_import_and_resolvable_refuse_all_14_jit_sandbox_twins() {
        const ALL_14_SANDBOX_TWINS: &[&str] = &[
            "rt_jit_sandbox_create",
            "rt_jit_sandbox_set_budget",
            "rt_jit_sandbox_compile",
            "rt_jit_sandbox_has_function",
            "rt_jit_sandbox_arg_i64",
            "rt_jit_sandbox_invoke",
            "rt_jit_sandbox_result_i64",
            "rt_jit_sandbox_error",
            "rt_jit_sandbox_steps_used",
            "rt_jit_sandbox_cleanup",
            "rt_jit_compile_ir",
            "rt_jit_ir_function_count",
            "rt_jit_call_desc",
            "rt_jit_entry_count",
        ];
        let sig = Signature::new(CallConv::SystemV);
        for sym in ALL_14_SANDBOX_TWINS {
            assert!(
                !jit_import_resolvable(sym),
                "cranelift_sffi::jit_import_resolvable must refuse {sym}"
            );
            assert!(
                admit_jit_import(sym, &sig, CallConv::SystemV, false).is_err(),
                "cranelift_sffi::admit_jit_import(plain) must refuse {sym}"
            );
            assert!(
                admit_jit_import(sym, &sig, CallConv::SystemV, true).is_err(),
                "cranelift_sffi::admit_jit_import(runtime_only) must refuse {sym}"
            );
        }
    }
}

#[cfg(all(test, any(target_arch = "x86_64", target_arch = "aarch64")))]
#[path = "cranelift_abort_tests.rs"]
mod abort_tests;

#[cfg(test)]
#[path = "cranelift_error_latch_tests.rs"]
mod error_latch_tests;

#[cfg(all(test, not(compiler_backfill), any(target_arch = "x86_64", target_arch = "aarch64")))]
#[path = "cranelift_jit_runtime_symbols_tests.rs"]
mod jit_runtime_symbols_tests;
