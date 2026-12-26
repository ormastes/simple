use super::*;
use std::collections::{HashMap, HashSet};

//==============================================================================
// Trait Metadata for Static Polymorphism
//==============================================================================

/// Method signature for vtable slot resolution
#[derive(Debug, Clone)]
pub struct HirMethodSignature {
    /// Method name
    pub name: String,
    /// Vtable slot index (0-based)
    pub vtable_slot: u32,
    /// Parameter types (excluding self/receiver)
    pub param_types: Vec<TypeId>,
    /// Return type
    pub return_type: TypeId,
    /// Method-level generic parameters (e.g. `["C"]`).
    pub generic_params: Vec<String>,
    /// Trait bounds for method-level generic parameters.
    pub generic_bounds: Vec<HirGenericBound>,
}

/// Trait information for static polymorphism support
///
/// Stores trait metadata including method signatures and vtable slot mappings.
/// Used during MIR lowering to resolve dynamic dispatch vtable slots.
#[derive(Debug, Clone)]
pub struct HirTraitInfo {
    /// Trait name
    pub name: String,
    /// Generic type parameters
    pub generic_params: Vec<String>,
    /// Method signatures indexed by name
    pub methods: HashMap<String, HirMethodSignature>,
    /// Total number of vtable slots (equals methods.len())
    pub vtable_size: u32,
    // Generic template metadata
    pub is_generic_template: bool,
    pub type_bindings: HashMap<String, TypeId>,
}

impl HirTraitInfo {
    /// Create a new trait info
    pub fn new(name: String) -> Self {
        Self {
            name,
            generic_params: Vec::new(),
            methods: HashMap::new(),
            vtable_size: 0,
            is_generic_template: false,
            type_bindings: HashMap::new(),
        }
    }

    /// Add a method and assign its vtable slot
    pub fn add_method(&mut self, name: String, param_types: Vec<TypeId>, return_type: TypeId) {
        self.add_generic_method(name, param_types, return_type, Vec::new(), Vec::new());
    }

    /// Add a generic method with preserved type-parameter bounds and assign its vtable slot.
    pub fn add_generic_method(
        &mut self,
        name: String,
        param_types: Vec<TypeId>,
        return_type: TypeId,
        generic_params: Vec<String>,
        generic_bounds: Vec<HirGenericBound>,
    ) {
        let slot = self.vtable_size;
        self.methods.insert(
            name.clone(),
            HirMethodSignature {
                name,
                vtable_slot: slot,
                param_types,
                return_type,
                generic_params,
                generic_bounds,
            },
        );
        self.vtable_size += 1;
    }

    /// Get vtable slot for a method by name
    pub fn get_vtable_slot(&self, method_name: &str) -> Option<u32> {
        self.methods.get(method_name).map(|m| m.vtable_slot)
    }

    /// Get method signature by name
    pub fn get_method(&self, method_name: &str) -> Option<&HirMethodSignature> {
        self.methods.get(method_name)
    }
}

/// HIR representation of an import statement.
#[derive(Debug, Clone)]
pub struct HirImport {
    /// The module path being imported from (e.g., ["crate", "core", "Option"])
    pub from_path: Vec<String>,
    /// The items being imported (name -> optional alias)
    pub items: Vec<(String, Option<String>)>,
    /// Whether this is a glob import (import *)
    pub is_glob: bool,
    /// Whether this is a type-only import (`use type`)
    /// Type-only imports don't create runtime dependencies and are excluded
    /// from circular dependency detection.
    pub is_type_only: bool,
    /// Whether this is a lazy import (`use lazy`)
    /// Lazy imports defer module loading until first symbol access.
    pub is_lazy: bool,
}

/// HIR representation of an impl block
#[derive(Debug, Clone)]
pub struct HirImpl {
    /// The type this impl block is for
    pub type_id: TypeId,
    /// Optional trait being implemented
    pub trait_id: Option<TypeId>,
    /// Optional trait name (string) — set when `impl TraitName for StructName`
    pub trait_name: Option<String>,
    /// Struct/type name (string)
    pub type_name: String,
    /// Methods: name -> function name
    pub methods: HashMap<String, String>,
}

/// HIR metadata for a raw top-level domain block.
///
/// Domain blocks are captured before domain-specific semantic passes exist, so
/// later tooling can see the authored payload without pretending it has been
/// validated.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HirDomainBlock {
    pub kind: String,
    pub payload: String,
    pub context: String,
}

impl HirDomainBlock {
    pub fn new(kind: String, payload: String, context: String) -> Self {
        Self { kind, payload, context }
    }
}

#[derive(Debug, Clone)]
pub struct HirGlobalArrayInit {
    pub element_type: TypeId,
    pub values: Vec<i64>,
    /// String-literal elements (e.g. `var slot: [text] = [""]`). When set,
    /// `values` is empty and module init pushes rt_string_new results instead.
    pub string_values: Option<Vec<String>>,
}

/// One field initializer for a module-level struct-literal global.
#[derive(Debug, Clone)]
pub enum HirGlobalFieldInit {
    /// Raw 64-bit word stored as-is (ints raw, bools 0/1, nil 3, f64 bits).
    Value(i64),
    /// String literal — allocated via rt_string_new at module init.
    Str(String),
    /// Empty array literal `[]` — allocated via rt_array_new(0) at module init.
    EmptyArray,
}

/// Module-level `var g: S = S(field: <simple>, ...)` initializer.
///
/// Field i is stored at byte offset i*8 — the same simplified sequential
/// layout MIR StructInit lowering uses. Globals whose struct-literal
/// initializer contains any non-simple field value are NOT recorded (they
/// stay zero in BSS — pre-existing limitation, see stage4 sugar_registry
/// crash 2026-06-10).
#[derive(Debug, Clone)]
pub struct HirGlobalStructInit {
    pub struct_name: Option<String>,
    pub fields: Vec<HirGlobalFieldInit>,
}

/// Design A.5 raw data item: a `const`/`static` carrying `@section`,
/// `@align` or `@global` is emitted as a raw byte image (an LLVM constant
/// array with the requested placement), NOT as a tagged heap value. It has
/// no Simple-side reader; it exists for linker scripts, boot firmware and
/// other asm (multiboot header, GDT, page-table reservations).
#[derive(Debug, Clone, PartialEq)]
pub struct HirRawDataItem {
    pub name: String,
    pub section: Option<String>,
    /// 0 = natural alignment of the element type.
    pub align: u32,
    pub is_global: bool,
    pub is_const: bool,
    /// Element width in bits (8/16/32/64).
    pub element_bits: u32,
    /// Element count (from the `[T; N]` type, or the initializer length).
    pub count: usize,
    /// Initializer values; empty with `zeroed = true` for `.bss`-eligible items.
    pub values: Vec<i64>,
    pub zeroed: bool,
}

/// HIR module
#[derive(Debug)]
pub struct HirModule {
    pub name: Option<String>,
    pub types: TypeRegistry,
    pub functions: Vec<HirFunction>,
    pub globals: Vec<(String, TypeId)>,
    /// Design A.5 `@section/@align/@global` data items (raw byte images).
    pub raw_data_items: Vec<HirRawDataItem>,
    /// Compile-time constant initial values for module-level `val` declarations.
    /// Maps global name to its integer initial value (extracted from literal initializers).
    pub global_init_values: HashMap<String, i64>,
    /// String constant initial values for module-level `val`/`var` declarations.
    /// Maps global name to its string value. These require runtime initialization
    /// (heap allocation) so they can't be stored in the data section directly.
    pub global_init_strings: HashMap<String, String>,
    /// Integer array literal initial values for module-level `val`/`var`.
    /// These require runtime allocation, then storage of the resulting array handle.
    pub global_init_arrays: HashMap<String, HirGlobalArrayInit>,
    /// Function-valued global initializers for module-level `val`/`var`.
    /// These require runtime allocation of the closure object before `main`.
    pub global_init_functions: HashMap<String, String>,
    /// Struct-literal global initializers (e.g. `var g: S = S(rules: [])`).
    /// Heap-allocated at module init; fields stored at sequential i*8 offsets.
    pub global_init_structs: HashMap<String, HirGlobalStructInit>,
    /// Globals whose initializer needs genuine runtime evaluation (a function
    /// call, or an expression referencing another global) and is therefore
    /// assigned by the synthesized `__module_init_dynamic` function (see
    /// hir/lower/module_lowering/module_pass.rs) instead of one of the
    /// const-foldable shapes above. Codegen must treat these as writable
    /// (Preemptible + writable data), the same as the other four
    /// global_init_* categories, or the runtime write segfaults into
    /// read-only JIT-allocated memory.
    pub dynamic_init_globals: HashSet<String>,
    /// Set of globals that are defined locally in this module (not imported).
    pub local_globals: HashSet<String>,
    /// Set of globals that are immutable (val/const, not var).
    pub immutable_globals: HashSet<String>,
    /// Type invariants: maps type name to its invariant
    pub type_invariants: HashMap<String, HirTypeInvariant>,
    /// Refined types: maps refined type name to its definition (CTR-020)
    pub refined_types: HashMap<String, HirRefinedType>,
    /// AOP advice declarations (#1000-1050)
    pub aop_advices: Vec<HirAopAdvice>,
    /// DI bindings (#1009-1019)
    pub di_bindings: Vec<HirDiBinding>,
    /// First-class DI graph declarations.
    pub inject_graphs: Vec<HirInjectGraph>,
    /// First-class security policy declarations.
    pub security_policies: Vec<HirSecurityPolicy>,
    /// Top-level security gate declarations.
    pub security_gates: Vec<HirSecurityGate>,
    /// Sandbox policy declarations.
    pub sandbox_policies: Vec<HirSandboxPolicy>,
    /// Native object-capability declarations.
    pub capability_policies: Vec<HirCapabilityPolicy>,
    /// UI permission snapshot policy declarations.
    pub ui_policies: Vec<HirUiPolicy>,
    /// Architecture rules (#1026-1035)
    pub arch_rules: Vec<HirArchRule>,
    /// Mock declarations (#1020-1025)
    pub mock_decls: Vec<HirMockDecl>,
    /// Import statements for dependency tracking
    pub imports: Vec<HirImport>,
    /// Trait information for static polymorphism (vtable slot resolution)
    pub trait_infos: HashMap<String, HirTraitInfo>,
    /// Lean 4 verification blocks for embedding formal proofs
    pub lean_blocks: Vec<HirLeanBlock>,
    /// Raw top-level domain blocks (`schema{}`, `style{}`, `music{}`, etc.)
    pub domain_blocks: Vec<HirDomainBlock>,
    /// Impl blocks
    pub impls: Vec<HirImpl>,
    /// Names of extern function declarations (e.g., `rt_getpid`, `aot_c_file`).
    /// These are globals that hold function pointers and need special handling
    /// in the codegen to initialize with the function's import address.
    pub extern_fn_names: HashSet<String>,
    /// Declared parameter types of extern function declarations, keyed by
    /// extern name. Externs are not `HirFunction`s, so without this table the
    /// MIR call lowering cannot see their parameter types and skips argument
    /// coercion: a raw i64 literal at an `Any` parameter reached the runtime
    /// untagged, where its low bits were misread as a value tag (rejected,
    /// re-floated, or re-specced). Registering the declared types lets the
    /// normal param-slot coercion box raw scalars exactly as it does for
    /// ordinary functions, matching the interpreter, which always hands
    /// externs tagged `Value`s.
    pub extern_param_types: HashMap<String, Vec<TypeId>>,
    /// Declared parameter types (excluding `self`) of imported class/struct/
    /// enum/impl methods, keyed by `Owner.method`. Mirrors `extern_param_types`
    /// so cross-module `MirLowerer::function_param_types` sees erased `ANY` /
    /// `T` and concrete scalar parameter slots identically to same-module
    /// calls.
    pub imported_method_param_types: HashMap<String, Vec<TypeId>>,
    /// Extern declarations tagged `@abi("system")` (Rust `extern "system"`
    /// semantics): name -> (declared param types, return type). The LLVM
    /// backend declares these with their real signature and `stdcall` only on
    /// Windows x86 (32-bit); everywhere else the entry is ignored.
    pub extern_system_abi: HashMap<String, (Vec<TypeId>, TypeId)>,
    /// Body-less extern declarations whose `@extern("runtime", "sym")` /
    /// `@extern(name: "sym")` attribute names a link symbol other than the
    /// declared name: declared name -> link symbol (todo 1128 part 2). Calls
    /// and function values keep the declared name through HIR/MIR lowering
    /// and are renamed to the link symbol by `apply_abi_symbol_overrides`.
    pub extern_link_names: HashMap<String, String>,
    /// Function names imported via `use` statements.
    /// These should NOT become global variables in MIR — they are only used
    /// for type resolution during HIR lowering.
    pub imported_function_names: HashSet<String>,
    /// Per-imported-function read-only/non-retaining parameter summary
    /// (local callee name -> flags per parameter position). Absent or `false`
    /// fails closed to conservatively assuming mutation/retention.
    pub imported_readonly_params: HashMap<String, Vec<bool>>,
    /// Recorded type bindings for this module (FR-COMPILER-007).
    /// Populated during HIR lowering when type aliases, newtypes, and generic
    /// instantiations are registered.  Consumers (diagnostics, doc-gen) read
    /// this log to surface original names alongside resolved TypeIds.
    pub type_bindings_log: Vec<TypeBinding>,
    /// Declaration KIND for every named aggregate registered in this module:
    /// `true` = declared with `struct` (VALUE semantics — assigning it copies),
    /// `false` = declared with `class`/`actor` (IDENTITY semantics — assigning
    /// it shares the referent).
    ///
    /// F1/S3. Both `register_struct` and `register_class` collapse into the
    /// same `HirType::Struct` (there is no `HirType::Class`), so the kind the
    /// parser knew — `ast::ClassDef::is_value_type`, set at
    /// `parser/src/types_def/mod.rs:109` (struct) and `:232` (class) — was
    /// discarded the moment HIR lowering ran, leaving MIR and both backends
    /// with nothing to branch on. This side table is the kind's carrier; it
    /// mirrors `class_type_names` in the pure-Simple lowering
    /// (`src/compiler/50.mir/mir_lowering_types.spl:85`).
    ///
    /// A name ABSENT from this map is unknown, NOT "value type": builtins,
    /// imported-but-unlowered aggregates, and synthesized pseudo-structs never
    /// get an entry. Consumers must treat `None` as "do not change behaviour"
    /// so a missing entry can never silently convert identity into copy.
    pub type_value_kinds: HashMap<String, bool>,
}

impl HirModule {
    pub fn new() -> Self {
        Self {
            name: None,
            types: TypeRegistry::new(),
            functions: Vec::new(),
            globals: Vec::new(),
            raw_data_items: Vec::new(),
            global_init_values: HashMap::new(),
            global_init_strings: HashMap::new(),
            global_init_arrays: HashMap::new(),
            global_init_functions: HashMap::new(),
            global_init_structs: HashMap::new(),
            dynamic_init_globals: HashSet::new(),
            local_globals: HashSet::new(),
            immutable_globals: HashSet::new(),
            type_invariants: HashMap::new(),
            refined_types: HashMap::new(),
            aop_advices: Vec::new(),
            di_bindings: Vec::new(),
            inject_graphs: Vec::new(),
            security_policies: Vec::new(),
            security_gates: Vec::new(),
            sandbox_policies: Vec::new(),
            capability_policies: Vec::new(),
            ui_policies: Vec::new(),
            arch_rules: Vec::new(),
            mock_decls: Vec::new(),
            imports: Vec::new(),
            trait_infos: HashMap::new(),
            lean_blocks: Vec::new(),
            domain_blocks: Vec::new(),
            impls: Vec::new(),
            extern_fn_names: HashSet::new(),
            extern_param_types: HashMap::new(),
            imported_method_param_types: HashMap::new(),
            extern_system_abi: HashMap::new(),
            extern_link_names: HashMap::new(),
            imported_function_names: HashSet::new(),
            imported_readonly_params: HashMap::new(),
            type_bindings_log: Vec::new(),
            type_value_kinds: HashMap::new(),
        }
    }

    /// Declaration kind of a named aggregate, or `None` when this module never
    /// registered that name (builtin, imported-but-unlowered, synthesized).
    ///
    /// `Some(true)` = `struct` (value semantics), `Some(false)` = `class`/actor
    /// (identity semantics). Callers MUST make `None` a no-op: see the field
    /// doc on `type_value_kinds` for why absence is not "value type".
    /// Record an extern's signature when it carries `@abi("system")`.
    /// Called from every site that fills `extern_param_types`.
    pub fn record_extern_system_abi(
        &mut self,
        name: &str,
        attributes: &[simple_parser::ast::Attribute],
        params: &[TypeId],
        ret: TypeId,
    ) {
        use simple_parser::ast::{Expr, FStringPart};
        let is_system = attributes.iter().any(|a| {
            a.name == "abi"
                && a.args.as_ref().is_some_and(|args| match args.first() {
                    Some(Expr::String(s)) | Some(Expr::Identifier(s)) => s == "system",
                    Some(Expr::FString { parts, .. }) => {
                        matches!(parts.as_slice(), [FStringPart::Literal(s)] if s == "system")
                    }
                    _ => false,
                })
        });
        if is_system {
            self.extern_system_abi
                .insert(name.to_string(), (params.to_vec(), ret));
        }
    }

    pub fn type_is_value_kind(&self, name: &str) -> Option<bool> {
        self.type_value_kinds.get(name).copied()
    }

    /// Get trait info by name
    pub fn get_trait_info(&self, trait_name: &str) -> Option<&HirTraitInfo> {
        self.trait_infos.get(trait_name)
    }

    /// Get vtable slot for a method on a trait
    pub fn get_vtable_slot(&self, trait_name: &str, method_name: &str) -> Option<u32> {
        self.trait_infos
            .get(trait_name)
            .and_then(|info| info.get_vtable_slot(method_name))
    }

    /// Get method signature from a trait
    pub fn get_trait_method(&self, trait_name: &str, method_name: &str) -> Option<&HirMethodSignature> {
        self.trait_infos
            .get(trait_name)
            .and_then(|info| info.get_method(method_name))
    }

    /// Get the type invariant for a type by name
    pub fn get_type_invariant(&self, type_name: &str) -> Option<&HirTypeInvariant> {
        self.type_invariants.get(type_name)
    }

    /// Get the refined type definition by name (CTR-020)
    pub fn get_refined_type(&self, type_name: &str) -> Option<&HirRefinedType> {
        self.refined_types.get(type_name)
    }

    /// CTR-021: Check subtype relationship between two types
    ///
    /// Returns the relationship between `from_type` and `to_type`:
    /// - `Same`: Types are identical
    /// - `Subtype`: from_type is a subtype of to_type (no check needed)
    /// - `NeedsCheck`: Narrowing from base to refined (runtime check needed)
    /// - `Incompatible`: Types are not related
    pub fn check_subtype(&self, from_type: TypeId, to_type: TypeId) -> SubtypeResult {
        if from_type == to_type {
            return SubtypeResult::Same;
        }

        // Check if either type is a refined type
        let from_type_name = self.types.get_type_name(from_type);
        let to_type_name = self.types.get_type_name(to_type);

        // Check refined type relationships
        if let Some(from_name) = from_type_name {
            if let Some(refined) = self.refined_types.get(from_name) {
                // from_type is refined, check if to_type is its base
                if refined.base_type == to_type {
                    // Widening: refined -> base (no check needed)
                    return SubtypeResult::Subtype;
                }
            }
        }

        if let Some(to_name) = to_type_name {
            if let Some(refined) = self.refined_types.get(to_name) {
                // to_type is refined, check if from_type is its base
                if refined.base_type == from_type {
                    // Narrowing: base -> refined (check needed)
                    return SubtypeResult::NeedsCheck;
                }
            }
        }

        // Check through type aliases
        if let Some(from_name) = from_type_name {
            if let Some(from_alias_id) = self.types.lookup(from_name) {
                if from_alias_id == to_type {
                    return SubtypeResult::Same;
                }
            }
        }

        SubtypeResult::Incompatible
    }

    /// CTR-022/CTR-023: Check if a value satisfies a refined type's predicate
    ///
    /// Returns:
    /// - `Ok(true)`: Predicate is provably satisfied at compile time
    /// - `Ok(false)`: Predicate is provably violated at compile time
    /// - `Err(predicate)`: Cannot prove at compile time, need runtime check
    pub fn check_refinement(&self, type_name: &str, value: &HirExpr) -> Result<bool, HirExpr> {
        if let Some(refined) = self.refined_types.get(type_name) {
            // CTR-022: Try compile-time evaluation
            if let Some(result) = refined.try_const_eval(value) {
                return Ok(result);
            }
            // CTR-023: Can't prove at compile time, return predicate for runtime check
            // Substitute self (local 0) with the actual value
            Err(refined.predicate.clone())
        } else {
            // Not a refined type, always satisfied
            Ok(true)
        }
    }
}

impl Default for HirModule {
    fn default() -> Self {
        Self::new()
    }
}
