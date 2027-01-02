use std::collections::{HashMap, HashSet};
use std::path::PathBuf;

use simple_parser::{Expr, Pattern, Type};

use super::super::capability::CapabilityEnv;
use super::super::lifetime::LifetimeContext;
use super::super::types::{HirGenericBound, HirModule, TypeId};
use super::deprecation_warning::DeprecationWarningCollector;
use super::lenient_global_diag::{LenientGlobal, LenientGlobalCollector, LenientGlobalKind};
use super::memory_warning::MemoryWarningCollector;
use crate::module_resolver::ModuleResolver;
use crate::type_inference_config::TypeInferenceConfig;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct ScopedExternDecl {
    pub owner: Option<String>,
    pub target: String,
    pub aliased: bool,
    pub public: bool,
    pub params: Vec<TypeId>,
    pub ret: TypeId,
}

type GlobalStructDefs = std::sync::Arc<HashMap<String, Vec<(String, Type)>>>;
type GlobalStructFieldDefaults = std::sync::Arc<HashMap<String, HashMap<String, Expr>>>;
type UniqueStructOwners = std::sync::Arc<HashMap<String, String>>;
type StructModuleOwners = std::sync::Arc<HashMap<PathBuf, String>>;
type DuplicateGlobalStructDefs = std::sync::Arc<HashMap<String, Vec<Vec<(String, Type)>>>>;
type AmbiguousFieldNames = std::sync::Arc<HashSet<String>>;
/// An enum registered by an import: name, type, file.
pub(super) type LoadedEnum = (String, super::super::types::HirType, std::path::PathBuf);
/// Field names by variant, for variants whose fields are all named.
pub(super) type EnumPayloadFieldNames = HashMap<String, Vec<String>>;
type GlobalEnumDefs = std::sync::Arc<HashMap<String, Vec<(String, Option<Vec<Type>>)>>>;
pub(crate) type QualifiedImportFunctions = std::sync::Arc<HashMap<String, String>>;

/// A project-wide enum entry that is the generic builtin `Option<T>`
/// (`Some(T) | None`, e.g. the legacy std `core/option.spl`). The table keeps
/// no generic params, so the shape is read from the `Some` payload naming a
/// single-letter type parameter. A user `enum Option: Some(i64) | None` is not
/// this.
pub(crate) fn global_def_is_builtin_option(name: &str, variants: &[(String, Option<Vec<Type>>)]) -> bool {
    name == "Option"
        && variants.len() == 2
        && variants.iter().any(|(v, p)| v == "None" && p.is_none())
        && variants.iter().any(|(v, p)| {
            v == "Some"
                && matches!(p.as_deref(), Some([Type::Simple(t)]) if t.len() == 1 && t.chars().all(|c| c.is_ascii_uppercase()))
        })
}

#[derive(Debug, Clone)]
pub(super) struct GenericIdentityParamSpec {
    pub index: usize,
    pub name: String,
    pub generic_param_pos: Option<usize>,
    /// Other parameters typed by the same type variable (index, name): the
    /// call is instantiated only when their arguments agree.
    pub same_type_params: Vec<(usize, String)>,
    /// Wrapper shape `fn f<T>(x: W<T>) -> W<T>`: the declared result IS the
    /// parameter's type, so the call yields the argument's (instantiated)
    /// type even though the erased result reads `W<any>`.
    pub wrapper: bool,
    /// Namesake methods disagree: never instantiated.
    pub ambiguous: bool,
}

/// A parameter declared as a word array: its name, array nesting depth and
/// numeric leaf element (`data: [[i64]]` is `data`, 2, `i64`). `name` is empty
/// for a slot that is not a parameter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct WordArraySlot {
    pub name: String,
    pub depth: usize,
    pub leaf: TypeId,
}

/// The values a literal-only unannotated result spans (`unannotated_body_result`).
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum LiteralRange {
    Int(i64, i64),
    Float(f64, f64),
}

/// What a `&mut T` (or `mut T`) parameter borrows, as its function declares it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum BorrowedParam {
    /// A type parameter of the function.
    Generic,
    List,
    /// Decided in the callee's module: a value struct or list written in place.
    InPlace,
    /// Decided in the callee's module: written back via `rt_mut_param_set`/`take`.
    WriteBack,
    /// A type with this name: struct, class, enum, number, ...
    Named(String),
    Other,
}

/// The `&mut` parameters of a native project.
#[derive(Debug, Default)]
pub(crate) struct BorrowedParams {
    /// By the mangled name of the function; only functions that have one. A call
    /// through a module's name (`m.f(x)`) finds its row only here.
    pub functions: HashMap<String, Vec<Option<BorrowedParam>>>,
    /// By the mangled name of the method (`prefix__Owner_dot_method`), excluding
    /// `self`; only methods that have a `&mut` user parameter.
    pub methods: HashMap<String, Vec<Option<BorrowedParam>>>,
    /// Is a type a value struct? Without the names that are a struct in one
    /// module and a class in another. Retained as a fallback when a callee's
    /// borrowed type could not be resolved in its defining module.
    pub value_kinds: HashMap<String, bool>,
}

/// A `_`-prefixed module global (`var`/`val`/`const`/`static`) seen through a
/// direct glob import (`use m.*` or an `export use` chain under it). Kept out
/// of `Lowerer::globals` until an expression or assignment actually references
/// it so unreferenced private globals never leak into `HirModule::globals`.
#[derive(Debug, Clone)]
pub(super) struct GlobPrivateGlobal {
    pub ty: TypeId,
    pub is_immutable: bool,
    pub source_file: PathBuf,
    pub ambiguous: bool,
}

#[derive(Debug, Clone)]
pub(super) struct LocalFnGlobalScopeSnapshot {
    pub globals: HashMap<String, TypeId>,
    pub glob_private_globals: HashMap<String, GlobPrivateGlobal>,
    pub immutable_globals: HashSet<String>,
    pub loaded_import_targets: HashSet<(PathBuf, String)>,
}

pub struct Lowerer {
    pub(super) module: HirModule,
    pub(super) globals: HashMap<String, TypeId>,
    /// Demand-promoted `_`-prefixed module globals from direct glob imports.
    pub(super) glob_private_globals: HashMap<String, GlobPrivateGlobal>,
    /// Nesting depth where private glob-global recording is suppressed (e.g.,
    /// non-exported `use` statements inside an imported module).
    pub(super) glob_private_suppress_depth: usize,
    /// Compile-time constant initial values for module-level `val` declarations.
    pub(super) global_init_values: HashMap<String, i64>,
    /// String constant initial values for module-level `val`/`var` declarations.
    pub(super) global_init_strings: HashMap<String, String>,
    /// Integer array literal initial values for module-level `val`/`var`.
    pub(super) global_init_arrays: HashMap<String, super::super::types::HirGlobalArrayInit>,
    pub(super) global_init_structs: HashMap<String, super::super::types::HirGlobalStructInit>,
    /// Function-valued global initializers for module-level `val`/`var`.
    pub(super) global_init_functions: HashMap<String, String>,
    /// Set of globals that are defined locally in this module (not imported).
    pub(super) local_globals: HashSet<String>,
    /// Set of module-level value bindings (`val`/`var`/`const`/`static`), as
    /// opposed to declared functions or type constructors. Calling one with
    /// named arguments is refused per Decision 35 (`[E-NAMED-ARG-FUNCTION-VALUE]`).
    pub(super) module_value_globals: HashSet<String>,
    /// Set of globals that are immutable (val/const, not var).
    pub(super) immutable_globals: HashSet<String>,
    /// Set of function names that are marked with #[pure] (CTR-031)
    /// These functions can be called from contract expressions
    pub(super) pure_functions: HashSet<String>,
    pub(super) proven_nonescaping_functions: HashSet<String>,
    /// Current class/struct type being lowered (for Self resolution)
    pub(super) current_class_type: Option<TypeId>,
    /// Current function/method name being lowered, used to enrich lowering diagnostics.
    pub(super) current_function_name: Option<String>,
    /// Return types the untyped-receiver `.method` suffix search borrowed
    /// from some same-named user method. They are a guess, not a declaration,
    /// so the Option->scalar return rule (`is_option_into_scalar`) skips them.
    pub(super) suffix_guessed_return_types: HashSet<TypeId>,
    /// `Result<any, E>` types made for a `?` early return
    /// (`result_err_only_type`): only these are judged by `E` alone.
    pub(super) try_err_only_types: HashSet<TypeId>,
    /// Set by `lookup_method_return_type` when its result came from that guess.
    pub(super) last_method_return_guessed: std::cell::Cell<bool>,
    /// Sticky per function: a suffix-search guess produced a FLOAT type in the
    /// function being lowered. A guessed float is not evidence, so the
    /// float-into-int errors and the int/float value join skip that function.
    pub(super) guessed_float_in_function: std::cell::Cell<bool>,
    /// Sticky per function: a suffix-search guess produced any primitive scalar
    /// type (`Int | Float | Bool | Char | UnitType`) in the function being
    /// lowered. A guessed scalar is not evidence, so non-literal expressions
    /// skip `reject_scalar_for_struct_slot` in that function.
    pub(super) guessed_scalar_in_function: std::cell::Cell<bool>,
    /// Declaration line of the function currently being lowered. Recorded so the
    /// `lenient_types` unresolved-name fallback can attribute the global it
    /// emits to a source location; `Expr::Identifier` carries no span of its own.
    pub(super) current_function_line: Option<usize>,
    /// `(line, column)` of the pattern currently being lowered into a
    /// pattern-condition test. Set by every entry point that owns a spanned
    /// pattern (match arm, `if val`, `elif val`, `while val`) so
    /// `option_pattern_shape_diag` can name a source location instead of only
    /// the run. `Pattern` itself carries no span; `MatchArm` and `IfStmt` do.
    pub(super) current_pattern_span: Option<(usize, usize)>,
    /// Line of the statement being lowered, for diagnostics raised below
    /// statement level (the E1003 Optional-vs-bare equality).
    pub(super) current_stmt_line: Option<usize>,
    /// Address of the AST node that is the implicit tail of the function body
    /// being lowered, when that tail is a `match` and the function declares a
    /// non-void return: its value is the return value, so a fall-through must
    /// fail closed like a `val`-position match. Compared by address only.
    /// doc/08_tracking/bug/seed_value_match_no_arm_yields_nil_2026-11-02.md
    pub(super) value_tail_match: Option<usize>,
    /// Addresses of the bare-name expression statements that are the implicit
    /// return value of the function being lowered (its tail, through tail
    /// `if`/`elif`/`else` and `match` arms), when the declared return type is
    /// a typed non-optional slot. A presence-narrowed name there is returned
    /// as its payload, not as the Option. Compared by address only.
    /// doc/08_tracking/bug/seed_presence_guard_narrows_block_tail_value_2026-12-11.md
    pub(super) fn_tail_value_names: std::collections::HashSet<usize>,
    /// Set while lowering a function declared `-> T` with `T` one of its
    /// (or its impl's) generic parameters: the addresses of its implicit
    /// return-value expression statements (tail, through `if`/`elif`/`else`
    /// and `match` arms). `T` erases to `any`, so the declared-return check
    /// admits a `T?`; `reject_generic_option_return` closes that.
    pub(super) fn_generic_return_tails: Option<std::collections::HashSet<usize>>,
    /// Module resolver for loading types from imports (optional for backward compatibility)
    pub(super) module_resolver: Option<ModuleResolver>,
    /// Current file being compiled (for resolving relative imports)
    pub(super) current_file: Option<PathBuf>,
    /// Track loaded modules to prevent circular dependencies.
    ///
    /// This is the ACTIVE import path, not a visited set: a module is inserted
    /// before its imports are followed and removed afterwards.
    pub(super) loaded_modules: HashSet<PathBuf>,
    /// The same active import path in visit order, so a detected cycle can be
    /// named (`a -> b -> c -> a`) rather than merely suppressed.
    pub(super) import_stack: Vec<PathBuf>,
    /// Import cycles observed while loading this module's imports.
    ///
    /// Cycles are tolerated, not rejected -- the loader has always absorbed
    /// them and returning an error here would break every existing build that
    /// contains one. They are recorded so they can be reported.
    pub(super) import_cycles: Vec<Vec<PathBuf>>,
    /// Track materialized import targets per module path. A module can be
    /// imported multiple times with different grouped symbols; path-only
    /// de-duplication skips later function imports.
    pub(super) loaded_import_targets: HashSet<(PathBuf, String)>,
    /// Resolved unit keys whose own transitive dependencies have already been
    /// loaded into this `Lowerer`. Keyed by `(unit_key, private_selection)`,
    /// storing whether that walk skipped any private extern declarations.
    pub(super) loaded_unit_deps: HashMap<(PathBuf, Vec<String>), bool>,
    /// Resolved unit keys whose intra-file type placeholders and scalar unit
    /// erasures were already pre-registered in this `Lowerer`.
    pub(super) preregistered_unit_placeholders: HashSet<PathBuf>,
    /// Resolved unit keys whose type names `preregister_imported_type_names`
    /// already placed. Placeholders are only added when absent and are never
    /// removed, so a second pass over the same unit is a no-op (but used to
    /// re-walk its items and re-`read_dir` its package every time).
    pub(super) preregistered_units: HashSet<PathBuf>,
    /// Memo for `resolve_imported_module_path`, keyed by (importing file,
    /// module segments, optional Single/Aliased target name).
    pub(super) resolved_import_paths: std::cell::RefCell<HashMap<(PathBuf, Vec<String>, Option<String>), crate::module_resolver::ResolvedModule>>,
    /// Nesting depth of dependency-only import loads: an imported module's own
    /// `use` statements, followed so its signatures resolve. Aliases those
    /// statements declare are private to that module and must not become
    /// names of the module being lowered (see `materialize_import_aliases`).
    pub(super) dependency_import_depth: usize,
    /// Bare enum name -> declaring file of the enum the module being lowered
    /// imported explicitly. Any later load (incl. dependency-only) of a same-named
    /// enum from another file must not replace it in the bare-name registry.
    pub(super) direct_enum_owners: HashMap<String, PathBuf>,
    /// Type aliases bound by the `use` lines of the module being lowered:
    /// alias -> (original name, aliased type). A dependency may declare or
    /// import another type under the alias name while it loads, so these are
    /// restored once every import is in (`reassert_direct_type_aliases`).
    pub(super) direct_type_aliases: HashMap<String, (String, TypeId)>,
    /// `use a.b as g` / `use a.b` of the module being lowered: `g` / `b` ->
    /// `a.b`. A module import loads none of the module's types; `g.Type(...)`
    /// loads the one it names (`qualified_import_constructor_type`).
    pub(super) module_import_paths: HashMap<String, simple_parser::ast::ModulePath>,
    /// Per module import: the module's file and the names of the structs and
    /// classes it declares (`None`: not a resolvable module). Filled on first
    /// use by `module_import_type_file`.
    pub(super) module_import_type_names: HashMap<String, Option<(PathBuf, HashSet<String>)>>,
    /// Enum names some `use` of the module being lowered requests explicitly.
    pub(super) direct_enum_wanted: HashSet<String>,
    /// Active `load_imported_types` import keys, outermost first.
    pub(super) import_key_stack: Vec<(PathBuf, String)>,
    /// Per import key: every enum registered while that import was loading.
    pub(super) enum_loads: HashMap<(PathBuf, String), Vec<LoadedEnum>>,
    /// Memory safety warning collector
    pub(super) memory_warnings: MemoryWarningCollector,
    /// Lifetime inference context for tracking reference lifetimes
    pub(super) lifetime_context: LifetimeContext,
    /// Capability environment for tracking active reference capabilities
    pub(super) capability_env: CapabilityEnv,
    /// Type aliases: alias_name -> original_name
    pub(super) type_aliases: HashMap<String, String>,
    /// Aliases with type parameters: `type Br<T> = Result<T, Er>`. See
    /// `expand_generic_alias`.
    pub(super) generic_aliases: HashMap<String, simple_parser::ast::TypeAliasDef>,
    /// Declarations of the generic enums in scope, for `Po<Er>`.
    pub(super) generic_enums: HashMap<String, simple_parser::ast::EnumDef>,
    /// `Owner.method` -> the type parameter of `Owner` that is its result:
    /// `class Bx<T>: fn get() -> T`.
    pub(super) owner_param_returns: HashMap<String, String>,
    /// Record units (`unit Name: T`) erased to their underlying scalar `T`.
    pub(super) record_unit_scalars: HashMap<String, TypeId>,
    /// Free-function (`f`) and method (`Type.m`, `self` excluded) signatures
    /// as authored type names, used to carry unit identity across calls for
    /// SPL-UNIT-002. A name declared twice with different signatures is
    /// stored empty (never checked).
    pub(super) fn_sig_type_names: HashMap<String, super::type_registration::UnitSig>,
    /// Struct/class fields as authored type names, for SPL-UNIT-002 on
    /// `p.field` and constructor field arguments.
    pub(super) type_field_type_names: HashMap<String, Vec<(String, Option<String>)>>,
    /// Function aliases: alias_name -> original_name
    pub(super) function_aliases: HashMap<String, String>,
    /// Free-function names THIS module's own source declares. Used to detect a
    /// `use m.{f as g}` whose original name `f` is also defined locally: on the
    /// non-flattened (native/AOT) lane, rewriting `g` back to the bare `f`
    /// there binds the LOCAL `f` and silently loses the import.
    pub(super) own_declared_function_names: std::collections::HashSet<String>,
    /// Names of the types this module's AST implements a trait for
    /// (`impl T for X`). Their instances carry an 8-byte vtable header ahead
    /// of field 0, which a receiver-blind field load cannot see; see
    /// `blind_field_candidate_has_vtable_header`.
    pub(super) trait_implementor_names: std::collections::HashSet<String>,
    /// Struct/class names this module declares itself. An imported
    /// constructor-call default `T(...)` is lowered in the caller only when `T`
    /// is not one of these (a local `T` would shadow the callee type).
    pub(super) own_declared_type_names: std::collections::HashSet<String>,
    /// Bare names registered both as `struct` and as `class` in this module.
    pub(super) mixed_kind_type_names: std::collections::HashSet<String>,
    /// Names this module imports by `use` (`*` for a glob import). A constructor
    /// default is lowered in the caller only for a type the caller itself sees.
    pub(super) own_imported_names: std::collections::HashSet<String>,
    /// Defining files of every imported struct/class, by bare name. A
    /// constructor default is lowered in the caller only when the caller sees
    /// exactly the callee module's own type (same single defining file).
    pub(super) imported_type_owners: HashMap<String, std::collections::HashSet<std::path::PathBuf>>,
    /// Defining files of every imported free function, by bare name.
    pub(super) imported_fn_owners: HashMap<String, std::collections::HashSet<std::path::PathBuf>>,
    /// All struct/class module owners in a flattened unit, keyed by bare name
    /// (recorded before `qualify_flattened_structs` renames colliding types).
    pub(super) flatten_all_type_owners: HashMap<String, Vec<Option<String>>>,
    /// Defining module owner for each entry in `fn_param_defaults` (emitted symbol -> owner).
    pub(super) fn_param_default_owners: HashMap<String, Option<String>>,
    /// Reverse lookup for suggestions: original -> Vec<aliases>
    pub(super) type_aliases_reverse: HashMap<String, Vec<String>>,
    /// Reverse lookup for function suggestions: original -> Vec<aliases>
    pub(super) function_aliases_reverse: HashMap<String, Vec<String>>,
    /// Deprecated items: name -> deprecation_message (None if no message)
    pub(super) deprecated_items: HashMap<String, Option<String>>,
    /// Deprecation warning collector
    pub(super) deprecation_warnings: DeprecationWarningCollector,
    /// Type inference configuration for empty collections
    pub(super) type_inference_config: TypeInferenceConfig,
    /// Pre-registered method return types: "ClassName.method" -> return TypeId
    pub(super) method_return_types: HashMap<String, TypeId>,
    /// Local non-generic free-function signatures for UFCS method-syntax fallback:
    /// fn name -> Some((min_arity, max_arity, first_param_ty, ret_ty)), or None if ambiguous.
    pub(super) local_free_fn_ufcs_sigs: HashMap<String, Option<(usize, usize, TypeId, TypeId)>>,
    /// Same rows for IMPORTED free functions (declared first parameter that
    /// resolves here, non-`Any` return), consulted only for a name with no
    /// same-module row, so a local declaration wins over an import.
    pub(super) imported_free_fn_ufcs_sigs: HashMap<String, Option<(usize, usize, TypeId, TypeId)>>,
    /// Authored free-function return types, before trait aliases erase to Any.
    pub(super) declared_function_returns: HashMap<String, Option<crate::hir::HirTraitDispatch>>,
    pub(super) trait_declared_owners: HashMap<std::path::PathBuf, HashMap<String, crate::hir::HirTraitDispatch>>,
    /// M12 3b: free-function parameter default-value expressions, keyed by
    /// function name (one Option per declared parameter; None = no default).
    /// Keyed by the emitted owner-specific symbol for flattened definitions.
    /// Captured from the AST during module lowering so omitted trailing
    /// arguments can be filled at call sites (`lower_call`).
    pub(super) fn_param_defaults: HashMap<String, Vec<Option<Expr>>>,
    /// `Owner.method` -> per user parameter, the declared `(param_types, ret_type)`
    /// of a `fn(...)`-typed parameter (`None` for any other parameter). An inner
    /// `None` is an erased generic parameter (`T` -> `ANY`). Lets a lambda
    /// passed to a method take its declared callback parameter and return types,
    /// as a lambda passed to a free function already does (`expr/calls.rs`).
    pub(super) method_callback_param_types:
        HashMap<String, Vec<Option<(Vec<Option<simple_parser::ast::Type>>, Option<simple_parser::ast::Type>)>>>,
    /// Importing module identity -> visible name -> parameter defaults.
    /// Separate from local declarations so cached facades and aliases retain
    /// the selected import's contract without a process-wide bare-name lookup.
    pub(super) imported_fn_param_defaults: HashMap<PathBuf, HashMap<String, Vec<Option<Expr>>>>,
    /// Declared parameter names, parallel to `fn_param_defaults` /
    /// `imported_fn_param_defaults` (same keys, same order). Lets a call that
    /// uses named arguments be mapped onto declared slots at the call site.
    pub(super) fn_param_names: HashMap<String, Vec<String>>,
    pub(super) imported_fn_param_names: HashMap<PathBuf, HashMap<String, Vec<String>>>,
    /// Per-parameter `bool`-declared slots, parallel to `fn_param_names`
    /// (same keys, same order). Drives the static bool-argument admission
    /// check at HIR call sites
    /// (doc/08_tracking/bug/bool_typed_parameter_accepts_non_bool_and_jit_corrupts_it_2026-08-04):
    /// a literal non-bool argument at a `bool` parameter is rejected at
    /// lowering so the JIT lane cannot re-tag it into a corrupt value.
    pub(super) fn_param_bool: HashMap<String, Vec<bool>>,
    /// Per-parameter DI-injected slots (`@inject` / `@sys_inject` function or
    /// parameter-level `@inject`), parallel to `fn_param_names`. Omitted
    /// injected parameters are resolved during MIR DI lowering, so HIR
    /// positional arity checks must not refuse them early.
    pub(super) fn_inject_params: HashMap<String, Vec<bool>>,
    /// Which parameters of a function are `&mut`.
    pub(super) fn_param_borrowed: HashMap<String, Vec<Option<BorrowedParam>>>,
    /// Which parameters of a function-typed value (`TypeId` of `HirType::Function`,
    /// which is not interned) are `&mut`.
    pub(super) fn_type_borrowed_params: HashMap<TypeId, Vec<Option<BorrowedParam>>>,
    /// The same for `Owner.method`, without `self`. Empty when two owners of
    /// one name disagree.
    pub(super) method_param_borrowed: HashMap<String, Vec<Option<BorrowedParam>>>,
    /// Per-parameter declared simple type name (`Kind` or `Kind?` -> "Kind"),
    /// parallel to `fn_param_names`. Lets the enum-slot admission check
    /// (`reject_callable_for_enum_slot`) see a callee whose HIR value type is
    /// not yet a `Function` (declared after the caller).
    pub(super) fn_param_type_names: HashMap<String, Vec<Option<String>>>,
    /// Which declared parameters are `T?`, parallel to `fn_param_type_names`
    /// (whose row drops the `?`): the E-OPTION-ARG check must not treat a
    /// forward callee's `x: T?` slot as a required `T`.
    /// doc/08_tracking/bug/seed_option_arg_false_positive_on_optional_param_2026-12-15.md
    pub(super) fn_param_optional_slots: HashMap<String, Vec<bool>>,
    /// Which declared parameters are explicitly traits (`dyn Trait` or an
    /// imported function parameter naming an imported `Node::Trait`), parallel
    /// to `fn_param_type_names`. Used when the trait definition is not in
    /// `module.trait_infos` (e.g. `dyn Trait` or unimported trait from helper).
    pub(super) fn_param_trait_slots: HashMap<String, Vec<bool>>,
    /// Same as `fn_param_type_names` for class/struct/impl/trait methods
    /// (including imported ones), keyed `Owner.method`, `self` excluded. The
    /// enum-slot check consumes it only for a receiver declared in the file
    /// being lowered; the float-into-int check consumes every row.
    pub(super) method_param_type_names: HashMap<String, Vec<Option<String>>>,
    /// Which declared parameters are `T?`, parallel to `method_param_type_names`
    /// and kept in lockstep under the same collision-empties rule.
    pub(super) method_param_optional_slots: HashMap<String, Vec<bool>>,
    /// Which declared method parameters are explicitly traits (`dyn Trait` or a
    /// `Node::Trait` in an imported owner's file), parallel to `method_param_type_names`.
    pub(super) method_param_trait_slots: HashMap<String, Vec<bool>>,
    /// Declared parameter NAMES of class/struct/impl/enum/trait methods
    /// (local and imported), keyed `Owner.method`, `self` excluded. Same
    /// collision rule as `method_param_type_names`: a disagreeing second row
    /// empties the entry. Consumed by `bind_named_method_args` so a named
    /// argument binds to its declared slot, as in the interpreter.
    pub(super) method_param_names: HashMap<String, Vec<String>>,
    /// Parameter count of each trait method that declares a default, by method name
    /// (the largest, when traits share the name). A receiver of unknown type may not
    /// omit any: see `reject_default_of_unknown_receiver`.
    pub(super) trait_defaulted_method_arity: HashMap<String, usize>,
    /// Types whose `new` declares no return type: an initializer, not a factory.
    pub(super) initializer_new_types: std::collections::HashSet<String>,
    /// Declared word-array shape per array parameter (`[i64]`, `List<u32>`, `[[i64]]`, `[i64]?`),
    /// parallel to `fn_param_type_names` / `method_param_type_names`, keyed the
    /// same way. Lets the `[u8]`-into-word-array check see a slot whose type is
    /// known only by its AST spelling.
    pub(super) fn_param_array_elems: HashMap<String, Vec<Option<WordArraySlot>>>,
    pub(super) method_param_array_elems: HashMap<String, Vec<Option<WordArraySlot>>>,
    /// `Owner.method` -> per user parameter, declared optional-element array AST
    /// type (`[T?]` / `[Option<T>]`), so method call arguments like
    /// `obj.consume(rows.map(\r: r.first()))` inherit `[T?]` target typing.
    pub(super) method_param_optional_array_types: HashMap<String, Vec<Option<simple_parser::ast::Type>>>,
    /// `Owner.method` keys of `method_param_type_names` declared `static`:
    /// only these rows are checked at a `Type.method(args)` call, so an
    /// instance method called with an explicit receiver never shifts slots.
    pub(super) static_method_names: HashSet<String>,
    /// Whole-program map of free-function name -> declared return type,
    /// built by `build_import_map`. Functions reached via the global import map
    /// (called without a `use` import) otherwise have no return-type info, so
    /// their call results become ANY and field access on them fails. Resolved
    /// into `method_return_types` in Pass 0.5c (additive: upgrade-only).
    pub(super) global_fn_return_types: Option<std::sync::Arc<HashMap<String, Type>>>,
    /// Native project: the `&mut` parameters of all its modules.
    pub(super) project_borrowed_params: Option<std::sync::Arc<BorrowedParams>>,
    /// Native project: mangled symbol -> per-parameter read-only/non-retaining flags.
    pub(super) project_readonly_params: Option<std::sync::Arc<HashMap<String, Vec<bool>>>>,
    pub(super) global_method_param_defaults: Option<std::sync::Arc<std::collections::HashMap<String, Vec<Option<simple_parser::ast::Expr>>>>>,
    /// Module-qualified source call (`variables.env_get`) to its exact native
    /// owner. Native-project builds populate this before expression lowering
    /// so duplicate bare functions do not turn the namespace into a global.
    pub(super) qualified_import_functions: Option<QualifiedImportFunctions>,
    /// Native project: mangled symbols of inherited trait-default rows
    /// (`imports.rs` `inherit_trait_defaults`). The import loader registers
    /// an inherited default's signature only for a `Type.method` this module
    /// binds to one of them; `None` (no project) registers none.
    pub(super) inherited_default_symbols: Option<std::sync::Arc<std::collections::HashSet<String>>>,
    /// Local alias -> original symbol name, for selective imports written
    /// `use m.{f as g}`.
    ///
    /// Module flattening merges `f` into the unit under its ORIGINAL name while
    /// call sites still say `g`, and records the mapping as
    /// `__simple_flatten_import_binding__=` marker consts. Every consumer of
    /// those markers used to live in the interpreter, so the codegen lane
    /// emitted `g` as an unresolved external symbol -- a silent whole-module
    /// JIT fallback (100-1000x) or a hard E1002 under AOT, where baremetal
    /// units have no interpreter to fall back to. Populated by
    /// `collect_flattened_import_aliases`, consumed by `lower_identifier`. See
    /// `doc/08_tracking/bug/aliased_use_import_does_not_bind_in_transitive_module_2026-08-10.md`.
    /// Keyed by local name only: two importers binding the same local name
    /// from different sources clobber each other here.
    pub(super) import_alias_bindings: HashMap<String, String>,
    /// Flattened unit only: every free-function name -> the flatten owner of
    /// each definition in item order (`None` = the untagged entry module).
    /// A name whose owners differ is a cross-module collision; each colliding
    /// definition is lowered under `flatten_emitted_symbol` so a selective
    /// import can no longer make a same-named function in another module
    /// override the importer's own (or vice versa). See
    /// `doc/08_tracking/bug/selective_use_leaks_same_named_fn_2026-09-13.md`.
    pub(super) flatten_fn_owners: HashMap<String, Vec<Option<String>>>,
    /// Flattened unit only: extern name -> (declaring owner, resolved return
    /// type) for every `extern fn` declaration of that name. Co-compiled modules
    /// may declare one runtime symbol with different return types (e.g.
    /// `rt_tuple_get(..) -> i64` vs `rt_tuple_get<T>(..) -> T?`); a call is typed
    /// by its own module's declaration, not the last one registered. See
    /// `doc/08_tracking/bug/seed_jit_extern_return_type_last_wins_2026-11-27.md`.
    pub(super) flatten_extern_owner_returns: HashMap<String, Vec<(Option<String>, TypeId)>>,
    /// Flattened unit only: extern name -> (declaring owner, resolved parameter
    /// types, resolved return type) for every `extern fn` declaration of that
    /// name. Co-compiled modules may declare one runtime symbol with different
    /// parameter shapes (e.g. `parser_types_expr.spl`'s
    /// `rt_tuple_get<T>(tuple: i64, index: i64) -> T?` vs `rt_prims.spl`'s
    /// `rt_tuple_get(pair: (i64, i64), index: i64) -> i64`). Without this, the
    /// last declaration overwrites `extern_param_types` globally and MIR skips
    /// unboxing an `any`-typed argument into a raw `i64` slot (bug
    /// `seed_jit_check_refuses_every_file_with_a_type_name_2026-12-31`).
    pub(super) flatten_extern_owner_params: HashMap<String, Vec<(Option<String>, Vec<TypeId>, TypeId)>>,
    /// Link symbols reserved by explicit runtime declarations. A same-named
    /// Simple function gets an owner-qualified implementation symbol, so an
    /// explicit call of the C target cannot bind the Simple definition.
    runtime_link_symbols: HashSet<String>,
    /// Extern name -> (declaring owner, link symbol) for every `extern`
    /// declaration of that name; the symbol is the name itself unless a
    /// body-less `@extern("runtime", "rt_x")` aliases it. Calls resolve an
    /// alias through the CALLER's module (`owner_scoped_extern_alias`), so two
    /// modules' private `q` aliases each bind their own target (todo 1138).
    pub(super) flatten_extern_owner_links: HashMap<String, Vec<ScopedExternDecl>>,
    pub(super) flattened_extern_reexports: crate::value::ExternReexports,
    pub(super) has_extern_aliases: bool,
    /// Runtime aliases the current unit has seen but cannot reach by its
    /// imports. Keep an unresolved reference from becoming a native stub.
    pub(super) hidden_private_extern_aliases: HashSet<String>,
    /// Source names selectively imported by the current visible import path.
    pub(super) private_extern_selection: Vec<String>,
    /// Bumped for each private alias skipped while walking import metadata.
    pub(super) skipped_private_extern_declarations: usize,
    /// Imports that need an exact selective replay after a public-only load.
    pub(super) private_extern_replay_imports: HashSet<(PathBuf, String)>,
    /// Flattened unit only: importer owner -> local name -> (source owner,
    /// source name), decoded from every `__simple_flatten_import_binding__`
    /// marker. Keyed by importer, unlike `import_alias_bindings`.
    pub(super) flatten_owner_import_bindings: HashMap<String, HashMap<String, (String, String)>>,
    /// Flattened unit only: importer owner -> every source owner it glob-imports
    /// (`use m.*` / `export use m.*`), in marker order. The `*` markers are
    /// not name bindings, so `flatten_owner_import_bindings` cannot hold them;
    /// `flatten_reexport_definer` follows these edges through glob facades.
    pub(super) flatten_owner_glob_sources: HashMap<String, Vec<String>>,
    /// Flattened unit only: importer owner -> local namespace name -> source
    /// owner, decoded from every `__simple_flatten_module_namespace__` marker
    /// (`use a.b` / `use a.b as m`). Consumed by `resolve_flatten_namespace_*`.
    pub(super) flatten_owner_module_namespaces: HashMap<String, HashMap<String, String>>,
    /// Function-body `use` imports active while lowering the current function.
    /// Saved/cleared/restored per function in `lower_function` so a local `use`
    /// inside `fn f()` settles co-compiled name collisions in `f`'s body without
    /// leaking to sibling functions.
    pub(super) local_fn_import_bindings: HashMap<String, (String, String)>,
    pub(super) local_fn_glob_sources: Vec<String>,
    pub(super) local_fn_module_namespaces: HashMap<String, String>,
    /// Lazy snapshot of `(globals, glob_private_globals, immutable_globals, loaded_import_targets)`
    /// taken on the first function-body `Node::UseStmt` and restored when leaving
    /// that function (or lambda), preventing function-local `use` mutations from
    /// leaking into sibling functions while keeping module-level promotions intact.
    pub(super) local_fn_saved_global_scope: Option<LocalFnGlobalScopeSnapshot>,
    /// Globals introduced solely by function-body `Node::UseStmt` inside functions
    /// that lowered cleanly, merged into `HirModule::globals` at module finish.
    pub(super) local_fn_emitted_globals: HashMap<String, TypeId>,
    /// True when lowering a single-unit JIT program (as opposed to a separate
    /// native-project object file), so unflattened function-body `use` globals
    /// are materialized locally under owner-mangled symbols.
    pub(super) jit_single_unit: bool,
    /// `(owner_path, decl_name) -> owner-mangled symbol` for module globals
    /// discovered only via function-body `use` in `jit_single_unit` mode.
    pub(super) local_use_unflattened_global_symbols: HashMap<(String, String), String>,
    /// Dynamic (non-const) initializers for unflattened function-body `use`
    /// globals, lowered in `lower_dynamic_module_init`.
    pub(super) local_use_dynamic_inits: Vec<(String, TypeId, String, simple_parser::ast::Expr)>,
    /// Parsed ASTs of unflattened modules discovered via function-body `use`
    /// in `jit_single_unit` mode, keyed by normalized owner path.
    pub(super) local_use_unflattened_modules: HashMap<String, std::sync::Arc<simple_parser::ast::Module>>,
    /// `(owner_path, fn_name) -> owner-mangled symbol` for helper functions of
    /// unflattened modules referenced by a lazily materialized global init.
    pub(super) local_use_unflattened_fn_symbols: HashMap<(String, String), String>,
    /// Unflattened helper functions queued to be lowered before
    /// `lower_dynamic_module_init`.
    pub(super) local_use_unflattened_functions: Vec<(String, simple_parser::ast::FunctionDef)>,
    /// Flatten owner of the function whose body is being lowered.
    pub(super) current_function_owner: Option<String>,
    /// Flattened unit only: module-global name declared by two or more
    /// distinct owners -> owner of each declaration in item order. Those
    /// declarations are lowered under `flattened_global_symbol` (see
    /// `module_lowering/flatten_global_owner.rs`).
    pub(super) flatten_global_owners: HashMap<String, Vec<Option<String>>>,
    /// Flattened unit only: every module-global name (colliding or not) ->
    /// owner of each declaration in item order.
    pub(super) flatten_all_global_owners: HashMap<String, Vec<Option<String>>>,
    /// Owner-exact symbol of each colliding flattened global -> its owner.
    pub(super) flatten_global_symbol_owners: HashMap<String, Option<String>>,
    pub(super) extern_alias_global_collisions: HashSet<String>,
    /// `(owner, name)` of every module global -> its scalar literal when it is
    /// a literal `const`, else `None`. Lets an omitted `param = CONST` default
    /// be inlined as its literal (`call_site_defaults`).
    pub(super) flatten_const_literals: super::module_lowering::ConstLiteralCensus,
    /// Flattened unit only: struct/class name declared by two or more
    /// distinct owners with differing layouts -> owner of each declaration
    /// (see `module_lowering/flatten_struct_owner.rs`).
    pub(super) flatten_struct_owners: super::module_lowering::FlattenStructOwners,
    /// Per-owner type-name scope cache for `flatten_struct_owners`.
    pub(super) flatten_struct_scopes: HashMap<Option<String>, super::module_lowering::FlattenStructScope>,
    /// When true, unknown types resolve to ANY instead of erroring.
    /// This allows compilation to proceed even when imports can't be fully resolved.
    pub(super) lenient_types: bool,
    /// Names that `lenient_types` lowered to `HirExprKind::Global` because they
    /// resolved to nothing. Each becomes a `GlobalLoad` and, if no other module
    /// defines it, an undeclared symbol that only fails at LINK time with no
    /// source location. Collected so such a failure is attributable; see
    /// `lenient_global_diag`.
    pub(super) lenient_globals: LenientGlobalCollector,
    /// Names of extern function declarations for codegen
    pub(super) extern_fn_names: HashSet<String>,
    /// Function names whose `i64` return word carries an erased tagged
    /// `RuntimeValue` (thin wrappers around `rt_enum_payload` / `rt_tuple_get` / etc.).
    pub(super) erased_runtime_value_fns: HashSet<String>,
    /// Function names imported via `use` statements (should not become globals in MIR)
    pub(super) imported_function_names: HashSet<String>,
    pub(super) imported_readonly_params: HashMap<String, Vec<bool>>,
    /// `HirType::Function` of each imported free function, for the function
    /// used as a VALUE. `globals` keeps the RETURN type under the same name
    /// (callers read it that way), so a value reference typed from `globals`
    /// claimed `add_one: i64` -- MIR then `BoxInt`ed the code pointer and the
    /// cranelift backend had no signature to build its `$boxed` entry from.
    pub(super) imported_function_value_types: HashMap<String, TypeId>,
    /// `Owner.method` keys whose imported definitions disagreed on parameter
    /// types (or used variadics); excluded from `imported_method_param_types`.
    pub(super) imported_method_param_collisions: HashSet<String>,
    /// `HirType::Function` of each free function DECLARED in this unit, recorded
    /// at registration so a module-level `val G = f` (lowered before any body)
    /// is typed as a function value rather than ANY.
    pub(super) declared_function_value_types: HashMap<String, TypeId>,
    /// Free function names with more than one declared signature in this unit
    /// (`expect(value: bool)` vs `expect(value)`). `declared_function_value_types`
    /// is last-wins for these, so inference must not treat it as authoritative.
    pub(super) overloaded_function_names: HashSet<String>,
    /// `HirType::Function` of a lowered function used as a call argument or
    /// callee, registered once per symbol by `global_fn_value_type`: the type
    /// registry does not intern, so registering per call grew RSS.
    pub(super) global_fn_value_type_memo: HashMap<String, TypeId>,
    /// The value types (registered at declaration, and once lowered) of a
    /// function with no annotated result, mapped to its symbol. The registry
    /// does not intern, so a TypeId names the function it was registered for,
    /// also through a local bound to it (`val f = label`).
    pub(super) unannotated_fn_value_owner: HashMap<TypeId, String>,
    /// Fresh array literal type IDs whose first element does not establish
    /// the type of every member. Aliases carry the same type ID.
    pub(super) unproven_array_literals: HashSet<TypeId>,
    /// Each lambda gets a fresh function TypeId. Record unreliable scalar
    /// results here, never against the shared primitive TypeIds.
    pub(super) unproven_lambda_results: HashSet<TypeId>,
    /// Every return path of each named function with an inferred result.
    /// A missing value or unresolved path prevents a concrete result proof.
    pub(super) unannotated_fn_results: HashMap<String, Option<Vec<(TypeId, Option<LiteralRange>)>>>,
    pub(super) pending_fn_result_checks: Vec<(String, TypeId, String)>,
    /// Generic free functions `fn f<T>(.., x: T, ..) -> T`: name -> parameter
    /// index/name and generic parameter index of the returned type param.
    /// Erased generics type the call as Any; a struct/class argument (or
    /// explicit `<Struct>`) recovers the nominal struct identity.
    pub(super) generic_identity_param: HashMap<String, GenericIdentityParamSpec>,
    /// Functions declared without a return annotation, by every key
    /// `generic_identity_param` uses (see `implicit_generic.rs`). The value is
    /// whether the body yields a value, known once the body is lowered.
    pub(super) unannotated_return_fns: HashMap<String, Option<bool>>,
    /// Typed uses of an uninferred value: (callee whose body was not yet
    /// lowered, error), judged once every body is lowered (a procedure's call
    /// is `()`, not an uninferred value).
    pub(super) pending_uninferred_uses: Vec<(Option<String>, super::error::LowerError)>,
    /// The entry file is a script by file kind (`.shs` / `.sscript`).
    pub(super) entry_is_script: bool,
    /// Untyped values at typed uses are errors (`SIMPLE_STRICT_ANY=1`), not
    /// the default warnings.
    pub(super) strict_any: bool,
    /// Canonical `module_prefix__Type` layouts from all compilation units.
    pub(super) global_struct_defs: Option<GlobalStructDefs>,
    /// Canonical `module_prefix__Type` -> declared field `= default` exprs,
    /// keyed like `global_struct_defs`. Fallback for `struct_field_defaults`
    /// when the constructed type reached this module only through the global
    /// layout map (e.g. a glob re-export), so its declaration was never
    /// registered locally and an omitted field would otherwise get nil.
    pub(super) global_struct_field_defaults: Option<GlobalStructFieldDefaults>,
    /// Bare names that have exactly one canonical nominal owner.  This is a
    /// compatibility index, never an identity source for colliding types.
    pub(super) unique_global_struct_owners: Option<UniqueStructOwners>,
    /// Resolver declaration path -> canonical module owner metadata.
    pub(super) struct_module_owners: Option<StructModuleOwners>,
    /// Duplicate struct/class definitions keyed by bare type name. Each value
    /// preserves all colliding layouts so field fallback can pick a unique
    /// variant by field name without merging incompatible offsets.
    pub(super) duplicate_global_struct_defs: Option<DuplicateGlobalStructDefs>,
    /// Field names that appear in more than one globally-known struct.
    /// Cross-module lookups skip these to avoid picking the wrong struct's
    /// byte offset (see the BeDomNode/BeLayoutBox `children` collision that
    /// originally motivated the old "single-field structs only" filter).
    pub(super) ambiguous_field_names: Option<AmbiguousFieldNames>,
    /// Global enum definitions from all compilation units, keyed by enum
    /// name with payload field types per variant. Set by the native_project
    /// compiler driver before `lower_module` runs and consumed by
    /// `register_global_enums()` to eagerly seed `module.types.name_to_id`
    /// and `globals` with real enum TypeIds. Without this, cross-module
    /// enum receivers reached via re-export (and not via a direct `use`
    /// chain) leave `lookup(EnumName)` returning None and the enum-variant
    /// early-return in `expr/access.rs::lower_field_access` falls through
    /// to the field-access fallback (W13-F class 1, fixed in W15-H).
    pub(super) global_enum_defs: Option<GlobalEnumDefs>,
    /// `user_option_shaped_enums`, keyed by the type count it was built at.
    pub(super) user_option_shaped_cache: Option<(usize, std::sync::Arc<Vec<(i64, Option<i64>, bool)>>)>,
    /// Bare enum names declared by several modules; their `global_enum_defs`
    /// row is a merged union, so a seeded registration from it is not one
    /// owner's declaration and must not yield a discriminant (#6953).
    pub(super) merged_global_enum_names: Option<std::sync::Arc<std::collections::HashSet<String>>>,
    /// Source file each struct/class bare name was DECLARED in, recorded by
    /// `register_struct`. A name that collides across modules maps to the file
    /// of whichever declaration registered last -- which is exactly the signal
    /// needed: `lower_struct_init_fields` only hard-rejects an unknown named
    /// argument when the construction site sits in that same file, so the
    /// registry entry it validates against is provably the local declaration
    /// and not a same-bare-name struct from another module. See the SOUNDNESS
    /// GATE comment in hir/lower/expr/collections.rs.
    pub(super) struct_decl_files: HashMap<String, Option<PathBuf>>,
    /// Declared field DEFAULT expressions, keyed by struct/class bare name then
    /// field name (`class D: var m: i64 = 7` -> `{"D": {"m": <7>}}`).
    ///
    /// ROOT FIX (JIT omitted-field-default bug, 2026-08-17):
    /// `lower_struct_init_fields` filled every declared slot nothing wrote with
    /// a `HirExprKind::Nil` placeholder, which MIR lowers to the raw nil tag
    /// `3`. Read back through an `i64`-typed field that surfaces as the literal
    /// integer `3`, so `class D: var n: i64 = 0; var m: i64 = 7` constructed as
    /// `D()` printed `n=3 m=3` under the JIT while the interpreter (which
    /// evaluates declared defaults directly) printed `n=0 m=7`. Recording the
    /// default expressions at registration time lets that loop lower the real
    /// default instead. Only bare names with a recorded default are affected;
    /// a field with NO declared default keeps the `Nil` placeholder exactly as
    /// before.
    pub(super) struct_field_defaults: HashMap<String, HashMap<String, Expr>>,
    /// Flatten owner of each type in `struct_field_defaults` (`None`: the entry,
    /// or a unit that is not flattened). See `lower_field_default`.
    pub(super) struct_field_default_owners: HashMap<String, Option<String>>,
    /// Authored field types and declaration provenance keyed by receiver TypeId.
    /// A reused type id from conflicting owners is tombstoned, not guessed. Preserve
    /// Optional and generic structure: only payload bindings may acquire the
    /// inner trait identity; the Option carrier itself must never acquire it.
    pub(super) struct_field_declared_types: HashMap<TypeId, Option<(String, HashMap<String, Type>)>>,
    /// Payload field names by enum name: `HirType::Enum` keeps the payload
    /// types only. One entry for each declaration of that name.
    pub(super) enum_payload_field_names: HashMap<String, Vec<EnumPayloadFieldNames>>,
    /// Local bindings authored as untyped empty array literals (`var xs = []`).
    ///
    /// These start as `[Any]` placeholders in HIR so later builtin `append`
    /// calls can specialize the local to the appended element type instead of
    /// freezing the seed to the configured scalar default element type.
    pub(super) untyped_empty_array_locals: HashSet<usize>,
    /// Local bindings authored without an explicit type annotation whose
    /// initial array literal defaulted to `[i64]` (e.g. `var xs = [1]`).
    /// If a `u64` element or `[u64]` array is later pushed/extended into `xs`,
    /// `xs` widens to `[Any]` so subsequent element reads preserve `HeapUInt`
    /// values `>= 2^63` instead of unboxing them as signed `i64`.
    pub(super) undeclared_i64_array_locals: HashSet<usize>,
    /// Active function generic parameter names (type & const generic params).
    pub(super) active_fn_generic_params: Vec<String>,
    /// Active function generic trait bounds (e.g. `C: FromIterator<...>`).
    pub(super) active_fn_generic_bounds: Vec<HirGenericBound>,
    /// Active impl/struct generic parameter names (type & const generic params).
    pub(super) active_impl_generic_params: Vec<String>,
    /// Active `(type_name, resolved_type_id)` of the enclosing `impl` block so
    /// parameterized builtin `impl` targets (`Result<T, E>`, `Option<T>`, `[T]`)
    /// give `self` its real `HirType` instead of falling back to `TypeId::VOID`.
    pub(super) active_impl_target: Option<(String, TypeId)>,
    /// Expected target TypeId propagated from `let x: Target = ...` or return types.
    pub(super) expected_target_type: Option<TypeId>,
    /// Active impl associated type bindings (`Self.Item -> Type`).
    pub(super) active_self_assoc_types: HashMap<String, Type>,
}

thread_local! {
    /// Private-fn references found by the lowering in progress; `Some` while
    /// the gate is armed (JIT run lane only, see `arm_private_ref_gate`).
    static PRIVATE_REF_VIOLATIONS: std::cell::RefCell<Option<Vec<PrivateRefViolation>>> = const { std::cell::RefCell::new(None) };
}

thread_local! {
    /// True while the unit being lowered on this thread has a SCRIPT entry
    /// file (see `set_entry_script_mode`).
    static ENTRY_SCRIPT_MODE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Tell the lowerings that follow on this thread whether the entry file is a
/// script by file kind (`.shs` / `.sscript`; `.spl` is a compiled safe module,
/// specs included). Script-owned
/// functions keep dynamically typed value joins; see
/// `Lowerer::join_value_arms`. Only the run/JIT lane sets it.
pub fn set_entry_script_mode(on: bool) {
    ENTRY_SCRIPT_MODE.with(|cell| cell.set(on));
}

pub(crate) fn entry_script_mode() -> bool {
    ENTRY_SCRIPT_MODE.with(|cell| cell.get())
}

fn private_ref_gate_armed() -> bool {
    PRIVATE_REF_VIOLATIONS.with(|cell| cell.borrow().is_some())
}

/// Arm the private-fn reference gate for the lowerings that follow on this
/// thread, until `take_private_ref_violations`.
pub(crate) fn arm_private_ref_gate() {
    PRIVATE_REF_VIOLATIONS.with(|cell| *cell.borrow_mut() = Some(Vec::new()));
}

/// A reference to a private fn of another directory found while lowering.
pub struct PrivateRefViolation {
    /// Emitted name of the function whose body holds the reference; `None`
    /// for module-level code (a global initializer), which always runs.
    pub function: Option<String>,
    /// The visibility error, as the interpreter's call rule words it.
    pub message: String,
}

/// Disarm the gate and return what it recorded: one entry per distinct
/// (holding function, private fn) reference in the lowered unit.
pub fn take_private_ref_violations() -> Vec<PrivateRefViolation> {
    PRIVATE_REF_VIOLATIONS.with(|cell| cell.borrow_mut().take()).unwrap_or_default()
}

impl Lowerer {
    /// Create a new lowerer with STRICT memory mode (Rust-level safety)
    /// Memory safety violations are compile-time ERRORS by default.
    /// Use `with_lenient_mode()` for backwards compatibility during migration.
    pub fn new() -> Self {
        Self {
            module: HirModule::new(),
            globals: HashMap::new(),
            glob_private_globals: HashMap::new(),
            glob_private_suppress_depth: 0,
            global_init_values: HashMap::new(),
            global_init_strings: HashMap::new(),
            global_init_arrays: HashMap::new(),
            global_init_structs: HashMap::new(),
            global_init_functions: HashMap::new(),
            local_globals: HashSet::new(),
            module_value_globals: HashSet::new(),
            immutable_globals: HashSet::new(),
            pure_functions: HashSet::new(),
            proven_nonescaping_functions: HashSet::new(),
            current_class_type: None,
            current_function_name: None,
            suffix_guessed_return_types: HashSet::new(),
            try_err_only_types: HashSet::new(),
            last_method_return_guessed: std::cell::Cell::new(false),
            guessed_float_in_function: std::cell::Cell::new(false),
            guessed_scalar_in_function: std::cell::Cell::new(false),
            current_function_line: None,
            current_pattern_span: None,
            current_stmt_line: None,
            value_tail_match: None,
            fn_tail_value_names: std::collections::HashSet::new(),
            fn_generic_return_tails: None,
            module_resolver: None,
            current_file: None,
            loaded_modules: HashSet::new(),
            import_stack: Vec::new(),
            import_cycles: Vec::new(),
            loaded_import_targets: HashSet::new(),
            loaded_unit_deps: HashMap::new(),
            preregistered_unit_placeholders: HashSet::new(),
            preregistered_units: HashSet::new(),
            resolved_import_paths: std::cell::RefCell::new(HashMap::new()),
            dependency_import_depth: 0,
            direct_enum_owners: HashMap::new(),
            direct_type_aliases: HashMap::new(),
            module_import_paths: HashMap::new(),
            module_import_type_names: HashMap::new(),
            direct_enum_wanted: HashSet::new(),
            import_key_stack: Vec::new(),
            enum_loads: HashMap::new(),
            memory_warnings: MemoryWarningCollector::strict(), // STRICT mode for Rust-level safety
            lifetime_context: LifetimeContext::new(),
            capability_env: CapabilityEnv::new(),
            type_aliases: HashMap::new(),
            generic_aliases: HashMap::new(),
            generic_enums: HashMap::new(),
            owner_param_returns: HashMap::new(),
            record_unit_scalars: HashMap::new(),
            fn_sig_type_names: HashMap::new(),
            type_field_type_names: HashMap::new(),
            function_aliases: HashMap::new(),
            own_declared_function_names: std::collections::HashSet::new(),
            trait_implementor_names: std::collections::HashSet::new(),
            own_declared_type_names: std::collections::HashSet::new(),
            mixed_kind_type_names: std::collections::HashSet::new(),
            own_imported_names: std::collections::HashSet::new(),
            imported_type_owners: HashMap::new(),
            imported_fn_owners: HashMap::new(),
            flatten_all_type_owners: HashMap::new(),
            fn_param_default_owners: HashMap::new(),
            import_alias_bindings: HashMap::new(),
            flatten_fn_owners: HashMap::new(),
            flatten_extern_owner_returns: HashMap::new(),
            flatten_extern_owner_params: HashMap::new(),
            runtime_link_symbols: HashSet::new(),
            flatten_extern_owner_links: HashMap::new(),
            flattened_extern_reexports: crate::value::ExternReexports::default(),
            has_extern_aliases: false,
            hidden_private_extern_aliases: HashSet::new(),
            private_extern_selection: Vec::new(),
            skipped_private_extern_declarations: 0,
            private_extern_replay_imports: HashSet::new(),
            flatten_owner_import_bindings: HashMap::new(),
            flatten_owner_glob_sources: HashMap::new(),
            flatten_owner_module_namespaces: HashMap::new(),
            local_fn_import_bindings: HashMap::new(),
            local_fn_glob_sources: Vec::new(),
            local_fn_module_namespaces: HashMap::new(),
            local_fn_saved_global_scope: None,
            local_fn_emitted_globals: HashMap::new(),
            jit_single_unit: false,
            local_use_unflattened_global_symbols: HashMap::new(),
            local_use_dynamic_inits: Vec::new(),
            local_use_unflattened_modules: HashMap::new(),
            local_use_unflattened_fn_symbols: HashMap::new(),
            local_use_unflattened_functions: Vec::new(),
            current_function_owner: None,
            flatten_global_owners: HashMap::new(),
            flatten_all_global_owners: HashMap::new(),
            flatten_struct_owners: HashMap::new(),
            flatten_struct_scopes: HashMap::new(),
            flatten_global_symbol_owners: HashMap::new(),
            extern_alias_global_collisions: HashSet::new(),
            flatten_const_literals: HashMap::new(),
            type_aliases_reverse: HashMap::new(),
            function_aliases_reverse: HashMap::new(),
            deprecated_items: HashMap::new(),
            deprecation_warnings: DeprecationWarningCollector::new(),
            type_inference_config: TypeInferenceConfig::default(),
            method_return_types: HashMap::new(),
            local_free_fn_ufcs_sigs: HashMap::new(),
            imported_free_fn_ufcs_sigs: HashMap::new(),
            declared_function_returns: HashMap::new(),
            trait_declared_owners: HashMap::new(),
            fn_param_defaults: HashMap::new(),
            method_callback_param_types: HashMap::new(),
            imported_fn_param_defaults: HashMap::new(),
            fn_param_names: HashMap::new(),
            imported_fn_param_names: HashMap::new(),
            fn_param_bool: HashMap::new(),
            fn_inject_params: HashMap::new(),
            fn_param_borrowed: HashMap::new(),
            fn_type_borrowed_params: HashMap::new(),
            method_param_borrowed: HashMap::new(),
            fn_param_type_names: HashMap::new(),
            fn_param_optional_slots: HashMap::new(),
            fn_param_trait_slots: HashMap::new(),
            method_param_type_names: HashMap::new(),
            method_param_optional_slots: HashMap::new(),
            method_param_trait_slots: HashMap::new(),
            method_param_names: HashMap::new(),
            trait_defaulted_method_arity: HashMap::new(),
            initializer_new_types: std::collections::HashSet::new(),
            fn_param_array_elems: HashMap::new(),
            method_param_array_elems: HashMap::new(),
            method_param_optional_array_types: HashMap::new(),
            static_method_names: HashSet::new(),
            global_fn_return_types: None,
            project_borrowed_params: None,
            project_readonly_params: None,
            global_method_param_defaults: None,
            qualified_import_functions: None,
            inherited_default_symbols: None,
            lenient_types: false,
            lenient_globals: LenientGlobalCollector::new(),
            extern_fn_names: HashSet::new(),
            erased_runtime_value_fns: HashSet::new(),
            imported_function_names: HashSet::new(),
            imported_readonly_params: HashMap::new(),
            imported_function_value_types: HashMap::new(),
            imported_method_param_collisions: HashSet::new(),
            declared_function_value_types: HashMap::new(),
            overloaded_function_names: HashSet::new(),
            global_fn_value_type_memo: HashMap::new(),
            unannotated_fn_value_owner: HashMap::new(),
            unproven_array_literals: HashSet::new(),
            unproven_lambda_results: HashSet::new(),
            unannotated_fn_results: HashMap::new(),
            pending_fn_result_checks: Vec::new(),
            generic_identity_param: HashMap::new(),
            unannotated_return_fns: HashMap::new(),
            pending_uninferred_uses: Vec::new(),
            entry_is_script: false,
            strict_any: std::env::var_os("SIMPLE_STRICT_ANY").is_some_and(|v| v != "0"),
            global_struct_defs: None,
            global_struct_field_defaults: None,
            unique_global_struct_owners: None,
            struct_module_owners: None,
            duplicate_global_struct_defs: None,
            struct_decl_files: HashMap::new(),
            struct_field_defaults: HashMap::new(),
            struct_field_default_owners: HashMap::new(),
            struct_field_declared_types: HashMap::new(),
            enum_payload_field_names: HashMap::new(),
            ambiguous_field_names: None,
            global_enum_defs: None,
            user_option_shaped_cache: None,
            merged_global_enum_names: None,
            untyped_empty_array_locals: HashSet::new(),
            undeclared_i64_array_locals: HashSet::new(),
            active_fn_generic_params: Vec::new(),
            active_fn_generic_bounds: Vec::new(),
            active_impl_generic_params: Vec::new(),
            active_impl_target: None,
            expected_target_type: None,
            active_self_assoc_types: HashMap::new(),
        }
    }

    /// Create a new lowerer with module resolution support for loading imported types
    /// Uses strict memory mode by default.
    pub fn with_module_resolver(module_resolver: ModuleResolver, current_file: PathBuf) -> Self {
        Self {
            module: HirModule::new(),
            globals: HashMap::new(),
            glob_private_globals: HashMap::new(),
            glob_private_suppress_depth: 0,
            global_init_values: HashMap::new(),
            global_init_strings: HashMap::new(),
            global_init_arrays: HashMap::new(),
            global_init_structs: HashMap::new(),
            global_init_functions: HashMap::new(),
            local_globals: HashSet::new(),
            module_value_globals: HashSet::new(),
            immutable_globals: HashSet::new(),
            pure_functions: HashSet::new(),
            proven_nonescaping_functions: HashSet::new(),
            current_class_type: None,
            current_function_name: None,
            suffix_guessed_return_types: HashSet::new(),
            try_err_only_types: HashSet::new(),
            last_method_return_guessed: std::cell::Cell::new(false),
            guessed_float_in_function: std::cell::Cell::new(false),
            guessed_scalar_in_function: std::cell::Cell::new(false),
            current_function_line: None,
            current_pattern_span: None,
            current_stmt_line: None,
            value_tail_match: None,
            fn_tail_value_names: std::collections::HashSet::new(),
            fn_generic_return_tails: None,
            module_resolver: Some(module_resolver),
            current_file: Some(current_file),
            loaded_modules: HashSet::new(),
            import_stack: Vec::new(),
            import_cycles: Vec::new(),
            loaded_import_targets: HashSet::new(),
            loaded_unit_deps: HashMap::new(),
            preregistered_unit_placeholders: HashSet::new(),
            preregistered_units: HashSet::new(),
            resolved_import_paths: std::cell::RefCell::new(HashMap::new()),
            dependency_import_depth: 0,
            direct_enum_owners: HashMap::new(),
            direct_type_aliases: HashMap::new(),
            module_import_paths: HashMap::new(),
            module_import_type_names: HashMap::new(),
            direct_enum_wanted: HashSet::new(),
            import_key_stack: Vec::new(),
            enum_loads: HashMap::new(),
            memory_warnings: MemoryWarningCollector::strict(), // STRICT by default
            lifetime_context: LifetimeContext::new(),
            capability_env: CapabilityEnv::new(),
            type_aliases: HashMap::new(),
            generic_aliases: HashMap::new(),
            generic_enums: HashMap::new(),
            owner_param_returns: HashMap::new(),
            record_unit_scalars: HashMap::new(),
            fn_sig_type_names: HashMap::new(),
            type_field_type_names: HashMap::new(),
            function_aliases: HashMap::new(),
            own_declared_function_names: std::collections::HashSet::new(),
            trait_implementor_names: std::collections::HashSet::new(),
            own_declared_type_names: std::collections::HashSet::new(),
            mixed_kind_type_names: std::collections::HashSet::new(),
            own_imported_names: std::collections::HashSet::new(),
            imported_type_owners: HashMap::new(),
            imported_fn_owners: HashMap::new(),
            flatten_all_type_owners: HashMap::new(),
            fn_param_default_owners: HashMap::new(),
            import_alias_bindings: HashMap::new(),
            flatten_fn_owners: HashMap::new(),
            flatten_extern_owner_returns: HashMap::new(),
            flatten_extern_owner_params: HashMap::new(),
            runtime_link_symbols: HashSet::new(),
            flatten_extern_owner_links: HashMap::new(),
            flattened_extern_reexports: crate::value::ExternReexports::default(),
            has_extern_aliases: false,
            hidden_private_extern_aliases: HashSet::new(),
            private_extern_selection: Vec::new(),
            skipped_private_extern_declarations: 0,
            private_extern_replay_imports: HashSet::new(),
            flatten_owner_import_bindings: HashMap::new(),
            flatten_owner_glob_sources: HashMap::new(),
            flatten_owner_module_namespaces: HashMap::new(),
            local_fn_import_bindings: HashMap::new(),
            local_fn_glob_sources: Vec::new(),
            local_fn_module_namespaces: HashMap::new(),
            local_fn_saved_global_scope: None,
            local_fn_emitted_globals: HashMap::new(),
            jit_single_unit: false,
            local_use_unflattened_global_symbols: HashMap::new(),
            local_use_dynamic_inits: Vec::new(),
            local_use_unflattened_modules: HashMap::new(),
            local_use_unflattened_fn_symbols: HashMap::new(),
            local_use_unflattened_functions: Vec::new(),
            current_function_owner: None,
            flatten_global_owners: HashMap::new(),
            flatten_all_global_owners: HashMap::new(),
            flatten_struct_owners: HashMap::new(),
            flatten_struct_scopes: HashMap::new(),
            flatten_global_symbol_owners: HashMap::new(),
            extern_alias_global_collisions: HashSet::new(),
            flatten_const_literals: HashMap::new(),
            type_aliases_reverse: HashMap::new(),
            function_aliases_reverse: HashMap::new(),
            deprecated_items: HashMap::new(),
            deprecation_warnings: DeprecationWarningCollector::new(),
            type_inference_config: TypeInferenceConfig::default(),
            method_return_types: HashMap::new(),
            local_free_fn_ufcs_sigs: HashMap::new(),
            imported_free_fn_ufcs_sigs: HashMap::new(),
            declared_function_returns: HashMap::new(),
            trait_declared_owners: HashMap::new(),
            fn_param_defaults: HashMap::new(),
            method_callback_param_types: HashMap::new(),
            imported_fn_param_defaults: HashMap::new(),
            fn_param_names: HashMap::new(),
            imported_fn_param_names: HashMap::new(),
            fn_param_bool: HashMap::new(),
            fn_inject_params: HashMap::new(),
            fn_param_borrowed: HashMap::new(),
            fn_type_borrowed_params: HashMap::new(),
            method_param_borrowed: HashMap::new(),
            fn_param_type_names: HashMap::new(),
            fn_param_optional_slots: HashMap::new(),
            fn_param_trait_slots: HashMap::new(),
            method_param_type_names: HashMap::new(),
            method_param_optional_slots: HashMap::new(),
            method_param_trait_slots: HashMap::new(),
            method_param_names: HashMap::new(),
            trait_defaulted_method_arity: HashMap::new(),
            initializer_new_types: std::collections::HashSet::new(),
            fn_param_array_elems: HashMap::new(),
            method_param_array_elems: HashMap::new(),
            method_param_optional_array_types: HashMap::new(),
            static_method_names: HashSet::new(),
            global_fn_return_types: None,
            project_borrowed_params: None,
            project_readonly_params: None,
            global_method_param_defaults: None,
            qualified_import_functions: None,
            inherited_default_symbols: None,
            lenient_types: false,
            lenient_globals: LenientGlobalCollector::new(),
            extern_fn_names: HashSet::new(),
            erased_runtime_value_fns: HashSet::new(),
            imported_function_names: HashSet::new(),
            imported_readonly_params: HashMap::new(),
            imported_function_value_types: HashMap::new(),
            imported_method_param_collisions: HashSet::new(),
            declared_function_value_types: HashMap::new(),
            overloaded_function_names: HashSet::new(),
            global_fn_value_type_memo: HashMap::new(),
            unannotated_fn_value_owner: HashMap::new(),
            unproven_array_literals: HashSet::new(),
            unproven_lambda_results: HashSet::new(),
            unannotated_fn_results: HashMap::new(),
            pending_fn_result_checks: Vec::new(),
            generic_identity_param: HashMap::new(),
            unannotated_return_fns: HashMap::new(),
            pending_uninferred_uses: Vec::new(),
            entry_is_script: false,
            strict_any: std::env::var_os("SIMPLE_STRICT_ANY").is_some_and(|v| v != "0"),
            global_struct_defs: None,
            global_struct_field_defaults: None,
            unique_global_struct_owners: None,
            struct_module_owners: None,
            duplicate_global_struct_defs: None,
            struct_decl_files: HashMap::new(),
            struct_field_defaults: HashMap::new(),
            struct_field_default_owners: HashMap::new(),
            struct_field_declared_types: HashMap::new(),
            enum_payload_field_names: HashMap::new(),
            ambiguous_field_names: None,
            global_enum_defs: None,
            user_option_shaped_cache: None,
            merged_global_enum_names: None,
            untyped_empty_array_locals: HashSet::new(),
            undeclared_i64_array_locals: HashSet::new(),
            active_fn_generic_params: Vec::new(),
            active_fn_generic_bounds: Vec::new(),
            active_impl_generic_params: Vec::new(),
            active_impl_target: None,
            expected_target_type: None,
            active_self_assoc_types: HashMap::new(),
        }
    }

    /// Create a lowerer with custom type inference configuration
    pub fn with_type_inference_config(mut self, config: TypeInferenceConfig) -> Self {
        self.type_inference_config = config;
        self
    }

    /// Set type inference configuration
    pub fn set_type_inference_config(&mut self, config: TypeInferenceConfig) {
        self.type_inference_config = config;
    }

    /// Get the current type inference configuration
    pub fn type_inference_config(&self) -> &TypeInferenceConfig {
        &self.type_inference_config
    }

    /// Alias for `new()` - strict mode is now the default
    #[deprecated(since = "1.0.0", note = "strict mode is now the default; use `new()` instead")]
    pub fn with_strict_memory_mode() -> Self {
        Self::new()
    }

    /// Create a new lowerer with LENIENT memory mode (for backwards compatibility)
    /// In lenient mode, capability violations produce WARNINGS instead of errors.
    /// Use this during migration to strict mode.
    pub fn with_lenient_mode() -> Self {
        Self {
            module: HirModule::new(),
            globals: HashMap::new(),
            glob_private_globals: HashMap::new(),
            glob_private_suppress_depth: 0,
            global_init_values: HashMap::new(),
            global_init_strings: HashMap::new(),
            global_init_arrays: HashMap::new(),
            global_init_structs: HashMap::new(),
            global_init_functions: HashMap::new(),
            local_globals: HashSet::new(),
            module_value_globals: HashSet::new(),
            immutable_globals: HashSet::new(),
            pure_functions: HashSet::new(),
            proven_nonescaping_functions: HashSet::new(),
            current_class_type: None,
            current_function_name: None,
            suffix_guessed_return_types: HashSet::new(),
            try_err_only_types: HashSet::new(),
            last_method_return_guessed: std::cell::Cell::new(false),
            guessed_float_in_function: std::cell::Cell::new(false),
            guessed_scalar_in_function: std::cell::Cell::new(false),
            current_function_line: None,
            current_pattern_span: None,
            current_stmt_line: None,
            value_tail_match: None,
            fn_tail_value_names: std::collections::HashSet::new(),
            fn_generic_return_tails: None,
            module_resolver: None,
            current_file: None,
            loaded_modules: HashSet::new(),
            import_stack: Vec::new(),
            import_cycles: Vec::new(),
            loaded_import_targets: HashSet::new(),
            loaded_unit_deps: HashMap::new(),
            preregistered_unit_placeholders: HashSet::new(),
            preregistered_units: HashSet::new(),
            resolved_import_paths: std::cell::RefCell::new(HashMap::new()),
            dependency_import_depth: 0,
            direct_enum_owners: HashMap::new(),
            direct_type_aliases: HashMap::new(),
            module_import_paths: HashMap::new(),
            module_import_type_names: HashMap::new(),
            direct_enum_wanted: HashSet::new(),
            import_key_stack: Vec::new(),
            enum_loads: HashMap::new(),
            memory_warnings: MemoryWarningCollector::new(), // Lenient mode (warnings only)
            lifetime_context: LifetimeContext::new(),
            capability_env: CapabilityEnv::new(),
            type_aliases: HashMap::new(),
            generic_aliases: HashMap::new(),
            generic_enums: HashMap::new(),
            owner_param_returns: HashMap::new(),
            record_unit_scalars: HashMap::new(),
            fn_sig_type_names: HashMap::new(),
            type_field_type_names: HashMap::new(),
            function_aliases: HashMap::new(),
            own_declared_function_names: std::collections::HashSet::new(),
            trait_implementor_names: std::collections::HashSet::new(),
            own_declared_type_names: std::collections::HashSet::new(),
            mixed_kind_type_names: std::collections::HashSet::new(),
            own_imported_names: std::collections::HashSet::new(),
            imported_type_owners: HashMap::new(),
            imported_fn_owners: HashMap::new(),
            flatten_all_type_owners: HashMap::new(),
            fn_param_default_owners: HashMap::new(),
            import_alias_bindings: HashMap::new(),
            flatten_fn_owners: HashMap::new(),
            flatten_extern_owner_returns: HashMap::new(),
            flatten_extern_owner_params: HashMap::new(),
            runtime_link_symbols: HashSet::new(),
            flatten_extern_owner_links: HashMap::new(),
            flattened_extern_reexports: crate::value::ExternReexports::default(),
            has_extern_aliases: false,
            hidden_private_extern_aliases: HashSet::new(),
            private_extern_selection: Vec::new(),
            skipped_private_extern_declarations: 0,
            private_extern_replay_imports: HashSet::new(),
            flatten_owner_import_bindings: HashMap::new(),
            flatten_owner_glob_sources: HashMap::new(),
            flatten_owner_module_namespaces: HashMap::new(),
            local_fn_import_bindings: HashMap::new(),
            local_fn_glob_sources: Vec::new(),
            local_fn_module_namespaces: HashMap::new(),
            local_fn_saved_global_scope: None,
            local_fn_emitted_globals: HashMap::new(),
            jit_single_unit: false,
            local_use_unflattened_global_symbols: HashMap::new(),
            local_use_dynamic_inits: Vec::new(),
            local_use_unflattened_modules: HashMap::new(),
            local_use_unflattened_fn_symbols: HashMap::new(),
            local_use_unflattened_functions: Vec::new(),
            current_function_owner: None,
            flatten_global_owners: HashMap::new(),
            flatten_all_global_owners: HashMap::new(),
            flatten_struct_owners: HashMap::new(),
            flatten_struct_scopes: HashMap::new(),
            flatten_global_symbol_owners: HashMap::new(),
            extern_alias_global_collisions: HashSet::new(),
            flatten_const_literals: HashMap::new(),
            type_aliases_reverse: HashMap::new(),
            function_aliases_reverse: HashMap::new(),
            deprecated_items: HashMap::new(),
            deprecation_warnings: DeprecationWarningCollector::new(),
            type_inference_config: TypeInferenceConfig::default(),
            method_return_types: HashMap::new(),
            local_free_fn_ufcs_sigs: HashMap::new(),
            imported_free_fn_ufcs_sigs: HashMap::new(),
            declared_function_returns: HashMap::new(),
            trait_declared_owners: HashMap::new(),
            fn_param_defaults: HashMap::new(),
            method_callback_param_types: HashMap::new(),
            imported_fn_param_defaults: HashMap::new(),
            fn_param_names: HashMap::new(),
            imported_fn_param_names: HashMap::new(),
            fn_param_bool: HashMap::new(),
            fn_inject_params: HashMap::new(),
            fn_param_borrowed: HashMap::new(),
            fn_type_borrowed_params: HashMap::new(),
            method_param_borrowed: HashMap::new(),
            fn_param_type_names: HashMap::new(),
            fn_param_optional_slots: HashMap::new(),
            fn_param_trait_slots: HashMap::new(),
            method_param_type_names: HashMap::new(),
            method_param_optional_slots: HashMap::new(),
            method_param_trait_slots: HashMap::new(),
            method_param_names: HashMap::new(),
            trait_defaulted_method_arity: HashMap::new(),
            initializer_new_types: std::collections::HashSet::new(),
            fn_param_array_elems: HashMap::new(),
            method_param_array_elems: HashMap::new(),
            method_param_optional_array_types: HashMap::new(),
            static_method_names: HashSet::new(),
            global_fn_return_types: None,
            project_borrowed_params: None,
            project_readonly_params: None,
            global_method_param_defaults: None,
            qualified_import_functions: None,
            inherited_default_symbols: None,
            lenient_types: false,
            lenient_globals: LenientGlobalCollector::new(),
            extern_fn_names: HashSet::new(),
            erased_runtime_value_fns: HashSet::new(),
            imported_function_names: HashSet::new(),
            imported_readonly_params: HashMap::new(),
            imported_function_value_types: HashMap::new(),
            imported_method_param_collisions: HashSet::new(),
            declared_function_value_types: HashMap::new(),
            overloaded_function_names: HashSet::new(),
            global_fn_value_type_memo: HashMap::new(),
            unannotated_fn_value_owner: HashMap::new(),
            unproven_array_literals: HashSet::new(),
            unproven_lambda_results: HashSet::new(),
            unannotated_fn_results: HashMap::new(),
            pending_fn_result_checks: Vec::new(),
            generic_identity_param: HashMap::new(),
            unannotated_return_fns: HashMap::new(),
            pending_uninferred_uses: Vec::new(),
            entry_is_script: false,
            strict_any: std::env::var_os("SIMPLE_STRICT_ANY").is_some_and(|v| v != "0"),
            global_struct_defs: None,
            global_struct_field_defaults: None,
            unique_global_struct_owners: None,
            struct_module_owners: None,
            duplicate_global_struct_defs: None,
            struct_decl_files: HashMap::new(),
            struct_field_defaults: HashMap::new(),
            struct_field_default_owners: HashMap::new(),
            struct_field_declared_types: HashMap::new(),
            enum_payload_field_names: HashMap::new(),
            ambiguous_field_names: None,
            global_enum_defs: None,
            user_option_shaped_cache: None,
            merged_global_enum_names: None,
            untyped_empty_array_locals: HashSet::new(),
            undeclared_i64_array_locals: HashSet::new(),
            active_fn_generic_params: Vec::new(),
            active_fn_generic_bounds: Vec::new(),
            active_impl_generic_params: Vec::new(),
            active_impl_target: None,
            expected_target_type: None,
            active_self_assoc_types: HashMap::new(),
        }
    }

    /// Get the collected memory warnings
    pub fn memory_warnings(&self) -> &MemoryWarningCollector {
        &self.memory_warnings
    }

    /// Get mutable access to the memory warnings collector
    pub fn memory_warnings_mut(&mut self) -> &mut MemoryWarningCollector {
        &mut self.memory_warnings
    }

    /// Set whether to use strict mode for memory safety checks
    pub fn set_strict_mode(&mut self, strict: bool) {
        self.memory_warnings.set_strict(strict);
    }

    /// Set whether to use lenient type resolution.
    /// When enabled, unknown types resolve to ANY instead of producing errors.
    /// This allows compilation to proceed even when imports can't be fully resolved.
    pub fn set_lenient_types(&mut self, lenient: bool) {
        self.lenient_types = lenient;
    }

    pub fn set_jit_single_unit(&mut self, jit_single_unit: bool) {
        self.jit_single_unit = jit_single_unit;
    }

    /// Make an untyped value at a typed use an error instead of a warning
    /// (the `SIMPLE_STRICT_ANY=1` behaviour; see `implicit_generic.rs`).
    pub fn set_strict_any(&mut self, strict: bool) {
        self.strict_any = strict;
    }

    /// Attribute a name that the `lenient_types` fallback is about to lower to
    /// `HirExprKind::Global`.
    ///
    /// This does not change what is compiled -- the fallback is load-bearing for
    /// cross-module references, which are genuinely unresolvable while lowering
    /// one file at a time. It records *where the name came from* so that a
    /// link-time "undefined symbol" can be traced back to a file and function
    /// instead of appearing with no source location at all.
    pub(super) fn record_lenient_global(&mut self, name: &str, kind: LenientGlobalKind) {
        let entry = LenientGlobal {
            file: self.current_file.as_ref().map(|path| path.display().to_string()),
            function: self.current_function_name.clone(),
            function_line: self.current_function_line,
            name: name.to_string(),
            kind,
        };
        // Flushed in batch to the process-global registry when this `Lowerer`
        // drops so multi-threaded native builds do not contend on a global
        // mutex per lenient identifier.
        self.lenient_globals.record(entry);
    }

    /// Names lowered as globals by the `lenient_types` fallback, dedup'd.
    ///
    /// The count is the population of symbols that can only fail at link time;
    /// `attributions_for` maps a linker-reported symbol back to its source.
    pub fn lenient_globals(&self) -> &LenientGlobalCollector {
        &self.lenient_globals
    }

    /// Pre-register global struct definitions from all compilation units.
    /// This ensures consistent field offsets across all modules by making
    /// every file's type registry aware of all struct layouts in the project.
    /// Set global struct definitions for cross-module field resolution.
    /// The type resolver uses these to look up field indices when the struct type
    /// isn't in the per-file registry.
    pub fn set_global_struct_defs(&mut self, defs: GlobalStructDefs) {
        self.global_struct_defs = Some(defs);
    }

    pub fn set_global_struct_field_defaults(&mut self, defaults: GlobalStructFieldDefaults) {
        self.global_struct_field_defaults = Some(defaults);
    }

    pub fn set_unique_global_struct_owners(&mut self, owners: UniqueStructOwners) {
        self.unique_global_struct_owners = Some(owners);
    }

    pub fn set_struct_module_owners(&mut self, owners: StructModuleOwners) {
        self.struct_module_owners = Some(owners);
    }

    /// Set the whole-program free-function return-type map (see field doc).
    pub fn set_global_method_param_defaults(&mut self, defs: std::sync::Arc<std::collections::HashMap<String, Vec<Option<simple_parser::ast::Expr>>>>) {
        self.global_method_param_defaults = Some(defs);
    }

    pub fn set_global_fn_return_types(&mut self, defs: std::sync::Arc<HashMap<String, Type>>) {
        self.global_fn_return_types = Some(defs);
    }

    pub(crate) fn set_project_borrowed_params(&mut self, params: std::sync::Arc<BorrowedParams>) {
        self.project_borrowed_params = Some(params);
    }

    pub(crate) fn set_project_readonly_params(&mut self, params: std::sync::Arc<HashMap<String, Vec<bool>>>) {
        self.project_readonly_params = Some(params);
    }

    pub(super) fn record_imported_readonly_params(&mut self, local_name: &str, mangled: &str) {
        if self.own_declared_function_names.contains(local_name) {
            return;
        }
        let Some(row) = self
            .project_readonly_params
            .as_ref()
            .and_then(|map| map.get(mangled))
            .filter(|row| row.iter().any(|&b| b))
        else {
            // Fail closed: poison any earlier entry under this bare name.
            self.imported_readonly_params.insert(local_name.to_string(), Vec::new());
            return;
        };
        match self.imported_readonly_params.get_mut(local_name) {
            Some(existing) => {
                // Conflicting/repeated import of the same bare name fails closed.
                existing.clear();
            }
            None => {
                self.imported_readonly_params
                    .insert(local_name.to_string(), row.clone());
            }
        }
    }

    pub(super) fn poison_imported_readonly_params(&mut self, local_name: &str) {
        self.imported_readonly_params
            .insert(local_name.to_string(), Vec::new());
    }

    pub(crate) fn set_qualified_import_functions(&mut self, functions: QualifiedImportFunctions) {
        self.qualified_import_functions = Some(functions);
    }

    pub(crate) fn set_inherited_default_symbols(&mut self, symbols: std::sync::Arc<std::collections::HashSet<String>>) {
        self.inherited_default_symbols = Some(symbols);
    }

    pub fn set_duplicate_global_struct_defs(&mut self, defs: DuplicateGlobalStructDefs) {
        self.duplicate_global_struct_defs = Some(defs);
    }

    /// Get global struct definitions (if set).
    pub fn global_struct_defs(&self) -> Option<&HashMap<String, Vec<(String, Type)>>> {
        self.global_struct_defs.as_deref()
    }

    /// Set the blacklist of ambiguous field names. Any field name on this
    /// list is skipped by the cross-module field lookup fallback in
    /// `get_field_info`, which falls back to a method call instead. See the
    /// comment on `global_struct_defs` and the `native_project/compiler.rs`
    /// setup site for background.
    pub fn set_ambiguous_field_names(&mut self, names: AmbiguousFieldNames) {
        self.ambiguous_field_names = Some(names);
    }

    /// Check whether a field name is globally ambiguous (defined in more
    /// than one known struct).
    pub(super) fn is_ambiguous_global_field(&self, name: &str) -> bool {
        self.ambiguous_field_names.as_ref().is_some_and(|s| s.contains(name))
    }

    /// Set global enum definitions for cross-module enum receiver resolution.
    /// W15-H: paired with `register_global_enums()`, which the
    /// `native_project` compiler driver calls before `lower_module(&ast)`.
    /// See the doc comment on `global_enum_defs` for the why.
    /// The project-wide `Option` entry, if any, is the generic builtin.
    pub(crate) fn global_option_is_builtin(&self) -> bool {
        self.global_enum_defs
            .as_ref()
            .and_then(|defs| defs.get("Option"))
            .is_some_and(|vs| global_def_is_builtin_option("Option", vs))
    }

    pub fn set_global_enum_defs(&mut self, defs: GlobalEnumDefs) {
        self.global_enum_defs = Some(defs);
    }

    /// Names whose `global_enum_defs` row merges several declarations; see
    /// `merged_global_enum_names`. Call before `register_global_enums`.
    pub fn set_merged_global_enum_names(&mut self, names: std::sync::Arc<std::collections::HashSet<String>>) {
        self.merged_global_enum_names = Some(names);
    }

    /// #6953: discriminant of `variant` in its OWNING enum (the enum
    /// `owner_ty` is, else `enum_name`, else the index every enum visible to
    /// this module agrees on). Only when none resolves does it fall back to
    /// the reported name-only lookup.
    pub(crate) fn owner_variant_discriminant(
        &self,
        owner_ty: crate::hir::TypeId,
        enum_name: Option<&str>,
        variant: &str,
        site: &'static str,
    ) -> i64 {
        self.module
            .types
            .owned_or_unique_variant_discriminant(owner_ty, enum_name, variant)
            .unwrap_or_else(|| crate::hir::name_only_variant_discriminant(site, variant))
    }

    /// Eagerly register every enum from `global_enum_defs` into the local
    /// type registry as a real `HirType::Enum` and bind its name in
    /// `self.globals` to the freshly-allocated TypeId.
    ///
    /// MUST be called by the compiler driver after `set_global_enum_defs`
    /// and BEFORE `lower_module(&ast)`. The lowerer's Pass 0 placeholder
    /// registration in `module_pass.rs::lower_module` then takes precedence
    /// for any enum that is also locally defined in this compilation unit
    /// (we lookup-guard with `is_none()`), so this only fills in the
    /// cross-module gap that the per-`use_stmt` import-loader pass misses
    /// when an enum reaches the file via re-export rather than a direct
    /// `use` chain (W13-F class 1).
    ///
    /// All names are registered before payloads are resolved so references to
    /// another project enum do not depend on hash-map iteration order.
    pub fn register_global_enums(&mut self) {
        let defs = match self.global_enum_defs.clone() {
            Some(d) => d,
            None => return,
        };
        let mut seeded = Vec::new();
        for enum_name in defs.keys() {
            // Skip enums that already have a real registration (locally
            // defined in this compilation unit, or pre-registered by
            // `preregister_imported_type_names` for a directly-imported
            // enum). `register_named` would otherwise allocate a fresh
            // TypeId and orphan the original.
            if self.module.types.lookup(enum_name).is_some() {
                continue;
            }
            let type_id = self.module.types.register_named(
                enum_name.clone(),
                super::super::types::HirType::Enum {
                    name: enum_name.clone(),
                    variants: vec![],
                    generic_params: vec![],
                    is_generic_template: false,
                    type_bindings: std::collections::HashMap::new(),
                },
            );
            // Bind the enum name in `self.globals` to the real TypeId.
            // HashMap::insert overwrites — this displaces any prior binding
            // (notably `TypeId::ANY` set by the declare_globals pass for
            // imported enum names that lacked a registered TypeId), which
            // is the W13-F class 1 root cause.
            self.globals.insert(enum_name.clone(), type_id);
            seeded.push(enum_name.clone());
        }

        for enum_name in seeded {
            let Some(variant_summary) = defs.get(&enum_name) else {
                continue;
            };
            let variants = self.resolve_global_enum_variants(variant_summary);
            let type_id = self.module.types.update_named(
                enum_name.clone(),
                super::super::types::HirType::Enum {
                    name: enum_name.clone(),
                    variants,
                    generic_params: vec![],
                    is_generic_template: false,
                    type_bindings: std::collections::HashMap::new(),
                },
            );
            if self
                .merged_global_enum_names
                .as_ref()
                .is_some_and(|names| names.contains(&enum_name))
            {
                self.module.types.mark_merged_enum(type_id);
            }
            self.globals.insert(enum_name, type_id);
        }
    }

    /// Call it wherever an enum declaration is registered.
    pub(super) fn record_enum_payload_field_names(&mut self, e: &simple_parser::ast::EnumDef) {
        if !e.generic_params.is_empty() {
            let mut declaration = e.clone();
            declaration.methods.clear();
            self.generic_enums.insert(e.name.clone(), declaration);
        }
        let names: EnumPayloadFieldNames = e
            .variants
            .iter()
            .filter_map(|v| {
                let names: Option<Vec<String>> = v.fields.as_ref()?.iter().map(|f| f.name.clone()).collect();
                Some((v.name.clone(), names?))
            })
            .collect();
        let declarations = self.enum_payload_field_names.entry(e.name.clone()).or_default();
        if !declarations.contains(&names) {
            declarations.push(names);
        }
    }

    /// The field names, in declaration order, that named arguments of
    /// `enum_name.variant(..)` bind to. Modules can declare enums of one name:
    /// then the one declaration that has all the written names counts, and
    /// without exactly one the arguments keep their written order.
    pub(super) fn enum_payload_names_for(
        &self,
        enum_name: &str,
        variant: &str,
        args: &[simple_parser::ast::Argument],
    ) -> Option<Vec<String>> {
        let declarations = self.enum_payload_field_names.get(enum_name)?;
        if let [only] = declarations.as_slice() {
            return only.get(variant).cloned();
        }
        let mut fitting = declarations.iter().filter_map(|names| names.get(variant)).filter(|names| {
            names.len() == args.len() && args.iter().filter_map(|arg| arg.name.as_ref()).all(|name| names.contains(name))
        });
        let first = fitting.next()?;
        fitting.all(|names| names == first).then(|| first.clone())
    }

    pub(super) fn resolve_global_enum_variants(
        &mut self,
        summary: &[(String, Option<Vec<Type>>)],
    ) -> Vec<(String, Option<Vec<TypeId>>)> {
        summary
            .iter()
            .map(|(variant_name, payload)| {
                let payload = payload.as_ref().map(|fields| {
                    fields
                        .iter()
                        .map(|field| match field {
                            Type::Simple(name) if name == "Any" => TypeId::ANY,
                            _ => self.resolve_type(field).unwrap_or(TypeId::ANY),
                        })
                        .collect()
                });
                (variant_name.clone(), payload)
            })
            .collect()
    }

    /// Take ownership of the memory warnings
    pub fn take_memory_warnings(&mut self) -> MemoryWarningCollector {
        std::mem::take(&mut self.memory_warnings)
    }

    /// Get the collected deprecation warnings
    pub fn deprecation_warnings(&self) -> &DeprecationWarningCollector {
        &self.deprecation_warnings
    }

    /// Take ownership of the deprecation warnings
    pub fn take_deprecation_warnings(&mut self) -> DeprecationWarningCollector {
        std::mem::take(&mut self.deprecation_warnings)
    }

    /// Check if a function is marked as pure
    pub fn is_pure_function(&self, name: &str) -> bool {
        self.pure_functions.contains(name)
    }

    pub(super) fn extract_pattern_name(pattern: &Pattern) -> Option<String> {
        match pattern {
            Pattern::Identifier(n) => Some(n.clone()),
            Pattern::MutIdentifier(n) => Some(n.clone()),
            Pattern::MoveIdentifier(n) => Some(n.clone()),
            Pattern::Typed { pattern: inner, .. } => Self::extract_pattern_name(inner),
            _ => None,
        }
    }

    /// Extract type annotation from a Pattern::Typed wrapper.
    /// Returns None if the pattern doesn't have a type annotation.
    pub(super) fn extract_pattern_type(pattern: &Pattern) -> Option<&simple_parser::Type> {
        match pattern {
            Pattern::Typed { ty, .. } => Some(ty),
            _ => None,
        }
    }

    /// Get the lifetime context
    pub fn lifetime_context(&self) -> &LifetimeContext {
        &self.lifetime_context
    }

    /// Get mutable access to the lifetime context
    pub fn lifetime_context_mut(&mut self) -> &mut LifetimeContext {
        &mut self.lifetime_context
    }

    /// Check if there are any lifetime violations
    pub fn has_lifetime_violations(&self) -> bool {
        self.lifetime_context.has_violations()
    }

    /// Get all lifetime violations
    pub fn lifetime_violations(&self) -> &[super::super::lifetime::LifetimeViolation] {
        self.lifetime_context.violations()
    }

    /// Generate Lean 4 verification code for lifetime constraints
    pub fn generate_lean4_lifetime_verification(&self) -> String {
        self.lifetime_context.generate_lean4()
    }

    /// Get the capability environment
    pub fn capability_env(&self) -> &CapabilityEnv {
        &self.capability_env
    }

    /// Get mutable access to the capability environment
    pub fn capability_env_mut(&mut self) -> &mut CapabilityEnv {
        &mut self.capability_env
    }

    // === Alias and Deprecation Tracking ===

    /// Register a type alias name mapping: alias NewName = OldName
    pub(super) fn register_type_alias_mapping(&mut self, alias_name: String, target_name: String) {
        // Add forward mapping
        self.type_aliases.insert(alias_name.clone(), target_name.clone());

        // Add reverse mapping for suggestion lookup
        self.type_aliases_reverse
            .entry(target_name)
            .or_default()
            .push(alias_name);
    }

    /// Register a function alias: fn new_name = old_name
    pub(super) fn register_function_alias(&mut self, alias_name: String, target_name: String) {
        // Add forward mapping
        self.function_aliases.insert(alias_name.clone(), target_name.clone());

        // Add reverse mapping for suggestion lookup
        self.function_aliases_reverse
            .entry(target_name)
            .or_default()
            .push(alias_name);
    }

    /// Mark an item as deprecated with an optional message
    pub(super) fn mark_deprecated(&mut self, name: String, message: Option<String>) {
        self.deprecated_items.insert(name, message);
    }

    /// Check if an item is deprecated
    pub fn is_deprecated(&self, name: &str) -> bool {
        self.deprecated_items.contains_key(name)
    }

    /// Get the deprecation message for an item
    pub fn deprecation_message(&self, name: &str) -> Option<&str> {
        self.deprecated_items.get(name).and_then(|opt| opt.as_deref())
    }

    /// Resolve a type alias transitively to its original type name (bounding cycles fail-closed).
    pub fn resolve_type_alias(&self, name: &str) -> Option<&str> {
        let mut current = self.type_aliases.get(name)?.as_str();
        for _ in 0..=self.type_aliases.len() {
            match self.type_aliases.get(current) {
                Some(next) if next != current => current = next.as_str(),
                Some(_) => return None,
                None => return Some(current),
            }
        }
        None
    }

    /// Build the flattened-import alias map (local alias -> original symbol).
    ///
    /// Scans the flattened module for `__simple_flatten_import_binding__=`
    /// marker consts, the same records the interpreter consumes, and keeps only
    /// the entries where the local binding differs from the source symbol --
    /// i.e. genuine `use m.{f as g}` aliases. Plain selective imports and the
    /// `*` glob marker need no rewrite because local name == original name, and
    /// recording them would be a no-op mapping that could mask a real symbol.
    ///
    /// This is the codegen-side consumer whose absence made aliased imports
    /// lower to unresolved external symbols.
    pub(super) fn collect_flattened_import_aliases(&mut self, ast_module: &simple_parser::Module) {
        use crate::interpreter::{decode_import_binding_marker, flatten_owner_mangled_name};

        // Flattening merges every imported module's items into one namespace. An
        // imported free function whose bare name cannot survive that merge is
        // given an owner-unique symbol by
        // `pipeline::module_loader::strip_flattened_import_nodes` (which is what
        // the native-project lane has always done via its `raw_to_mangled`
        // module-prefix scheme). `main` is the case that matters: it used to be
        // DROPPED at flatten time, so an alias to it bound the ENTRY module's
        // `main` and recursed forever.
        //
        // The marker records `source_owner` as the same `normalize_path_key`
        // string the flattener mangles with, so recomputing the mangled symbol
        // here resolves the alias to the exact function the `use` names -- no
        // side table, and no reliance on the bare name being unique.
        //
        // A source name that is still ambiguous after that is left UNRESOLVED on
        // purpose: the resulting unresolved-symbol error is correct behaviour
        // compared to silently binding the wrong function. See
        // `doc/08_tracking/bug/flattened_lane_does_not_mangle_duplicate_function_names_2026-08-10.md`.
        self.flatten_fn_owners.clear();
        self.flatten_extern_owner_returns.clear();
        self.flatten_extern_owner_params.clear();
        self.runtime_link_symbols.clear();
        self.flatten_extern_owner_links.clear();
        self.flattened_extern_reexports = crate::value::ExternReexports::default();
        self.has_extern_aliases = false;
        self.hidden_private_extern_aliases.clear();
        self.flatten_owner_import_bindings.clear();
        self.flatten_owner_glob_sources.clear();
        self.flatten_owner_module_namespaces.clear();
        self.flatten_all_type_owners.clear();
        let mut definition_counts: HashMap<&str, usize> = HashMap::new();
        // Every name the flattened unit really DECLARES, function or value. The
        // alias branch in `lower_identifier` now runs ahead of the
        // callable/global lookups (see there for why), so an entry recorded here
        // must be provably free of any real declaration of the alias name --
        // otherwise the alias could shadow a genuine value, not just a phantom
        // `use` registration.
        let mut declared_names: std::collections::HashSet<&str> = std::collections::HashSet::new();
        for item in &ast_module.items {
            match item {
                simple_parser::Node::Function(f) => {
                    if !f.body.statements.is_empty() {
                        if let Some(target) = super::module_lowering::ast_extern_runtime_target(f) {
                            self.runtime_link_symbols.insert(target);
                        }
                    }
                    *definition_counts.entry(f.name.as_str()).or_insert(0) += 1;
                    declared_names.insert(f.name.as_str());
                    let owner = Self::flatten_owner_of(f.attributes.iter().map(|a| a.name.as_str()));
                    self.flatten_fn_owners.entry(f.name.clone()).or_default().push(owner);
                }
                simple_parser::Node::Struct(s) => {
                    let owner = Self::flatten_owner_of(s.attributes.iter().map(|a| a.name.as_str())).or_else(|| {
                        Self::flatten_owner_of(
                            s.methods
                                .iter()
                                .flat_map(|m| m.attributes.iter().map(|a| a.name.as_str())),
                        )
                    });
                    self.flatten_all_type_owners.entry(s.name.clone()).or_default().push(owner);
                }
                simple_parser::Node::Class(c) => {
                    let owner = Self::flatten_owner_of(c.attributes.iter().map(|a| a.name.as_str())).or_else(|| {
                        Self::flatten_owner_of(
                            c.methods
                                .iter()
                                .flat_map(|m| m.attributes.iter().map(|a| a.name.as_str())),
                        )
                    });
                    self.flatten_all_type_owners.entry(c.name.clone()).or_default().push(owner);
                }
                simple_parser::Node::Const(c) => {
                    declared_names.insert(c.name.as_str());
                }
                simple_parser::Node::Static(st) => {
                    declared_names.insert(st.name.as_str());
                }
                simple_parser::Node::Let(l) => {
                    if let simple_parser::ast::Pattern::Identifier(name)
                    | simple_parser::ast::Pattern::MutIdentifier(name)
                    | simple_parser::ast::Pattern::MoveIdentifier(name) = &l.pattern
                    {
                        declared_names.insert(name.as_str());
                    }
                }
                _ => {}
            }
        }

        for item in &ast_module.items {
            let simple_parser::Node::Const(marker) = item else {
                continue;
            };
            if let Some((importer, local_name, source_owner)) =
                crate::interpreter::decode_module_namespace_marker(&marker.name)
            {
                // A real declaration of the namespace name wins, as for aliases.
                if !declared_names.contains(local_name) {
                    self.flatten_owner_module_namespaces
                        .entry(importer.to_string())
                        .or_default()
                        .insert(local_name.to_string(), source_owner.to_string());
                }
                continue;
            }
            let Some((importer, local_name, source_owner, source_name)) = decode_import_binding_marker(&marker.name)
            else {
                continue;
            };
            if marker.visibility.is_public() {
                self.flattened_extern_reexports.record(importer, local_name, source_owner, source_name);
            }
            if local_name == "*" && source_name == "*" {
                let sources = self.flatten_owner_glob_sources.entry(importer.to_string()).or_default();
                if !sources.iter().any(|known| known == source_owner) {
                    sources.push(source_owner.to_string());
                }
            }
            if local_name != "*" && source_name != "*" {
                self.flatten_owner_import_bindings
                    .entry(importer.to_string())
                    .or_default()
                    .insert(
                        local_name.to_string(),
                        (source_owner.to_string(), source_name.to_string()),
                    );
            }
            if local_name == "*" || source_name == "*" || local_name == source_name {
                continue;
            }
            // A real declaration of the alias name -- function or value -- wins
            // over the import. Recording a mapping at all would be misleading,
            // and since the alias branch now outranks the callable/global
            // lookups it would actively shadow the real declaration.
            if declared_names.contains(local_name) {
                continue;
            }
            // Prefer the owner-mangled symbol. It names exactly the function in
            // the module the `use` names, so it is unambiguous by construction
            // and is checked for existence before it is trusted.
            let owner_mangled = flatten_owner_mangled_name(source_owner, source_name);
            let resolved = if definition_counts.get(owner_mangled.as_str()).copied() == Some(1) {
                owner_mangled
            } else if definition_counts.get(source_name).copied() == Some(1) {
                // Unmangled and unique in the flattened unit: the bare name is
                // the only candidate, so binding it is safe.
                source_name.to_string()
            } else if self.flatten_owner_defines(Some(source_owner), source_name) {
                // Ambiguous bare name, but the marker names the exact owner and
                // `flatten_emitted_symbol` is the symbol that owner's definition
                // is lowered under -- exact, not a guess.
                self.flatten_emitted_symbol(Some(source_owner), source_name)
            } else {
                // Absent or ambiguous. Do NOT guess -- leave the alias
                // unresolved so the lane reports an unresolved symbol instead of
                // calling the wrong function.
                continue;
            };
            self.import_alias_bindings.insert(local_name.to_string(), resolved);
        }
    }

    /// Resolve a selective-import alias (`use m.{f as g}`) to its original symbol.
    pub(super) fn resolve_import_alias(&self, name: &str) -> Option<&str> {
        self.import_alias_bindings.get(name).map(|s| s.as_str())
    }

    /// Flatten owner recorded on a definition by
    /// `pipeline::module_loader::tag_node_function_owners`; `None` when untagged
    /// (the entry module, or any non-flattened unit).
    pub(super) fn flatten_owner_of<'a>(attribute_names: impl IntoIterator<Item = &'a str>) -> Option<String> {
        attribute_names
            .into_iter()
            .find_map(|name| name.strip_prefix(crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX))
            .map(str::to_string)
    }

    /// File a body-lowering diagnostic should name. Import flattening splices
    /// an imported module's items into the entry unit while `current_file`
    /// stays the ENTRY path, so a verdict raised while an imported function
    /// lowers would name the wrong file; the flattener's owner attribute
    /// (`flatten_owner_of`) still identifies the DEFINING module. Entry-module
    /// functions and non-flattened units carry no attribute and keep
    /// `current_file`. Same attribution policy as `record_private_ref`.
    /// seed_lowering_error_names_entry_file_not_defining_module_2026-11-26
    pub(super) fn body_diagnostic_file(&self) -> String {
        match &self.current_function_owner {
            Some(owner) => owner.clone(),
            None => self
                .current_file
                .as_ref()
                .map(|path| path.display().to_string())
                .unwrap_or_default(),
        }
    }

    /// Return type of a call to extern `name` as declared by the CALLING
    /// module, when co-compiled modules declare `name` with different return
    /// types. `None` (keep the bare-name type) when every declaration agrees or
    /// the caller's module declares none of its own.
    ///
    /// Without this the last registered declaration typed every call: with
    /// `enum_wire.spl`'s `rt_tuple_get(..) -> i64` loaded after the frontend's
    /// `rt_tuple_get<T>(..) -> T?`, a `text` payload read came back as a raw
    /// word typed `i64` and was int-boxed (`word << 3`); `rt_text_eq_any` then
    /// dereferenced it as a C string (SIGSEGV).
    pub(super) fn owner_scoped_extern_return(&self, name: &str) -> Option<TypeId> {
        let decls = self.flatten_extern_owner_returns.get(name)?;
        let first = decls.first()?.1;
        if decls.iter().all(|(_, ty)| *ty == first) {
            return None;
        }
        decls
            .iter()
            .find(|(owner, _)| *owner == self.current_function_owner)
            .map(|(_, ty)| *ty)
    }

    /// Full function signature (`HirType::Function { params, ret }`) of a call
    /// to extern `name` as declared by the CALLING module when co-compiled
    /// modules (or an imported extern) disagree on its parameter types.
    ///
    /// MIR's `callee_param_types` reads `HirType::Function` on `callee.ty`
    /// before falling back to the flat `HirModule::extern_param_types` map, so
    /// stamping this signature onto the call's `Global` callee keeps argument
    /// coercion (e.g. unboxing `any -> i64` for `rt_tuple_get`) faithful to the
    /// calling module's own declaration.
    pub(super) fn owner_scoped_extern_fn_type(&mut self, name: &str) -> Option<TypeId> {
        let decls = self.flatten_extern_owner_params.get(name)?;
        let (params, ret) = decls
            .iter()
            .find(|(owner, _, _)| *owner == self.current_function_owner)
            .map(|(_, params, ret)| (params.clone(), *ret))?;
        let flat_differs = self
            .module
            .extern_param_types
            .get(name)
            .is_some_and(|flat| flat != &params);
        let owners_differ = decls.iter().any(|(_, other_params, _)| other_params != &params);
        if !flat_differs && !owners_differ {
            return None;
        }
        Some(self.module.types.register(crate::hir::HirType::Function { params, ret }))
    }

    /// Resolve an explicit C alias from the module that wrote the reference.
    /// A selective import can bind a private declaration; a glob can only
    /// bind public declarations. Missing and conflicting aliases are errors so
    /// a flattened global or the MIR link map cannot bind an invisible alias.
    pub(super) fn owner_scoped_extern_alias<'a>(
        &'a self,
        name: &str,
    ) -> super::error::LowerResult<Option<&'a ScopedExternDecl>> {
        use super::error::LowerError;

        let owner = self.current_function_owner.as_deref();
        let importer = owner.unwrap_or("<entry>");
        let binding = self.flatten_owner_import_bindings.get(importer).and_then(|bindings| bindings.get(name));
        // `use m.{close as native_close}` of a plain extern: the link symbol is
        // the DECLARED name. `function_aliases` only holds the entry module's
        // own aliases, so an imported module's rename reached codegen as an
        // undefined `native_close`.
        let renamed = binding.is_some_and(|(_, source_name)| source_name != name)
            && !self.hidden_private_extern_aliases.contains(name);
        if !self.has_extern_aliases && !renamed {
            return Ok(None);
        }
        let aliases = self.flatten_extern_owner_links.get(name).into_iter().flatten();
        if !aliases.clone().any(|decl| decl.aliased) && binding.is_none() {
            return Ok(None);
        }
        let declares_global = |owner: Option<&str>, name: &str| {
            self.flatten_global_owners
                .get(name)
                .is_some_and(|owners| owners.iter().any(|candidate| candidate.as_deref() == owner))
        };
        if self.flatten_owner_defines(owner, name) || declares_global(owner, name) {
            return Ok(None);
        }
        let mut resolved: Option<&ScopedExternDecl> = None;
        let mut select = |decl: &'a ScopedExternDecl| -> super::error::LowerResult<()> {
            if let Some(previous) = resolved {
                if previous.target != decl.target || previous.params != decl.params || previous.ret != decl.ret {
                    return Err(LowerError::AmbiguousCallable(format!(
                        "extern alias '{name}' has conflicting declarations in scope"
                    )));
                }
            } else {
                resolved = Some(decl);
            }
            Ok(())
        };
        let own = aliases.clone().filter(|decl| decl.owner.as_deref() == owner);
        if own.clone().next().is_some() {
            for decl in own {
                select(decl)?;
            }
            return Ok(resolved.filter(|decl| decl.aliased));
        }
        let mut pending = Vec::new();
        if let Some((source_owner, source_name)) = binding {
            if declares_global(Some(source_owner), source_name)
                || self.flatten_reexport_definer(importer, source_owner, source_name).is_some()
            {
                return Ok(None);
            }
            pending.push((source_owner.as_str(), source_name.as_str(), false));
        } else {
            if self.flatten_fn_owners.contains_key(name) && !self.flatten_free_fn_out_of_scope(name) {
                return Ok(None);
            }
            if let Some(globs) = self.flatten_owner_glob_sources.get(importer) {
                pending.extend(globs.iter().map(|owner| (owner.as_str(), name, true)));
            }
        }
        let mut seen = HashSet::new();
        while let Some((source_owner, source_name, public_only)) = pending.pop() {
            if source_owner == importer || !seen.insert((source_owner, source_name, public_only)) {
                continue;
            }
            if seen.len() > 64 {
                return Err(LowerError::AmbiguousCallable(format!("extern alias '{name}' import chain exceeds 64 bindings")));
            }
            let declarations = self.flatten_extern_owner_links.get(source_name).into_iter().flatten()
                .filter(|decl| decl.owner.as_deref() == Some(source_owner));
            if declarations.clone().next().is_some() {
                for decl in declarations.filter(|decl| !public_only || decl.public) {
                    select(decl)?;
                }
                continue;
            }
            for reexport in self.flattened_extern_reexports.forwards(source_owner, source_name) {
                if reexport.local == "*" {
                    pending.push((&reexport.owner, source_name, true));
                } else {
                    pending.push((&reexport.owner, &reexport.source, public_only));
                }
            }
        }
        if let Some(decl) = resolved {
            return Ok((decl.aliased || renamed).then_some(decl));
        }
        if aliases.clone().any(|decl| decl.aliased) {
            return Err(LowerError::UnknownVariable(format!("extern alias '{name}' is outside this module's scope")));
        }
        Ok(None)
    }

    fn flatten_is_collision(&self, name: &str) -> bool {
        self.flatten_fn_owners
            .get(name)
            .is_some_and(|owners| owners.iter().any(|owner| owner != &owners[0]))
    }

    /// The `(owner, name)` that DECLARES the function an import binding names,
    /// following re-export facades (`export use m.{f}` / `export use m.*`).
    ///
    /// A binding records the module the `use` names. When that module is a
    /// facade it declares nothing, and stopping there made the owner-exact
    /// lookup fall back to the bare name -- under a cross-module collision the
    /// "last definition" of an unrelated module, i.e. a silent miscompile
    /// (`app.io.file_ops` re-exports `file_exists`; ~15 modules of the
    /// native-build closure declare one). Mirrors the interpreter's walk in
    /// `interpreter_call::import_bound_candidate`: at each hop a declaration in
    /// the current owner wins, else the owner's own binding for the name, else
    /// its glob edges. Fail-closed (`None`, keeping the historical lookup) on a
    /// hop back into the importer (recursion trap), on two distinct declaring
    /// owners reachable through globs (ambiguous), or past the hop budget.
    pub(super) fn flatten_reexport_definer(
        &self,
        importer: &str,
        source_owner: &str,
        source_name: &str,
    ) -> Option<(String, String)> {
        const HOP_BUDGET: usize = 64;
        let mut found: Option<(String, String)> = None;
        let mut seen: std::collections::HashSet<(String, String)> = std::collections::HashSet::new();
        let mut pending = vec![(source_owner.to_string(), source_name.to_string())];
        let mut hops = 0usize;
        while let Some((owner, name)) = pending.pop() {
            hops += 1;
            if hops > HOP_BUDGET {
                return None;
            }
            if owner == importer || !seen.insert((owner.clone(), name.clone())) {
                continue;
            }
            if self.flatten_owner_defines(Some(&owner), &name) {
                match &found {
                    None => found = Some((owner, name)),
                    Some(previous) if previous.0 == owner && previous.1 == name => {}
                    Some(_) => return None,
                }
                continue;
            }
            if let Some(next) = self
                .flatten_owner_import_bindings
                .get(&owner)
                .and_then(|bindings| bindings.get(&name))
            {
                pending.push(next.clone());
                continue;
            }
            if let Some(globs) = self.flatten_owner_glob_sources.get(&owner) {
                for glob_owner in globs.iter().rev() {
                    pending.push((glob_owner.clone(), name.clone()));
                }
            }
            for edge in self.flattened_extern_reexports.forwards(&owner, &name) {
                let next_name = if edge.source == "*" {
                    name.clone()
                } else {
                    edge.source.clone()
                };
                pending.push((edge.owner.clone(), next_name));
            }
        }
        found
    }

    /// Call-site candidates for a bare `name(args)` whose module BOTH declares
    /// a colliding `name` and selectively imports another module's `name`
    /// (`use alpha.{same_name}` beside a local `fn same_name(n: i64)`).
    ///
    /// `flatten_owned_callable` rule 1 is name-only and returns the module's
    /// own definition, so `same_name("x", "y")` used to run the `(i64)` body
    /// with a text handle read as an integer. Both definitions are visible to
    /// the caller; the arguments choose (`select_flatten_call_candidate`).
    /// `None` when the module sees only one definition -- the existing rules
    /// stand. Bug: seed_same_name_fn_binding_2026-11-27 (form 1).
    pub(super) fn flatten_call_site_candidates(&self, name: &str) -> Option<[String; 2]> {
        let importer = self.current_function_owner.as_deref().unwrap_or("<entry>");
        if self.local_fn_import_bindings.contains_key(name)
            || !self.flatten_local_non_private_glob_declarers(importer, name).is_empty()
        {
            return None;
        }
        if !self.flatten_is_collision(name) {
            return None;
        }
        let current = self.current_function_owner.as_deref();
        if !self.flatten_owner_defines(current, name) {
            return None;
        }
        let (source_owner, source_name) = self
            .flatten_owner_import_bindings
            .get(importer)
            .and_then(|bindings| bindings.get(name))
            .and_then(|(owner, source)| self.flatten_reexport_definer(importer, owner, source))?;
        let own = self.flatten_emitted_symbol(current, name);
        let imported = self.flatten_emitted_symbol(Some(&source_owner), &source_name);
        (own != imported).then_some([own, imported])
    }

    /// True when the flattened unit declares a free function `name` that the
    /// function being lowered can NOT see: its module neither defines `name`
    /// nor imports it (selectively, or through a glob / re-export facade).
    ///
    /// Flattening merges every imported module's functions into one namespace,
    /// so codegen finds such a function under its bare name and binds an
    /// erased-receiver `x.name()` to it. For a text-only builtin
    /// (`byte_len`, `char_count`) that turned `fn f(x): x.byte_len()` into a
    /// call of an unrelated module's `fn byte_len(data: [u8])`
    /// (seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28).
    pub(super) fn flatten_free_fn_out_of_scope(&self, name: &str) -> bool {
        if !self.flatten_fn_owners.contains_key(name) {
            return false;
        }
        let current = self.current_function_owner.as_deref();
        if self.flatten_owner_defines(current, name) {
            return false;
        }
        let importer = current.unwrap_or("<entry>");
        if self
            .flatten_owner_import_bindings
            .get(importer)
            .is_some_and(|bindings| bindings.contains_key(name))
        {
            return false;
        }
        !self
            .flatten_owner_glob_sources
            .get(importer)
            .into_iter()
            .flatten()
            .any(|glob_owner| self.flatten_reexport_definer(importer, glob_owner, name).is_some())
    }

    pub(super) fn flatten_owner_defines(&self, owner: Option<&str>, name: &str) -> bool {
        if let Some(o) = owner {
            if self
                .local_use_unflattened_fn_symbols
                .contains_key(&(o.to_string(), name.to_string()))
            {
                return true;
            }
            if let Some(module) = self.local_use_unflattened_modules.get(o) {
                if module
                    .items
                    .iter()
                    .any(|item| matches!(item, simple_parser::ast::Node::Function(f) if f.name == name))
                {
                    return true;
                }
            }
        }
        self.flatten_fn_owners
            .get(name)
            .is_some_and(|owners| owners.iter().any(|o| o.as_deref() == owner))
    }

    /// Symbol the free function `name` defined by `owner` is lowered under.
    ///
    /// A Simple definition whose name is also an explicit runtime target always
    /// gets its owner-mangled symbol, leaving the bare name to the C import.
    /// Otherwise the name stays bare unless several modules define it. Then
    /// every owner-tagged definition gets its owner-mangled symbol (the scheme
    /// already shared by flattening and alias resolution), except that one
    /// definition keeps the bare name for references nothing can attribute to
    /// an owner (indirect uses, the entry module's own calls): the entry
    /// module's definition when it has one, else the last definition -- exactly
    /// the definition bare-name last-write-wins picked before.
    pub(super) fn flatten_emitted_symbol(&self, owner: Option<&str>, name: &str) -> String {
        if self.runtime_link_symbols.contains(name) {
            return crate::interpreter::flatten_owner_mangled_name(owner.unwrap_or("<entry>"), name);
        }
        let Some(owner) = owner else {
            return name.to_string();
        };
        if let Some(mangled) = self
            .local_use_unflattened_fn_symbols
            .get(&(owner.to_string(), name.to_string()))
        {
            return mangled.clone();
        }
        if !self.flatten_is_collision(name) {
            return name.to_string();
        }
        let owners = &self.flatten_fn_owners[name];
        let entry_defines = owners.iter().any(Option::is_none);
        if !entry_defines && owners.last().and_then(|o| o.as_deref()) == Some(owner) {
            return name.to_string();
        }
        crate::interpreter::flatten_owner_mangled_name(owner, name)
    }

    /// Owner-exact symbol for a bare callable `name` referenced from the
    /// function being lowered, or `None` to keep the historical lookup.
    ///
    /// 1. the current module defines a colliding `name` -> its own definition;
    /// 2. the current module imports `name` (possibly as an alias) -> the
    ///    definition in the module that import names;
    /// 3. `name` is a function alias of a colliding name -> a definition from a
    ///    module other than the importer (an import never names the importer's
    ///    own function; this is the `fn f(): g()` recursion trap).
    pub(super) fn resolve_flatten_owned_callable(&self, name: &str) -> Option<String> {
        match self.flatten_owned_callable(name) {
            FlattenCallable::Resolved(symbol) if symbol != name => Some(symbol),
            _ => None,
        }
    }

    /// Owner decision 2026-11-09 (bug
    /// `jit_co_compiled_definition_ambiguity_debt_2026-09-15`): a bare callable
    /// `name` that several co-compiled modules define, referenced from a module
    /// that neither defines it nor imports it (selectively, through a re-export
    /// facade, or through exactly one glob source that declares it), is a
    /// COMPILE ERROR. It used to fall back to whichever definition kept the
    /// bare name -- the entry module's, else the LAST one loaded -- a silent
    /// wrong dispatch that depended only on `use` ordering. Returns the
    /// diagnostic text, or `None` when the reference is unambiguous.
    pub(super) fn flatten_ambiguous_callable(&self, name: &str) -> Option<String> {
        let FlattenCallable::Ambiguous(owners) = self.flatten_owned_callable(name) else {
            return None;
        };
        let importer = self.current_function_owner.as_deref().unwrap_or("<entry file>");
        Some(format!(
            "ambiguous call to `{name}`: {} co-compiled definitions ({}) and `{importer}` neither \
             defines nor imports it, so no definition can be selected. Qualify the reference with \
             a selective import (`use <module>.{{{name}}}`) naming the intended definition, or \
             rename the duplicate definitions to unique names. \
             [compiler_cross_module_private_symbol_collision]",
            owners.len(),
            owners.join(", "),
        ))
    }

    /// Shared resolution behind `resolve_flatten_owned_callable` and
    /// `flatten_ambiguous_callable`, in priority order:
    ///
    /// 1. the current module defines a colliding `name` -> its own definition;
    /// 2. the current module imports `name` (possibly as an alias) -> the
    ///    definition in the module that import names (re-exports followed);
    /// 3. exactly one of the current module's glob sources (`use m.*`)
    ///    declares `name` -> that definition;
    /// 4. `name` is a function alias of a colliding name -> a definition from a
    ///    module other than the importer (an import never names the importer's
    ///    own function; this is the `fn f(): g()` recursion trap);
    /// 5. otherwise a colliding `name` is `Ambiguous` (owner list for the
    ///    diagnostic) and a non-colliding one is `NotCollision`.
    fn flatten_glob_declarer_visible(&self, importer: &str, owner: &str, name: &str) -> bool {
        let owner_arc = std::sync::Arc::<str>::from(owner);
        let caller_arc: std::sync::Arc<str> = if importer == "<entry>" {
            match self.current_file.as_ref() {
                Some(entry) => std::sync::Arc::from(
                    crate::interpreter::normalize_path_key(entry)
                        .to_string_lossy()
                        .as_ref(),
                ),
                None => return true,
            }
        } else {
            std::sync::Arc::from(importer)
        };
        crate::interpreter::interpreter_module::is_fn_visible_to(name, &owner_arc, &caller_arc)
    }

    fn flatten_glob_declarers(&self, importer: &str, name: &str) -> Vec<(String, String)> {
        let mut local_declarers: Vec<(String, String)> = Vec::new();
        for glob_owner in &self.local_fn_glob_sources {
            if let Some(declarer) = self.flatten_reexport_definer(importer, glob_owner, name) {
                if self.flatten_glob_declarer_visible(importer, &declarer.0, &declarer.1)
                    && !local_declarers.contains(&declarer)
                {
                    local_declarers.push(declarer);
                }
            }
        }
        let local_public: Vec<(String, String)> = local_declarers
            .iter()
            .filter(|(owner, source_name)| {
                !crate::interpreter::interpreter_module::is_private_fn_of(
                    &std::sync::Arc::<str>::from(owner.as_str()),
                    source_name,
                )
            })
            .cloned()
            .collect();
        if !local_public.is_empty() {
            return local_public;
        }
        let mut declarers = local_declarers;
        for glob_owner in self.flatten_owner_glob_sources.get(importer).into_iter().flatten() {
            if let Some(declarer) = self.flatten_reexport_definer(importer, glob_owner, name) {
                if self.flatten_glob_declarer_visible(importer, &declarer.0, &declarer.1)
                    && !declarers.contains(&declarer)
                {
                    declarers.push(declarer);
                }
            }
        }
        if declarers.len() > 1 {
            let public_only: Vec<(String, String)> = declarers
                .iter()
                .filter(|(owner, source_name)| {
                    !crate::interpreter::interpreter_module::is_private_fn_of(
                        &std::sync::Arc::<str>::from(owner.as_str()),
                        source_name,
                    )
                })
                .cloned()
                .collect();
            if !public_only.is_empty() {
                return public_only;
            }
        }
        declarers
    }

    fn flatten_local_non_private_glob_declarers(&self, importer: &str, name: &str) -> Vec<(String, String)> {
        let mut local_public: Vec<(String, String)> = Vec::new();
        for glob_owner in &self.local_fn_glob_sources {
            if let Some(declarer) = self.flatten_reexport_definer(importer, glob_owner, name) {
                let is_private = crate::interpreter::interpreter_module::is_private_fn_of(
                    &std::sync::Arc::<str>::from(declarer.0.as_str()),
                    &declarer.1,
                );
                if !is_private
                    && self.flatten_glob_declarer_visible(importer, &declarer.0, &declarer.1)
                    && !local_public.contains(&declarer)
                {
                    local_public.push(declarer);
                }
            }
        }
        local_public
    }

    fn flatten_owned_callable(&self, name: &str) -> FlattenCallable {
        if let Some(curr_owner) = self.current_function_owner.as_deref() {
            if let Some(mangled) = self
                .local_use_unflattened_fn_symbols
                .get(&(curr_owner.to_string(), name.to_string()))
            {
                return FlattenCallable::Resolved(mangled.clone());
            }
        }
        let has_local_unflattened = !self.local_use_unflattened_modules.is_empty();
        let has_local_globs = !self.local_fn_glob_sources.is_empty();
        if self.flatten_fn_owners.is_empty() && !has_local_unflattened {
            return FlattenCallable::NotCollision;
        }
        let current = self.current_function_owner.as_deref();
        // Untagged (entry-module) callers record their imports under the
        // `<entry>` importer, exactly like `resolve_flatten_owned_global`.
        let importer = current.unwrap_or("<entry>");
        let needs_owner = self.flatten_is_collision(name) || self.runtime_link_symbols.contains(name);
        // Tier 1: Function-body explicit `use m.{name}` wins first.
        if let Some((source_owner, source_name)) = self
            .local_fn_import_bindings
            .get(name)
            .and_then(|(source_owner, source_name)| {
                self.flatten_reexport_definer(importer, source_owner, source_name)
            })
        {
            return FlattenCallable::Resolved(self.flatten_emitted_symbol(Some(&source_owner), &source_name));
        }
        // Tier 2: Function-body non-private glob declarer wins over module-level
        // own / explicit / glob definitions (whether flattened or unflattened).
        if has_local_globs {
            let local_public = self.flatten_local_non_private_glob_declarers(importer, name);
            if let [(owner, source_name)] = local_public.as_slice() {
                return FlattenCallable::Resolved(self.flatten_emitted_symbol(Some(owner), source_name));
            }
        }
        // Tier 3a: Caller module's own definition beats any private function-body glob declarer.
        if self.flatten_owner_defines(current, name) {
            return if needs_owner {
                FlattenCallable::Resolved(self.flatten_emitted_symbol(current, name))
            } else {
                FlattenCallable::NotCollision
            };
        }
        // Tier 3b: Module-level explicit import beats any private function-body glob declarer.
        if let Some((source_owner, source_name)) = self
            .flatten_owner_import_bindings
            .get(importer)
            .and_then(|bindings| bindings.get(name))
            .and_then(|(source_owner, source_name)| {
                self.flatten_reexport_definer(importer, source_owner, source_name)
            })
        {
            return FlattenCallable::Resolved(self.flatten_emitted_symbol(Some(&source_owner), &source_name));
        }
        // Tier 3c: Module-level public globs + uncontested private function-body globs.
        if needs_owner || has_local_unflattened {
            let declarers = self.flatten_glob_declarers(importer, name);
            if let [(owner, source_name)] = declarers.as_slice() {
                if needs_owner
                    || self
                        .local_use_unflattened_fn_symbols
                        .contains_key(&(owner.clone(), source_name.clone()))
                {
                    return FlattenCallable::Resolved(self.flatten_emitted_symbol(Some(owner), source_name));
                }
            }
            if !self.flatten_is_collision(name) {
                return FlattenCallable::NotCollision;
            }
            let mut owners: Vec<String> = self.flatten_fn_owners[name]
                .iter()
                .map(|owner| owner.clone().unwrap_or_else(|| "<entry file>".to_string()))
                .collect();
            owners.sort();
            owners.dedup();
            return FlattenCallable::Ambiguous(owners);
        }
        if !self.flatten_fn_owners.contains_key(name) {
            if let Some(symbol) = self
                .resolve_function_alias(name)
                .filter(|original| *original != name && self.flatten_is_collision(original))
                .and_then(|original| {
                    let owners = &self.flatten_fn_owners[original];
                    owners
                        .iter()
                        .rev()
                        .find(|owner| owner.is_some() && owner.as_deref() != current)
                        .map(|owner| self.flatten_emitted_symbol(owner.as_deref(), original))
                })
            {
                return FlattenCallable::Resolved(symbol);
            }
        }
        FlattenCallable::NotCollision
    }

    /// Owner-exact symbol for a bare module-global `name` referenced from the
    /// function being lowered, or `None` to keep the bare-name lookup.
    ///
    /// Reject bare reads or writes of a module variable declared in a module
    /// that the current module selectively imported without listing `name`.
    /// Matches `interpreter::check_unlisted_selective_global`.
    /// Bug: seed_unlisted_import_name_write_stays_local_2026-12-26.
    pub(super) fn check_unlisted_selective_global(
        &self,
        name: &str,
        ctx: &super::context::FunctionContext,
    ) -> super::error::LowerResult<()> {
        if self.flatten_all_global_owners.is_empty() || ctx.lookup(name).is_some() {
            return Ok(());
        }
        let Some(global_owners) = self.flatten_all_global_owners.get(name) else {
            return Ok(());
        };
        let current = self.current_function_owner.as_deref();
        if global_owners.iter().any(|owner| owner.as_deref() == current)
            || self.flatten_owner_defines(current, name)
            || self.flatten_namespace_owner(name).is_some()
            || self
                .flatten_all_type_owners
                .get(name)
                .is_some_and(|owners| owners.iter().any(|owner| owner.as_deref() == current))
        {
            return Ok(());
        }
        let importer = current.unwrap_or("<entry>");
        if self.local_fn_import_bindings.contains_key(name) {
            return Ok(());
        }
        let Some(bindings) = self.flatten_owner_import_bindings.get(importer) else {
            return Ok(());
        };
        if bindings.contains_key(name) {
            return Ok(());
        }
        let mut declaring_owner: Option<String> = None;
        let mut stack: Vec<String> = Vec::new();
        let mut visited: HashSet<String> = HashSet::new();
        for (source_owner, _) in bindings.values() {
            if visited.insert(source_owner.clone()) {
                stack.push(source_owner.clone());
            }
        }
        while let Some(source) = stack.pop() {
            if global_owners.iter().any(|owner| owner.as_deref() == Some(source.as_str())) {
                declaring_owner = Some(source);
                break;
            }
            for edge in self.flattened_extern_reexports.forwards(&source, name) {
                if visited.insert(edge.owner.clone()) {
                    stack.push(edge.owner.clone());
                }
            }
        }
        let Some(declaring_owner) = declaring_owner else {
            return Ok(());
        };
        let mut glob_stack: Vec<String> = self
            .flatten_owner_glob_sources
            .get(importer)
            .cloned()
            .unwrap_or_default();
        glob_stack.extend(self.local_fn_glob_sources.iter().cloned());
        let mut glob_visited: HashSet<String> = HashSet::new();
        while let Some(glob_src) = glob_stack.pop() {
            if !glob_visited.insert(glob_src.clone()) {
                continue;
            }
            if glob_src == declaring_owner
                || global_owners.iter().any(|owner| owner.as_deref() == Some(glob_src.as_str()))
            {
                return Ok(());
            }
            if let Some(next) = self.flatten_owner_glob_sources.get(&glob_src) {
                glob_stack.extend(next.iter().cloned());
            }
            if let Some(src_bindings) = self.flatten_owner_import_bindings.get(&glob_src) {
                if let Some((reexp_owner, _)) = src_bindings.get(name) {
                    glob_stack.push(reexp_owner.clone());
                }
            }
        }
        Err(super::error::LowerError::UnknownVariable(format!(
            "{} `{name}` is declared in `{declaring_owner}` which is imported selectively without listing `{name}`",
            crate::interpreter::UNLISTED_SELECTIVE_IMPORT_TAG
        )))
    }

    fn flatten_global_declarers_from(
        &self,
        seeds: impl IntoIterator<Item = (String, String)>,
    ) -> Vec<(String, String)> {
        let mut stack: Vec<(String, String)> = seeds.into_iter().collect();
        let mut visited: HashSet<(String, String)> = HashSet::new();
        let mut declarers: Vec<(String, String)> = Vec::new();
        while let Some((src, cur_name)) = stack.pop() {
            if !visited.insert((src.clone(), cur_name.clone())) {
                continue;
            }
            if self
                .flatten_all_global_owners
                .get(&cur_name)
                .is_some_and(|owners| owners.iter().any(|owner| owner.as_deref() == Some(src.as_str())))
            {
                let declarer = (src, cur_name);
                if !declarers.contains(&declarer) {
                    declarers.push(declarer);
                }
                continue;
            }
            for edge in self.flattened_extern_reexports.forwards(&src, &cur_name) {
                let next_name = if edge.source == "*" {
                    cur_name.clone()
                } else {
                    edge.source.clone()
                };
                stack.push((edge.owner.clone(), next_name));
            }
        }
        declarers
    }

    fn flatten_glob_global_declarers(&self, importer: &str, name: &str) -> Vec<(String, String)> {
        self.flatten_global_declarers_from(
            self.local_fn_glob_sources
                .iter()
                .chain(self.flatten_owner_glob_sources.get(importer).into_iter().flatten())
                .map(|src| (src.clone(), name.to_string())),
        )
    }

    /// Reject bare reads or writes of a `_`-prefixed private module global
    /// provided by two or more distinct declaring modules through wildcard
    /// imports (`use left.*` and `use right.*`) or a multi-owner re-export
    /// facade (`use fac_both.{_tmp}`) in a flattened unit.
    /// Matches `interpreter::check_ambiguous_private_global` and non-flattened
    /// `Lowerer::promote_glob_private_global`.
    /// Bug: interp_two_wildcard_owners_private_global_silent_2026-12-31.
    pub(super) fn check_ambiguous_private_global(
        &self,
        name: &str,
        ctx: &super::context::FunctionContext,
    ) -> super::error::LowerResult<()> {
        if !name.starts_with('_')
            || name.len() <= 1
            || self.flatten_all_global_owners.is_empty()
            || ctx.lookup(name).is_some()
        {
            return Ok(());
        }
        let current = self.current_function_owner.as_deref();
        if self
            .flatten_all_global_owners
            .get(name)
            .is_some_and(|owners| owners.iter().any(|owner| owner.as_deref() == current))
            || self.flatten_owner_defines(current, name)
            || self.flatten_namespace_owner(name).is_some()
            || self
                .flatten_all_type_owners
                .get(name)
                .is_some_and(|owners| owners.iter().any(|owner| owner.as_deref() == current))
        {
            return Ok(());
        }
        let importer = current.unwrap_or("<entry>");
        if let Some((source_owner, source_name)) = self
            .local_fn_import_bindings
            .get(name)
            .or_else(|| self.flatten_owner_import_bindings.get(importer)?.get(name))
        {
            if self
                .flatten_global_declarers_from([(source_owner.clone(), source_name.clone())])
                .len()
                > 1
            {
                return Err(super::error::LowerError::Unsupported(
                    crate::interpreter::ambiguous_private_global_message(name),
                ));
            }
            return Ok(());
        }
        if self.flatten_glob_global_declarers(importer, name).len() > 1 {
            return Err(super::error::LowerError::Unsupported(
                crate::interpreter::ambiguous_private_global_message(name),
            ));
        }
        Ok(())
    }

    /// Mirrors `resolve_flatten_owned_callable` for globals (PR #1936 is the
    /// interpreter twin): the current module's own colliding declaration wins,
    /// else the declaration in the module a selective import of `name` names
    /// (including transitive `export use` facades and aliased imports of
    /// non-colliding globals, e.g. `use m.{g as a}`), else a unique
    /// wildcard-imported declaring owner.
    /// Untagged (entry-module) functions import under the `<entry>` key.
    pub(super) fn resolve_flatten_owned_global(&self, name: &str) -> Option<String> {
        use super::module_lowering::flattened_global_symbol;
        let current = self.current_function_owner.as_deref();
        let importer = current.unwrap_or("<entry>");
        let local_explicit = self.local_fn_import_bindings.get(name).cloned();
        if local_explicit.is_none() {
            if let Some(curr_owner) = current {
                if let Some(mangled) = self
                    .local_use_unflattened_global_symbols
                    .get(&(curr_owner.to_string(), name.to_string()))
                {
                    return Some(mangled.clone());
                }
            }
        }
        if local_explicit.is_none() && !self.flatten_global_owners.is_empty() {
            if let Some(owners) = self
                .flatten_global_owners
                .get(name)
                .filter(|owners| owners.iter().any(|owner| owner.as_deref() == current))
            {
                let resolved = flattened_global_symbol(
                    owners,
                    current,
                    name,
                    self.extern_alias_global_collisions.contains(name),
                );
                return (resolved != name).then_some(resolved);
            }
        }
        let explicit = local_explicit.or_else(|| self.flatten_owner_import_bindings.get(importer)?.get(name).cloned());
        let (source_owner, source_name) = if let Some((exp_owner, exp_name)) = explicit {
            let mut declarers = self.flatten_global_declarers_from([(exp_owner.clone(), exp_name.clone())]);
            if declarers.len() == 1 {
                declarers.pop()?
            } else if declarers.is_empty() {
                (exp_owner, exp_name)
            } else {
                return None;
            }
        } else {
            let mut declarers = self.flatten_glob_global_declarers(importer, name);
            if declarers.len() == 1 {
                declarers.pop()?
            } else {
                return None;
            }
        };
        if let Some(mangled) = self
            .local_use_unflattened_global_symbols
            .get(&(source_owner.clone(), source_name.clone()))
        {
            return Some(mangled.clone());
        }
        if let Some(owners) = self.flatten_global_owners.get(&source_name).filter(|owners| {
            owners
                .iter()
                .any(|owner| owner.as_deref() == Some(source_owner.as_str()))
        }) {
            let resolved = flattened_global_symbol(
                owners,
                Some(&source_owner),
                &source_name,
                self.extern_alias_global_collisions.contains(&source_name),
            );
            return (resolved != name).then_some(resolved);
        }
        // Non-colliding aliased selective import (`use leaf.{counter as c}`):
        // resolve `c` to `counter` when `source_owner` (or a re-export target)
        // declares `source_name` as a module global.
        if source_name != name {
            if let Some(owners) = self.flatten_all_global_owners.get(&source_name) {
                if owners.iter().any(|owner| owner.as_deref() == Some(source_owner.as_str())) {
                    return Some(source_name);
                }
            }
        }
        None
    }

    /// Source owner of namespace `ns` (`use a.b` / `use a.b as ns`) as imported
    /// by the module whose function is being lowered. Flattened unit only.
    pub(super) fn flatten_namespace_owner(&self, ns: &str) -> Option<&str> {
        if let Some(owner) = self.local_fn_module_namespaces.get(ns) {
            return Some(owner.as_str());
        }
        let importer = self.current_function_owner.as_deref().unwrap_or("<entry>");
        self.flatten_owner_module_namespaces
            .get(importer)?
            .get(ns)
            .map(String::as_str)
    }

    /// Record function-body `use` bindings so co-compiled callable/namespace
    /// resolution sees imports declared inside the enclosing function.
    pub(super) fn record_local_fn_use_bindings(
        &mut self,
        module_path: &simple_parser::ast::ModulePath,
        target: &simple_parser::ast::ImportTarget,
    ) {
        use simple_parser::ast::ImportTarget;
        let Some(resolver) = self.module_resolver.as_ref() else {
            return;
        };
        let current_file_buf: Option<PathBuf> = self
            .current_function_owner
            .as_deref()
            .filter(|o| *o != "<entry>")
            .map(PathBuf::from)
            .or_else(|| self.current_file.clone());
        let Some(current_file) = current_file_buf.as_deref() else {
            return;
        };
        let Ok(resolved) = self.resolve_imported_module_path(resolver, current_file, module_path, target) else {
            return;
        };
        let source_owner = crate::interpreter::normalize_path_key(&resolved.path)
            .to_string_lossy()
            .into_owned();
        let module_stem = resolved
            .path
            .file_stem()
            .and_then(|s| s.to_str())
            .and_then(|stem| {
                if stem == "__init__" {
                    resolved.path.parent().and_then(|d| d.file_name()).and_then(|s| s.to_str())
                } else {
                    Some(stem)
                }
            })
            .map(str::to_string);
        fn record_target(
            target: &ImportTarget,
            source_owner: &str,
            module_stem: Option<&str>,
            bindings: &mut HashMap<String, (String, String)>,
            globs: &mut Vec<String>,
            namespaces: &mut HashMap<String, String>,
        ) {
            match target {
                ImportTarget::Group(items) => {
                    for item in items {
                        record_target(item, source_owner, None, bindings, globs, namespaces);
                    }
                }
                ImportTarget::Single(name) => {
                    if module_stem == Some(name.as_str()) {
                        namespaces.insert(name.clone(), source_owner.to_string());
                    } else {
                        bindings.insert(name.clone(), (source_owner.to_string(), name.clone()));
                    }
                }
                ImportTarget::Aliased { name, alias } => {
                    if module_stem == Some(name.as_str()) {
                        namespaces.insert(alias.clone(), source_owner.to_string());
                    } else {
                        bindings.insert(alias.clone(), (source_owner.to_string(), name.clone()));
                    }
                }
                ImportTarget::Glob => {
                    if !globs.iter().any(|g| g == source_owner) {
                        globs.push(source_owner.to_string());
                    }
                }
            }
        }
        record_target(
            target,
            &source_owner,
            module_stem.as_deref(),
            &mut self.local_fn_import_bindings,
            &mut self.local_fn_glob_sources,
            &mut self.local_fn_module_namespaces,
        );
        self.record_local_use_module_metadata(&resolved.path, &mut HashSet::new());
    }

    /// Lazily snapshot global/import lookup tables before a function-body
    /// `Node::UseStmt` mutates them, so sibling functions stay isolated.
    pub(super) fn snapshot_local_fn_global_scope(&mut self) {
        if self.local_fn_saved_global_scope.is_none() {
            self.local_fn_saved_global_scope = Some(LocalFnGlobalScopeSnapshot {
                globals: self.globals.clone(),
                glob_private_globals: self.glob_private_globals.clone(),
                immutable_globals: self.immutable_globals.clone(),
                loaded_import_targets: self.loaded_import_targets.clone(),
            });
        }
    }

    /// Restore global/import lookup tables after leaving a function (or lambda)
    /// that executed a function-body `Node::UseStmt`, preserving any globals that
    /// were emitted during a successful body so `HirModule::globals` still sees them.
    pub(super) fn restore_local_fn_global_scope(&mut self, keep_emitted: bool) {
        let Some(saved) = self.local_fn_saved_global_scope.take() else {
            return;
        };
        if keep_emitted {
            for (name, &ty) in &self.globals {
                if !saved.globals.contains_key(name) {
                    self.local_fn_emitted_globals.insert(name.clone(), ty);
                }
            }
        }
        self.globals = saved.globals;
        self.glob_private_globals = saved.glob_private_globals;
        self.immutable_globals = saved.immutable_globals;
        self.loaded_import_targets = saved.loaded_import_targets;
    }

    /// Populate `flatten_all_global_owners` and `flattened_extern_reexports` for
    /// a module imported only inside a function body (not flattened at top level),
    /// walking transitive `export use` chains with a cycle guard.
    fn record_local_use_module_metadata(
        &mut self,
        module_file: &std::path::Path,
        visited: &mut HashSet<PathBuf>,
    ) {
        use simple_parser::ast::{ImportTarget, Node, Pattern};
        fn pattern_ident(pattern: &Pattern) -> Option<&str> {
            match pattern {
                Pattern::Identifier(n) | Pattern::MutIdentifier(n) | Pattern::MoveIdentifier(n) => Some(n.as_str()),
                Pattern::Typed { pattern, .. } => pattern_ident(pattern),
                _ => None,
            }
        }
        fn record_export_edges(
            reexports: &mut crate::value::ExternReexports,
            importer: &str,
            child_owner: &str,
            target: &ImportTarget,
        ) {
            match target {
                ImportTarget::Glob => reexports.record(importer, "*", child_owner, "*"),
                ImportTarget::Single(n) => reexports.record(importer, n, child_owner, n),
                ImportTarget::Aliased { name, alias } => reexports.record(importer, alias, child_owner, name),
                ImportTarget::Group(items) => {
                    for item in items {
                        record_export_edges(reexports, importer, child_owner, item);
                    }
                }
            }
        }

        let unit_key = crate::interpreter::normalize_path_key(module_file);
        if !visited.insert(unit_key.clone()) {
            return;
        }
        let owner_str = unit_key.to_string_lossy().into_owned();
        let parsed = super::import_loader::parsed_imported_module(module_file).or_else(|| {
            let src = std::fs::read_to_string(module_file).ok()?;
            simple_parser::Parser::new(&src).parse().ok().map(std::sync::Arc::new)
        });
        let Some(imported_module) = parsed else {
            return;
        };
        crate::interpreter::interpreter_module::register_module_private_fns(module_file, &imported_module.items);

        let mut export_children: Vec<PathBuf> = Vec::new();
        let mut owner_had_unflattened_global = false;
        let mut owner_had_unflattened_fn = false;
        for item in &imported_module.items {
            if let Node::Function(f) = item {
                let already_flattened = self
                    .flatten_fn_owners
                    .get(&f.name)
                    .is_some_and(|owners| owners.iter().any(|o| o.as_deref() == Some(owner_str.as_str())));
                if !already_flattened {
                    owner_had_unflattened_fn = true;
                }
            }
            let decl_name = match item {
                Node::Static(s) => Some(s.name.as_str()),
                Node::Const(c) if !c.name.starts_with("__simple_flatten_") => Some(c.name.as_str()),
                Node::Let(l) => pattern_ident(&l.pattern),
                _ => None,
            };
            if let Some(name) = decl_name {
                let already_flattened = self
                    .flatten_all_global_owners
                    .get(name)
                    .is_some_and(|owners| owners.iter().any(|o| o.as_deref() == Some(owner_str.as_str())));
                let owners = self.flatten_all_global_owners.entry(name.to_string()).or_default();
                if !already_flattened {
                    owners.push(Some(owner_str.clone()));
                    owner_had_unflattened_global = true;
                }
            }
            if let Node::ExportUseStmt(export_use) = item {
                if export_use.path.segments.is_empty() {
                    continue;
                }
                let resolved_child = self
                    .module_resolver
                    .as_ref()
                    .and_then(|r| {
                        self.resolve_imported_module_path(r, module_file, &export_use.path, &export_use.target)
                            .ok()
                    });
                if let Some(child) = resolved_child {
                    let child_owner = crate::interpreter::normalize_path_key(&child.path)
                        .to_string_lossy()
                        .into_owned();
                    record_export_edges(
                        &mut self.flattened_extern_reexports,
                        &owner_str,
                        &child_owner,
                        &export_use.target,
                    );
                    export_children.push(child.path);
                }
            }
        }
        if self.jit_single_unit && (owner_had_unflattened_global || owner_had_unflattened_fn) {
            self.local_use_unflattened_modules
                .entry(owner_str)
                .or_insert(imported_module);
        }
        for child_path in export_children {
            self.record_local_use_module_metadata(&child_path, visited);
        }
    }

    /// Lazily materialize an unflattened function-body `use` callable on demand
    /// (independent of whether any global in that module has been lowered yet).
    pub(super) fn ensure_local_use_unflattened_callable_materialized(&mut self, name: &str) {
        if !self.jit_single_unit || self.local_use_unflattened_modules.is_empty() {
            return;
        }
        let current = self.current_function_owner.as_deref();
        let importer = current.unwrap_or("<entry>");
        let target: Option<(String, String)> = if let Some((exp_owner, exp_name)) =
            self.local_fn_import_bindings.get(name).cloned()
        {
            // Tier 1: Function-body explicit `use m.{name}`.
            self.flatten_reexport_definer(importer, &exp_owner, &exp_name)
        } else if !self.local_fn_glob_sources.is_empty() {
            let mut local_public = self.flatten_local_non_private_glob_declarers(importer, name);
            if local_public.len() == 1 {
                // Tier 2: Function-body non-private glob beats own / module-level bindings.
                local_public.pop()
            } else if self.flatten_owner_defines(current, name) {
                // Tier 3a: Caller's own definition beats private function-body globs.
                current
                    .filter(|o| self.local_use_unflattened_modules.contains_key(*o))
                    .map(|o| (o.to_string(), name.to_string()))
            } else if self
                .flatten_owner_import_bindings
                .get(importer)
                .is_some_and(|bindings| bindings.contains_key(name))
            {
                // Tier 3b: Module-level explicit import beats private function-body globs.
                None
            } else {
                // Tier 3c: Uncontested private function-body glob or module-level glob.
                let mut declarers = self.flatten_glob_declarers(importer, name);
                if declarers.len() == 1 {
                    declarers.pop()
                } else {
                    None
                }
            }
        } else if let Some(curr_owner) = current.filter(|o| self.local_use_unflattened_modules.contains_key(*o)) {
            self.flatten_owner_defines(Some(curr_owner), name)
                .then(|| (curr_owner.to_string(), name.to_string()))
        } else {
            None
        };
        let Some((owner_str, fn_name)) = target else {
            return;
        };
        let Some(imported_module) = self.local_use_unflattened_modules.get(&owner_str).cloned() else {
            return;
        };
        if let Some(func_def) = imported_module.items.iter().find_map(|item| match item {
            simple_parser::ast::Node::Function(f) if f.name == fn_name => Some(f),
            _ => None,
        }) {
            self.materialize_local_use_unflattened_function(&owner_str, &imported_module, func_def);
        }
    }

    /// Lazily materialize an unflattened function-body `use` global (and only
    /// the same-owner globals/helper functions its initializer depends on) so
    /// unimported globals in that module never trigger spurious lowering errors.
    pub(super) fn ensure_local_use_unflattened_global_materialized(&mut self, name: &str) {
        if !self.jit_single_unit || self.local_use_unflattened_modules.is_empty() {
            return;
        }
        let current = self.current_function_owner.as_deref();
        let importer = current.unwrap_or("<entry>");
        let target: Option<(String, String)> = if let Some((exp_owner, exp_name)) =
            self.local_fn_import_bindings.get(name).cloned()
        {
            let mut declarers = self.flatten_global_declarers_from([(exp_owner.clone(), exp_name.clone())]);
            if declarers.len() == 1 {
                declarers.pop()
            } else {
                None
            }
        } else if let Some(curr_owner) = current.filter(|o| self.local_use_unflattened_modules.contains_key(*o)) {
            Some((curr_owner.to_string(), name.to_string()))
        } else if !self.local_fn_glob_sources.is_empty() {
            let mut declarers = self.flatten_glob_global_declarers(importer, name);
            if declarers.len() == 1 {
                declarers.pop()
            } else {
                None
            }
        } else {
            None
        };
        if let Some((owner_str, decl_name)) = target {
            if self.local_use_unflattened_modules.contains_key(&owner_str) {
                self.materialize_local_use_unflattened_global(&owner_str, &decl_name);
            }
        }
    }

    fn materialize_local_use_unflattened_global(&mut self, owner_str: &str, decl_name: &str) {
        use simple_parser::ast::{Node, Pattern};
        fn pattern_ident(pattern: &Pattern) -> Option<&str> {
            match pattern {
                Pattern::Identifier(n) | Pattern::MutIdentifier(n) | Pattern::MoveIdentifier(n) => Some(n.as_str()),
                Pattern::Typed { pattern, .. } => pattern_ident(pattern),
                _ => None,
            }
        }
        let key = (owner_str.to_string(), decl_name.to_string());
        if let Some(existing_mangled) = self.local_use_unflattened_global_symbols.get(&key).cloned() {
            if let Some(&ty) = self.local_fn_emitted_globals.get(&existing_mangled) {
                self.globals.entry(existing_mangled).or_insert(ty);
            }
            return;
        }
        let Some(imported_module) = self.local_use_unflattened_modules.get(owner_str).cloned() else {
            return;
        };
        let found = imported_module.items.iter().enumerate().find(|(_, item)| {
            let item_name = match item {
                Node::Static(s) => Some(s.name.as_str()),
                Node::Const(c) if !c.name.starts_with("__simple_flatten_") => Some(c.name.as_str()),
                Node::Let(l) => pattern_ident(&l.pattern),
                _ => None,
            };
            item_name == Some(decl_name)
        });
        let Some((item_idx, item)) = found else {
            return;
        };
        let Some((_, ty, is_immutable)) =
            self.resolve_imported_global_decl(item, &imported_module.items[..item_idx])
        else {
            return;
        };
        let mangled = crate::interpreter::flatten_owner_mangled_name(owner_str, decl_name);
        self.local_use_unflattened_global_symbols.insert(key, mangled.clone());
        self.globals.insert(mangled.clone(), ty);
        self.local_fn_emitted_globals.insert(mangled.clone(), ty);
        self.local_globals.insert(mangled.clone());
        if is_immutable {
            self.immutable_globals.insert(mangled.clone());
        }
        let init_expr = match item {
            Node::Let(l) => l.value.as_ref(),
            Node::Const(c) => Some(&c.value),
            Node::Static(s) => Some(&s.value),
            _ => None,
        };
        if let Some(expr) = init_expr {
            let mut refs = Vec::new();
            Self::collect_expr_ident_refs(expr, &mut refs);
            self.materialize_local_use_unflattened_deps(owner_str, &imported_module, &refs, Some(decl_name));
        }
        self.seed_local_use_unflattened_global_init(&mangled, ty, item, owner_str);
    }

    fn materialize_local_use_unflattened_deps(
        &mut self,
        owner_str: &str,
        imported_module: &simple_parser::ast::Module,
        refs: &[String],
        skip_global: Option<&str>,
    ) {
        use simple_parser::ast::{Node, Pattern};
        fn pattern_ident(pattern: &Pattern) -> Option<&str> {
            match pattern {
                Pattern::Identifier(n) | Pattern::MutIdentifier(n) | Pattern::MoveIdentifier(n) => Some(n.as_str()),
                Pattern::Typed { pattern, .. } => pattern_ident(pattern),
                _ => None,
            }
        }
        for ident in refs {
            if skip_global == Some(ident.as_str()) {
                continue;
            }
            let is_global = imported_module.items.iter().any(|item| match item {
                Node::Static(s) => s.name == *ident,
                Node::Const(c) if !c.name.starts_with("__simple_flatten_") => c.name == *ident,
                Node::Let(l) => pattern_ident(&l.pattern) == Some(ident.as_str()),
                _ => false,
            });
            if is_global {
                self.materialize_local_use_unflattened_global(owner_str, ident);
                continue;
            }
            if let Some(func_def) = imported_module.items.iter().find_map(|item| match item {
                Node::Function(f) if f.name == *ident => Some(f),
                _ => None,
            }) {
                self.materialize_local_use_unflattened_function(owner_str, imported_module, func_def);
            }
        }
    }

    fn materialize_local_use_unflattened_function(
        &mut self,
        owner_str: &str,
        imported_module: &simple_parser::ast::Module,
        func_def: &simple_parser::ast::FunctionDef,
    ) {
        let key = (owner_str.to_string(), func_def.name.clone());
        if let Some(existing_mangled) = self.local_use_unflattened_fn_symbols.get(&key).cloned() {
            if let Some(&ty) = self.local_fn_emitted_globals.get(&existing_mangled) {
                self.globals.entry(existing_mangled).or_insert(ty);
            }
            return;
        }
        let mangled = crate::interpreter::flatten_owner_mangled_name(owner_str, &func_def.name);
        self.local_use_unflattened_fn_symbols.insert(key, mangled.clone());
        let ret_ty = self.resolve_type_opt(&func_def.return_type).unwrap_or(TypeId::ANY);
        self.method_return_types.insert(mangled.clone(), ret_ty);
        self.globals.insert(mangled.clone(), ret_ty);
        self.local_fn_emitted_globals.insert(mangled.clone(), ret_ty);
        self.local_globals.insert(mangled.clone());
        if func_def.generic_params.is_empty() {
            let params: Vec<TypeId> = func_def
                .params
                .iter()
                .map(|p| self.signature_param_type(p.ty.as_ref()))
                .collect();
            let fn_ty = self
                .module
                .types
                .register(crate::hir::HirType::Function { params, ret: ret_ty });
            self.declared_function_value_types.insert(mangled.clone(), fn_ty);
        }
        let mut refs = Vec::new();
        Self::collect_block_ident_refs(&func_def.body.statements, &mut refs);
        self.materialize_local_use_unflattened_deps(owner_str, imported_module, &refs, None);
        let mut cloned = func_def.clone();
        cloned.name = mangled;
        if !cloned
            .attributes
            .iter()
            .any(|a| a.name.starts_with(crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX))
        {
            cloned.attributes.push(simple_parser::ast::Attribute {
                span: cloned.span,
                name: format!("{}{}", crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX, owner_str),
                value: None,
                args: None,
                named_args: None,
            });
        }
        self.local_use_unflattened_functions
            .push((owner_str.to_string(), cloned));
    }

    fn collect_expr_ident_refs(expr: &simple_parser::ast::Expr, out: &mut Vec<String>) {
        use simple_parser::ast::{Expr, FStringPart};
        match expr {
            Expr::Identifier(name) => {
                if !out.contains(name) {
                    out.push(name.clone());
                }
            }
            Expr::Binary { left, right, .. } => {
                Self::collect_expr_ident_refs(left, out);
                Self::collect_expr_ident_refs(right, out);
            }
            Expr::Unary { operand, .. }
            | Expr::Try(operand)
            | Expr::Await(operand)
            | Expr::Yield(Some(operand))
            | Expr::Cast { expr: operand, .. }
            | Expr::Spread(operand)
            | Expr::DictSpread(operand)
            | Expr::StructSpread(operand)
            | Expr::FieldAccess { receiver: operand, .. }
            | Expr::TupleIndex { receiver: operand, .. }
            | Expr::GenericInst { expr: operand, .. } => {
                Self::collect_expr_ident_refs(operand, out);
            }
            Expr::Call { callee, args } => {
                Self::collect_expr_ident_refs(callee, out);
                for arg in args {
                    Self::collect_expr_ident_refs(&arg.value, out);
                }
            }
            Expr::MethodCall { receiver, args, .. } => {
                Self::collect_expr_ident_refs(receiver, out);
                for arg in args {
                    Self::collect_expr_ident_refs(&arg.value, out);
                }
            }
            Expr::Index { receiver, index } => {
                Self::collect_expr_ident_refs(receiver, out);
                Self::collect_expr_ident_refs(index, out);
            }
            Expr::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                Self::collect_expr_ident_refs(condition, out);
                Self::collect_expr_ident_refs(then_branch, out);
                if let Some(eb) = else_branch {
                    Self::collect_expr_ident_refs(eb, out);
                }
            }
            Expr::Match { subject, arms } => {
                Self::collect_expr_ident_refs(subject, out);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        Self::collect_expr_ident_refs(g, out);
                    }
                    Self::collect_block_ident_refs(&arm.body.statements, out);
                }
            }
            Expr::DoBlock(nodes) | Expr::UnsafeBlock(nodes, _) => {
                Self::collect_block_ident_refs(nodes, out);
            }
            Expr::Lambda { body, .. } => {
                Self::collect_expr_ident_refs(body, out);
            }
            Expr::Tuple(es) | Expr::Array(es) | Expr::VecLiteral(es) => {
                for e in es {
                    Self::collect_expr_ident_refs(e, out);
                }
            }
            Expr::ArrayRepeat { value, count } => {
                Self::collect_expr_ident_refs(value, out);
                Self::collect_expr_ident_refs(count, out);
            }
            Expr::Dict(pairs) => {
                for (k, v) in pairs {
                    Self::collect_expr_ident_refs(k, out);
                    Self::collect_expr_ident_refs(v, out);
                }
            }
            Expr::StructInit { fields, spread, .. } => {
                for (_, v) in fields {
                    Self::collect_expr_ident_refs(v, out);
                }
                if let Some(s) = spread {
                    Self::collect_expr_ident_refs(s, out);
                }
            }
            Expr::FString { parts, .. } => {
                for p in parts {
                    if let FStringPart::Expr(e) | FStringPart::DebugExpr(e) = p {
                        Self::collect_expr_ident_refs(e, out);
                    }
                }
            }
            Expr::Coalesce { expr: l, default: r }
            | Expr::UnwrapOr { expr: l, default: r }
            | Expr::UnwrapOrReturn { expr: l, default: r }
            | Expr::CastOr { expr: l, default: r, .. } => {
                Self::collect_expr_ident_refs(l, out);
                Self::collect_expr_ident_refs(r, out);
            }
            Expr::UnwrapElse { expr: l, fallback_fn } | Expr::CastElse { expr: l, fallback_fn, .. } => {
                Self::collect_expr_ident_refs(l, out);
                Self::collect_expr_ident_refs(fallback_fn, out);
            }
            _ => {}
        }
    }

    fn collect_block_ident_refs(nodes: &[simple_parser::ast::Node], out: &mut Vec<String>) {
        use simple_parser::ast::Node;
        for node in nodes {
            match node {
                Node::Expression(e) => Self::collect_expr_ident_refs(e, out),
                Node::Let(l) => {
                    if let Some(v) = &l.value {
                        Self::collect_expr_ident_refs(v, out);
                    }
                }
                Node::Const(c) => Self::collect_expr_ident_refs(&c.value, out),
                Node::Static(s) => Self::collect_expr_ident_refs(&s.value, out),
                Node::Assignment(a) => {
                    Self::collect_expr_ident_refs(&a.target, out);
                    Self::collect_expr_ident_refs(&a.value, out);
                }
                Node::Return(r) => {
                    if let Some(v) = &r.value {
                        Self::collect_expr_ident_refs(v, out);
                    }
                }
                Node::If(i) => {
                    Self::collect_expr_ident_refs(&i.condition, out);
                    Self::collect_block_ident_refs(&i.then_block.statements, out);
                    for (_, cond, blk) in &i.elif_branches {
                        Self::collect_expr_ident_refs(cond, out);
                        Self::collect_block_ident_refs(&blk.statements, out);
                    }
                    if let Some(eb) = &i.else_block {
                        Self::collect_block_ident_refs(&eb.statements, out);
                    }
                }
                Node::Match(m) => {
                    Self::collect_expr_ident_refs(&m.subject, out);
                    for arm in &m.arms {
                        if let Some(g) = &arm.guard {
                            Self::collect_expr_ident_refs(g, out);
                        }
                        Self::collect_block_ident_refs(&arm.body.statements, out);
                    }
                }
                Node::For(f) => {
                    Self::collect_expr_ident_refs(&f.iterable, out);
                    Self::collect_block_ident_refs(&f.body.statements, out);
                }
                Node::While(w) => {
                    Self::collect_expr_ident_refs(&w.condition, out);
                    Self::collect_block_ident_refs(&w.body.statements, out);
                }
                Node::Loop(l) => {
                    Self::collect_block_ident_refs(&l.body.statements, out);
                }
                _ => {}
            }
        }
    }

    /// `(owner, name)` of the free function a bare `name`, referenced from the
    /// function being lowered, binds to when ANOTHER module of the flattened
    /// unit declares it: the definition its import names (selective, alias,
    /// re-export facade, single glob source), else the unit's only definition
    /// (the flattened namespace binds a bare name with no import at all).
    /// `None` for the caller's own definition and for anything ambiguous.
    fn flatten_foreign_callable_definer(&self, name: &str) -> Option<(String, String)> {
        let current = self.current_function_owner.as_deref();
        let importer = current.unwrap_or("<entry>");
        if let Some((source_owner, source_name)) = self.local_fn_import_bindings.get(name) {
            if let Some(definer) = self.flatten_reexport_definer(importer, source_owner, source_name) {
                return Some(definer);
            }
        }
        if !self.local_fn_glob_sources.is_empty() {
            let mut local_public = self.flatten_local_non_private_glob_declarers(importer, name);
            if local_public.len() == 1 {
                return local_public.pop();
            }
        }
        if self.flatten_owner_defines(current, name) {
            return None;
        }
        if let Some((source_owner, source_name)) = self
            .flatten_owner_import_bindings
            .get(importer)
            .and_then(|bindings| bindings.get(name))
        {
            // An unresolved walk (hop budget, ambiguous facade) falls through to
            // the glob and only-definition rules: the name still binds.
            if let Some(definer) = self.flatten_reexport_definer(importer, source_owner, source_name) {
                return Some(definer);
            }
        }
        let mut declarers = self.flatten_glob_declarers(importer, name);
        match declarers.len() {
            0 => {}
            1 => return declarers.pop(),
            _ => return None,
        }
        let owners = self.flatten_fn_owners.get(name)?;
        let only = owners.first()?.clone()?;
        owners
            .iter()
            .all(|owner| owner.as_deref() == Some(only.as_str()))
            .then(|| (only, name.to_string()))
    }

    /// JIT run lane: a bare `name` lowered as a module-level callable (call,
    /// value, alias) is a use of it by the module being lowered. Record it
    /// when it reaches a private fn of another directory (the interpreter's
    /// call rule, `check_private_call_visibility`, with a lexical caller).
    /// jit_main_lane_skips_private_import_visibility_2026-11-13.
    pub(super) fn gate_private_fn_ref(&self, name: &str) {
        if !private_ref_gate_armed() {
            return;
        }
        if let Some((owner, source_name)) = self.flatten_foreign_callable_definer(name) {
            self.record_private_ref(&owner, &source_name);
        }
    }

    /// `ns.member` through a whole-module import (see `gate_private_fn_ref`).
    pub(super) fn gate_private_namespace_ref(&self, ns: &str, member: &str) {
        if !private_ref_gate_armed() {
            return;
        }
        let Some(source_owner) = self.flatten_namespace_owner(ns) else {
            return;
        };
        let importer = self.current_function_owner.as_deref().unwrap_or("<entry>");
        if let Some((owner, name)) = self.flatten_reexport_definer(importer, source_owner, member) {
            self.record_private_ref(&owner, &name);
        }
    }

    fn record_private_ref(&self, owner: &str, name: &str) {
        use crate::interpreter::interpreter_module::check_private_call_visibility;
        let caller: std::sync::Arc<str> = match (&self.current_function_owner, &self.current_file) {
            (Some(owner), _) => std::sync::Arc::from(owner.as_str()),
            (None, Some(entry)) => {
                std::sync::Arc::from(crate::interpreter::normalize_path_key(entry).to_string_lossy().as_ref())
            }
            (None, None) => return,
        };
        let owner: std::sync::Arc<str> = std::sync::Arc::from(owner);
        if let Err(error) = check_private_call_visibility(name, &owner, &caller) {
            let message = error.to_string();
            // Same name `lower_function` emits the function under: a method
            // keeps `Type.method`, a free function its flatten symbol.
            let function = self.current_function_name.as_ref().map(|name| {
                if name.contains('.') {
                    name.clone()
                } else {
                    self.flatten_emitted_symbol(self.current_function_owner.as_deref(), name)
                }
            });
            PRIVATE_REF_VIOLATIONS.with(|cell| {
                if let Some(found) = cell.borrow_mut().as_mut() {
                    if !found.iter().any(|v| v.function == function && v.message == message) {
                        found.push(PrivateRefViolation { function, message });
                    }
                }
            });
        }
    }

    /// Owner-exact symbol of free function `member` reached as `ns.member(...)`
    /// through a whole-module import, following re-export facades; `None` when
    /// `ns` is not such a namespace or its module does not provide `member`.
    /// See doc/08_tracking/bug/jit_module_namespace_member_access_unresolved_2026-11-13.md
    pub(super) fn resolve_flatten_namespace_callable(&self, ns: &str, member: &str) -> Option<String> {
        let source_owner = self.flatten_namespace_owner(ns)?;
        let importer = self.current_function_owner.as_deref().unwrap_or("<entry>");
        let (owner, name) = self.flatten_reexport_definer(importer, source_owner, member)?;
        Some(self.flatten_emitted_symbol(Some(&owner), &name))
    }

    /// Owner-exact symbol of module global `member` reached as `ns.member`
    /// through a whole-module import; `None` unless the namespace's module
    /// itself declares `member`.
    pub(super) fn resolve_flatten_namespace_global(&self, ns: &str, member: &str) -> Option<String> {
        use super::module_lowering::flattened_global_symbol;
        let source_owner = self.flatten_namespace_owner(ns)?;
        if !self
            .flatten_const_literals
            .contains_key(&(Some(source_owner.to_string()), member.to_string()))
        {
            return None;
        }
        Some(match self.flatten_global_owners.get(member) {
            Some(owners) => flattened_global_symbol(owners, Some(source_owner), member, self.extern_alias_global_collisions.contains(member)),
            None => member.to_string(),
        })
    }

    /// Resolve a struct/class/enum/bitfield named `ns.member` imported via a
    /// whole-module import (`use m as ns` / `use m`). Flattened unit only.
    pub(super) fn resolve_flatten_namespace_type(&self, ns: &str, member: &str) -> Option<(String, TypeId)> {
        let source_owner = self.flatten_namespace_owner(ns)?;
        if self.resolve_flatten_namespace_callable(ns, member).is_some()
            || self.resolve_flatten_namespace_global(ns, member).is_some()
        {
            return None;
        }
        let type_name = super::module_lowering::resolve_owned_struct(
            &self.flatten_struct_owners,
            &self.flatten_owner_import_bindings,
            &self.flatten_owner_glob_sources,
            Some(source_owner),
            member,
        )
        .unwrap_or_else(|| member.to_string());
        let ty_id = self.module.types.lookup(&type_name)?;
        match self.module.types.get(ty_id) {
            Some(
                crate::hir::HirType::Struct { .. }
                | crate::hir::HirType::Enum { .. }
                | crate::hir::HirType::Bitfield { .. },
            ) => Some((type_name, ty_id)),
            _ => None,
        }
    }

    /// Install the type-name scope of `current_function_owner` as the type
    /// registry overlay (same-named flattened structs/classes resolve to the
    /// owner's own or imported declaration), returning the previous overlay.
    /// No-op (empty overlay) for units without a struct-name collision.
    pub(super) fn enter_flatten_struct_scope(&mut self) -> super::module_lowering::FlattenStructScope {
        if self.flatten_struct_owners.is_empty() {
            return self.module.types.replace_scope_aliases(HashMap::new());
        }
        let owner = self.current_function_owner.clone();
        let scope = match self.flatten_struct_scopes.get(&owner) {
            Some(scope) => scope.clone(),
            None => {
                let scope = super::module_lowering::struct_scope_for(
                    &self.flatten_struct_owners,
                    &self.flatten_owner_import_bindings,
                    &self.flatten_owner_glob_sources,
                    owner.as_deref(),
                );
                self.flatten_struct_scopes.insert(owner, scope.clone());
                scope
            }
        };
        self.module.types.replace_scope_aliases(scope)
    }

    /// Type of module-global `name` as seen from the function being lowered:
    /// its owner-exact symbol's type when it is a colliding flattened global.
    pub(super) fn flatten_aware_global_type(&self, name: &str) -> Option<TypeId> {
        self.resolve_flatten_owned_global(name)
            .and_then(|symbol| self.globals.get(&symbol).copied())
            .or_else(|| self.globals.get(name).copied())
    }

    /// Resolve a function alias to its original function name
    pub fn resolve_function_alias(&self, name: &str) -> Option<&str> {
        let mut current = self.function_aliases.get(name)?.as_str();
        // Re-export facades can introduce multiple alias hops. Follow the
        // complete chain while bounding malformed cycles fail-closed.
        for _ in 0..=self.function_aliases.len() {
            match self.function_aliases.get(current) {
                Some(next) if next != current => current = next.as_str(),
                Some(_) => return None,
                None => return Some(current),
            }
        }
        None
    }

    pub(super) fn generic_identity_param_spec(
        f: &simple_parser::ast::FunctionDef,
    ) -> Option<GenericIdentityParamSpec> {
        let ret_param = match f.return_type.as_ref() {
            Some(Type::Simple(ret_param)) => ret_param,
            Some(ret @ Type::Generic { args, .. })
                if args.iter().any(|a| matches!(a, Type::Simple(n) if f.generic_params.contains(n))) =>
            {
                return Self::generic_wrapper_param_spec(f, ret);
            }
            _ => return Self::implicit_identity_param_spec(f),
        };
        let generic_param_pos = f.generic_params.iter().position(|g| g == ret_param)?;
        let (index, param) = f.params.iter().enumerate().find(|(_, p)| {
            matches!(&p.ty, Some(Type::Simple(n)) if n == ret_param)
        })?;
        let same_type_params = f
            .params
            .iter()
            .enumerate()
            .filter(|(i, p)| *i != index && matches!(&p.ty, Some(Type::Simple(n)) if n == ret_param))
            .map(|(i, p)| (i, p.name.clone()))
            .collect();
        Some(GenericIdentityParamSpec {
            index,
            name: param.name.clone(),
            generic_param_pos: Some(generic_param_pos),
            same_type_params,
            wrapper: false,
            ambiguous: false,
        })
    }

    /// `fn f<T>(x: W<T>, ..) -> W<T>` (e.g. `Result<T, text>` passed through):
    /// the first parameter declared with exactly the result type.
    fn generic_wrapper_param_spec(
        f: &simple_parser::ast::FunctionDef,
        ret: &Type,
    ) -> Option<GenericIdentityParamSpec> {
        // A type variable of the result that any other parameter also uses
        // (`fn f<T>(r: Result<T, text>, d: T)` can return `Ok(d)`) is not
        // fixed by the wrapped argument alone: no wrapper refinement.
        let ret_vars: Vec<&String> = f.generic_params.iter().filter(|g| type_mentions(ret, g)).collect();
        let others_use_var = f
            .params
            .iter()
            .any(|p| p.ty.as_ref() != Some(ret) && p.ty.as_ref().is_some_and(|t| ret_vars.iter().any(|g| type_mentions(t, g))));
        if others_use_var {
            return None;
        }
        let mut same = f
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| p.ty.as_ref() == Some(ret) && p.name != "self" && !p.variadic);
        let (index, param) = same.next()?;
        Some(GenericIdentityParamSpec {
            index,
            name: param.name.clone(),
            generic_param_pos: None,
            same_type_params: same.map(|(i, p)| (i, p.name.clone())).collect(),
            wrapper: true,
            ambiguous: false,
        })
    }

    pub(super) fn register_generic_identity_param(
        &mut self,
        key: &str,
        f: &simple_parser::ast::FunctionDef,
    ) {
        if let Some(spec) = Self::generic_identity_param_spec(f) {
            self.generic_identity_param.insert(key.to_string(), spec);
        }
        if f.return_type.is_none() {
            self.unannotated_return_fns.entry(key.to_string()).or_insert(None);
        }
    }

    /// The same for methods, under `Owner.method`. `self` is no argument. The
    /// type parameters of `Owner` count as the method's own.
    pub(super) fn register_generic_identity_methods(
        &mut self,
        owner: &str,
        owner_generic_params: &[String],
        methods: &[simple_parser::ast::FunctionDef],
    ) {
        let declared = match self.module.types.lookup(owner).and_then(|ty| self.module.types.get(ty)) {
            Some(crate::hir::HirType::Struct { generic_params, .. }) if owner_generic_params.is_empty() => generic_params.clone(),
            _ => owner_generic_params.to_vec(),
        };
        for method in methods.iter().filter(|m| m.return_type.is_some()) {
            if let Some(Type::Simple(ret)) = &method.return_type {
                if declared.contains(ret) && !method.generic_params.contains(ret) {
                    self.owner_param_returns.insert(format!("{owner}.{}", method.name), ret.clone());
                }
            }
            if method.generic_params.is_empty() && declared.is_empty() {
                continue;
            }
            let mut signature = method.clone();
            signature.generic_params.extend(declared.iter().cloned());
            signature.params.retain(|p| p.name != "self");
            let Some(spec) = Self::generic_identity_param_spec(&signature) else {
                continue;
            };
            // Two modules may each have an `Owner.method`. When their results
            // follow different parameters, the call stays erased.
            match self.generic_identity_param.entry(format!("{owner}.{}", method.name)) {
                std::collections::hash_map::Entry::Occupied(mut known) => {
                    let agree = known.get().index == spec.index
                        && known.get().wrapper == spec.wrapper
                        && known.get().same_type_params == spec.same_type_params;
                    if !agree {
                        known.get_mut().ambiguous = true;
                    }
                }
                std::collections::hash_map::Entry::Vacant(free) => {
                    free.insert(spec);
                }
            }
        }
    }

    pub(super) fn record_generic_identity_param_alias(&mut self, original: &str, alias: &str) {
        if let Some(spec) = self.generic_identity_param.get(original).cloned() {
            self.generic_identity_param.insert(alias.to_string(), spec);
        }
        if let Some(verdict) = self.unannotated_return_fns.get(original).copied() {
            self.unannotated_return_fns.insert(alias.to_string(), verdict);
        }
    }

    /// Find non-deprecated alternatives for a deprecated type
    pub fn find_non_deprecated_type_alternative(&self, name: &str) -> Option<String> {
        // Get the original type (if this is an alias)
        let original = self.type_aliases.get(name).map(|s| s.as_str()).unwrap_or(name);

        // Find all aliases of the original
        if let Some(aliases) = self.type_aliases_reverse.get(original) {
            for alias in aliases {
                // Return first non-deprecated alias
                if !self.deprecated_items.contains_key(alias) {
                    return Some(alias.clone());
                }
            }
        }

        // If original itself is not deprecated, suggest it
        if !self.deprecated_items.contains_key(original) {
            return Some(original.to_string());
        }

        None
    }

    /// Find non-deprecated alternatives for a deprecated function
    pub fn find_non_deprecated_function_alternative(&self, name: &str) -> Option<String> {
        // Get the original function (if this is an alias)
        let original = self.function_aliases.get(name).map(|s| s.as_str()).unwrap_or(name);

        // Find all aliases of the original
        if let Some(aliases) = self.function_aliases_reverse.get(original) {
            for alias in aliases {
                // Return first non-deprecated alias
                if !self.deprecated_items.contains_key(alias) {
                    return Some(alias.clone());
                }
            }
        }

        // If original itself is not deprecated, suggest it
        if !self.deprecated_items.contains_key(original) {
            return Some(original.to_string());
        }

        None
    }

    pub(crate) fn impl_target_type_name(target: &Type) -> Option<String> {
        match target {
            Type::Simple(name) | Type::Generic { name, .. } => Some(name.clone()),
            Type::Array { size: None, .. } => Some("array".to_string()),
            _ => None,
        }
    }

    pub(super) fn extract_generic_bounds(where_clause: &[simple_parser::ast::WhereBound]) -> Vec<super::super::types::HirGenericBound> {
        where_clause
            .iter()
            .filter_map(|bound| {
                let bounds: Vec<super::super::types::HirTraitBound> = bound
                    .bounds
                    .iter()
                    .filter_map(|ty| match ty {
                        Type::Simple(name) => Some(super::super::types::HirTraitBound {
                            trait_name: name.clone(),
                            type_args: Vec::new(),
                        }),
                        Type::Generic { name, args } => Some(super::super::types::HirTraitBound {
                            trait_name: name.clone(),
                            type_args: args.iter().map(|a| format!("{a:?}")).collect(),
                        }),
                        _ => None,
                    })
                    .collect();
                if bounds.is_empty() {
                    None
                } else {
                    Some(super::super::types::HirGenericBound {
                        type_param: bound.type_param.clone(),
                        bounds,
                    })
                }
            })
            .collect()
    }

    pub(super) fn resolve_builtin_impl_target_type(
        &mut self,
        target: &Type,
        type_name: &str,
    ) -> Option<TypeId> {
        if let Some(id) = self.module.types.lookup(type_name) {
            return Some(id);
        }
        match target {
            Type::Simple(name) if matches!(name.as_str(), "Option" | "Result" | "list" | "tuple") => {
                self.resolve_type(target).ok()
            }
            Type::Generic { name, .. } if matches!(name.as_str(), "Option" | "Result") => {
                self.resolve_type(target).ok()
            }
            Type::Array { .. } | Type::Optional(_) => self.resolve_type(target).ok(),
            _ => None,
        }
    }

    pub(super) fn enter_impl_signature_scope(
        &mut self,
        impl_block: &simple_parser::ast::ImplBlock,
        type_name: &str,
    ) -> (Option<TypeId>, Vec<String>, HashMap<String, Type>, Option<(String, TypeId)>) {
        let impl_generics = self.collect_impl_generic_params(impl_block, type_name);
        let assoc_types = impl_block
            .associated_types
            .iter()
            .map(|a| (a.name.clone(), a.ty.clone()))
            .collect();
        let prev_class = self.current_class_type;
        let prev_generics = std::mem::replace(&mut self.active_impl_generic_params, impl_generics);
        let prev_assoc = std::mem::replace(&mut self.active_self_assoc_types, assoc_types);
        let resolved_target = self.resolve_builtin_impl_target_type(&impl_block.target_type, type_name);
        if let Some(id) = resolved_target {
            self.current_class_type = Some(id);
        }
        let prev_impl_target = std::mem::replace(
            &mut self.active_impl_target,
            resolved_target.map(|id| (type_name.to_string(), id)),
        );
        (prev_class, prev_generics, prev_assoc, prev_impl_target)
    }

    pub(super) fn restore_impl_signature_scope(
        &mut self,
        saved: (Option<TypeId>, Vec<String>, HashMap<String, Type>, Option<(String, TypeId)>),
    ) {
        self.current_class_type = saved.0;
        self.active_impl_generic_params = saved.1;
        self.active_self_assoc_types = saved.2;
        self.active_impl_target = saved.3;
    }
}

impl Default for Lowerer {
    fn default() -> Self {
        Self::new()
    }
}

/// Outcome of resolving a bare callable name inside a flattened unit; see
/// `Lowerer::flatten_owned_callable`.
pub(super) enum FlattenCallable {
    /// Not a cross-module collision (or not a flattened unit): bare lookup.
    NotCollision,
    /// The owner-exact symbol the reference must bind to.
    Resolved(String),
    /// Several modules define the name and nothing selects one; the owners.
    Ambiguous(Vec<String>),
}

/// Whether `ty` names the type variable `var` anywhere; an unrecognised type
/// form counts as a use (refuses the refinement rather than guessing).
fn type_mentions(ty: &Type, var: &str) -> bool {
    match ty {
        Type::Simple(name) => name == var,
        Type::Generic { name, args } => name == var || args.iter().any(|a| type_mentions(a, var)),
        Type::Capability { inner, .. } | Type::Pointer { inner, .. } => type_mentions(inner, var),
        Type::Tuple(items) | Type::Union(items) => items.iter().any(|t| type_mentions(t, var)),
        Type::Array { element, .. } => type_mentions(element, var),
        Type::Function { params, ret } => {
            params.iter().any(|t| type_mentions(t, var)) || ret.as_deref().is_some_and(|r| type_mentions(r, var))
        }
        Type::DynTrait(_) => false,
        _ => true,
    }
}
