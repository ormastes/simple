//! Helper functions for module evaluation.
//!
//! This module contains helper functions used during module evaluation,
//! including type registration, import processing, and export handling.

use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;

use tracing::{trace, warn};

use simple_parser::ast::{Attribute, ClassDef, Expr, FunctionDef, ImportTarget, Node, Pattern, Type, Visibility};

use crate::error::CompileError;
use crate::value::{Env, ExportTable, LayeredEnv, ModuleTable, TableView, Value};
use crate::interpreter::{
    tag_function_module_owner, FUNCTION_MODULE_OWNER, FUNCTION_OVERLOADS, MODULE_GLOBAL_BINDINGS_BY_OWNER,
    MODULE_GLOBALS_BY_OWNER, MODULE_GLOBALS_INITIAL_BY_OWNER, TRAIT_IMPLS, TRAITS,
};

use crate::interpreter::interpreter_module::export_handler::load_export_source;
use crate::interpreter::module_cache::{
    filter_functions_from_value, module_dict_contains, module_exports_owner, module_owner_key, module_table_for,
};

type Enums = HashMap<String, Arc<simple_parser::ast::EnumDef>>;
type ImplMethods = HashMap<String, Vec<Arc<simple_parser::ast::FunctionDef>>>;

fn record_function_owner(function: &Arc<FunctionDef>, owner: Option<&Arc<str>>) {
    if let Some(owner) = owner {
        FUNCTION_MODULE_OWNER.with(|cell| {
            cell.borrow_mut()
                .insert(Arc::as_ptr(function) as usize, Arc::clone(owner));
        });
    }
}

/// Track a type's mangled static (`Type__m`) in `FUNCTION_OVERLOADS` so every
/// overload stays a scoring candidate (the export table keeps only the last).
fn track_static_overload(mangled: &str, method: &Arc<FunctionDef>) {
    FUNCTION_OVERLOADS.with(|cell| {
        crate::interpreter::record_overload_in_map(&mut cell.borrow_mut(), mangled, method);
    });
}

/// Stamps the declaring module on a type, as the flattening loader does: a type
/// without methods has no other carrier, and its field defaults need it.
fn tag_type_owner_attr(attributes: &mut Vec<Attribute>, span: simple_parser::Span, owner_attr: Option<&str>) {
    let Some(name) = owner_attr else {
        return;
    };
    if !attributes
        .iter()
        .any(|attr| attr.name.starts_with(crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX))
    {
        attributes.push(Attribute {
            span,
            name: name.to_string(),
            value: None,
            args: None,
            named_args: None,
        });
    }
}

fn tag_methods_owner_attr(methods: &mut [FunctionDef], owner_attr: Option<&str>) {
    let Some(attr_name) = owner_attr else {
        return;
    };
    for method in methods {
        if !method
            .attributes
            .iter()
            .any(|attr| attr.name.starts_with(crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX))
        {
            method.attributes.push(Attribute {
                span: method.span,
                name: attr_name.to_string(),
                value: None,
                args: None,
                named_args: None,
            });
        }
    }
}

fn tag_methods_owner(methods: &mut [FunctionDef], owner: Option<&Arc<str>>) {
    if let Some(owner) = owner {
        for method in methods {
            tag_function_module_owner(method, owner);
        }
    }
}

fn module_owner(module_path: Option<&Path>) -> Option<Arc<str>> {
    module_path.map(module_owner_key)
}

struct ModuleExecOwnerGuard(Option<std::sync::Arc<str>>);

impl Drop for ModuleExecOwnerGuard {
    fn drop(&mut self) {
        let prev = self.0.take();
        crate::interpreter::CURRENT_EXEC_MODULE.with(|cell| *cell.borrow_mut() = prev);
    }
}

fn enter_module_exec_owner(module_path: Option<&Path>) -> Option<ModuleExecOwnerGuard> {
    let owner = module_owner(module_path)?;
    let prev = crate::interpreter::CURRENT_EXEC_MODULE.with(|cell| cell.borrow_mut().replace(owner));
    Some(ModuleExecOwnerGuard(prev))
}

fn record_owned_global(module_path: Option<&Path>, name: &str, value: &Value) {
    MODULE_GLOBALS.with(|cell| {
        cell.borrow_mut().insert(name.to_owned(), value.clone());
    });
    let Some(owner) = module_owner(module_path) else {
        return;
    };
    crate::interpreter::set_owned_global(&owner, name, value.clone(), true);
    MODULE_GLOBALS_INITIAL_BY_OWNER.with(|cell| {
        cell.borrow_mut()
            .entry(owner)
            .or_default()
            .insert(name.to_owned(), value.clone());
    });
}

/// The live globals of a module that the loader put into the entry unit
/// (`FLATTENED_OWNERS`): that unit runs its initializers. Building the
/// export table of the module must not run them again. Their side effects
/// happened twice and the importer got objects of its own
/// (seed_interpreter_imported_val_evaluated_twice_2026-12-23).
struct InitializedGlobals(Option<Arc<HashMap<String, Value>>>);

impl InitializedGlobals {
    fn of(module_path: Option<&Path>) -> Self {
        Self(
            module_owner(module_path)
                .filter(|owner| crate::interpreter::is_flattened_owner(owner))
                .and_then(|owner| MODULE_GLOBALS_BY_OWNER.with(|cell| cell.borrow().get(&owner).cloned())),
        )
    }

    /// A lambda is made again: it captures the names of its own module.
    fn get(&self, name: &str, init: Option<&Expr>) -> Option<Value> {
        if matches!(init, Some(Expr::Lambda { .. })) {
            return None;
        }
        self.0.as_ref()?.get(name).cloned()
    }
}

fn imported_binding(source_owner: &Arc<str>, source_name: &str) -> (Arc<str>, String) {
    crate::interpreter::owner_bindings(source_owner)
        .and_then(|bindings| bindings.get(source_name).map(std::borrow::Cow::into_owned))
        .unwrap_or_else(|| (Arc::clone(source_owner), source_name.to_owned()))
}

/// The binding-table key of the module whose `use` statement is being
/// processed. An entry script evaluated without flattening has no module
/// path; its root imports record under the same `<entry>` owner the
/// flattened lane's markers and root function declarations use, so
/// `import_bound_candidate`'s `<entry>` fallback finds them. Recording
/// nothing (the old behavior) left entry-level selective imports to the
/// first-registered tie-break, which is registration-order dependent.
fn importing_owner(module_path: Option<&Path>) -> Option<Arc<str>> {
    Some(module_owner(module_path).unwrap_or_else(|| Arc::from("<entry>")))
}

fn record_import_binding(
    module_path: Option<&Path>,
    local_name: &str,
    source_owner: Option<&Arc<str>>,
    source_name: &str,
) {
    let (Some(importer), Some(source_owner)) = (importing_owner(module_path), source_owner) else {
        return;
    };
    let binding = imported_binding(source_owner, source_name);
    // `ModuleBindings::insert` is a no-op for an identical binding — the
    // common case for the lazy re-imports the lint/parse hot path performs
    // per declaration — so the shared table is not copied for it.
    crate::interpreter::record_owner_binding(Arc::clone(&importer), local_name.to_owned(), binding);
    crate::interpreter::record_owner_explicit_source(
        importer,
        local_name.to_owned(),
        (Arc::clone(source_owner), source_name.to_owned()),
    );
}

/// Re-export counterpart of [`record_import_binding`]: when the source module
/// declares `source_name` itself, bind to THAT declaration instead of whatever
/// the source's own binding table resolves the name to (a glob-imported twin).
fn record_reexport_binding(
    module_path: Option<&Path>,
    local_name: &str,
    source_owner: Option<&Arc<str>>,
    source_name: &str,
    functions: &HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
) {
    if let (Some(importer), Some(owner)) = (module_owner(module_path), source_owner) {
        if crate::interpreter::interpreter_call::function_declared_by(owner, source_name, functions) {
            crate::interpreter::record_owner_binding(
                importer,
                local_name.to_owned(),
                (Arc::clone(owner), source_name.to_owned()),
            );
            return;
        }
    }
    record_import_binding(module_path, local_name, source_owner, source_name);
}

/// Whole-surface counterpart of [`record_import_binding`]: bind every key of
/// `names` as `record_import_binding(module_path, key, source_owner, key)`
/// would, by one reference instead of one entry per key.
fn record_import_layer(module_path: Option<&Path>, source_owner: Option<&Arc<str>>, names: &Arc<ModuleTable>) {
    let (Some(importer), Some(source_owner)) = (importing_owner(module_path), source_owner) else {
        return;
    };
    crate::interpreter::record_owner_binding_layer(importer, Arc::clone(source_owner), Arc::clone(names));
}

fn has_driver_manifest_attr(attrs: &[Attribute]) -> bool {
    attrs
        .iter()
        .any(|attr| attr.name == "driver" || attr.name == "native_lib")
}

fn method_with_impl_driver_attrs(method: &FunctionDef, impl_attrs: &[Attribute]) -> FunctionDef {
    if !has_driver_manifest_attr(impl_attrs) || has_driver_manifest_attr(&method.attributes) {
        return method.clone();
    }
    let mut method = method.clone();
    let mut attrs = impl_attrs.to_vec();
    attrs.extend(method.attributes);
    method.attributes = attrs;
    method
}

use crate::interpreter::evaluate_expr;
use crate::interpreter::MODULE_GLOBALS;
use crate::interpreter::GLOBAL_IMPL_METHODS;
use crate::interpreter::module_cache::MODULE_CLASSES_CACHE;
use crate::interpreter::core_types::get_pattern_name;

/// Add builtin types to the module environment
pub(super) fn add_builtin_types(env: &mut Env) {
    let builtin_types = [
        "Dict", "List", "Set", "Array", "Tuple", "Option", "Result", "Some", "Ok", "Err",
    ];

    for type_name in &builtin_types {
        env.insert(
            type_name.to_string(),
            Value::Constructor {
                class_name: type_name.to_string(),
            },
        );
    }

    // None is a special case - it's an enum variant, not a constructor
    env.insert(
        "None".to_string(),
        Value::Enum {
            enum_name: "Option".to_string(),
            variant: "None".to_string(),
            payload: None,
        },
    );
}

/// Identity of a class `name` declared by a lazily evaluated module: its bare
/// name, unless another module already declared a class of that name -- then
/// the owner-exact symbol the flattened lanes use (owner decision 2026-11-27:
/// a class is identified by its owner module). The module's own table keeps
/// the bare key, so its code still names the class `name`; instances, exports
/// and the global tables carry the identity.
fn lazy_class_identity(name: &str, module_ident: Option<&Arc<str>>) -> String {
    match module_ident {
        Some(owner) if crate::interpreter::class_name_owned_elsewhere(name, owner) => {
            crate::interpreter::note_renamed_class();
            crate::interpreter::flatten_owner_mangled_name(owner, name)
        }
        _ => name.to_string(),
    }
}

/// Prefix the statics of a class (or struct) `name` with identity `identity`
/// register under: the identity, except that a class keeping its bare name
/// after another module's enum of that name took the bare `name__m` keys its
/// statics by its owner identity. The class itself is not renamed (the enum
/// and class censuses stay independent); only the static keys separate.
fn class_static_key(identity: &str, name: &str, module_ident: Option<&Arc<str>>) -> String {
    match module_ident {
        Some(owner) if identity == name && crate::interpreter::enum_name_owned_elsewhere(name, owner) => {
            crate::interpreter::flatten_owner_mangled_name(owner, name)
        }
        _ => identity.to_string(),
    }
}

/// `<static_key>__<method>`; when the key is not the type's identity, the bare
/// `<name>__<method>` is recorded as shared so a caller resolves it through
/// the `name` it sees (`SHARED_ENUM_STATICS`).
fn static_mangled_name(static_key: &str, identity: &str, name: &str, method: &str) -> String {
    if static_key != identity {
        crate::interpreter::note_shared_enum_static(format!("{name}__{method}"));
    }
    format!("{static_key}__{method}")
}

/// First pass: register functions and types
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(super) fn register_definitions(
    items: &[Node],
    module_path: Option<&Path>,
    local_functions: &mut HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
    global_functions: &mut HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
    local_classes: &mut HashMap<String, Arc<ClassDef>>,
    global_classes: &mut HashMap<String, Arc<ClassDef>>,
    local_enums: &mut Enums,
    global_enums: &mut Enums,
    exports: &mut ExportTable,
    env: &mut Env,
) {
    // Module identity for this batch of registrations, recorded in
    // FUNCTION_MODULE_OWNER so unqualified-call tie-breaking (see
    // `select_overload` in interpreter_call/mod.rs) can prefer the candidate
    // that belongs to the calling function's own module. `None` when the
    // module path is unavailable — those functions simply get no owner entry
    // and fall back to the pre-existing first-registered tie-break.
    let module_ident = module_owner(module_path);
    let owner_attr_name = module_ident
        .as_ref()
        .map(|owner| format!("{}{owner}", crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX));
    if crate::interpreter::is_coverage_enabled() {
        crate::interpreter::register_module_sites(items, module_ident.as_deref());
    }

    // Owner identity each enum of this module keys its statics by
    // (`enum_static_key`); the enum itself stays registered by bare name.
    // Every enum of the module is recorded before any item registers, and
    // enums register first, so an `impl Opt:` written above `enum Opt` keys
    // its statics like the enum's own and enriches the enum's definition.
    let is_enum = |item: &&Node| matches!(item, Node::Enum(_));
    let mut enum_identities: HashMap<String, String> = HashMap::new();
    let mut has_enums = false;
    for item in items {
        if let Node::Enum(e) = item {
            has_enums = true;
            if let Some(owner) = module_ident.as_ref() {
                crate::interpreter::note_enum_owner(&e.name, owner);
                enum_identities.insert(e.name.clone(), crate::interpreter::enum_static_key(&e.name, owner));
            }
        }
    }

    let ordered_items: Box<dyn Iterator<Item = &Node>> = if has_enums {
        Box::new(items.iter().filter(is_enum).chain(items.iter().filter(|item| !is_enum(item))))
    } else {
        Box::new(items.iter())
    };

    for item in ordered_items {
        match item {
            Node::Function(f) => {
                if (f.is_abstract || f.body.statements.is_empty()) && local_functions.contains_key(&f.name) {
                    continue;
                }
                let arc_f = Arc::new(f.clone());
                record_function_owner(&arc_f, module_ident.as_ref());
                local_functions.insert(f.name.clone(), Arc::clone(&arc_f));
                FUNCTION_OVERLOADS.with(|cell| {
                    crate::interpreter::record_overload_in_map(&mut cell.borrow_mut(), &f.name, &arc_f);
                });
                // Don't add "main" from imported modules to global functions
                // to prevent auto-execution when the main script finishes
                if f.name != "main" {
                    crate::interpreter::insert_global_fn(global_functions, f.name.clone(), arc_f);
                }
            }
            Node::Class(c) => {
                let mut class = c.clone();
                tag_methods_owner_attr(&mut class.methods, owner_attr_name.as_deref());
                tag_type_owner_attr(&mut class.attributes, c.span, owner_attr_name.as_deref());
                let identity = lazy_class_identity(&c.name, module_ident.as_ref());
                class.name = identity.clone();
                let arc_c = Arc::new(class);
                local_classes.insert(c.name.clone(), Arc::clone(&arc_c));
                global_classes.insert(identity.clone(), Arc::clone(&arc_c));
                exports.insert(
                    c.name.clone(),
                    Value::Constructor {
                        class_name: identity.clone(),
                    },
                );
                // Register static methods as mangled free functions (ClassName__method)
                let static_key = class_static_key(&identity, &c.name, module_ident.as_ref());
                for method in &arc_c.methods {
                    let is_static = method.is_static || !method.params.iter().any(|p| p.name == "self");
                    if is_static {
                        let mangled = static_mangled_name(&static_key, &identity, &c.name, &method.name);
                        let arc_method = Arc::new(method.clone());
                        record_function_owner(&arc_method, module_ident.as_ref());
                        local_functions.insert(mangled.clone(), Arc::clone(&arc_method));
                        crate::interpreter::insert_global_fn(global_functions, mangled.clone(), Arc::clone(&arc_method));
                        track_static_overload(&mangled, &arc_method);
                        exports.insert(
                            mangled.clone(),
                            Value::Function {
                                name: mangled,
                                def: arc_method,
                                captured_env: Env::shared_empty(),
                            },
                        );
                    }
                }
            }
            Node::Struct(s) => {
                // Treat structs like classes for export purposes
                // Include struct methods so they're available for method calls
                let mut class_def = crate::interpreter::core_types::struct_def_to_class_def(s);
                tag_methods_owner_attr(&mut class_def.methods, owner_attr_name.as_deref());
                tag_type_owner_attr(&mut class_def.attributes, s.span, owner_attr_name.as_deref());
                let identity = lazy_class_identity(&s.name, module_ident.as_ref());
                class_def.name = identity.clone();
                let arc_class_def = Arc::new(class_def);
                local_classes.insert(s.name.clone(), Arc::clone(&arc_class_def));
                global_classes.insert(identity.clone(), Arc::clone(&arc_class_def));
                exports.insert(
                    s.name.clone(),
                    Value::Constructor {
                        class_name: identity.clone(),
                    },
                );
                // Register static methods as mangled free functions (StructName__method)
                let static_key = class_static_key(&identity, &s.name, module_ident.as_ref());
                for method in &arc_class_def.methods {
                    let is_static = method.is_static || !method.params.iter().any(|p| p.name == "self");
                    if is_static {
                        let mangled = static_mangled_name(&static_key, &identity, &s.name, &method.name);
                        let arc_method = Arc::new(method.clone());
                        record_function_owner(&arc_method, module_ident.as_ref());
                        local_functions.insert(mangled.clone(), Arc::clone(&arc_method));
                        crate::interpreter::insert_global_fn(global_functions, mangled.clone(), Arc::clone(&arc_method));
                        track_static_overload(&mangled, &arc_method);
                        exports.insert(
                            mangled.clone(),
                            Value::Function {
                                name: mangled,
                                def: arc_method,
                                captured_env: Env::shared_empty(),
                            },
                        );
                    }
                }
            }
            // `unit Name: T [as sfx]` is a constructible `Name { value: T }` record
            // (same registration as the entry path, interpreter_eval.rs `Node::Unit`).
            // Without this arm a lazily loaded module never exported its unit
            // constructor, so `Name(value: x)` in a transitively imported module
            // failed "function `Name` not found" unless the entry flattened it
            // (brace import). Bug: seed_dotted_use_transitive_unit_ctor_capacity_not_found_2026-11-28.
            Node::Unit(u) => {
                crate::interpreter_unit::register_standalone_unit_locals(u);
                if let Some(mut class) = crate::interpreter_unit::unit_constructor_class(u) {
                    // Same owner identity as the Class/Struct arms: a same-named
                    // class/struct of another module must not be overwritten in
                    // the flat table or treated as an auto-unwrapping record unit.
                    let identity = lazy_class_identity(&u.name, module_ident.as_ref());
                    class.name = identity.clone();
                    crate::interpreter_unit::register_record_unit_class(&identity);
                    let arc_class = Arc::new(class);
                    local_classes.insert(u.name.clone(), Arc::clone(&arc_class));
                    global_classes.insert(identity.clone(), arc_class);
                    let ctor = Value::Constructor { class_name: identity };
                    exports.insert(u.name.clone(), ctor.clone());
                    env.insert(u.name.clone(), ctor);
                } else {
                    env.insert(u.name.clone(), Value::Nil);
                }
            }
            Node::Impl(impl_block) => {
                // Add impl block methods to the corresponding class/struct/enum
                let type_name = crate::hir::lower::Lowerer::impl_target_type_name(&impl_block.target_type);
                if let Some(type_name) = type_name {
                    let tagged_method = |m: &FunctionDef| -> FunctionDef {
                        let mut method = method_with_impl_driver_attrs(m, &impl_block.attributes);
                        if let Some(owner) = module_ident.as_ref() {
                            tag_function_module_owner(&mut method, owner);
                        }
                        method
                    };
                    // A class this module declares under an owner-exact identity
                    // (`lazy_class_identity`) is keyed by that identity in the
                    // global tables.
                    let global_type_name = local_classes
                        .get(&type_name)
                        .map(|class_def| class_def.name.clone())
                        .unwrap_or_else(|| type_name.clone());
                    // Statics of an enum this module declares use its owner identity.
                    let static_owner_name = enum_identities.get(&type_name).unwrap_or(&global_type_name).clone();
                    let mut methods_to_register: Vec<FunctionDef> =
                        impl_block.methods.iter().map(tagged_method).collect();
                    if let Some(ref trait_name) = impl_block.trait_name {
                        let trait_def_opt = TRAITS.with(|cell| cell.borrow().get(trait_name).cloned());
                        if let Some(trait_def) = trait_def_opt {
                            let existing_names: std::collections::HashSet<&str> =
                                impl_block.methods.iter().map(|m| m.name.as_str()).collect();
                            for dm in &trait_def.methods {
                                if !dm.is_abstract && !existing_names.contains(dm.name.as_str()) {
                                    methods_to_register.push(tagged_method(dm));
                                }
                            }
                        }
                        let trait_arcs: Vec<Arc<FunctionDef>> =
                            methods_to_register.iter().cloned().map(Arc::new).collect();
                        TRAIT_IMPLS.with(|cell| {
                            cell.borrow_mut()
                                .insert((trait_name.clone(), global_type_name.clone()), trait_arcs);
                        });
                    }
                    // Handle classes: avoid double-cloning ClassDef when local_classes and
                    // global_classes share the same Arc.
                    let prior_global_class = global_classes.get(&global_type_name).cloned();
                    let same_class_arc = match (local_classes.get(&type_name), prior_global_class.as_ref()) {
                        (Some(lc), Some(gc)) => Arc::ptr_eq(lc, gc),
                        _ => false,
                    };
                    if same_class_arc {
                        if let Some(class_def) = local_classes.get_mut(&type_name) {
                            Arc::make_mut(class_def)
                                .methods
                                .extend(methods_to_register.iter().cloned());
                            if let Some(gc) = global_classes.get_mut(&global_type_name) {
                                *gc = Arc::clone(class_def);
                            }
                        }
                    } else {
                        if let Some(class_def) = local_classes.get_mut(&type_name) {
                            Arc::make_mut(class_def)
                                .methods
                                .extend(methods_to_register.iter().cloned());
                        }
                        if let Some(class_def) = global_classes.get_mut(&global_type_name) {
                            Arc::make_mut(class_def)
                                .methods
                                .extend(methods_to_register.iter().cloned());
                        }
                    }
                    // Handle enums - add impl methods to enum definition
                    let same_enum_arc = match (local_enums.get(&type_name), global_enums.get(&type_name)) {
                        (Some(le), Some(ge)) => Arc::ptr_eq(le, ge),
                        _ => false,
                    };
                    if same_enum_arc {
                        if let Some(enum_def) = local_enums.get_mut(&type_name) {
                            Arc::make_mut(enum_def)
                                .methods
                                .extend(methods_to_register.iter().cloned());
                            if let Some(ge) = global_enums.get_mut(&type_name) {
                                *ge = Arc::clone(enum_def);
                            }
                        }
                    } else {
                        if let Some(enum_def) = local_enums.get_mut(&type_name) {
                            Arc::make_mut(enum_def)
                                .methods
                                .extend(methods_to_register.iter().cloned());
                        }
                        if let Some(enum_def) = global_enums.get_mut(&type_name) {
                            Arc::make_mut(enum_def)
                                .methods
                                .extend(methods_to_register.iter().cloned());
                        }
                    }
                    // Register static methods from impl blocks as mangled free functions
                    for method in &methods_to_register {
                        let is_static = method.is_static || !method.params.iter().any(|p| p.name == "self");
                        if is_static {
                            let mangled = format!("{}__{}", static_owner_name, method.name);
                            if static_owner_name != global_type_name && enum_identities.contains_key(&type_name) {
                                crate::interpreter::note_shared_enum_static(format!("{type_name}__{}", method.name));
                            }
                            let arc_method = Arc::new(method.clone());
                            record_function_owner(&arc_method, module_ident.as_ref());
                            local_functions.insert(mangled.clone(), Arc::clone(&arc_method));
                            crate::interpreter::insert_global_fn(global_functions, mangled.clone(), Arc::clone(&arc_method));
                            track_static_overload(&mangled, &arc_method);
                            exports.insert(
                                mangled.clone(),
                                Value::Function {
                                    name: mangled,
                                    def: arc_method,
                                    captured_env: Env::shared_empty(),
                                },
                            );
                        }
                    }
                    // Populate GLOBAL_IMPL_METHODS for cross-module fallback
                    // (mirrors GLOBAL_ENUMS pattern for enum definitions)
                    GLOBAL_IMPL_METHODS.with(|cell| {
                        let mut global_impls = cell.borrow_mut();
                        let methods = global_impls.entry(global_type_name.clone()).or_default();
                        methods.extend(methods_to_register.into_iter().map(Arc::new));
                    });
                    // Point the owner-keyed slots that held the PRE-enrichment
                    // allocation at the enriched one (an extension `impl` of a
                    // class another module declares). Keyed by allocation, not
                    // by bare name: module A's cached `Config` must survive
                    // module B's `impl Config:`.
                    if let (Some(prior), Some(enriched)) = (prior_global_class.as_ref(), global_classes.get(&global_type_name)) {
                        crate::interpreter::refresh_cached_class(prior, enriched);
                    }
                }
            }
            Node::Enum(e) => {
                let mut enum_def = e.clone();
                tag_methods_owner_attr(&mut enum_def.methods, owner_attr_name.as_deref());
                let arc_e = Arc::new(enum_def);
                local_enums.insert(e.name.clone(), Arc::clone(&arc_e));
                warn_on_ambiguous_bare_enum_name(global_enums.get(&e.name), &arc_e);
                global_enums.insert(e.name.clone(), Arc::clone(&arc_e));
                // Statics key by an owner identity (as a class's do), from the enum census: a second module
                // declaring an enum of this name must not pool its statics under
                // the first one's `Name__m`. The identity also names the enum in
                // the flat tables so scoring finds its type parameters.
                let identity = enum_identities.get(&e.name).cloned().unwrap_or_else(|| e.name.clone());
                if identity != e.name {
                    local_enums.insert(identity.clone(), Arc::clone(&arc_e));
                    global_enums.insert(identity.clone(), Arc::clone(&arc_e));
                }
                // Export enum as EnumType so EnumName.VariantName syntax works
                let enum_type = Value::EnumType {
                    enum_name: e.name.clone(),
                };
                exports.insert(e.name.clone(), enum_type.clone());
                // CRITICAL FIX: Also add to env so it's available in closures
                env.insert(e.name.clone(), enum_type);
                // Register enum static methods as mangled free functions
                for method in &arc_e.methods {
                    let is_static = method.is_static || !method.params.iter().any(|p| p.name == "self");
                    if is_static {
                        let mangled = format!("{}__{}", identity, method.name);
                        if identity != e.name {
                            crate::interpreter::note_shared_enum_static(format!("{}__{}", e.name, method.name));
                        }
                        let arc_method = Arc::new(method.clone());
                        record_function_owner(&arc_method, module_ident.as_ref());
                        local_functions.insert(mangled.clone(), Arc::clone(&arc_method));
                        crate::interpreter::insert_global_fn(global_functions, mangled.clone(), Arc::clone(&arc_method));
                        track_static_overload(&mangled, &arc_method);
                        exports.insert(
                            mangled.clone(),
                            Value::Function {
                                name: mangled,
                                def: arc_method,
                                captured_env: Env::shared_empty(),
                            },
                        );
                    }
                }
                // Register enum variant constructors as EnumName__VariantName
                for variant in &e.variants {
                    let mangled = format!("{}__{}", e.name, variant.name);
                    // Export variant as an enum value (unit variant) or constructor
                    let variant_value =
                        if variant.fields.is_none() || variant.fields.as_ref().is_none_or(|f| f.is_empty()) {
                            // Unit variant - export as enum value
                            Value::Enum {
                                enum_name: e.name.clone(),
                                variant: variant.name.clone(),
                                payload: None,
                            }
                        } else {
                            // Variant with fields - export as constructor
                            Value::Constructor {
                                class_name: mangled.clone(),
                            }
                        };
                    exports.insert(mangled.clone(), variant_value.clone());
                    env.insert(mangled, variant_value);
                }
            }
            Node::Macro(m) => {
                // Register macro in exports with special prefix
                exports.insert(format!("macro:{}", m.name), Value::text(format!("macro:{}", m.name)));
                // Also register in the thread-local USER_MACROS
                crate::interpreter::USER_MACROS.with(|cell| cell.borrow_mut().insert(m.name.clone(), m.clone()));
            }
            Node::Extern(ext) => {
                // Register extern function declarations in the global EXTERN_FUNCTIONS
                crate::interpreter::register_extern_decl(ext, module_ident.as_deref());
                crate::interpreter::EXTERN_FUNCTIONS.with(|cell| {
                    let mut externs = cell.borrow_mut();
                    externs.insert(ext.name.clone());
                    if crate::is_debug_mode() && std::env::var("SIMPLE_DEBUG_EXTERN_REGISTRATION").is_ok() {
                        eprintln!(
                            "[DEBUG] Registered extern function from module: {} (total: {})",
                            ext.name,
                            externs.len()
                        );
                    }
                });
            }
            Node::Trait(t) => {
                TRAITS.with(|cell| {
                    let mut registry = cell.borrow_mut();
                    // Default methods stay code of this module in every `impl`.
                    let mut owned = t.clone();
                    tag_methods_owner(&mut owned.methods, module_ident.as_ref());
                    if let Some(owner) = &module_ident {
                        registry.insert(format!("{owner}::{}", t.name), owned.clone());
                    }
                    registry.insert(t.name.clone(), owned);
                });
                // Export trait as TraitType so trait exports work
                let trait_type = Value::TraitType {
                    trait_name: t.name.clone(),
                };
                exports.insert(t.name.clone(), trait_type.clone());
                // Also add to env so it's available in the module
                env.insert(t.name.clone(), trait_type);
            }
            Node::TypeAlias(t) => {
                crate::interpreter::record_declared_type_alias(&t.name, &t.ty);
                // Type aliases are a type-check-time feature, but the alias name still
                // needs to exist so package re-exports don't warn spuriously.
                exports.insert(t.name.clone(), Value::Nil);
                env.insert(t.name.clone(), Value::Nil);
            }
            Node::ClassAlias(ca) => {
                let target_ty = ca
                    .target_type
                    .clone()
                    .unwrap_or_else(|| Type::Simple(ca.target.clone()));
                crate::interpreter::record_declared_type_alias(&ca.name, &target_ty);
                exports.insert(ca.name.clone(), Value::Nil);
                env.insert(ca.name.clone(), Value::Nil);
            }
            Node::FunctionAlias(fa) => {
                exports.insert(fa.name.clone(), Value::Nil);
                env.insert(fa.name.clone(), Value::Nil);
            }
            _ => {}
        }
    }
}

/// Second pass: process imports and assignments to build the environment
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
pub(super) fn process_imports_and_assignments(
    items: &[Node],
    module_path: Option<&Path>,
    env: &mut Env,
    local_functions: &mut HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
    local_classes: &mut HashMap<String, Arc<ClassDef>>,
    local_enums: &Enums,
    impl_methods: &ImplMethods,
    global_functions: &mut HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
    global_classes: &mut HashMap<String, Arc<ClassDef>>,
    global_enums: &mut Enums,
    exports: &mut ExportTable,
    bare_exports: &mut Vec<Vec<(String, String)>>,
) -> Result<(), CompileError> {
    // Classes visible to module-level initializers: this module's own plus
    // every class merged in by its imports. Built lazily, rebuilt after an
    // import. See init_classes_view.
    // Initializers and top-level statements run with `global_functions`, the
    // table the eager lane uses: the callee frames inherit it, so an imported
    // function called here reaches the helpers of its own module. A table of
    // only this module's names made each of them "function not found".
    // Which same-named definition a call means is decided by module owner
    // (interpreter_call), not by this table.
    // `init_functions` holds the names visible in this module; an AOP
    // interceptor is looked up among them.
    let mut init_functions = InitializerFunctions::default();
    let mut selective = crate::interpreter::interpreter_eval::SelectiveFunctions::default();
    let mut init_classes_cache: Option<HashMap<String, Arc<ClassDef>>> = None;
    // A lazy first-use load runs top-level code like the eager (flattened)
    // lane: initializer errors propagate and top-level statements execute.
    // Otherwise this per-module path keeps its historical lenient behaviour.
    // The entry unit runs the top level of the modules that are in it.
    let in_entry_unit = module_owner(module_path).is_some_and(|owner| crate::interpreter::is_flattened_owner(&owner));
    let strict = crate::interpreter::interpreter_module::lazy_init_strict() && !in_entry_unit;
    // Errors raised while evaluating a top-level item are positioned at that
    // item (as the eager module loop does, interpreter_eval.rs); the caller's
    // statement span is restored afterwards, on error returns too.
    struct RestoreSpan(Option<simple_parser::Span>);
    impl Drop for RestoreSpan {
        fn drop(&mut self) {
            crate::interpreter::set_current_node_span(self.0.take());
        }
    }
    let initialized = InitializedGlobals::of(module_path);
    let _restore_span = strict.then(|| RestoreSpan(crate::interpreter::get_current_node_span()));
    for item in items.iter() {
        if strict {
            crate::interpreter::set_current_node_span(item.span().map(Into::into));
        }
        match item {
            Node::UseStmt(use_stmt) => {
                init_classes_cache = None;
                crate::units::scope::unit_scope_record_use(use_stmt);
                process_use_stmt(
                    use_stmt,
                    &mut selective,
                    &mut init_functions,
                    module_path,
                    env,
                    global_functions,
                    global_classes,
                    global_enums,
                    exports,
                )?;
            }
            Node::Let(stmt) => {
                // The initializer is written here: its names resolve through the
                // imports of this module, not those of the module that loads it.
                let _exec_owner = enter_module_exec_owner(module_path);
                if let Some(message) = crate::impl_duplicate_check::let_integer_literal_range_mismatch(stmt) {
                    return Err(CompileError::semantic(message));
                }
                if let Some(name) = get_pattern_name(&stmt.pattern) {
                    if let Some(value) = initialized.get(&name, stmt.value.as_ref()) {
                        env.insert(name.clone(), value.clone());
                        exports.insert(name, value);
                        continue;
                    }
                }
                // Evaluate module-level let statements (for global variables)
                if let Some(init) = &stmt.value {
                    let init_classes = init_classes_view(&mut init_classes_cache, local_classes, global_classes);
                    let evaluated = evaluate_expr(
                        init,
                        env,
                        global_functions,
                        init_classes,
                        local_enums,
                        impl_methods,
                    );
                    if let Err(err) = &evaluated {
                        if strict || crate::interpreter::is_ambiguous_private_global_error(err) {
                            return Err(evaluated.unwrap_err());
                        }
                    }
                    if let Ok(value) = evaluated
                    {
                        // Apply the declared type exactly as a local `val` does:
                        // an imported `val K: u64 = 0xFFFF_8000_0000_0000` must
                        // stay unsigned, not a negative Int that compares SIGNED.
                        let declared = match (&stmt.ty, &stmt.pattern) {
                            (Some(ty), _) => Some(ty),
                            (None, Pattern::Typed { ty, .. }) => Some(ty),
                            _ => None,
                        };
                        let value = crate::interpreter::coerce_to_declared_type(value, declared);
                        // Handle all pattern types (Identifier, MutIdentifier, Typed)
                        if let Some(name) = get_pattern_name(&stmt.pattern) {
                            env.insert(name.clone(), value.clone());
                            // Export constants so they're visible after import
                            exports.insert(name.clone(), value.clone());
                            // Sync module-level vars to MODULE_GLOBALS so that functions
                            // within this module can read/write them even when called from
                            // other modules (where the function's captured_env may not be used).
                            record_owned_global(module_path, &name, &value);
                            crate::interpreter::record_global_declared_slot_type(
                                module_owner(module_path).as_deref(),
                                &name,
                                declared,
                            );
                        }
                    }
                } else if let (Some(Type::Array { element, size: Some(size_expr) }), Some(name)) = (
                    match (&stmt.ty, &stmt.pattern) {
                        (Some(ty), _) => Some(ty),
                        (None, Pattern::Typed { ty, .. }) => Some(ty),
                        _ => None,
                    },
                    get_pattern_name(&stmt.pattern),
                ) {
                    // `var table: [T; N]` with no initializer is zero-filled
                    // module state. Without a binding the name is invisible to
                    // the module's own functions ("variable not found"), see
                    // interpreter_fd_ownership_private_module_globals_not_linked_2026-08-12.
                    if let Ok(Value::Int(n)) =
                        evaluate_expr(
                            &size_expr,
                            env,
                            global_functions,
                            local_classes,
                            local_enums,
                            impl_methods,
                        )
                    {
                        if n >= 0 {
                            let zero = crate::interpreter::fixed_array_zero_element(element.as_ref());
                            let value = Value::FixedSizeArray {
                                size: n as usize,
                                data: vec![zero; n as usize],
                            };
                            env.insert(name.clone(), value.clone());
                            exports.insert(name.clone(), value.clone());
                            record_owned_global(module_path, &name, &value);
                        }
                    }
                } else if let Some(name) = get_pattern_name(&stmt.pattern) {
                    // `var g: SomeEnum` / `var g: SomeClass` with no initializer
                    // (owner decision 2026-11-09): first variant / default
                    // construction, never nil. Classes/enums were registered in
                    // the first pass, so later-declared and imported types resolve.
                    if let Some(value) = crate::interpreter::node_exec_noinit_named_type_default_decl(
                        stmt, env, global_functions, local_classes, local_enums, impl_methods,
                    ) {
                        env.insert(name.clone(), value.clone());
                        exports.insert(name.clone(), value.clone());
                        record_owned_global(module_path, &name, &value);
                    }
                }
            }
            Node::Const(stmt) => {
                let _exec_owner = enter_module_exec_owner(module_path);
                crate::impl_duplicate_check::check_declared_integer_literal(stmt.ty.as_ref(), &stmt.value)
                    .map_err(CompileError::semantic)?;
                if let Some(value) = initialized.get(&stmt.name, Some(&stmt.value)) {
                    env.insert(stmt.name.clone(), value.clone());
                    exports.insert(stmt.name.clone(), value);
                    continue;
                }
                let value = evaluate_expr(
                    &stmt.value,
                    env,
                    global_functions,
                    local_classes,
                    local_enums,
                    impl_methods,
                )?;
                let value = crate::interpreter::coerce_to_declared_type(value, stmt.ty.as_ref());
                env.insert(stmt.name.clone(), value.clone());
                exports.insert(stmt.name.clone(), value.clone());
                record_owned_global(module_path, &stmt.name, &value);
            }
            Node::Static(stmt) => {
                let _exec_owner = enter_module_exec_owner(module_path);
                crate::impl_duplicate_check::check_declared_integer_literal(stmt.ty.as_ref(), &stmt.value)
                    .map_err(CompileError::semantic)?;
                if let Some(value) = initialized.get(&stmt.name, Some(&stmt.value)) {
                    env.insert(stmt.name.clone(), value.clone());
                    exports.insert(stmt.name.clone(), value);
                    continue;
                }
                let value = evaluate_expr(
                    &stmt.value,
                    env,
                    global_functions,
                    local_classes,
                    local_enums,
                    impl_methods,
                )?;
                let value = crate::interpreter::coerce_to_declared_type(value, stmt.ty.as_ref());
                env.insert(stmt.name.clone(), value.clone());
                exports.insert(stmt.name.clone(), value.clone());
                record_owned_global(module_path, &stmt.name, &value);
                crate::interpreter::record_global_declared_slot_type(
                    module_owner(module_path).as_deref(),
                    &stmt.name,
                    stmt.ty.as_ref(),
                );
            }
            Node::Assignment(stmt) => {
                // Evaluate module-level assignments
                let _exec_owner = enter_module_exec_owner(module_path);
                fn check_module_assign_target_ambiguity(
                    target: &Expr,
                    env: &mut Env,
                    global_functions: &mut HashMap<String, Arc<FunctionDef>>,
                    global_classes: &mut HashMap<String, Arc<ClassDef>>,
                ) -> Result<(), CompileError> {
                    if let Expr::Tuple(targets) = target {
                        for sub in targets {
                            check_module_assign_target_ambiguity(sub, env, global_functions, global_classes)?;
                        }
                        return Ok(());
                    }
                    if let Some(name) = crate::interpreter::expr::receiver_root_identifier(target) {
                        crate::interpreter::interpreter_module::force_all_lazy_imports_for_private_global(
                            name,
                            env,
                            global_functions,
                            global_classes,
                        )?;
                        crate::interpreter::check_ambiguous_private_global(name, env)?;
                    }
                    Ok(())
                }
                check_module_assign_target_ambiguity(&stmt.target, env, global_functions, global_classes)?;
                if let Expr::Identifier(name) = &stmt.target {
                    if let Some(value) = initialized.get(name, Some(&stmt.value)) {
                        env.insert(name.clone(), value.clone());
                        exports.insert(name.clone(), value);
                        continue;
                    }
                    let slot_ty = if stmt.op == simple_parser::ast::AssignOp::Assign {
                        let slot_ty = crate::interpreter::global_declared_slot_type(env, name);
                        if let Some(ref slot_ty) = slot_ty {
                            crate::impl_duplicate_check::check_declared_integer_literal(Some(slot_ty), &stmt.value)
                                .map_err(CompileError::semantic)?;
                        }
                        slot_ty
                    } else {
                        None
                    };
                    let evaluated =
                        evaluate_expr(
                            &stmt.value,
                            env,
                            global_functions,
                            local_classes,
                            local_enums,
                            impl_methods,
                        );
                    if let Err(err) = &evaluated {
                        if strict || crate::interpreter::is_ambiguous_private_global_error(err) {
                            return Err(evaluated.unwrap_err());
                        }
                    }
                    if let Ok(value) = evaluated {
                        let value = crate::interpreter::coerce_to_declared_type(value, slot_ty.as_ref());
                        let imported_target = module_path.map(module_owner_key).and_then(|mid_owner| {
                            if crate::interpreter::owned_global(&mid_owner, name).is_some() {
                                return None;
                            }
                            let (src_owner, src_name) = crate::interpreter::owner_bindings(&mid_owner)?
                                .get(name)
                                .map(std::borrow::Cow::into_owned)?;
                            let mut declarers = crate::interpreter::global_declarers_from([(src_owner, src_name)]);
                            (declarers.len() == 1).then(|| declarers.pop().unwrap())
                        });
                        if let Some((target_owner, target_name)) = imported_target {
                            env.insert(name.clone(), value.clone());
                            crate::interpreter::set_owned_global(&target_owner, &target_name, value, false);
                        } else {
                            env.insert(name.clone(), value.clone());
                            // Export vars so they're visible after import
                            exports.insert(name.clone(), value.clone());
                            // Sync to MODULE_GLOBALS for the same reason as Node::Let above
                            record_owned_global(module_path, name, &value);
                        }
                    }
                } else if strict {
                    let init_classes = init_classes_view(&mut init_classes_cache, local_classes, global_classes);
                    crate::interpreter::exec_node(
                        item,
                        env,
                        global_functions,
                        init_classes,
                        local_enums,
                        impl_methods,
                    )?;
                }
            }
            // Top-level statements (`print ...`, `if`, loops): the eager lane runs
            // them in source order (interpreter_eval.rs module loop); so does a
            // lazy first-use load. An imported `main()` call never runs.
            Node::Expression(_)
            | Node::If(_)
            | Node::For(_)
            | Node::While(_)
            | Node::Loop(_)
            | Node::Match(_)
            | Node::Context(_)
            | Node::With(_)
                if strict && !is_main_call(item) =>
            {
                let init_classes = init_classes_view(&mut init_classes_cache, local_classes, global_classes);
                let _exec_owner = enter_module_exec_owner(module_path);
                crate::interpreter::exec_node(
                    item,
                    env,
                    global_functions,
                    init_classes,
                    local_enums,
                    impl_methods,
                )?;
            }
            Node::AopAdvice(advice) => {
                if !in_entry_unit {
                    let funcs = init_functions.view(local_functions);
                    crate::interpreter::interpreter_call::aop_runtime::register_module_advice(advice, funcs)?;
                }
            }
            Node::ExportUseStmt(export_stmt) => {
                init_classes_cache = None;
                process_export_stmt(
                    export_stmt,
                    module_path,
                    env,
                    global_functions,
                    global_classes,
                    global_enums,
                    exports,
                    bare_exports,
                )?;
            }
            Node::InternalExportDecl(decl) => {
                let names_to_export: Vec<(String, String)> = decl
                    .symbols
                    .iter()
                    .map(|name| (name.clone(), name.clone()))
                    .collect();
                if !names_to_export.is_empty() {
                    bare_exports.push(names_to_export);
                }
            }
            _ => {}
        }
    }
    // Third step: resolve `type X = Y`, `alias X = Y`, and `fn a = b` aliases once
    // imports are bound, rejecting direct/mutual cycles and following chains.
    let mut mod_type_alias_links: HashMap<String, String> = HashMap::new();
    let mut mod_fn_alias_links: HashMap<String, String> = HashMap::new();
    for item in items.iter() {
        match item {
            Node::TypeAlias(t) => {
                if let Type::Simple(tgt) = &t.ty {
                    mod_type_alias_links.insert(t.name.clone(), tgt.clone());
                }
            }
            Node::ClassAlias(ca) => {
                if !ca.target.is_empty() {
                    mod_type_alias_links.insert(ca.name.clone(), ca.target.clone());
                }
            }
            Node::FunctionAlias(fa) => {
                mod_fn_alias_links.insert(fa.name.clone(), fa.target.clone());
            }
            _ => {}
        }
    }
    for (alias_name, target) in &mod_type_alias_links {
        let mut cur = target.as_str();
        let mut seen = std::collections::HashSet::new();
        seen.insert(alias_name.as_str());
        while let Some(next) = mod_type_alias_links.get(cur) {
            if !seen.insert(cur) {
                return Err(CompileError::semantic(format!("cyclic type alias `{alias_name}`")));
            }
            cur = next.as_str();
        }
    }
    for (alias_name, target) in &mod_fn_alias_links {
        let mut cur = target.as_str();
        let mut seen = std::collections::HashSet::new();
        seen.insert(alias_name.as_str());
        while let Some(next) = mod_fn_alias_links.get(cur) {
            if !seen.insert(cur) {
                return Err(CompileError::semantic(format!("cyclic function alias `{alias_name}`")));
            }
            cur = next.as_str();
        }
    }
    for item in items.iter() {
        match item {
            Node::TypeAlias(t) => {
                let resolved_ty = crate::interpreter::resolve_declared_type_alias(&t.ty);
                let target = match &resolved_ty {
                    Type::Simple(name) => Some(name.as_str()),
                    Type::Generic { name, .. } => Some(name.as_str()),
                    _ => None,
                };
                let Some(target) = target else { continue };
                let resolved = if local_classes.contains_key(target) || global_classes.contains_key(target) {
                    Some(Value::Constructor {
                        class_name: target.to_string(),
                    })
                } else if local_enums.contains_key(target) || global_enums.contains_key(target) {
                    Some(Value::EnumType {
                        enum_name: target.to_string(),
                    })
                } else {
                    None
                };
                if let Some(value) = resolved {
                    exports.insert(t.name.clone(), value.clone());
                    env.insert(t.name.clone(), value);
                }
            }
            Node::ClassAlias(ca) => {
                let raw_ty = ca
                    .target_type
                    .clone()
                    .unwrap_or_else(|| Type::Simple(ca.target.clone()));
                let resolved_ty = crate::interpreter::resolve_declared_type_alias(&raw_ty);
                let target = match &resolved_ty {
                    Type::Simple(name) => Some(name.as_str()),
                    Type::Generic { name, .. } => Some(name.as_str()),
                    _ => if !ca.target.is_empty() { Some(ca.target.as_str()) } else { None },
                };
                let Some(target) = target else { continue };
                let resolved = if local_classes.contains_key(target) || global_classes.contains_key(target) {
                    Some(Value::Constructor {
                        class_name: target.to_string(),
                    })
                } else if local_enums.contains_key(target) || global_enums.contains_key(target) {
                    Some(Value::EnumType {
                        enum_name: target.to_string(),
                    })
                } else {
                    None
                };
                if let Some(value) = resolved {
                    exports.insert(ca.name.clone(), value.clone());
                    env.insert(ca.name.clone(), value);
                }
            }
            Node::FunctionAlias(fa) => {
                let mut terminal = fa.target.as_str();
                while let Some(next) = mod_fn_alias_links.get(terminal) {
                    terminal = next.as_str();
                }
                if let Some(target_fn) = local_functions
                    .get(terminal)
                    .or_else(|| global_functions.get(terminal))
                    .cloned()
                {
                    local_functions.insert(fa.name.clone(), target_fn.clone());
                    global_functions.insert(fa.name.clone(), target_fn.clone());
                    let val = Value::Function {
                        name: target_fn.name.clone(),
                        def: target_fn,
                        captured_env: Arc::new(Env::new()),
                    };
                    exports.insert(fa.name.clone(), val.clone());
                    env.insert(fa.name.clone(), val);
                } else if let Some(existing) = env.get(terminal).cloned() {
                    exports.insert(fa.name.clone(), existing.clone());
                    env.insert(fa.name.clone(), existing);
                }
            }
            _ => {}
        }
    }
    Ok(())
}

/// Class map for evaluating a module-level initializer.
///
/// `local_classes` holds only this module's own classes, but an initializer
/// such as `var g: Mutex = mutex_new(0)` runs an imported function whose body
/// constructs ITS module's class (`Mutex(...)`). With only the local map that
/// call failed ("function `Mutex` not found"), the error was swallowed and the
/// var stayed unbound, so the module's own functions later reported
/// "variable not found" (interp_transitive_import_private_globals_not_linked_2026-11-23).
/// Local classes win over same-named imported ones.
fn is_main_call(item: &Node) -> bool {
    matches!(
        item,
        Node::Expression(Expr::Call { callee, .. }) if matches!(callee.as_ref(), Expr::Identifier(name) if name == "main")
    )
}

type InitFunctions = HashMap<String, Arc<FunctionDef>>;

#[derive(Default)]
struct InitializerFunctions {
    selected: InitFunctions,
    merged: Option<InitFunctions>,
}

impl InitializerFunctions {
    fn view<'a>(&'a mut self, local: &'a mut InitFunctions) -> &'a mut InitFunctions {
        if self.selected.is_empty() {
            return local;
        }
        self.merged.get_or_insert_with(|| {
            let mut merged = self.selected.clone();
            merged.extend(local.iter().map(|(name, def)| (name.clone(), Arc::clone(def))));
            merged
        })
    }
}

fn init_classes_view<'a>(
    cache: &'a mut Option<HashMap<String, Arc<ClassDef>>>,
    local_classes: &HashMap<String, Arc<ClassDef>>,
    global_classes: &HashMap<String, Arc<ClassDef>>,
) -> &'a mut HashMap<String, Arc<ClassDef>> {
    cache.get_or_insert_with(|| {
        let mut merged = global_classes.clone();
        merged.extend(local_classes.iter().map(|(k, v)| (k.clone(), Arc::clone(v))));
        merged
    })
}

fn merge_module_table_functions(
    table: &ModuleTable,
    global_functions: &mut HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
) {
    if table.fn_bloom() == 0 {
        return;
    }

    fn apply_winner(
        root_table: &ModuleTable,
        sub_def: &Arc<simple_parser::ast::FunctionDef>,
        name: &str,
        global_functions: &mut HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
        state: Option<&mut crate::interpreter::MergedFnState>,
    ) -> bool {
        let bit = crate::value::fn_name_bloom_bit(name);
        crate::interpreter::note_colliding_fn_bloom_bit(bit);
        let winner = match root_table.get(name) {
            Some(Value::Function { def: w, .. }) => w,
            _ => return false,
        };
        let is_own = Arc::ptr_eq(winner, sub_def);
        if let Some(existing) = global_functions.get_mut(name) {
            if !Arc::ptr_eq(existing, winner) {
                *existing = Arc::clone(winner);
                if let Some(s) = state {
                    s.note_dirty_bits(bit);
                }
            }
        }
        is_own
    }

    fn walk<'a>(
        root_table: &'a ModuleTable,
        sub: &'a ModuleTable,
        visited: &mut crate::value::FrameSet<u32>,
        seen_colliding: &mut crate::value::FrameSet<&'a str>,
        global_functions: &mut HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
        mut state: Option<&mut crate::interpreter::MergedFnState>,
    ) -> bool {
        if sub.fn_bloom() == 0 || !visited.insert(sub.id()) {
            return true;
        }
        let colliding = crate::interpreter::colliding_fn_bloom();
        let dirty_opt = state
            .as_deref_mut()
            .and_then(|s| crate::interpreter::merged_fn_table_is_clean(s, sub.id(), sub.fn_bloom() & colliding));
        let mut applied_all = true;
        match dirty_opt {
            Some(0) => return true,
            Some(dirty_mask) => {
                if (sub.own_fn_bloom() & dirty_mask) != 0 {
                    for (name, def) in sub.own_functions() {
                        let bit = crate::value::fn_name_bloom_bit(name);
                        if (bit & dirty_mask) == 0 {
                            continue;
                        }
                        if !seen_colliding.insert(name.as_str()) {
                            if !global_functions
                                .get(name.as_str())
                                .is_some_and(|e| Arc::ptr_eq(e, def))
                            {
                                applied_all = false;
                            }
                            continue;
                        }
                        match global_functions.get_mut(name.as_str()) {
                            Some(existing) if Arc::ptr_eq(existing, def) => {}
                            Some(_) => {
                                if !apply_winner(root_table, def, name, global_functions, state.as_deref_mut()) {
                                    applied_all = false;
                                }
                            }
                            None => {
                                global_functions.insert(name.clone(), Arc::clone(def));
                                if let Some(s) = state.as_deref_mut() {
                                    s.note_dirty_bits(bit);
                                }
                            }
                        }
                    }
                }
                for layer in sub.layers().iter().rev() {
                    if (layer.fn_bloom() & dirty_mask) != 0
                        && !walk(
                            root_table,
                            layer,
                            visited,
                            seen_colliding,
                            global_functions,
                            state.as_deref_mut(),
                        )
                    {
                        applied_all = false;
                    }
                }
            }
            None => {
                let own_fns = sub.own_functions();
                if !own_fns.is_empty() {
                    if crate::interpreter::mark_overload_table_registered(sub.id()) {
                        FUNCTION_OVERLOADS.with(|cell| {
                            let mut overloads = cell.borrow_mut();
                            for (name, def) in own_fns {
                                crate::interpreter::record_overload_in_map(&mut overloads, name, def);
                            }
                        });
                    }
                    let colliding_now = crate::interpreter::colliding_fn_bloom();
                    for (name, def) in own_fns {
                        let bit = crate::value::fn_name_bloom_bit(name);
                        let is_colliding = (bit & colliding_now) != 0;
                        if is_colliding && !seen_colliding.insert(name.as_str()) {
                            if !global_functions
                                .get(name.as_str())
                                .is_some_and(|e| Arc::ptr_eq(e, def))
                            {
                                applied_all = false;
                            }
                            continue;
                        }
                        match global_functions.get_mut(name.as_str()) {
                            Some(existing) if Arc::ptr_eq(existing, def) => {}
                            Some(_) => {
                                seen_colliding.insert(name.as_str());
                                if !apply_winner(root_table, def, name, global_functions, state.as_deref_mut()) {
                                    applied_all = false;
                                }
                            }
                            None => {
                                global_functions.insert(name.clone(), Arc::clone(def));
                                if is_colliding {
                                    if let Some(s) = state.as_deref_mut() {
                                        s.note_dirty_bits(bit);
                                    }
                                }
                            }
                        }
                    }
                }
                for layer in sub.layers().iter().rev() {
                    if !walk(
                        root_table,
                        layer,
                        visited,
                        seen_colliding,
                        global_functions,
                        state.as_deref_mut(),
                    ) {
                        applied_all = false;
                    }
                }
            }
        }
        let is_root = std::ptr::eq(sub, root_table);
        if let Some(s) = state {
            crate::interpreter::set_merged_fn_table_clean(s, sub.id(), is_root || applied_all);
        }
        applied_all
    }

    crate::interpreter::with_current_merged_fn_state(|mut state| {
        if let Some(s) = state.as_deref_mut() {
            let colliding = crate::interpreter::colliding_fn_bloom();
            if crate::interpreter::merged_fn_table_is_clean(s, table.id(), table.fn_bloom() & colliding) == Some(0) {
                return;
            }
        }
        let mut visited = crate::value::FrameSet::default();
        let mut seen_colliding = crate::value::FrameSet::default();
        let _ = walk(table, table, &mut visited, &mut seen_colliding, global_functions, state);
    });
}

/// Process a use statement (import)
fn process_use_stmt(
    use_stmt: &simple_parser::ast::UseStmt,
    selective: &mut crate::interpreter::interpreter_eval::SelectiveFunctions,
    init_functions: &mut InitializerFunctions,
    module_path: Option<&Path>,
    env: &mut Env,
    global_functions: &mut HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
    global_classes: &mut HashMap<String, Arc<ClassDef>>,
    global_enums: &mut Enums,
    exports: &mut ExportTable,
) -> Result<(), CompileError> {
    // Skip type-only imports at runtime - they're only for compile-time type checking
    if use_stmt.is_type_only {
        trace!("Skipping type-only import: {:?}", use_stmt.path);
        return Ok(());
    }

    // `use lazy`: register only; the module is loaded on first use of a name
    // it binds (interpreter_module/lazy_imports.rs). Parity with the
    // pure-Simple interpreter's register_deferred_module (eval_decls.spl).
    if use_stmt.is_lazy {
        trace!("Deferring lazy import: {:?}", use_stmt.path);
        crate::interpreter::interpreter_module::register_lazy_import(use_stmt, module_path, module_owner(module_path));
        return Ok(());
    }

    // Recursively load imported modules
    let binding_name = match &use_stmt.target {
        ImportTarget::Single(name) => name.clone(),
        ImportTarget::Aliased { alias, .. } => alias.clone(),
        ImportTarget::Glob | ImportTarget::Group(_) => use_stmt
            .path
            .segments
            .last()
            .cloned()
            .unwrap_or_else(|| "module".to_string()),
    };

    let failures_before = crate::interpreter::interpreter_module::lazy_init_failure_events();
    let res = crate::interpreter::interpreter_module::module_loader::load_and_merge_module(
        use_stmt,
        module_path,
        global_functions,
        global_classes,
        global_enums,
    );
    match res {
        Ok(value) => {
            let source_owner = module_exports_owner(&value);
            // Unpack module exports into current namespace
            if let Value::Dict(module_exports) = &value {
                // The imported surface as one shared table (the registered
                // layered table of a finished module, or exactly this dict).
                let view = module_table_for(module_exports);
                merge_module_table_functions(&view.table, global_functions);
                // The export table and the env take the imported table BY
                // REFERENCE (one layer, not one entry per export): copying it
                // made each of them as wide as the module's transitive import
                // closure. Same visible result --
                // see `ExportTable::push_layer` / `CowEnv::push_import_layer`.
                // doc/08_tracking/bug/interpreter_use_unpack_reexports_transitive_closure_2026-10-20.md
                exports.push_layer(Arc::clone(&view.table));
                env.push_import_layer(view.clone());
                // The BINDING table is different: a whole-surface layer there
                // participates in overload/import-bound call resolution, so a
                // selective import must not push one. A later selective
                // import's layer used to evict the explicit forward bindings
                // an earlier import recorded and rebind those names through
                // its own (transitive) surface -- e.g. `use identity.{entity_ref}`
                // followed by `use semantic.{ExecutionMode}` rebound
                // `entity_ref` to a same-named function of a module the
                // importer never named, in statement order. Only a glob
                // import binds a whole surface; a group import binds exactly
                // its named items, matching the flatten lane's import-binding
                // markers. Bug:
                // seed_overload_owner_flattened_param_order_dependent_rejection_2026-12-06.
                match &use_stmt.target {
                    ImportTarget::Glob => {
                        record_import_layer(module_path, source_owner.as_ref(), &view.table);
                    }
                    ImportTarget::Group(items) => {
                        if let (Some(importer), Some(owner)) = (importing_owner(module_path), source_owner.as_ref()) {
                            crate::interpreter::record_selective_import_source(importer, Arc::clone(owner));
                        }
                        for item in items {
                            let (local_name, source_name, aliased) = match item {
                                ImportTarget::Single(name) => (name, name, false),
                                ImportTarget::Aliased { name, alias } => (alias, name, true),
                                _ => continue,
                            };
                            if let Some(export_value) = view.get(source_name) {
                                if let Some(owner) = &source_owner {
                                    selective.bind(local_name, owner, &export_value)?;
                                }
                                let mut bound_from_def = false;
                                if let Value::Function { name, def, .. } = &export_value {
                                    init_functions.selected.insert(local_name.clone(), Arc::clone(def));
                                    init_functions.merged = None;
                                    if let (Some(importer), Some(decl_owner)) = (
                                        importing_owner(module_path),
                                        crate::interpreter::interpreter_call::function_module_owner(def),
                                    ) {
                                        crate::interpreter::record_owner_binding(
                                            importer,
                                            local_name.to_owned(),
                                            (decl_owner, name.clone()),
                                        );
                                        bound_from_def = true;
                                    }
                                }
                                if !bound_from_def {
                                    record_import_binding(module_path, local_name, source_owner.as_ref(), source_name);
                                }
                                // Only ALIASED items get explicit env/export
                                // entries (the historical behavior): an
                                // explicit env entry snapshots the value, so
                                // an unaliased `use m.{g}` of a module GLOBAL
                                // must keep resolving `g` through the live
                                // env layer pushed above, or a later write by
                                // the defining module is invisible to the
                                // importer.
                                if aliased {
                                    env.insert(local_name.clone(), export_value.clone());
                                    exports.insert(local_name.clone(), export_value.clone());
                                }
                            }
                        }
                    }
                    ImportTarget::Single(_) | ImportTarget::Aliased { .. } => {}
                }
            }
            // For glob imports, don't overwrite the unpacked exports with the module dict
            // This prevents a class named "shell" from being overwritten by the "shell" module dict
            match &use_stmt.target {
                ImportTarget::Glob => {
                    // For glob imports, only insert the module dict if there's no export with the same name
                    if let Value::Dict(exports) = &value {
                        if !module_dict_contains(exports, &binding_name) {
                            env.insert(binding_name.clone(), value);
                        }
                    }
                }
                _ => {
                    // For non-glob imports, keep the module dict under its name for qualified access
                    env.insert(binding_name.clone(), value);
                }
            }
            Ok(())
        }
        Err(e)
            if super::super::module_loader::is_unprovided_use_error(&e)
                || crate::interpreter::is_ambiguous_private_global_error(&e)
                || e.to_string().contains("ambiguous import of `") =>
        {
            Err(e)
        }
        Err(e) if super::super::module_loader::is_circular_import_error(&e) => Err(e),
        Err(e)
            if crate::interpreter::interpreter_module::lazy_init_strict()
                && crate::interpreter::interpreter_module::lazy_init_failure_events() != failures_before =>
        {
            Err(e)
        }
        Err(_e) => {
            // Module loading failed - use empty dict
            env.insert(binding_name.clone(), Value::Dict(Arc::new(crate::value::DictMap::new())));
            Ok(())
        }
    }
}

/// Process an export statement
#[allow(clippy::too_many_arguments)] // reason: ABI-locked or codegen entry signature; refactoring would break caller contract
fn process_export_stmt(
    export_stmt: &simple_parser::ast::ExportUseStmt,
    module_path: Option<&Path>,
    env: &mut Env,
    global_functions: &mut HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
    global_classes: &mut HashMap<String, Arc<ClassDef>>,
    global_enums: &mut Enums,
    exports: &mut ExportTable,
    bare_exports: &mut Vec<Vec<(String, String)>>,
) -> Result<(), CompileError> {
    // Check if this is a bare export (export X, Y) or re-export (export X from Y)
    if export_stmt.path.segments.is_empty() {
        // Bare export: export X, Y, Z  /  export impl_name as public_name.
        // Each entry is (local source name, exported public name).
        fn bare_pair(item: &ImportTarget) -> Option<(String, String)> {
            match item {
                ImportTarget::Single(name) => Some((name.clone(), name.clone())),
                ImportTarget::Aliased { name, alias } => Some((name.clone(), alias.clone())),
                _ => None,
            }
        }
        let names_to_export = match &export_stmt.target {
            ImportTarget::Group(items) => items.iter().filter_map(bare_pair).collect(),
            other => bare_pair(other).into_iter().collect(),
        };
        bare_exports.push(names_to_export);
    } else {
        // Re-export: export X, Y from module
        let loaded = match load_export_source(export_stmt, module_path, global_functions, global_classes, global_enums) {
            Err(e)
                if super::super::module_loader::is_unprovided_use_error(&e)
                    || crate::interpreter::is_ambiguous_private_global_error(&e)
                    || e.to_string().contains("ambiguous import of `") =>
            {
                return Err(e);
            }
            other => other,
        };
        if let Ok((source_dict, source_owner)) = loaded {
            let source_exports = module_table_for(&source_dict);
            match &export_stmt.target {
                ImportTarget::Single(name) => {
                    if let Some(value) = source_exports.get(name) {
                        if let (Some(importer), Some(src)) = (importing_owner(module_path), source_owner.as_ref()) {
                            crate::interpreter::record_extern_reexport(&importer, name, src, name);
                        }
                        record_reexport_binding(module_path, name, source_owner.as_ref(), name, global_functions);
                        exports.insert(name.clone(), value.clone());
                        env.insert(name.clone(), value.clone());
                    }
                }
                ImportTarget::Aliased { name, alias } => {
                    if let Some(value) = source_exports.get(name) {
                        if let (Some(importer), Some(src)) = (importing_owner(module_path), source_owner.as_ref()) {
                            crate::interpreter::record_extern_reexport(&importer, alias, src, name);
                        }
                        record_reexport_binding(module_path, alias, source_owner.as_ref(), name, global_functions);
                        exports.insert(alias.clone(), value.clone());
                        env.insert(alias.clone(), value.clone());
                    }
                }
                ImportTarget::Glob => {
                    // Export everything from the source module, by reference.
                    if let (Some(importer), Some(src)) = (importing_owner(module_path), source_owner.as_ref()) {
                        crate::interpreter::record_extern_reexport(&importer, "*", src, "*");
                    }
                    exports.push_layer(Arc::clone(&source_exports.table));
                    record_import_layer(module_path, source_owner.as_ref(), &source_exports.table);
                    env.push_import_layer(source_exports.clone());
                }
                ImportTarget::Group(items) => {
                    // Export specific items
                    if let (Some(importer), Some(src)) = (importing_owner(module_path), source_owner.as_ref()) {
                        crate::interpreter::record_selective_import_source(importer, Arc::clone(src));
                    }
                    for item in items {
                        match item {
                            ImportTarget::Single(name) => {
                                if let Some(value) = source_exports.get(name) {
                                    if let (Some(importer), Some(src)) = (importing_owner(module_path), source_owner.as_ref()) {
                                        crate::interpreter::record_extern_reexport(&importer, name, src, name);
                                    }
                                    record_reexport_binding(module_path, name, source_owner.as_ref(), name, global_functions);
                                    exports.insert(name.clone(), value.clone());
                                    env.insert(name.clone(), value.clone());
                                }
                            }
                            ImportTarget::Aliased { name, alias } => {
                                if let Some(value) = source_exports.get(name) {
                                    if let (Some(importer), Some(src)) = (importing_owner(module_path), source_owner.as_ref()) {
                                        crate::interpreter::record_extern_reexport(&importer, alias, src, name);
                                    }
                                    record_reexport_binding(module_path, alias, source_owner.as_ref(), name, global_functions);
                                    exports.insert(alias.clone(), value.clone());
                                    env.insert(alias.clone(), value.clone());
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// Create a filtered environment for captured closures.
/// Preserves imported functions (with their inner captured_env stripped) so that
/// transitive imports work: if module B imports C's functions, B's exported functions
/// can still call C's functions when invoked from module A. (BUG-002 fix)
/// Only the inner captured_env is stripped to prevent exponential memory growth.
///
/// Imported tables stay layers: filtering is per entry, so the filtered view
/// of an imported table is `filter_functions_from_value` of the whole table
/// (memoised once per source dict), shared rather than re-collected here.
pub(super) fn create_filtered_env(env: &Env) -> LayeredEnv {
    let Some((overlay, base)) = env.module_parts() else {
        return LayeredEnv::from_map(
            env.iter()
                .map(|(k, v)| (k.clone(), filter_functions_from_value(v)))
                .collect(),
        );
    };
    let mut own: HashMap<String, Value> = overlay
        .map(|(k, v)| (k.clone(), filter_functions_from_value(v)))
        .collect();
    let mut layers: Vec<TableView> = Vec::new();
    if let Some(base) = base {
        for (k, v) in base.own() {
            own.entry(k.clone()).or_insert_with(|| filter_functions_from_value(v));
        }
        for layer in base.layers() {
            // Filtering is per entry, so the filtered view of a layer is the
            // layer's table read through `filtered_own` (built once per table).
            layers.push(TableView {
                table: Arc::clone(&layer.table),
                filtered: true,
            });
        }
    }
    LayeredEnv::from_parts(own, layers)
}

/// Export functions with filtered environment captured.
/// Returns the `Arc<FunctionDef>` map so the caller can reuse the same Arc instances
/// for caching (avoids creating duplicate Arc wrappers).
pub(super) fn export_functions(
    local_functions: &HashMap<String, Arc<simple_parser::ast::FunctionDef>>,
    frozen_env: &Arc<LayeredEnv>,
    exports: &mut ExportTable,
    env: &mut Env,
) -> HashMap<String, Arc<simple_parser::ast::FunctionDef>> {
    // First pass: Add all module functions to env with empty captured_env
    // We pre-build shared Arc<FunctionDef> per function so both passes share the same allocation.
    trace!(functions = local_functions.len(), "First pass: adding functions to env");
    let shared_defs: HashMap<String, Arc<simple_parser::ast::FunctionDef>> = local_functions
        .iter()
        .map(|(name, f)| (name.clone(), Arc::clone(f)))
        .collect();
    for (name, shared_def) in &shared_defs {
        env.insert(
            name.clone(),
            Value::Function {
                name: name.clone(),
                def: shared_def.clone(),
                captured_env: Env::shared_empty(),
            },
        );
    }

    // Second pass: Export public functions with filtered environment captured
    // Only export functions marked as 'pub' - others need explicit export statements
    trace!(
        functions = local_functions.len(),
        env_size = frozen_env.retained_len(),
        "Second pass: exporting public functions"
    );
    // Shared-base CowEnv: the frozen map exists exactly once; every exported
    // function's captured_env is an O(1) Arc-base view of it.
    let shared_env = Arc::new(Env::with_base(Arc::clone(frozen_env)));
    let mut exported_count = 0;
    for (name, shared_def) in &shared_defs {
        let func_with_env = Value::Function {
            name: name.clone(),
            def: shared_def.clone(),
            captured_env: shared_env.clone(),
        };
        // Always add to env (for internal module use)
        env.insert(name.clone(), func_with_env.clone());

        // Export all top-level functions by default (Simple convention: all functions are public unless private)
        // This matches the Simple compiler's behavior where functions don't need `pub` keyword
        exports.insert(name.clone(), func_with_env);
        exported_count += 1;
    }
    trace!(
        total_functions = local_functions.len(),
        exported = exported_count,
        "Finished exporting public functions"
    );

    // Return the shared Arc defs so the caller can reuse them for caching
    shared_defs
}

/// Process bare export statements
pub(super) fn process_bare_exports(
    bare_exports: &[Vec<(String, String)>],
    env: &Env,
    exports: &mut ExportTable,
    module_path: Option<&Path>,
) {
    let suppress_undefined_export_warning = module_path.is_some_and(|path| {
        let normalized = path.to_string_lossy().replace('\\', "/");
        normalized.ends_with("/src/compiler_rust/lib/std/src/spec/__init__.spl")
    });
    for export_names in bare_exports {
        for (name, public_name) in export_names {
            if let Some(value) = env.get(name) {
                // Don't override if already exported
                if !exports.contains_key(public_name) {
                    trace!(name = %name, public_name = %public_name, "Adding bare export");
                    exports.insert(public_name.clone(), value.clone());
                }
            } else if name != public_name {
                // An aliased export needs the LOCAL name; a value already
                // exported under the public name is not the aliased symbol.
                if let Some(value) = exports.get(name).cloned() {
                    if !exports.contains_key(public_name) {
                        exports.insert(public_name.clone(), value);
                    }
                    trace!(name = %name, public_name = %public_name, "Aliased bare export of auto-exported symbol");
                } else if suppress_undefined_export_warning {
                    trace!(name = %name, "Suppressing undefined bare export for std.spec fast shim");
                } else {
                    warn!(name = %name, "Export statement references undefined symbol");
                }
            } else {
                // Check if it's already in exports (e.g., enums are auto-exported)
                if exports.contains_key(name) {
                    trace!(name = %name, "Bare export already in exports, skipping");
                } else if suppress_undefined_export_warning {
                    trace!(name = %name, "Suppressing undefined bare export for std.spec fast shim");
                } else {
                    // Warn if exported name doesn't exist
                    warn!(name = %name, "Export statement references undefined symbol");
                }
            }
        }
    }
    trace!(total_exports = exports.retained_len(), "Finished processing bare exports");
}

/// Staged diagnostic for `enum_bare_name_collision_registry_2026-08-01` /
/// `seed_enum_variant_bare_name_last_registration_wins_2026_10_19`: enum lookup
/// is keyed by bare name, so a second enum with the same name but a different
/// variant set silently replaces the first. Stage 1 only WARNS (no rejection).
/// Returns true when a warning was emitted.
pub(crate) fn warn_on_ambiguous_bare_enum_name(
    previous: Option<&Arc<simple_parser::ast::EnumDef>>,
    new_def: &simple_parser::ast::EnumDef,
) -> bool {
    let Some(prev) = previous else { return false };
    let names = |d: &simple_parser::ast::EnumDef| -> Vec<String> {
        let mut v: Vec<String> = d.variants.iter().map(|x| x.name.clone()).collect();
        v.sort();
        v
    };
    if names(prev) == names(new_def) {
        return false;
    }
    if simple_common::tool_closure_quiet::tool_closure_quiet() {
        // The colliding enums belong to the lint tool's own closure.
        return true;
    }
    eprintln!(
        "warning[enum-bare-name-ambiguous]: enum `{}` is registered again with a different variant set \
         ([{}] replaces [{}]); enum lookup is keyed by bare name and the last registration wins. \
         Rename one enum (see seed_enum_variant_bare_name_last_registration_wins_2026_10_19)",
        new_def.name,
        names(new_def).join(", "),
        names(prev).join(", ")
    );
    true
}

#[cfg(test)]
mod enum_bare_name_warning_tests {
    use super::*;
    use simple_parser::ast::EnumDef;

    fn parse_enum(src: &str) -> Arc<EnumDef> {
        let mut parser = simple_parser::Parser::new(src);
        let module = parser.parse().expect("parse");
        for n in module.items {
            if let Node::Enum(e) = n {
                return Arc::new(e);
            }
        }
        panic!("no enum in source");
    }

    #[test]
    fn warns_when_same_name_has_different_variants() {
        let a = parse_enum("enum ByteOrder:
    NotApplicable
    LittleEndian
");
        let b = parse_enum("enum ByteOrder:
    LittleEndian
    Native
");
        assert!(warn_on_ambiguous_bare_enum_name(Some(&a), &b));
    }

    #[test]
    fn silent_for_first_registration_and_identical_redefinition() {
        let a = parse_enum("enum E:
    A
    B
");
        let b = parse_enum("enum E:
    B
    A
");
        assert!(!warn_on_ambiguous_bare_enum_name(None, &a));
        assert!(!warn_on_ambiguous_bare_enum_name(Some(&a), &b));
    }
}

#[cfg(test)]
mod merge_module_table_functions_tests {
    use super::*;
    use crate::value::DictMap;

    fn parse_fn(src: &str) -> Arc<FunctionDef> {
        let mut parser = simple_parser::Parser::new(src);
        let module = parser.parse().expect("parse");
        for item in module.items {
            if let Node::Function(f) = item {
                return Arc::new(f);
            }
        }
        panic!("no function in source");
    }

    fn fn_table(entries: &[(&str, &Arc<FunctionDef>)], layers: Vec<Arc<ModuleTable>>) -> Arc<ModuleTable> {
        let mut own = DictMap::new();
        for (name, def) in entries {
            own.insert(
                (*name).to_string(),
                Value::Function {
                    name: (*name).to_string(),
                    def: Arc::clone(def),
                    captured_env: Env::shared_empty(),
                },
            );
        }
        Arc::new(ModuleTable::new(Arc::new(own), layers))
    }

    #[test]
    fn merge_module_table_functions_preserves_layer_precedence_and_collision_updates() {
        crate::interpreter::clear_interpreter_state();
        let f_low = parse_fn("fn foo() -> i64:\n    1\n");
        let f_high = parse_fn("fn foo() -> i64:\n    2\n");
        let f_a = parse_fn("fn a_fn() -> i64:\n    3\n");
        let f_b = parse_fn("fn b_fn() -> i64:\n    4\n");

        let low = fn_table(&[("foo", &f_low), ("a_fn", &f_a)], Vec::new());
        let high = fn_table(&[("foo", &f_high), ("b_fn", &f_b)], Vec::new());
        // `layers.iter().rev()` visits `high` before `low`, so `high` must win.
        let root = fn_table(&[], vec![Arc::clone(&low), Arc::clone(&high)]);

        let _guard = crate::interpreter::MergedFnTablesGuard::enter();
        let mut global_functions = HashMap::new();

        merge_module_table_functions(&root, &mut global_functions);
        assert!(Arc::ptr_eq(&global_functions["foo"], &f_high));
        assert!(Arc::ptr_eq(&global_functions["a_fn"], &f_a));
        assert!(Arc::ptr_eq(&global_functions["b_fn"], &f_b));

        // Direct import of `low` overwrites colliding `foo` with `f_low`.
        merge_module_table_functions(&low, &mut global_functions);
        assert!(Arc::ptr_eq(&global_functions["foo"], &f_low));

        // Re-importing `root` detects the dirty colliding bit and restores `f_high`.
        merge_module_table_functions(&root, &mut global_functions);
        assert!(Arc::ptr_eq(&global_functions["foo"], &f_high));

        // Repeating clean `root` merge leaves `f_high` intact.
        merge_module_table_functions(&root, &mut global_functions);
        assert!(Arc::ptr_eq(&global_functions["foo"], &f_high));
    }

    #[test]
    fn merge_module_table_functions_resets_across_guard_scopes() {
        crate::interpreter::clear_interpreter_state();
        let f_only = parse_fn("fn scoped_fn() -> i64:\n    5\n");
        let tbl = fn_table(&[("scoped_fn", &f_only)], Vec::new());

        {
            let _guard = crate::interpreter::MergedFnTablesGuard::enter();
            let mut globals1 = HashMap::new();
            merge_module_table_functions(&tbl, &mut globals1);
            assert!(globals1.contains_key("scoped_fn"));
        }

        let _guard2 = crate::interpreter::MergedFnTablesGuard::enter();
        let mut globals2 = HashMap::new();
        merge_module_table_functions(&tbl, &mut globals2);
        assert!(globals2.contains_key("scoped_fn"));
    }
}
