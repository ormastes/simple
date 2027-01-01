//! Import map building, symbol resolution, module resolver integration.

use std::path::{Path, PathBuf};

use rayon::prelude::*;

use crate::codegen::common_backend::{enum_runtime_module_name_from_path, module_prefix_from_path};
use super::{safe_canonicalize, source_root_for_file};

/// Import map build result.
#[derive(Default)]
pub(crate) struct ImportMapResult {
    /// Mangled symbols of the inherited trait-default rows added by
    /// `inherit_trait_defaults` (decided by declaring identity).
    pub inherited_default_symbols: std::collections::HashSet<String>,
    /// raw name -> mangled name (unique entries get direct mapping, ambiguous pick first)
    pub map: std::collections::HashMap<String, String>,
    /// Set of raw names with multiple definitions
    pub ambiguous: std::collections::HashSet<String>,
    /// raw name -> all mangled names (for per-module `use` statement resolution)
    pub runtime_shadow_exports: std::collections::HashSet<String>,
    pub all_mangled: std::collections::HashMap<String, Vec<String>>,
    /// module_prefix -> (func_name -> actual_mangled_name) for re-exported functions.
    pub re_exports: std::collections::HashMap<String, std::collections::HashMap<String, String>>,
    /// Project-wide `impl Trait for Type` declarations. MIR lowering uses this
    /// to distinguish real cross-module vtable dispatch from unsupported
    /// duck-typed calls.
    pub trait_impls: std::collections::HashMap<String, Vec<String>>,
    /// Every method name declared by any trait (abstract or default).
    pub trait_method_names: std::collections::HashSet<String>,
    /// Collision-free native owners whose object layout includes a vtable
    /// header. Keys use the same `module_prefix__Type` identity as native
    /// symbols and are therefore safe across duplicate bare type names.
    pub vtable_type_owners: std::collections::HashSet<String>,
    /// Primary externally linkable vtable symbol for each qualified owner.
    /// First source-order trait implementation wins, matching object
    /// construction's existing primary-vtable rule.
    pub vtable_symbols: std::collections::HashMap<String, String>,
    /// Trait-qualified vtable redirects: trait_name -> [(header_sym, trait_sym)]
    /// for every owner whose primary vtable differs from its table for `trait_name`.
    pub vtable_trait_redirects: std::collections::BTreeMap<String, Vec<(String, String)>>,
    /// Canonical struct definitions: `module_prefix__Type` -> field names (in
    /// order).  This is the source of truth for cross-module layouts: a bare
    /// type name is not a nominal identity.
    pub struct_defs: std::collections::HashMap<String, Vec<(String, simple_parser::Type)>>,
    /// Declared field `= default` expressions keyed by the same canonical
    /// `module_prefix__Type` owner as `struct_defs` (first definition wins,
    /// mirroring `record_struct_fields`). The HIR lowerer fills an omitted
    /// constructor field from here when the type is not in its local registry.
    pub struct_field_defaults: std::collections::HashMap<String, std::collections::HashMap<String, simple_parser::ast::Expr>>,
    /// Compatibility index for a bare type name that has exactly one owner in
    /// the compilation closure.  Colliding names are deliberately absent.
    pub unique_struct_owners: std::collections::HashMap<String, String>,
    /// Resolver declaration path -> canonical module-prefix owner.  The HIR
    /// loader records the resolved declaration path for an imported nominal
    /// type and uses this metadata to recover its canonical layout key.
    pub struct_module_owners: std::collections::HashMap<PathBuf, String>,
    /// Duplicate global struct/class definitions keyed by bare type name.
    /// Each entry preserves the full field layout for every colliding
    /// definition so the HIR lowerer can disambiguate field lookups by the
    /// requested field name instead of relying on the lossy first-wins map.
    pub duplicate_struct_defs: std::collections::HashMap<String, Vec<Vec<(String, simple_parser::Type)>>>,
    /// Global enum definitions with their payload field types.
    ///
    /// W15-H: this fixes class-1 of the HIR ANY-field bug — TitleCase enum
    /// receivers (`TypeKind`, `TokenKind`, etc.) referenced in a compilation
    /// unit that does not transitively reach them via a `use` chain were
    /// missing from `module.types.name_to_id`, so `lookup(recv_name)` in
    /// `expr/access.rs::lower_field_access` returned None and the
    /// enum-variant early-return fell through to the field-access fallback.
    pub enum_defs: std::collections::HashMap<String, Vec<(String, Option<Vec<simple_parser::Type>>)>>,
    /// Bare enum names declared by more than one module. Their `enum_defs`
    /// entry is a merged variant union, never one owner's order (#6953).
    pub duplicate_enum_names: std::collections::HashSet<String>,
    /// Mangled enum owner (`module__Enum`) to stable dotted runtime identity.
    pub enum_runtime_names: std::collections::HashMap<String, String>,
    /// First project-wide stable-ID collision, if any.
    pub enum_runtime_collision: Option<String>,
    /// Set of mangled names that correspond to module-level `val`/`var`/`const`
    /// (i.e. DATA, not functions). Used by the cranelift backend to decide
    /// whether a cross-module imported global should be declared as a data
    /// import (read value from memory) or a function import (load function
    /// address). Without this set, data constants imported across modules
    /// get incorrectly routed through the function-import fast path and
    /// `GlobalLoad` returns the symbol's address instead of its value.
    pub data_exports: std::collections::HashSet<String>,
    /// Mangled symbols of module-level data declarations (`var`/`val`/`const`/`static`,
    /// `ItemSummary::Data` ONLY -- never `Class`/`Struct`/`Enum` type metadata or functions).
    /// Used for single-provider wildcard private global binding so private types
    /// (`struct _Hidden`) cannot hijack `use_map` or re-exports.
    pub global_data_symbols: std::collections::HashSet<String>,
    /// Mangled module global -> the scalar literal a call site inlines for it
    /// when a default names it (`const_literal_census`). Hashed into the
    /// global's interface-slice row, so a literal-only edit reaches every
    /// caller whose slice names the global.
    pub data_literals: std::collections::HashMap<String, simple_parser::ast::Expr>,
    /// Mangled symbols of free functions (`fn` and `extern fn`, never types,
    /// methods, or data). Used to detect ambiguous bare calls across star imports.
    pub free_fn_symbols: std::collections::HashSet<String>,
    /// Mangled symbols of `pub` free functions (`pub fn` / `pub extern fn`), so
    /// a `pub` definition beats a non-`pub` one across two star imports.
    pub public_fn_symbols: std::collections::HashSet<String>,
    /// Mangled function name → declared parameter count. Used by the codegen
    /// backend to strip the spurious nil receiver that HIR→MIR lowering adds
    /// to module-qualified free function calls (`mod.func(args)` → MIR args
    /// `[nil, args...]`). Without this, the cross-module import signature is
    /// built from `arg_vals.len()` which includes the nil, causing the callee
    /// to receive nil in its first register instead of the real argument.
    pub fn_arities: std::collections::HashMap<String, usize>,
    pub fn_return_types: std::collections::HashMap<String, simple_parser::Type>,
    pub borrowed_params: crate::hir::lower::BorrowedParams,
    /// Mangled free function name -> per-parameter read-only/non-retaining
    /// summary (only entries with at least one `true` flag are retained).
    /// Hashed into `InterfaceSliceIndex` so body flips invalidate callers.
    pub readonly_params: std::collections::HashMap<String, Vec<bool>>,
    /// Defaults for uniquely resolved Owner.method symbols, excluding self.
    pub method_param_defaults: std::collections::HashMap<String, Vec<Option<simple_parser::ast::Expr>>>,
    /// Every declared parameter default in the closure, keyed by the
    /// owner-mangled symbol (`prefix__fn`, `prefix__Type_dot_method`), for
    /// free functions AND for methods whose bare name is not unique. Not read
    /// by codegen: the HIR import loader inlines these defaults at call sites
    /// straight from the imported file, so the object cache key
    /// (`InterfaceSliceIndex`) needs them to see a default-only change.
    pub interface_param_defaults: std::collections::HashMap<String, Vec<Option<simple_parser::ast::Expr>>>,
    /// Declaration-header rows of every item and method in the closure
    /// (`InterfaceDeclRow`), hashed into each naming module's interface slice.
    pub interface_decls: Vec<InterfaceDeclRow>,
}

/// Sanitize a mangled symbol name for the host platform.
fn sanitize_mangled(name: String) -> String {
    if name.contains('.') {
        name.replace('.', "_dot_")
    } else {
        name
    }
}


/// One declaration-HEADER row of the per-module interface slice
/// (`InterfaceSliceIndex`). The HIR import loader reads every imported
/// declaration header -- parameter types, method signatures, field defaults,
/// global types, enum discriminants, type aliases, extern signatures -- and
/// the caller's codegen depends on it (an `i64` argument bound to an `f64`
/// parameter is converted AT THE CALL SITE). `digest` covers the whole header
/// with spans, doc comments and bodies removed, so a body or doc edit stays
/// local and any header edit reaches every module that names `key`.
/// `tokens` are the identifiers inside the header's types and default
/// expressions, followed transitively like the other rows' payloads.
#[derive(Clone, Debug)]
pub(crate) struct InterfaceDeclRow {
    pub key: String,
    pub digest: u64,
    pub tokens: Vec<String>,
}

fn decl_row<H: std::fmt::Debug, T: std::fmt::Debug>(key: String, header: &H, token_source: &T) -> InterfaceDeclRow {
    let payload = super::span_free_debug(header);
    let digest = super::hash_one(&("decl", &key, &payload));
    let tokens = super::quoted_payload_tokens(&super::span_free_debug(token_source));
    InterfaceDeclRow { key, digest, tokens }
}

/// `HashMap` Debug order is per-process random; the digest must not be.
fn sorted_bindings(
    bindings: &std::collections::HashMap<String, simple_parser::Type>,
) -> Vec<(&String, &simple_parser::Type)> {
    let mut v: Vec<(&String, &simple_parser::Type)> = bindings.iter().collect();
    v.sort_by(|a, b| a.0.cmp(b.0));
    v
}

/// Header row of a free function or method. The destructuring is exhaustive
/// on purpose: a new `FunctionDef` field fails to compile here until someone
/// decides whether it is part of the interface.
fn function_header_row(key: String, f: &simple_parser::ast::FunctionDef) -> InterfaceDeclRow {
    let simple_parser::ast::FunctionDef {
        span: _,
        name,
        generic_params,
        params,
        return_type,
        where_clause,
        body: _,
        visibility,
        effects,
        decorators,
        attributes,
        doc_comment: _,
        contract,
        is_abstract,
        is_sync,
        bounds_block,
        is_static,
        is_me_method,
        is_generator,
        return_constraint,
        is_generic_template,
        specialization_of,
        type_bindings,
    } = f;
    let header = (
        (name, generic_params, params, return_type, where_clause, visibility, effects, decorators, attributes),
        (contract, is_abstract, is_sync, bounds_block, is_static, is_me_method, is_generator, return_constraint),
        (is_generic_template, specialization_of, sorted_bindings(type_bindings)),
    );
    let types_and_defaults: Vec<(&Option<simple_parser::Type>, &Option<simple_parser::ast::Expr>)> =
        params.iter().map(|p| (&p.ty, &p.default)).collect();
    decl_row(key, &header, &(types_and_defaults, return_type))
}

fn method_header_rows(prefix: &str, owner: &str, methods: &[simple_parser::ast::FunctionDef], rows: &mut Vec<InterfaceDeclRow>) {
    for m in methods {
        rows.push(function_header_row(sanitize_mangled(format!("{prefix}__{owner}.{}", m.name)), m));
    }
}

fn field_defaults_of(fields: &[simple_parser::ast::Field]) -> Vec<&Option<simple_parser::ast::Expr>> {
    fields.iter().map(|f| &f.default).collect()
}

/// Header rows of one top-level item: the item itself (without its methods
/// or doc comment) plus one row per method, keyed exactly like the method's
/// `fn_arities` row. Items with no cross-module header contribute nothing.
fn item_header_rows(prefix: &str, item: &simple_parser::ast::Node, rows: &mut Vec<InterfaceDeclRow>) {
    use simple_parser::ast::Node;
    match item {
        Node::Function(f) => rows.push(function_header_row(format!("{prefix}__{}", f.name), f)),
        Node::Struct(s) => {
            let simple_parser::ast::StructDef {
                span: _,
                name,
                generic_params,
                where_clause,
                fields,
                methods,
                visibility,
                attributes,
                doc_comment: _,
                invariant,
                is_generic_template,
                specialization_of,
                type_bindings,
            } = s;
            let header = (
                (name, generic_params, where_clause, fields, visibility, attributes, invariant),
                (is_generic_template, specialization_of, sorted_bindings(type_bindings)),
            );
            rows.push(decl_row(format!("{prefix}__{name}"), &header, &field_defaults_of(fields)));
            method_header_rows(prefix, name, methods, rows);
        }
        Node::Class(c) => {
            let simple_parser::ast::ClassDef {
                span: _,
                name,
                generic_params,
                where_clause,
                fields,
                methods,
                parent,
                visibility,
                effects,
                attributes,
                doc_comment: _,
                is_generic_template,
                specialization_of,
                type_bindings,
                invariant,
                macro_invocations,
                mixins,
                is_value_type,
            } = c;
            let header = (
                (name, generic_params, where_clause, fields, parent, visibility, effects, attributes),
                (is_generic_template, specialization_of, sorted_bindings(type_bindings), invariant),
                (macro_invocations, mixins, is_value_type),
            );
            rows.push(decl_row(format!("{prefix}__{name}"), &header, &field_defaults_of(fields)));
            method_header_rows(prefix, name, methods, rows);
        }
        Node::Enum(e) => {
            let simple_parser::ast::EnumDef {
                span: _,
                name,
                generic_params,
                where_clause,
                variants,
                methods,
                visibility,
                attributes,
                doc_comment: _,
                is_generic_template,
                specialization_of,
                type_bindings,
            } = e;
            let header = (
                (name, generic_params, where_clause, variants, visibility, attributes),
                (is_generic_template, specialization_of, sorted_bindings(type_bindings)),
            );
            let discriminants: Vec<&Option<simple_parser::ast::Expr>> = variants.iter().map(|v| &v.discriminant).collect();
            rows.push(decl_row(format!("{prefix}__{name}"), &header, &discriminants));
            method_header_rows(prefix, name, methods, rows);
        }
        Node::Trait(t) => {
            let simple_parser::ast::TraitDef {
                span: _,
                name,
                generic_params,
                super_traits,
                where_clause,
                associated_types,
                methods,
                visibility,
                doc_comment: _,
                is_generic_template,
                specialization_of,
                type_bindings,
            } = t;
            let header = (
                (name, generic_params, super_traits, where_clause, associated_types, visibility),
                (is_generic_template, specialization_of, sorted_bindings(type_bindings)),
            );
            rows.push(decl_row(format!("{prefix}__{name}"), &header, &()));
            method_header_rows(prefix, name, methods, rows);
        }
        Node::Impl(imp) => {
            if let Some(type_name) = crate::hir::lower::Lowerer::impl_target_type_name(&imp.target_type) {
                method_header_rows(prefix, &type_name, &imp.methods, rows);
            }
        }
        Node::Extend(ext) => method_header_rows(prefix, &ext.target_type, &ext.methods, rows),
        Node::Unit(u) => {
            // The import loader registers every unit's scalar base
            // (`register_record_unit_scalar`), so `unit Id: i64` -> `f64`
            // changes how an importer lowers an `Id`-typed value.
            let simple_parser::ast::UnitDef {
                span: _,
                name,
                base_types,
                suffix,
                visibility,
            } = u;
            rows.push(decl_row(format!("{prefix}__{name}"), &(name, base_types, suffix, visibility), base_types));
        }
        Node::Mixin(m) => {
            let simple_parser::ast::MixinDef {
                span: _,
                name,
                generic_params,
                required_traits,
                required_mixins,
                fields,
                methods,
                required_methods,
                visibility,
                doc_comment: _,
            } = m;
            let header = (name, generic_params, required_traits, required_mixins, fields, required_methods, visibility);
            rows.push(decl_row(format!("{prefix}__{name}"), &header, &field_defaults_of(fields)));
            method_header_rows(prefix, name, methods, rows);
        }
        Node::TypeAlias(ta) => {
            let simple_parser::ast::TypeAliasDef {
                span: _,
                name,
                generic_params,
                ty,
                visibility,
                where_clause,
                attributes,
            } = ta;
            rows.push(decl_row(format!("{prefix}__{name}"), &(name, generic_params, ty, visibility, where_clause, attributes), ty));
        }
        Node::Bitfield(b) => {
            let simple_parser::ast::BitfieldDef {
                span: _,
                name,
                base_type,
                fields,
                constants,
                visibility,
                attributes,
                doc_comment: _,
            } = b;
            rows.push(decl_row(
                format!("{prefix}__{name}"),
                &(name, base_type, fields, constants, visibility, attributes),
                base_type,
            ));
        }
        Node::Extern(e) => {
            let simple_parser::ast::ExternDef {
                span: _,
                name,
                params,
                return_type,
                visibility,
                attributes,
            } = e;
            let types: Vec<&Option<simple_parser::Type>> = params.iter().map(|p| &p.ty).collect();
            rows.push(decl_row(format!("{prefix}__{name}"), &(name, params, return_type, visibility, attributes), &(types, return_type)));
        }
        Node::ExternClass(ec) => {
            for m in &ec.methods {
                let types: Vec<&Option<simple_parser::Type>> = m.params.iter().map(|p| &p.ty).collect();
                rows.push(decl_row(
                    sanitize_mangled(format!("{prefix}__{}.{}", ec.name, m.name)),
                    &(&ec.name, &ec.generic_params, &ec.attributes, m),
                    &(types, &m.return_type),
                ));
            }
        }
        Node::Const(c) => {
            let simple_parser::ast::ConstStmt {
                span: _,
                name,
                ty,
                value,
                visibility,
                attributes,
            } = c;
            rows.push(decl_row(format!("{prefix}__{name}"), &(name, ty, value, visibility, attributes), ty));
        }
        Node::Static(s) => {
            let simple_parser::ast::StaticStmt {
                span: _,
                name,
                ty,
                value,
                mutability,
                visibility,
                attributes,
            } = s;
            rows.push(decl_row(format!("{prefix}__{name}"), &(name, ty, value, mutability, visibility, attributes), ty));
        }
        Node::Let(l) => {
            if let Some(name) = extract_let_name(&l.pattern) {
                let simple_parser::ast::LetStmt {
                    span: _,
                    pattern,
                    ty,
                    value,
                    mutability,
                    storage_class,
                    is_ghost,
                    is_suspend,
                } = l;
                rows.push(decl_row(
                    format!("{prefix}__{name}"),
                    &(pattern, ty, value, mutability, storage_class, is_ghost, is_suspend),
                    ty,
                ));
            }
        }
        // No interface row: the import loader reads no declaration from these
        // (`use`/`export` forms are followed by the re-export resolution, not by
        // rows; the rest are statements or kinds the loader skips). Listed by
        // name (no `_` arm) so a new Node kind fails to compile here until
        // someone decides whether it needs a row, instead of silently getting
        // none.
        Node::InterfaceBinding(_)
        | Node::Actor(_)
        | Node::ClassAlias(_)
        | Node::FunctionAlias(_)
        | Node::Macro(_)
        | Node::UnitFamily(_)
        | Node::CompoundUnit(_)
        | Node::HandlePool(_)
        | Node::LiteralFunction(_)
        | Node::DomainBlock(_)
        | Node::ModDecl(_)
        | Node::UseStmt(_)
        | Node::MultiUse(_)
        | Node::CommonUseStmt(_)
        | Node::ExportUseStmt(_)
        | Node::StructuredExportStmt(_)
        | Node::AutoImportStmt(_)
        | Node::RequiresCapabilities(_)
        | Node::FriendDecl(_)
        | Node::InternalExportDecl(_)
        | Node::LayerDecl(_)
        | Node::AopAdvice(_)
        | Node::DiBinding(_)
        | Node::InjectGraph(_)
        | Node::SecurityPolicy(_)
        | Node::SecurityGate(_)
        | Node::SandboxPolicy(_)
        | Node::CapabilityPolicy(_)
        | Node::UiPolicy(_)
        | Node::ArchitectureRule(_)
        | Node::MockDecl(_)
        | Node::Assignment(_)
        | Node::Return(_)
        | Node::If(_)
        | Node::Match(_)
        | Node::For(_)
        | Node::While(_)
        | Node::Loop(_)
        | Node::Break(_)
        | Node::Continue(_)
        | Node::Pass(_)
        | Node::Skip(_)
        | Node::Defer(_)
        | Node::ErrDefer(_)
        | Node::Guard(_)
        | Node::Assert(_)
        | Node::Assume(_)
        | Node::Admit(_)
        | Node::ProofHint(_)
        | Node::Calc(_)
        | Node::Context(_)
        | Node::With(_)
        | Node::Expression(_)
        | Node::LeanBlock(_)
        | Node::InlineAsm(_)
        | Node::Newtype(_) => {}
    }
}
fn has_concrete_body(body: &simple_parser::ast::Block) -> bool {
    !body.statements.is_empty() && !matches!(body.statements.as_slice(), [simple_parser::ast::Node::Pass(_)])
}

/// Record a method's DECLARED return type under the qualified key
/// `"{Type}.{method}"`, which is exactly the key
/// `Lowerer::static_call_return_type_name` (`hir/lower/stmt_lowering.rs`) looks
/// up when it types the local in `var x = Type.factory()`.
///
/// Without a row here that lookup returns None and the local is erased to
/// `TypeId::ANY`, which makes MIR emit a BARE `MethodCallStatic{"find"}` whose
/// name codegen's `is_bare_builtin_collection_method` heuristic then routes to
/// the builtin `rt_find` before any user-method resolution — reading a type
/// header class instances do not carry. See
/// `doc/08_tracking/bug/riscv64_erased_receiver_routes_class_method_to_rt_find_2026-08-31.md`.
///
/// #202 added this for `Node::Impl` only. `Node::Class`, `Node::Struct` and
/// `Node::Extend` declare their methods INLINE and were left without it, so a
/// `class` with an inline `static fn` factory — the exact shape of
/// `DispatchRegistry.new_for_test` — still erased. Qualified keys share no
/// namespace with the bare function names recorded by the `Node::Function` arm,
/// so they cannot collide with them; a genuine cross-module clash on the same
/// qualified name is marked ambiguous (empty `Type::Simple`) exactly as that arm
/// does and is dropped by the `retain` before the map is returned.
fn record_method_return_type(
    fn_return_types: &mut std::collections::HashMap<String, simple_parser::Type>,
    raw: String,
    method: &simple_parser::ast::FunctionDef,
) {
    let Some(captured) = method.return_type.clone() else {
        return;
    };
    match fn_return_types.entry(raw) {
        std::collections::hash_map::Entry::Occupied(mut e) => {
            if e.get() != &captured {
                e.insert(simple_parser::Type::Simple(String::new()));
            }
        }
        std::collections::hash_map::Entry::Vacant(e) => {
            e.insert(captured);
        }
    }
}

/// Parameter count of an imported method AS THE CALLEE IS COMPILED, receiver
/// included. Must mirror `inject_implicit_self` in
/// hir/lower/module_lowering/function.rs exactly: the parser marks every
/// self-less method `is_static` (parser/types_def/mod.rs), but HIR still
/// injects an implicit `self` when the BODY uses `self`. Counting only
/// `!is_static` here declared such methods one parameter short, so every
/// cross-module call dropped the receiver (`closures_structs.rs`
/// `sig_params == args.len()`): the callee read `self` from the first user
/// argument — the stage-2 `NativeModuleCacheFactSetV1.witness` SIGSEGV.
fn method_arity(method: &simple_parser::ast::FunctionDef) -> usize {
    let has_self = method.params.iter().any(|param| param.name == "self");
    let implicit_self = !has_self && (!method.is_static || crate::hir::block_uses_self(&method.body));
    method.params.len() + usize::from(implicit_self)
}

/// The module declaring the type `type_name` that module `module_prefix`
/// names: the module itself when it declares the type, otherwise the single
/// module its `use` rows import `type_name` from (by name or glob).
/// `None` when that is not exactly one module: callers then inherit nothing
/// (fail closed to the pre-inheritance behaviour).
fn declaring_module_of_type(
    module_prefix: &str,
    type_name: &str,
    module_uses: &std::collections::HashMap<String, Vec<(Vec<String>, simple_parser::ast::ImportTarget)>>,
    all_mangled: &std::collections::HashMap<String, Vec<String>>,
    re_exports: &std::collections::HashMap<String, std::collections::HashMap<String, String>>,
) -> Option<String> {
    let type_suffix = format!("__{type_name}");
    let declarations = all_mangled.get(type_name)?;
    let declaring_prefix = |mangled: &String| mangled.strip_suffix(type_suffix.as_str()).map(str::to_string);
    if declarations.iter().any(|mangled| declaring_prefix(mangled).as_deref() == Some(module_prefix)) {
        return Some(module_prefix.to_string());
    }
    // Whether a `use` row binds `type_name` under its own name (an alias
    // spelling resolves nothing here: fail closed).
    fn imports_name(target: &simple_parser::ast::ImportTarget, type_name: &str) -> bool {
        match target {
            simple_parser::ast::ImportTarget::Single(name) => name == type_name,
            simple_parser::ast::ImportTarget::Group(items) => items.iter().any(|item| imports_name(item, type_name)),
            simple_parser::ast::ImportTarget::Glob => true,
            simple_parser::ast::ImportTarget::Aliased { .. } => false,
        }
    }
    let mut found: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    for (segments, target) in module_uses.get(module_prefix).into_iter().flatten() {
        if !imports_name(target, type_name) {
            continue;
        }
        let segments: Vec<&str> = segments.iter().map(|s| if s == "std" { "lib" } else { s.as_str() }).collect();
        if let Some(prefix) = resolve_import_name_strict(type_name, &segments, all_mangled, re_exports)
            .as_ref()
            .and_then(|mangled| declaring_prefix(mangled))
        {
            found.insert(prefix);
        }
    }
    if found.len() == 1 {
        return found.into_iter().next();
    }
    None
}

/// Default methods a type inherits from a trait it implements (an `impl Trait
/// for Type` block, a struct trait header `struct T(Trait):`, or a `class T
/// with Trait`). The impl's module lowers every non-overridden default body as
/// its own `Type.method` (module_pass), so an importer must bind `Type.method`
/// to `<impl prefix>__Type.method` like an own method. Without the row a
/// cross-module `p.code()` bound to no definition and returned 3 (the nil tag).
///
/// Decided by IDENTITY: the impl's target is resolved to its declaring module
/// D (`declaring_module_of_type`), and the type's own methods are those of
/// every body or `impl` block (inherent or trait, in any module) that resolves
/// to the same (D, type). A default is inherited only when that type has no
/// own method of the name. An unresolvable target, or a trait name declared
/// more than once, inherits nothing (fail closed). Returns the mangled symbols
/// of the rows added; the HIR import loader registers a default's signature
/// only for a call bound to one of them.
fn inherit_trait_defaults(
    pending: Vec<(String, String, String, std::collections::HashSet<String>)>,
    trait_default_methods: &std::collections::HashMap<String, Vec<Vec<(String, usize, Option<Vec<Option<simple_parser::ast::Expr>>>)>>>,
    type_method_sources: &[(String, String, std::collections::HashSet<String>)],
    module_uses: &std::collections::HashMap<String, Vec<(Vec<String>, simple_parser::ast::ImportTarget)>>,
    re_exports: &std::collections::HashMap<String, std::collections::HashMap<String, String>>,
    fn_arities: &mut std::collections::HashMap<String, usize>,
    mangled_method_defaults: &mut std::collections::HashMap<String, Vec<Option<simple_parser::ast::Expr>>>,
    raw_to_mangled: &mut std::collections::HashMap<String, Vec<String>>,
) -> std::collections::HashSet<String> {
    let mut own_methods: std::collections::HashMap<(String, String), std::collections::HashSet<String>> =
        std::collections::HashMap::new();
    for (prefix, type_name, methods) in type_method_sources {
        if let Some(declaring) = declaring_module_of_type(prefix, type_name, module_uses, raw_to_mangled, re_exports) {
            own_methods.entry((declaring, type_name.clone())).or_default().extend(methods.iter().cloned());
        }
    }
    let mut inherited_symbols = std::collections::HashSet::new();
    let mut inherited_methods: std::collections::HashSet<(String, String, String)> = std::collections::HashSet::new();
    for (impl_prefix, type_name, trait_name, block_methods) in pending {
        let Some([defaults]) = trait_default_methods.get(&trait_name).map(Vec::as_slice) else {
            continue;
        };
        let Some(declaring) = declaring_module_of_type(&impl_prefix, &type_name, module_uses, raw_to_mangled, re_exports) else {
            continue;
        };
        let own = own_methods.get(&(declaring.clone(), type_name.clone()));
        for (bare, arity, param_defaults) in defaults {
            if block_methods.contains(bare) || own.is_some_and(|own| own.contains(bare)) {
                continue;
            }
            // Two traits giving one type the same default name: the first wins.
            if !inherited_methods.insert((declaring.clone(), type_name.clone(), bare.clone())) {
                continue;
            }
            let raw = format!("{type_name}.{bare}");
            let mangled = sanitize_mangled(format!("{impl_prefix}__{raw}"));
            fn_arities.insert(mangled.clone(), *arity);
            if let Some(param_defaults) = param_defaults {
                mangled_method_defaults.entry(mangled.clone()).or_insert_with(|| param_defaults.clone());
            }
            inherited_symbols.insert(mangled.clone());
            let owners = raw_to_mangled.entry(raw).or_default();
            if !owners.contains(&mangled) {
                owners.push(mangled);
            }
        }
    }
    inherited_symbols
}

/// Try alternate name forms to resolve a call target through use_map/import_map.
/// True when a method-call qualifier names a BUILTIN receiver type rather than a
/// user-defined one. Methods on these are builtin operations and must never be
/// rebound to a same-named user function -- see the call site in
/// `resolve_name_variants`.
fn is_builtin_receiver_type(type_part: &str) -> bool {
    matches!(
        type_part,
        "Array" | "Slice" | "Dict" | "Map" | "Set" | "List" | "Tuple" | "Range" | "text" | "String" | "str"
            // Canonical numeric owners emitted by MIR builtin_type_name.
            // HIR resolves aliases (int/float) to these primitive TypeIds.
            // Dropping u8 from u8.to_i64 used to bind VfsFileSize.to_i64.
            | "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "f32" | "f64"
    )
}

pub(crate) fn resolve_name_variants(
    name: &str,
    use_map: &std::collections::HashMap<String, String>,
    import_map: &std::collections::HashMap<String, String>,
) -> Option<String> {
    if name.contains("_dot_") {
        let dotted = name.replace("_dot_", ".");
        if let Some(resolved) = use_map.get(&dotted).or_else(|| import_map.get(&dotted)) {
            return Some(resolved.clone());
        }
    }
    if let Some(pos) = name.find("__") {
        let type_part = &name[..pos];
        let method_part = &name[pos + 2..];
        let dotted = format!("{}.{}", type_part, method_part);
        if let Some(resolved) = use_map.get(&dotted).or_else(|| import_map.get(&dotted)) {
            return Some(resolved.clone());
        }
        // Lowercase-joined spellings (`str_slice`, `strslice`) are the
        // constructor/factory convention for USER types. For a BUILTIN
        // receiver they must never rebind: the method is a builtin operation
        // and a same-spelled user free function hijacks every call in the
        // closure. Measured: `str.slice` bound to
        // `compiler.frontend.core.types.str_slice` (code-point `s[a:b]`) and
        // every text `.slice(a, b)` in the stage-2 compiler closure cut at
        // code-point instead of byte offsets (00.common manifest parsed
        // "ect:" for "project:"; stage2_test_runner_libunit_project_name_missing_2026-11-27).
        if !is_builtin_receiver_type(type_part) {
            let lower_joined = format!("{}_{}", type_part.to_lowercase(), method_part);
            if let Some(resolved) = use_map.get(&lower_joined).or_else(|| import_map.get(&lower_joined)) {
                return Some(resolved.clone());
            }
            let lower_no_sep = format!("{}{}", type_part.to_lowercase(), method_part.to_lowercase());
            if let Some(resolved) = import_map.get(&lower_no_sep) {
                return Some(resolved.clone());
            }
        }
    }
    if let Some(pos) = name.find('.') {
        let type_part = &name[..pos];
        let method_part = &name[pos + 1..];
        let underscored = format!("{}__{}", &name[..pos], &name[pos + 1..]);
        if let Some(resolved) = use_map.get(&underscored).or_else(|| import_map.get(&underscored)) {
            return Some(resolved.clone());
        }
        let all_under = name.replace('.', "__");
        if all_under != underscored {
            if let Some(resolved) = use_map.get(&all_under).or_else(|| import_map.get(&all_under)) {
                return Some(resolved.clone());
            }
        }
        // Same builtin-receiver guard as the `__` branch above: `str.slice`
        // must not rebind to a user free function `str_slice` through the
        // lowercase-joined spelling (stage2_test_runner_libunit_project_name_missing_2026-11-27).
        if !is_builtin_receiver_type(type_part) {
            let lower_joined = format!("{}_{}", type_part.to_lowercase(), method_part);
            if let Some(resolved) = use_map.get(&lower_joined).or_else(|| import_map.get(&lower_joined)) {
                return Some(resolved.clone());
            }
        }
        // Last-resort bare-method lookup: DISCARDS the type qualifier and matches
        // on the method name alone. For a BUILTIN receiver that is never right --
        // the method is a builtin operation on that type, and binding it to a
        // same-named user method reinterprets the receiver as an unrelated
        // struct. Measured: `Array.is_empty` bound to `span_mod__Sp_dot_is_empty`,
        // which answered `false` for every receiver and silently emptied every
        // MIR body (bootstrap_stage2_empty_mir_bodies_2026-07-05).
        //
        // A rule fix, not an `is_empty` special case. The builtin-receiver
        // methods that previously depended on this fallback (`is_empty`, `ptr`,
        // `to_bytes`) now have real lowerings in
        // codegen/llvm/functions.rs's MethodCallStatic arm, so blocking it here
        // no longer leaves them unresolved.
        if !method_part.is_empty() && !is_builtin_receiver_type(type_part) {
            if let Some(resolved) = use_map.get(method_part).or_else(|| import_map.get(method_part)) {
                return Some(resolved.clone());
            }
        }
    }
    // Try enum variant constructor pattern
    for (i, _) in name.match_indices('_').rev() {
        let variant = &name[i + 1..];
        if variant.is_empty() {
            continue;
        }
        if !variant.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
            continue;
        }
        let prefix_raw = &name[..i];
        if prefix_raw.is_empty() {
            continue;
        }
        for (key, resolved) in import_map.iter().chain(use_map.iter()) {
            if let Some(dot_pos) = key.rfind('.') {
                let key_variant = &key[dot_pos + 1..];
                let key_type = &key[..dot_pos];
                if key_variant == variant
                    && key_type.to_lowercase().replace("_", "") == prefix_raw.to_lowercase().replace("_", "")
                {
                    return Some(resolved.clone());
                }
            }
        }
    }
    None
}

pub(crate) fn suffix_of(name: &str) -> Option<&str> {
    let bytes = name.as_bytes();
    let mut search_end = name.len();
    while let Some(pos) = name[..search_end].rfind("__") {
        // The module/name separator is the FIRST `__` of the trailing
        // underscore run: `mod___u64` is `mod` + `__` + `_u64`. Splitting at
        // the last `__` indexed a private `_u64` helper as `u64`, and
        // `resolve_by_suffix("to_u64")` -> ("to", "u64") then bound every
        // erased-receiver `.to_u64()` to that helper (Stage 2 SIGSEGV in
        // xxh3 via elf_artifact_gate::_u64, 2026-11-04).
        let mut start = pos;
        while start > 0 && bytes[start - 1] == b'_' {
            start -= 1;
        }
        // Similarly, `<Owner>_dot__<priv>` puts `__` right after `_dot`: the
        // trailing `_` of `_dot_` plus the leading `_` of `_<priv>`. Splitting
        // there strips both the owner and the leading `_`, indexing a private
        // method like `ProfileTable_dot__index_of` under bare `index_of`.
        if name[..start].ends_with("_dot") {
            search_end = start - 4;
            continue;
        }
        if start == 0 {
            return Some(&name[pos + 2..]);
        }
        return Some(&name[start + 2..]);
    }
    if let Some((_, suffix)) = name.rsplit_once('.') {
        Some(suffix)
    } else {
        None
    }
}

/// Build a suffix index from all mangled names for fuzzy method resolution.
pub(crate) fn build_suffix_index(
    all_mangled: &std::collections::HashMap<String, Vec<String>>,
) -> std::collections::HashMap<String, Vec<String>> {
    let mut index: std::collections::HashMap<String, Vec<String>> = std::collections::HashMap::new();
    for mangled_list in all_mangled.values() {
        for mangled in mangled_list {
            if let Some(suffix) = suffix_of(mangled) {
                index.entry(suffix.to_string()).or_default().push(mangled.clone());
                if let Some(dot_pos) = suffix.rfind('.') {
                    let sub_suffix = &suffix[dot_pos + 1..];
                    if !sub_suffix.is_empty() && sub_suffix.starts_with(|c: char| c.is_ascii_uppercase()) {
                        index.entry(sub_suffix.to_string()).or_default().push(mangled.clone());
                    }
                }
            }
        }
    }
    index
}

/// Resolve an unresolved call name by suffix matching against the suffix index.
pub(crate) fn resolve_by_suffix(
    name: &str,
    suffix_index: &std::collections::HashMap<String, Vec<String>>,
) -> Option<String> {
    if let Some(candidates) = suffix_index.get(name) {
        if candidates.len() == 1 {
            return Some(candidates[0].clone());
        }
    }
    for (i, _) in name.match_indices('_').rev() {
        let prefix = &name[..i];
        let method = &name[i + 1..];
        if method.is_empty() || prefix.is_empty() {
            continue;
        }

        if let Some(candidates) = suffix_index.get(method) {
            if candidates.len() == 1 {
                return Some(candidates[0].clone());
            }
            let prefix_lower = prefix.to_lowercase();
            let matching: Vec<_> = candidates
                .iter()
                .filter(|c| c.to_lowercase().contains(&prefix_lower))
                .collect();
            if matching.len() == 1 {
                return Some(matching[0].clone());
            }
            if !matching.is_empty() {
                if let Some(best) = matching.iter().min_by_key(|c| c.len()) {
                    return Some((*best).clone());
                }
            }
        }
    }
    None
}

/// Build an import map for cross-module function resolution.
pub(crate) fn build_import_map(
    file_sources: &[(PathBuf, String)],
    source_dirs: &[PathBuf],
    fallback_root: &Path,
) -> ImportMapResult {
    use std::collections::{HashMap, HashSet};

    let mut runtime_shadow_exports = std::collections::HashSet::new();
    let mut owner_sets = OwnerSets::new();
    let mut raw_to_mangled: HashMap<String, Vec<String>> = HashMap::new();
    let mut struct_defs: HashMap<String, Vec<(String, simple_parser::Type)>> = HashMap::new();
    let mut unique_struct_owners: HashMap<String, String> = HashMap::new();
    let mut struct_field_defaults: HashMap<String, HashMap<String, simple_parser::ast::Expr>> = HashMap::new();
    let mut struct_module_owners: HashMap<PathBuf, String> = HashMap::new();
    let mut duplicate_struct_defs: HashMap<String, Vec<Vec<(String, simple_parser::Type)>>> = HashMap::new();
    let mut enum_defs: HashMap<String, Vec<(String, Option<Vec<simple_parser::Type>>)>> = HashMap::new();
    let mut enum_runtime_names: HashMap<String, String> = HashMap::new();
    let mut enum_runtime_id_names: HashMap<u32, String> = HashMap::new();
    let mut enum_runtime_collision = None;
    let mut duplicate_enum_defs: HashSet<String> = HashSet::new();
    let mut data_exports: HashSet<String> = HashSet::new();
    let mut global_data_symbols: HashSet<String> = HashSet::new();
    let mut data_literals: HashMap<String, simple_parser::ast::Expr> = HashMap::new();
    let mut free_fn_symbols: HashSet<String> = HashSet::new();
    let mut public_fn_symbols: HashSet<String> = HashSet::new();
    let mut fn_arities: HashMap<String, usize> = HashMap::new();
    let mut trait_impls: HashMap<String, Vec<String>> = HashMap::new();
    let mut vtable_type_owners: HashSet<String> = HashSet::new();
    let mut vtable_symbols: HashMap<String, String> = HashMap::new();
    let mut vtable_trait_redirects: std::collections::BTreeMap<String, Vec<(String, String)>> =
        std::collections::BTreeMap::new();
    let mut pending_vtable_impls: Vec<(String, String, String)> = Vec::new();
    let mut trait_def_names: HashSet<String> = HashSet::new();
    // `class Name with Trait:` candidates, resolved once every trait and mixin
    // declaration in the project has been scanned (see the resolution below).
    let mut pending_class_with: Vec<(String, String, String, HashSet<String>)> = Vec::new();
    let mut trait_abstract_methods: HashMap<String, Vec<HashSet<String>>> = HashMap::new();
    // Trait name -> one entry per declaration: its default-bodied methods as
    // (bare name, arity, defaults). See `inherit_trait_defaults` below.
    let mut trait_default_methods: HashMap<String, Vec<Vec<(String, usize, Option<Vec<Option<simple_parser::ast::Expr>>>)>>> = HashMap::new();
    // (owner module prefix, type name, trait name, names the owner defines itself).
    let mut pending_inherited_defaults: Vec<(String, String, String, HashSet<String>)> = Vec::new();
    // Module prefix -> its `use` rows, and every (module prefix, type name,
    // method names) a type body or `impl` block declares. Together they give
    // each type's own methods by declaring identity (`inherit_trait_defaults`).
    let mut module_uses: HashMap<String, Vec<(Vec<String>, simple_parser::ast::ImportTarget)>> = HashMap::new();
    let mut type_method_sources: Vec<(String, String, HashSet<String>)> = Vec::new();
    let mut mixin_def_names: HashSet<String> = HashSet::new();
    let mut trait_method_names: HashSet<String> = HashSet::new();
    // Bare function name -> declared return type. This includes primitive
    // returns: losing `u64` here turns native comparisons into mixed ANY/scalar
    // operations whose tagged ABI differs from raw machine integers.
    let mut fn_return_types: HashMap<String, simple_parser::Type> = HashMap::new();
    let mut borrowed_params = crate::hir::lower::BorrowedParams::default();
    let mut readonly_params: HashMap<String, Vec<bool>> = HashMap::new();
    let mut value_kinds: HashMap<String, Option<bool>> = HashMap::new();
    let mut owned_value_kinds: HashMap<(String, String), bool> = HashMap::new();
    let mut type_aliases: HashMap<(String, String), simple_parser::Type> = HashMap::new();
    let mut type_raw_to_mangled: HashMap<String, Vec<String>> = HashMap::new();
    let mut pending_borrowed_functions: Vec<(String, String, Vec<Option<crate::hir::lower::BorrowedParam>>)> =
        Vec::new();
    let mut pending_borrowed_methods: Vec<(String, String, Vec<Option<crate::hir::lower::BorrowedParam>>)> =
        Vec::new();
    let mut mangled_method_defaults: std::collections::HashMap<String, Vec<Option<simple_parser::ast::Expr>>> = HashMap::new();
    let mut interface_param_defaults: std::collections::HashMap<String, Vec<Option<simple_parser::ast::Expr>>> = HashMap::new();
    let mut interface_decls: Vec<InterfaceDeclRow> = Vec::new();

    // Parse and summarize each physical module once in parallel so the worker
    // immediately drops function bodies and AST blocks before returning. The
    // merge loop below walks `summaries` in `unique_files` order, preserving
    // every first-wins / push-order merge rule identically to the old walk.
    #[derive(Default)]
    struct ExportMetadata {
        path: PathBuf,
        root: PathBuf,
        prefix: String,
        public_imports: Vec<(Vec<String>, simple_parser::ast::ImportTarget, bool)>,
        explicit_targets: Vec<simple_parser::ast::ImportTarget>,
        bare_exports: Vec<String>,
    }

    struct CallableSummary {
        raw: String,
        bare: String,
        mangled: String,
        arity: usize,
        defaults: Option<Vec<Option<simple_parser::ast::Expr>>>,
        return_type: Option<simple_parser::Type>,
        borrowed: Vec<Option<crate::hir::lower::BorrowedParam>>,
    }

    enum ItemSummary {
        Function {
            bodied_runtime: bool,
            public: bool,
            name: String,
            mangled: String,
            arity: usize,
            interface_defaults: Option<(String, Vec<Option<simple_parser::ast::Expr>>)>,
            return_type: Option<simple_parser::Type>,
            borrowed: Vec<Option<crate::hir::lower::BorrowedParam>>,
            readonly: Vec<bool>,
        },
        Class {
            name: String,
            is_value_type: bool,
            type_mangled: String,
            fields: Vec<(String, simple_parser::Type)>,
            field_defaults: Vec<(String, simple_parser::ast::Expr)>,
            mixins: Vec<String>,
            own_methods: HashSet<String>,
            methods: Vec<CallableSummary>,
        },
        Extern {
            name: String,
            public: bool,
            /// Link symbol: the `@extern("runtime", "sym")` target, else `name`.
            link: String,
        },
        ExternClass {
            methods: Vec<(String, String, String, usize)>,
        },
        Data {
            name: String,
            mangled: String,
            literal: Option<simple_parser::ast::Expr>,
        },
        Struct {
            name: String,
            type_mangled: String,
            implements_trait: Option<String>,
            fields: Vec<(String, simple_parser::Type)>,
            field_defaults: Vec<(String, simple_parser::ast::Expr)>,
            methods: Vec<CallableSummary>,
        },
        Enum {
            name: String,
            type_mangled: String,
            runtime_name: String,
            runtime_id: u32,
            variants: Vec<(String, Option<Vec<simple_parser::Type>>)>,
            methods: Vec<CallableSummary>,
            named_variant_fields: Vec<(String, Vec<(String, simple_parser::Type)>)>,
        },
        Mixin {
            name: String,
        },
        Trait {
            name: String,
            method_names: Vec<String>,
            abstract_methods: HashSet<String>,
            concrete_methods: Vec<CallableSummary>,
        },
        Impl {
            type_name: String,
            trait_name: Option<String>,
            own_names: HashSet<String>,
            methods: Vec<CallableSummary>,
        },
        Extend {
            methods: Vec<CallableSummary>,
        },
        TypeAlias {
            name: String,
            ty: simple_parser::Type,
        },
    }

    struct ModuleSummary {
        runtime_shadow_exports: Vec<String>,
        prefix: String,
        items: Vec<ItemSummary>,
        decl_rows: Vec<InterfaceDeclRow>,
        export_metadata: Option<ExportMetadata>,
        // This module's `use` rows: resolve which declaring module an
        // `impl Trait for T` of an imported `T` targets (`inherit_trait_defaults`).
        uses: Vec<(Vec<String>, simple_parser::ast::ImportTarget)>,
    }

    /// Method defaults as an omitting call site may lower them: a bare name of
    /// a scalar-literal `const` of the method's own file becomes that literal
    /// (`imported_call_site_defaults`), as imported free functions already do.
    fn extract_callable_defaults(
        f: &simple_parser::ast::FunctionDef,
        items: &[simple_parser::ast::Node],
        own_consts: &crate::hir::lower::module_lowering::ConstLiteralCensus,
    ) -> Option<Vec<Option<simple_parser::ast::Expr>>> {
        let user_params = if f.params.first().is_some_and(|p| p.name == "self") {
            &f.params[1..]
        } else {
            &f.params[..]
        };
        if user_params.iter().any(|p| p.default.is_some()) {
            Some(crate::hir::lower::module_lowering::imported_call_site_defaults(items, own_consts, user_params))
        } else {
            None
        }
    }

    fn extract_callable_return_type(f: &simple_parser::ast::FunctionDef) -> Option<simple_parser::Type> {
        f.return_type.clone()
    }

    fn extract_method_borrowed(f: &simple_parser::ast::FunctionDef) -> Vec<Option<crate::hir::lower::BorrowedParam>> {
        let user_params = if f.params.first().is_some_and(|p| p.name == "self") {
            &f.params[1..]
        } else {
            &f.params[..]
        };
        crate::hir::Lowerer::borrowed_param_row(user_params, &f.generic_params)
    }

    let target_arch = super::effective_target().arch;
    let mut seen_canonical = HashSet::new();
    let unique_files: Vec<(&PathBuf, &String, PathBuf)> = file_sources
        .iter()
        .filter_map(|(path, source)| {
            let canonical_path = safe_canonicalize(path);
            seen_canonical
                .insert(canonical_path.clone())
                .then_some((path, source, canonical_path))
        })
        .collect();
    let summaries: Vec<ModuleSummary> = unique_files
        .par_iter()
        .map(|(path, source, canonical_path)| {
            let per_file_root = source_root_for_file(path, source_dirs, fallback_root);
            let prefix = module_prefix_from_path(path, &per_file_root);
            let runtime_module_name = enum_runtime_module_name_from_path(path, fallback_root);
            let filtered_source = crate::pipeline::cfg_strip::strip_inactive_cfg_arch_globals(source, target_arch);
            let mut parser = simple_parser::Parser::new(&filtered_source);
            let ast = parser.parse().ok().map(|mut ast| {
                // Keep the arity/return-type map consistent with the codegen unit:
                // drop wrong-arch `@cfg` function variants so a non-target variant
                // does not seed these maps (bug
                // x64_freestanding_cfg_multivariant_misdispatch).
                super::discovery::strip_inactive_cfg_arch_fns(&mut ast, target_arch);
                ast
            });
            let Some(ast) = ast else {
                return ModuleSummary {
                    runtime_shadow_exports: Vec::new(),
                    prefix,
                    items: Vec::new(),
                    decl_rows: Vec::new(),
                    export_metadata: None,
                    uses: Vec::new(),
                };
            };

            // Only a real Simple definition beside a bodied runtime binding needs
            // disambiguation from the C target. Other bodyless ABI twins keep
            // their established native resolution.
            let runtime_targets: std::collections::HashSet<_> = ast.items.iter().filter_map(|node| {
                let simple_parser::ast::Node::Function(f) = node else { return None };
                if f.body.statements.is_empty() { return None; }
                crate::hir::lower::module_lowering::ast_extern_runtime_target(f)
            }).collect();
            let runtime_shadow_exports = ast.items.iter().filter_map(|node| {
                let simple_parser::ast::Node::Function(f) = node else { return None };
                (runtime_targets.contains(&f.name) && !f.body.statements.is_empty()
                    && crate::hir::lower::module_lowering::ast_function_abi_override(f).is_none())
                    .then(|| format!("{prefix}__{}", f.name))
            }).collect();
            let own_consts = crate::hir::lower::module_lowering::const_literal_census(&ast.items);
            let readonly_index = crate::hir::lower::FileReadonlyIndex::from_items(&ast.items);
            let mut items = Vec::new();
            let mut decl_rows: Vec<InterfaceDeclRow> = Vec::new();
            let mut item_metadata = ExportMetadata {
                path: canonical_path.clone(),
                root: per_file_root,
                prefix: prefix.clone(),
                ..Default::default()
            };
            let mut internal_imports = Vec::new();

            for item in &ast.items {
                item_header_rows(&prefix, item, &mut decl_rows);
                match item {
                    simple_parser::ast::Node::UseStmt(u) => {
                        internal_imports.push((u.path.segments.clone(), u.target.clone()));
                    }
                    simple_parser::ast::Node::MultiUse(mu) => {
                        for (path, target) in &mu.imports {
                            internal_imports.push((path.segments.clone(), target.clone()));
                        }
                    }
                    simple_parser::ast::Node::ExportUseStmt(export) => {
                        if export.path.segments.is_empty() {
                            collect_target_names(&export.target, &mut item_metadata.bare_exports);
                        } else {
                            item_metadata.public_imports.push((
                                export.path.segments.clone(),
                                export.target.clone(),
                                false,
                            ));
                            item_metadata.explicit_targets.push(export.target.clone());
                        }
                    }
                    simple_parser::ast::Node::Function(f) => {
                        let interface_defaults = if f.params.iter().any(|p| p.default.is_some()) {
                            Some((
                                format!("{}__{}", prefix, f.name),
                                f.params.iter().map(|p| p.default.clone()).collect(),
                            ))
                        } else {
                            None
                        };
                        let abi_override = crate::hir::lower::module_lowering::ast_function_abi_override(f);
                        let has_abi_override = abi_override.is_some();
                        if matches!(
                            abi_override,
                            Some(crate::hir::lower::module_lowering::AstFnAbiOverride::ExternRuntime(_))
                        ) || !f.body.statements.is_empty()
                        {
                            let bodied_runtime = !f.body.statements.is_empty() && matches!(abi_override,
                                Some(crate::hir::lower::module_lowering::AstFnAbiOverride::ExternRuntime(_)));
                            let mangled = match abi_override {
                                Some(crate::hir::lower::module_lowering::AstFnAbiOverride::ExternRuntime(sym))
                                | Some(crate::hir::lower::module_lowering::AstFnAbiOverride::Export(sym)) => sym,
                                _ => format!("{}__{}", prefix, f.name),
                            };
                            items.push(ItemSummary::Function {
                                bodied_runtime,
                                public: f.visibility.is_public(),
                                name: f.name.clone(),
                                mangled,
                                arity: f.params.len(),
                                interface_defaults,
                                return_type: f.return_type.clone(),
                                borrowed: crate::hir::Lowerer::borrowed_param_row(&f.params, &f.generic_params),
                                readonly: if !has_abi_override {
                                    readonly_index.function_readonly_params(f)
                                } else {
                                    Vec::new()
                                },
                            });
                        } else if let Some((k, v)) = interface_defaults {
                            items.push(ItemSummary::Function {
                                bodied_runtime: false,
                                public: false,
                                name: String::new(),
                                mangled: String::new(),
                                arity: 0,
                                interface_defaults: Some((k, v)),
                                return_type: None,
                                borrowed: Vec::new(),
                                readonly: Vec::new(),
                            });
                        }
                    }
                    simple_parser::ast::Node::Class(c) => {
                        let type_mangled = format!("{}__{}", prefix, c.name);
                        let fields: Vec<(String, simple_parser::Type)> =
                            c.fields.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
                        let field_defaults: Vec<(String, simple_parser::ast::Expr)> = if fields.is_empty() {
                            Vec::new()
                        } else {
                            c.fields
                                .iter()
                                .filter_map(|f| f.default.as_ref().map(|d| (f.name.clone(), d.clone())))
                                .collect()
                        };
                        let own_methods: HashSet<String> = c.methods.iter().map(|m| m.name.clone()).collect();
                        let mixins: Vec<String> = c.mixins.iter().map(|mr| mr.name.clone()).collect();
                        let methods = c
                            .methods
                            .iter()
                            .filter(|m| !m.body.statements.is_empty())
                            .map(|m| CallableSummary {
                                raw: format!("{}.{}", c.name, m.name),
                                bare: m.name.clone(),
                                mangled: sanitize_mangled(format!("{}__{}.{}", prefix, c.name, m.name)),
                                arity: method_arity(m),
                                defaults: extract_callable_defaults(m, &ast.items, &own_consts),
                                return_type: extract_callable_return_type(m),
                                borrowed: extract_method_borrowed(m),
                            })
                            .collect();
                        items.push(ItemSummary::Class {
                            name: c.name.clone(),
                            is_value_type: c.is_value_type,
                            type_mangled,
                            fields,
                            field_defaults,
                            mixins,
                            own_methods,
                            methods,
                        });
                    }
                    simple_parser::ast::Node::Extern(e) => {
                        let link = crate::hir::lower::module_lowering::extern_attribute_link_target(&e.attributes)
                            .unwrap_or_else(|| e.name.clone());
                        items.push(ItemSummary::Extern { name: e.name.clone(), public: e.visibility.is_public(), link });
                    }
                    simple_parser::ast::Node::ExternClass(ec) => {
                        let methods = ec
                            .methods
                            .iter()
                            .map(|m| {
                                let raw = format!("{}.{}", ec.name, m.name);
                                let mangled = sanitize_mangled(format!("{}__{}.{}", prefix, ec.name, m.name));
                                let arity = m.params.len()
                                    + usize::from(!matches!(m.kind, simple_parser::ast::ExternMethodKind::Static));
                                (raw, m.name.clone(), mangled, arity)
                            })
                            .collect();
                        items.push(ItemSummary::ExternClass { methods });
                    }
                    simple_parser::ast::Node::Let(l) => {
                        if let Some(name) = extract_let_name(&l.pattern) {
                            let mangled = format!("{}__{}", prefix, name);
                            let literal = own_consts.get(&(None, name.clone())).cloned().flatten();
                            items.push(ItemSummary::Data { name, mangled, literal });
                        }
                    }
                    simple_parser::ast::Node::Const(c) => {
                        let mangled = format!("{}__{}", prefix, c.name);
                        items.push(ItemSummary::Data {
                            name: c.name.clone(),
                            mangled,
                            literal: own_consts.get(&(None, c.name.clone())).cloned().flatten(),
                        });
                    }
                    simple_parser::ast::Node::Static(s) => {
                        let mangled = format!("{}__{}", prefix, s.name);
                        items.push(ItemSummary::Data {
                            name: s.name.clone(),
                            mangled,
                            literal: None,
                        });
                    }
                    simple_parser::ast::Node::Struct(s) => {
                        let implements_trait = s
                            .attributes
                            .iter()
                            .find(|attribute| attribute.name == "implements")
                            .and_then(|attribute| attribute.args.as_ref())
                            .and_then(|arguments| arguments.first())
                            .and_then(|argument| match argument {
                                simple_parser::ast::Expr::Identifier(name) => Some(name.clone()),
                                _ => None,
                            });
                        let type_mangled = format!("{}__{}", prefix, s.name);
                        let fields: Vec<(String, simple_parser::Type)> =
                            s.fields.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
                        let field_defaults: Vec<(String, simple_parser::ast::Expr)> = if fields.is_empty() {
                            Vec::new()
                        } else {
                            s.fields
                                .iter()
                                .filter_map(|f| f.default.as_ref().map(|d| (f.name.clone(), d.clone())))
                                .collect()
                        };
                        let methods = s
                            .methods
                            .iter()
                            .filter(|m| !m.body.statements.is_empty())
                            .map(|m| CallableSummary {
                                raw: format!("{}.{}", s.name, m.name),
                                bare: m.name.clone(),
                                mangled: sanitize_mangled(format!("{}__{}.{}", prefix, s.name, m.name)),
                                arity: method_arity(m),
                                defaults: extract_callable_defaults(m, &ast.items, &own_consts),
                                return_type: extract_callable_return_type(m),
                                borrowed: extract_method_borrowed(m),
                            })
                            .collect();
                        items.push(ItemSummary::Struct {
                            name: s.name.clone(),
                            type_mangled,
                            implements_trait,
                            fields,
                            field_defaults,
                            methods,
                        });
                    }
                    simple_parser::ast::Node::Enum(e) => {
                        let type_mangled = format!("{}__{}", prefix, e.name);
                        let runtime_name = if runtime_module_name.is_empty() {
                            e.name.clone()
                        } else {
                            format!("{}.{}", runtime_module_name, e.name)
                        };
                        let runtime_id = crate::codegen::shared::enum_runtime_type_id(&runtime_name);
                        let variants: Vec<(String, Option<Vec<simple_parser::Type>>)> = e
                            .variants
                            .iter()
                            .map(|v| {
                                let payload = v
                                    .fields
                                    .as_ref()
                                    .map(|fields| fields.iter().map(|field| field.ty.clone()).collect());
                                (v.name.clone(), payload)
                            })
                            .collect();
                        let methods = e
                            .methods
                            .iter()
                            .filter(|m| !m.body.statements.is_empty())
                            .map(|m| CallableSummary {
                                raw: format!("{}.{}", e.name, m.name),
                                bare: m.name.clone(),
                                mangled: sanitize_mangled(format!("{}__{}.{}", prefix, e.name, m.name)),
                                arity: method_arity(m),
                                defaults: extract_callable_defaults(m, &ast.items, &own_consts),
                                return_type: None,
                                borrowed: extract_method_borrowed(m),
                            })
                            .collect();
                        let mut named_variant_fields = Vec::new();
                        for v in &e.variants {
                            if let Some(ref fields) = v.fields {
                                let named: Vec<(String, simple_parser::Type)> = fields
                                    .iter()
                                    .filter_map(|f| f.name.as_ref().map(|n| (n.clone(), f.ty.clone())))
                                    .collect();
                                if !named.is_empty() {
                                    named_variant_fields.push((v.name.clone(), named));
                                }
                            }
                        }
                        items.push(ItemSummary::Enum {
                            name: e.name.clone(),
                            type_mangled,
                            runtime_name,
                            runtime_id,
                            variants,
                            methods,
                            named_variant_fields,
                        });
                    }
                    simple_parser::ast::Node::Mixin(m) => {
                        items.push(ItemSummary::Mixin { name: m.name.clone() });
                    }
                    simple_parser::ast::Node::Trait(t) => {
                        let method_names = t.methods.iter().map(|m| m.name.clone()).collect();
                        let abstract_methods = t
                            .methods
                            .iter()
                            .filter(|m| m.is_abstract)
                            .map(|m| m.name.clone())
                            .collect();
                        let concrete_methods = t
                            .methods
                            .iter()
                            .filter(|m| has_concrete_body(&m.body))
                            .map(|m| CallableSummary {
                                raw: format!("{}.{}", t.name, m.name),
                                bare: m.name.clone(),
                                mangled: sanitize_mangled(format!("{}__{}.{}", prefix, t.name, m.name)),
                                arity: method_arity(m),
                                defaults: extract_callable_defaults(m, &ast.items, &own_consts),
                                return_type: None,
                                borrowed: extract_method_borrowed(m),
                            })
                            .collect();
                        items.push(ItemSummary::Trait {
                            name: t.name.clone(),
                            method_names,
                            abstract_methods,
                            concrete_methods,
                        });
                    }
                    simple_parser::ast::Node::Impl(imp) => {
                        if let Some(type_name) = crate::hir::lower::Lowerer::impl_target_type_name(&imp.target_type) {
                            let methods = imp
                                .methods
                                .iter()
                                .filter(|m| !m.body.statements.is_empty())
                                .map(|m| CallableSummary {
                                    raw: format!("{}.{}", type_name, m.name),
                                    bare: m.name.clone(),
                                    mangled: sanitize_mangled(format!("{}__{}.{}", prefix, type_name, m.name)),
                                    arity: method_arity(m),
                                    defaults: extract_callable_defaults(m, &ast.items, &own_consts),
                                    return_type: extract_callable_return_type(m),
                                    borrowed: extract_method_borrowed(m),
                                })
                                .collect();
                            items.push(ItemSummary::Impl {
                                type_name,
                                trait_name: imp.trait_name.clone(),
                                own_names: imp.methods.iter().map(|m| m.name.clone()).collect(),
                                methods,
                            });
                        }
                    }
                    simple_parser::ast::Node::Extend(ext) => {
                        let methods = ext
                            .methods
                            .iter()
                            .filter(|m| !m.body.statements.is_empty())
                            .map(|m| CallableSummary {
                                raw: format!("{}.{}", ext.target_type, m.name),
                                bare: m.name.clone(),
                                mangled: sanitize_mangled(format!("{}__{}.{}", prefix, ext.target_type, m.name)),
                                arity: method_arity(m),
                                defaults: extract_callable_defaults(m, &ast.items, &own_consts),
                                return_type: extract_callable_return_type(m),
                                borrowed: extract_method_borrowed(m),
                            })
                            .collect();
                        items.push(ItemSummary::Extend { methods });
                    }
                    simple_parser::ast::Node::TypeAlias(ta) => {
                        items.push(ItemSummary::TypeAlias {
                            name: ta.name.clone(),
                            ty: ta.ty.clone(),
                        });
                    }
                    _ => {}
                }
            }

            item_metadata.bare_exports.sort();
            item_metadata.bare_exports.dedup();
            let uses = internal_imports.clone();
            for (segments, target) in internal_imports {
                if item_metadata
                    .bare_exports
                    .iter()
                    .any(|name| import_target_exports_name(&target, name))
                    || matches!(target, simple_parser::ast::ImportTarget::Glob)
                        && !item_metadata.bare_exports.is_empty()
                {
                    item_metadata.public_imports.push((segments, target, true));
                }
            }

            ModuleSummary {
                runtime_shadow_exports,
                prefix,
                items,
                decl_rows,
                export_metadata: Some(item_metadata),
                uses,
            }
        })
        .collect();

    let mut metadata = Vec::new();
    let merge_return_type =
        |fn_return_types: &mut HashMap<String, simple_parser::Type>, key: String, cap: Option<simple_parser::Type>| {
            if let Some(cap) = cap {
                match fn_return_types.entry(key) {
                    std::collections::hash_map::Entry::Occupied(mut e) => {
                        if e.get() != &cap {
                            e.insert(simple_parser::Type::Simple(String::new()));
                        }
                    }
                    std::collections::hash_map::Entry::Vacant(e) => {
                        e.insert(cap);
                    }
                }
            }
        };
    let merge_callables = |callables: Vec<CallableSummary>,
                           owner_prefix: &str,
                           fn_arities: &mut HashMap<String, usize>,
                           mangled_method_defaults: &mut HashMap<String, Vec<Option<simple_parser::ast::Expr>>>,
                           raw_to_mangled: &mut HashMap<String, Vec<String>>,
                           fn_return_types: &mut HashMap<String, simple_parser::Type>,
                           pending_borrowed_methods: &mut Vec<(String, String, Vec<Option<crate::hir::lower::BorrowedParam>>)>| {
        for c in callables {
            fn_arities.insert(c.mangled.clone(), c.arity);
            if let Some(defaults) = c.defaults {
                mangled_method_defaults.insert(c.mangled.clone(), defaults);
            }
            if c.borrowed.iter().any(Option::is_some) {
                pending_borrowed_methods.push((owner_prefix.to_string(), c.mangled.clone(), c.borrowed));
            }
            raw_to_mangled.entry(c.bare).or_default().push(c.mangled.clone());
            raw_to_mangled.entry(c.raw.clone()).or_default().push(c.mangled);
            merge_return_type(fn_return_types, c.raw, c.return_type);
        }
    };

    for ((path, _, canonical_path), summary) in unique_files.iter().zip(summaries) {
        runtime_shadow_exports.extend(summary.runtime_shadow_exports);
        let prefix = summary.prefix;
        module_uses.insert(prefix.clone(), summary.uses);
        // `path` is the exact declaration identity used by the resolver in
        // normal builds; retain its canonical spelling too for callers that
        // canonicalize before handing it to the HIR lowerer.
        struct_module_owners.insert((*path).clone(), prefix.clone());
        struct_module_owners.insert(canonical_path.clone(), prefix.clone());

        for item in summary.items {
            match item {
                ItemSummary::Function {
                    bodied_runtime,
                    public,
                    name,
                    mangled,
                    arity,
                    interface_defaults,
                    return_type,
                    borrowed,
                    readonly,
                } => {
                    if bodied_runtime {
                        // A bare C symbol has no module segment. Preserve the
                        // provider for selective, glob and forwarded imports.
                        owner_sets.entry(prefix.clone()).or_default()
                            .entry(name.clone()).or_default().insert(mangled.clone());
                    }
                    if let Some((key, defaults)) = interface_defaults {
                        interface_param_defaults.insert(key, defaults);
                    }
                    if !mangled.is_empty() {
                        free_fn_symbols.insert(mangled.clone());
                        if public {
                            public_fn_symbols.insert(mangled.clone());
                        }
                        fn_arities.insert(mangled.clone(), arity);
                        raw_to_mangled.entry(name.clone()).or_default().push(mangled.clone());
                        if borrowed.iter().any(Option::is_some) {
                            pending_borrowed_functions.push((prefix.clone(), mangled.clone(), borrowed));
                        }
                        if readonly.iter().any(|&b| b) {
                            match readonly_params.get_mut(&mangled) {
                                Some(existing) => existing.clear(),
                                None => {
                                    readonly_params.insert(mangled.clone(), readonly);
                                }
                            }
                        } else {
                            readonly_params.insert(mangled.clone(), Vec::new());
                        }
                        if let Some(cap) = return_type {
                            fn_return_types.insert(mangled, cap.clone());
                            merge_return_type(&mut fn_return_types, name, Some(cap));
                        }
                    }
                }
                ItemSummary::Class {
                    name,
                    is_value_type,
                    type_mangled,
                    fields,
                    field_defaults,
                    mixins,
                    own_methods,
                    methods,
                } => {
                    record_value_kind(&mut value_kinds, &name, is_value_type);
                    owned_value_kinds.insert((prefix.clone(), name.clone()), is_value_type);
                    type_raw_to_mangled
                        .entry(name.clone())
                        .or_default()
                        .push(type_mangled.clone());
                    raw_to_mangled.entry(name.clone()).or_default().push(type_mangled.clone());
                    data_exports.insert(type_mangled);
                    if !fields.is_empty() {
                        record_struct_fields(
                            &mut struct_defs,
                            &mut unique_struct_owners,
                            &mut duplicate_struct_defs,
                            &prefix,
                            &name,
                            fields,
                        );
                        if !field_defaults.is_empty() {
                            let canonical_owner = format!("{prefix}__{name}");
                            if !struct_field_defaults.contains_key(&canonical_owner) {
                                let defaults: std::collections::HashMap<String, simple_parser::ast::Expr> =
                                    field_defaults.into_iter().collect();
                                struct_field_defaults.insert(canonical_owner, defaults);
                            }
                        }
                    }
                    type_method_sources.push((prefix.clone(), name.clone(), own_methods.clone()));
                    for mixin_name in mixins {
                        pending_class_with.push((prefix.clone(), name.clone(), mixin_name, own_methods.clone()));
                    }
                    merge_callables(
                        methods,
                        &prefix,
                        &mut fn_arities,
                        &mut mangled_method_defaults,
                        &mut raw_to_mangled,
                        &mut fn_return_types,
                        &mut pending_borrowed_methods,
                    );
                }
                ItemSummary::Extern { name, public, link } => {
                    free_fn_symbols.insert(link.clone());
                    if public {
                        public_fn_symbols.insert(link.clone());
                    }
                    if link == name {
                        raw_to_mangled.entry(name).or_default().push(link);
                    } else if public {
                        owner_sets.entry(prefix.clone()).or_default()
                            .entry(name.clone()).or_default().insert(link.clone());
                        raw_to_mangled.entry(name).or_default().push(link);
                    }
                    // A private alias binds through selective HIR imports.
                    // A build-wide bare fallback would publish it to every unit.
                }
                ItemSummary::ExternClass { methods } => {
                    for (raw, bare, mangled, arity) in methods {
                        fn_arities.insert(mangled.clone(), arity);
                        raw_to_mangled.entry(raw).or_default().push(mangled.clone());
                        raw_to_mangled.entry(bare).or_default().push(mangled);
                    }
                }
                ItemSummary::Data { name, mangled, literal } => {
                    if let Some(literal) = literal {
                        data_literals.insert(mangled.clone(), literal);
                    }
                    raw_to_mangled.entry(name).or_default().push(mangled.clone());
                    data_exports.insert(mangled.clone());
                    global_data_symbols.insert(mangled);
                }
                ItemSummary::Struct {
                    name,
                    type_mangled,
                    implements_trait,
                    fields,
                    field_defaults,
                    methods,
                } => {
                    record_value_kind(&mut value_kinds, &name, true);
                    owned_value_kinds.insert((prefix.clone(), name.clone()), true);
                    type_raw_to_mangled
                        .entry(name.clone())
                        .or_default()
                        .push(type_mangled.clone());
                    type_method_sources.push((prefix.clone(), name.clone(), methods.iter().map(|m| m.bare.clone()).collect()));
                    if let Some(trait_name) = implements_trait {
                        let own_names = methods.iter().map(|m| m.bare.clone()).collect();
                        pending_inherited_defaults.push((prefix.clone(), name.clone(), trait_name.clone(), own_names));
                        pending_vtable_impls.push((prefix.clone(), name.clone(), trait_name));
                    }
                    raw_to_mangled.entry(name.clone()).or_default().push(type_mangled.clone());
                    data_exports.insert(type_mangled);
                    if !fields.is_empty() {
                        record_struct_fields(
                            &mut struct_defs,
                            &mut unique_struct_owners,
                            &mut duplicate_struct_defs,
                            &prefix,
                            &name,
                            fields,
                        );
                        if !field_defaults.is_empty() {
                            let canonical_owner = format!("{prefix}__{name}");
                            if !struct_field_defaults.contains_key(&canonical_owner) {
                                let defaults: std::collections::HashMap<String, simple_parser::ast::Expr> =
                                    field_defaults.into_iter().collect();
                                struct_field_defaults.insert(canonical_owner, defaults);
                            }
                        }
                    }
                    merge_callables(
                        methods,
                        &prefix,
                        &mut fn_arities,
                        &mut mangled_method_defaults,
                        &mut raw_to_mangled,
                        &mut fn_return_types,
                        &mut pending_borrowed_methods,
                    );
                }
                ItemSummary::Enum {
                    name,
                    type_mangled,
                    runtime_name,
                    runtime_id,
                    mut variants,
                    methods,
                    named_variant_fields,
                } => {
                    if let Some(existing) = enum_runtime_id_names.get(&runtime_id) {
                        if existing != &runtime_name && enum_runtime_collision.is_none() {
                            enum_runtime_collision = Some(format!(
                                "enum runtime ID collision: '{}' and '{}'",
                                existing, runtime_name
                            ));
                        }
                    } else {
                        enum_runtime_id_names.insert(runtime_id, runtime_name.clone());
                    }
                    enum_runtime_names.insert(type_mangled.clone(), runtime_name);
                    owned_value_kinds.insert((prefix.clone(), name.clone()), false);
                    type_raw_to_mangled
                        .entry(name.clone())
                        .or_default()
                        .push(type_mangled.clone());
                    raw_to_mangled.entry(name.clone()).or_default().push(type_mangled.clone());
                    data_exports.insert(type_mangled);
                    if enum_defs.contains_key(&name) {
                        duplicate_enum_defs.insert(name.clone());
                    }
                    let entry = enum_defs.entry(name.clone()).or_default();
                    if duplicate_enum_defs.contains(&name) {
                        let erase_payload = |payload: &mut Option<Vec<simple_parser::Type>>| {
                            if let Some(fields) = payload {
                                for field in fields {
                                    *field = simple_parser::Type::Simple("Any".to_string());
                                }
                            }
                        };
                        for (_, payload) in entry.iter_mut() {
                            erase_payload(payload);
                        }
                        for (_, payload) in variants.iter_mut() {
                            erase_payload(payload);
                        }
                    }
                    for (variant_name, variant_payload) in variants {
                        if let Some((_, existing_payload)) = entry.iter_mut().find(|(vn, _)| vn == &variant_name) {
                            let conflicting_payload_len = match (&*existing_payload, &variant_payload) {
                                (None, None) => None,
                                (Some(left), Some(right)) => Some(left.len().max(right.len())),
                                (Some(fields), None) | (None, Some(fields)) => Some(fields.len().max(1)),
                            };
                            if let Some(len) = conflicting_payload_len {
                                *existing_payload = Some(vec![simple_parser::Type::Simple("Any".to_string()); len]);
                            }
                        } else {
                            entry.push((variant_name, variant_payload));
                        }
                    }
                    for c in methods {
                        fn_arities.insert(c.mangled.clone(), c.arity);
                        if let Some(defaults) = c.defaults {
                            mangled_method_defaults.entry(c.mangled.clone()).or_insert(defaults);
                        }
                        if c.borrowed.iter().any(Option::is_some) {
                            pending_borrowed_methods.push((prefix.clone(), c.mangled.clone(), c.borrowed));
                        }
                        raw_to_mangled.entry(c.bare).or_default().push(c.mangled.clone());
                        raw_to_mangled.entry(c.raw).or_default().push(c.mangled);
                    }
                    for (vname, named) in named_variant_fields {
                        record_struct_fields(
                            &mut struct_defs,
                            &mut unique_struct_owners,
                            &mut duplicate_struct_defs,
                            &prefix,
                            &vname,
                            named,
                        );
                    }
                }
                ItemSummary::Mixin { name } => {
                    mixin_def_names.insert(name);
                }
                ItemSummary::Trait {
                    name,
                    method_names,
                    abstract_methods,
                    concrete_methods,
                } => {
                    trait_def_names.insert(name.clone());
                    owned_value_kinds.insert((prefix.clone(), name.clone()), false);
                    type_raw_to_mangled
                        .entry(name.clone())
                        .or_default()
                        .push(format!("{prefix}__{name}"));
                    trait_method_names.extend(method_names);
                    trait_default_methods
                        .entry(name.clone())
                        .or_default()
                        .push(concrete_methods.iter().map(|c| (c.bare.clone(), c.arity, c.defaults.clone())).collect());
                    trait_abstract_methods.entry(name).or_default().push(abstract_methods);
                    for c in concrete_methods {
                        fn_arities.insert(c.mangled.clone(), c.arity);
                        if let Some(defaults) = c.defaults {
                            mangled_method_defaults.entry(c.mangled.clone()).or_insert(defaults);
                        }
                        if c.borrowed.iter().any(Option::is_some) {
                            pending_borrowed_methods.push((prefix.clone(), c.mangled.clone(), c.borrowed));
                        }
                        raw_to_mangled.entry(c.bare).or_default().push(c.mangled.clone());
                        raw_to_mangled.entry(c.raw).or_default().push(c.mangled);
                    }
                }
                ItemSummary::Impl {
                    type_name,
                    trait_name,
                    own_names,
                    methods,
                } => {
                    type_method_sources.push((prefix.clone(), type_name.clone(), own_names.clone()));
                    if let Some(trait_name) = trait_name {
                        pending_inherited_defaults.push((prefix.clone(), type_name.clone(), trait_name.clone(), own_names));
                        let implementations = trait_impls.entry(trait_name.clone()).or_default();
                        if !implementations.iter().any(|candidate| candidate == &type_name) {
                            implementations.push(type_name.clone());
                        }
                        pending_vtable_impls.push((prefix.clone(), type_name, trait_name));
                    }
                    merge_callables(
                        methods,
                        &prefix,
                        &mut fn_arities,
                        &mut mangled_method_defaults,
                        &mut raw_to_mangled,
                        &mut fn_return_types,
                        &mut pending_borrowed_methods,
                    );
                }
                ItemSummary::Extend { methods } => {
                    merge_callables(
                        methods,
                        &prefix,
                        &mut fn_arities,
                        &mut mangled_method_defaults,
                        &mut raw_to_mangled,
                        &mut fn_return_types,
                        &mut pending_borrowed_methods,
                    );
                }
                ItemSummary::TypeAlias { name, ty } => {
                    type_raw_to_mangled
                        .entry(name.clone())
                        .or_default()
                        .push(format!("{prefix}__{name}"));
                    type_aliases.insert((prefix.clone(), name), ty);
                }
            }
        }
        interface_decls.extend(summary.decl_rows);
        if let Some(item_metadata) = summary.export_metadata {
            metadata.push(item_metadata);
        }
    }

    // Resolve `map` and `ambiguous` before dropping unused temporaries.
    let mut map = std::collections::HashMap::new();
    let mut ambiguous = std::collections::HashSet::new();
    for (raw, mangled_list) in &raw_to_mangled {
        if mangled_list.len() == 1 {
            map.insert(raw.clone(), mangled_list[0].clone());
        } else {
            ambiguous.insert(raw.clone());
            // Never serve a private (underscore-prefixed) helper across modules
            // on an ambiguous bare name: first-wins here bound test_config's
            // `.index_of() ?? -1` lowering to devhub__cmd_storage___index_of
            // (wrong module, wrong signature: ([text],text) walked a text as an
            // array) and SIGSEGV'd every `simple test` on the stage-4 full CLI.
            // Public ambiguous names keep first-wins until all consumers check
            // the `ambiguous` set.
            if !raw.starts_with('_') {
                // Prefer an extern identity binding over first-wins file order.
                // `Node::Extern` registers `name -> name` (the module asks for
                // the exact link symbol); a class method registers the same
                // BARE name towards its mangled `Owner.method`. When both are
                // present the callee is ambiguous, and pure file-order
                // first-wins bound path_identity's libc `free` to
                // RtStringBuilder.free whenever the builder module sorted
                // first — the freed "/home/..." path pointer then crashed
                // rt_string_builder_free at candidate startup
                // (bootstrap_imported_free_method_rebind_2026_10_12, #3352).
                // An explicit extern declaration is stronger evidence than a
                // same-named method's bare-name fallback, so it wins
                // regardless of module order. No extern identity among the
                // candidates keeps the historical first-wins behavior.
                let preferred = mangled_list
                    .iter()
                    .find(|candidate| candidate.as_str() == raw.as_str())
                    .unwrap_or(&mangled_list[0]);
                map.insert(raw.clone(), preferred.clone());
            }
        }
    }
    metadata.sort_by(|a, b| a.path.cmp(&b.path));

    // Owner resolution has two parts: a forwarded lookup through `owner_sets`
    // (which grows across fixed-point iterations) and a match against
    // `raw_to_mangled` (constant for the whole build). A single glob
    // `export use x.*` expands to every symbol name in the closure, so the
    // constant part -- ~99.9% of the ~5M bindings the fixed point visits on
    // the bootstrap closure -- is computed exactly once per binding, in
    // parallel, and only the forwarded lookups repeat below. Collecting an
    // indexed `par_iter` preserves order, so the fixed point visits imports
    // and bindings in the same sequence as the serial loop it replaces.
    struct PreparedImport<'a> {
        item: &'a ExportMetadata,
        expected_prefix: String,
        stripped_prefix: Option<String>,
        bindings: Vec<(String, String, std::collections::BTreeSet<String>)>,
    }
    let import_refs: Vec<(&ExportMetadata, &(Vec<String>, simple_parser::ast::ImportTarget, bool))> = metadata
        .iter()
        .flat_map(|item| item.public_imports.iter().map(move |import| (item, import)))
        .collect();
    let prepared_imports: Vec<PreparedImport<'_>> = import_refs
        .par_iter()
        .map(|(item, (segments, target, bare_only))| {
            let norm_segments: Vec<&str> = segments
                .iter()
                .map(|s| if s == "std" { "lib" } else { s.as_str() })
                .collect();
            let mut bindings = Vec::new();
            collect_target_bindings(target, &mut bindings);
            if matches!(target, simple_parser::ast::ImportTarget::Glob) {
                let names: Vec<String> = if *bare_only {
                    item.bare_exports.clone()
                } else {
                    raw_to_mangled
                        .iter()
                        .filter(|(name, candidates)| {
                            !name.starts_with('_')
                                || (name.len() > 1
                                    && !name.contains('.')
                                    && candidates
                                        .iter()
                                        .any(|c| global_data_symbols.contains(c) && !free_fn_symbols.contains(c)))
                        })
                        .map(|(name, _)| name.clone())
                        .collect()
                };
                bindings.extend(names.into_iter().map(|name| (name.clone(), name)));
            }
            let bindings = bindings
                .into_iter()
                .filter(|(public_name, _)| !*bare_only || item.bare_exports.contains(public_name))
                .map(|(public_name, source_name)| {
                    let mut owners = mangled_import_owner_candidates(&source_name, &norm_segments, &raw_to_mangled);
                    if matches!(target, simple_parser::ast::ImportTarget::Glob) && source_name.starts_with('_') {
                        owners.retain(|owner| global_data_symbols.contains(owner) && !free_fn_symbols.contains(owner));
                    }
                    (public_name, source_name, owners)
                })
                .collect();
            PreparedImport {
                item,
                expected_prefix: norm_segments.join("__"),
                stripped_prefix: (norm_segments.len() > 1).then(|| norm_segments[1..].join("__")),
                bindings,
            }
        })
        .collect();

    // Keyed prefix -> public name -> owners (the same `(prefix, name)` order as
    // one flat map) so the per-binding lookups borrow `&str` keys instead of
    // allocating a `(String, String)` tuple for each of them.
    type OwnerSets =
        std::collections::BTreeMap<String, std::collections::BTreeMap<String, std::collections::BTreeSet<String>>>;
    fn forwarded_owners(owner_sets: &OwnerSets, prefix: &str, name: &str) -> Vec<String> {
        owner_sets
            .get(prefix)
            .and_then(|names| names.get(name))
            .map(|owners| owners.iter().cloned().collect())
            .unwrap_or_default()
    }
    for _ in 0..=metadata.len() {
        let mut changed = false;
        for prepared in &prepared_imports {
            for (public_name, source_name, static_owners) in &prepared.bindings {
                let mut forwarded = forwarded_owners(&owner_sets, &prepared.expected_prefix, source_name);
                if let Some(stripped_prefix) = &prepared.stripped_prefix {
                    forwarded.extend(forwarded_owners(&owner_sets, stripped_prefix, source_name));
                }
                // An empty owner set never changes the fixed point and every
                // consumer below drops it (`owners.len() == 1`), so it is not
                // materialized as an entry.
                if static_owners.is_empty() && forwarded.is_empty() {
                    continue;
                }
                let entry = owner_sets
                    .entry(prepared.item.prefix.clone())
                    .or_default()
                    .entry(public_name.clone())
                    .or_default();
                let before = entry.len();
                entry.extend(static_owners.iter().cloned());
                entry.extend(forwarded);
                changed |= entry.len() != before;
            }
        }
        if !changed {
            break;
        }
    }
    let owner_sets: std::collections::BTreeMap<(String, String), std::collections::BTreeSet<String>> = owner_sets
        .into_iter()
        .flat_map(|(prefix, names)| {
            names
                .into_iter()
                .map(move |(name, owners)| ((prefix.clone(), name), owners))
        })
        .collect();

    let mut package_owner_sets = std::collections::BTreeMap::new();
    for item in metadata
        .iter()
        .filter(|item| item.path.file_name().is_some_and(|name| name == "__init__.spl"))
    {
        let Some(parent) = item.path.parent() else { continue };
        let package_prefix = module_prefix_from_path(parent, &item.root);
        for name in &item.bare_exports {
            let mut explicit = std::collections::BTreeSet::new();
            let mut implicit = std::collections::BTreeSet::new();
            for sibling in metadata.iter().filter(|candidate| {
                candidate.path.parent() == Some(parent)
                    && candidate.path.file_name().is_some_and(|file| file != "__init__.spl")
            }) {
                let expected = sanitize_mangled(format!("{}__{}", sibling.prefix, name));
                if raw_to_mangled
                    .get(name)
                    .is_some_and(|candidates| candidates.iter().any(|candidate| candidate == &expected))
                {
                    if sibling.bare_exports.contains(name) {
                        explicit.insert(expected);
                    } else {
                        implicit.insert(expected);
                    }
                }
                if let Some(owners) = owner_sets.get(&(sibling.prefix.clone(), name.clone())) {
                    if sibling.bare_exports.contains(name)
                        || sibling
                            .explicit_targets
                            .iter()
                            .any(|target| import_target_exports_name(target, name))
                    {
                        explicit.extend(owners.iter().cloned());
                    }
                }
            }
            package_owner_sets.insert(
                (package_prefix.clone(), name.clone()),
                if explicit.is_empty() { implicit } else { explicit },
            );
        }
    }

    let mut re_exports: std::collections::HashMap<String, std::collections::HashMap<String, String>> =
        std::collections::HashMap::new();
    for ((prefix, name), owners) in owner_sets.into_iter().chain(package_owner_sets) {
        if owners.len() == 1 {
            re_exports
                .entry(prefix)
                .or_default()
                .insert(name, owners.into_iter().next().unwrap());
        }
    }

    // `class Name with Trait:` is a trait implementation when the name is a
    // trait (not a mixin). HIR records it (`record_class_with_trait_impls`) only
    // when the class defines every abstract method of the selected trait, so
    // this side must be the MORE permissive one: if same-named traits exist,
    // require only the methods abstract in ALL of them. A class HIR declines is
    // then marked here and fails the link on its undefined vtable symbol --
    // never the reverse (a vtable-less object behind a virtual call).
    // One vtable header per object: only a class whose `with` clause names
    // exactly one non-mixin entry, and that has no explicit `impl Trait for`,
    // qualifies (same rule as HIR).
    let mut with_entry_counts: HashMap<(String, String), usize> = HashMap::new();
    for (class_prefix, class_name, name, _) in &pending_class_with {
        if !mixin_def_names.contains(name) {
            *with_entry_counts.entry((class_prefix.clone(), class_name.clone())).or_default() += 1;
        }
    }
    let explicitly_implemented: HashSet<String> = trait_impls.values().flatten().cloned().collect();
    for (class_prefix, class_name, trait_name, own_methods) in pending_class_with {
        if mixin_def_names.contains(&trait_name)
            || with_entry_counts.get(&(class_prefix.clone(), class_name.clone())) != Some(&1)
            || explicitly_implemented.contains(&class_name)
        {
            continue;
        }
        let Some(abstract_sets) = trait_abstract_methods.get(&trait_name) else { continue };
        let satisfies_common_required = abstract_sets
            .first()
            .into_iter()
            .flatten()
            .filter(|method| abstract_sets.iter().all(|set| set.contains(*method)))
            .all(|method| own_methods.contains(method));
        if !satisfies_common_required {
            continue;
        }
        let implementations = trait_impls.entry(trait_name.clone()).or_default();
        if !implementations.iter().any(|candidate| candidate == &class_name) {
            implementations.push(class_name.clone());
        }
        pending_inherited_defaults.push((class_prefix.clone(), class_name.clone(), trait_name.clone(), own_methods));
        pending_vtable_impls.push((class_prefix, class_name, trait_name));
    }

    let inherited_default_symbols = inherit_trait_defaults(
        pending_inherited_defaults,
        &trait_default_methods,
        &type_method_sources,
        &module_uses,
        &re_exports,
        &mut fn_arities,
        &mut mangled_method_defaults,
        &mut raw_to_mangled,
    );

    // Resolve trait-impl target ownership after every class/struct definition
    // has been scanned. Split `impl Trait for Type` files are common, so the
    // impl file's module prefix is not necessarily the concrete type owner.
    let mut resolved_vtable_entries: Vec<(String, String, String)> = Vec::new();
    for (impl_prefix, type_name, trait_name) in pending_vtable_impls {
        // MIR lowering only records a vtable_impls entry when the trait has a
        // trait_infos definition, so an `impl Trait for Type` whose trait is
        // declared nowhere in the project never EMITS a vtable. Marking the
        // type vtable-bearing here would emit dangling references at every
        // StructInit (undefined __vtable__..__for__Backend, 2026-07-24). No
        // dispatch site can hold slot numbers for an undefined trait, so
        // skipping is the consistent side.
        if !trait_def_names.contains(&trait_name) {
            continue;
        }
        let suffix = format!("__{type_name}");
        let mut candidates: Vec<String> = raw_to_mangled
            .get(&type_name)
            .into_iter()
            .flatten()
            .filter(|candidate| candidate.ends_with(&suffix) && data_exports.contains(candidate.as_str()))
            .cloned()
            .collect();
        candidates.sort();
        candidates.dedup();
        let local_candidate = format!("{impl_prefix}__{type_name}");
        let owner = if candidates.iter().any(|candidate| candidate == &local_candidate) {
            local_candidate
        } else if candidates.len() == 1 {
            candidates.remove(0)
        } else {
            // Preserve legacy ownership for unresolved/generic impl targets;
            // ambiguous imported construction remains fail-closed later.
            local_candidate
        };
        let table_sym = sanitize_mangled(format!("__vtable__{owner}__for__{trait_name}"));
        vtable_type_owners.insert(owner.clone());
        vtable_symbols
            .entry(owner.clone())
            .or_insert_with(|| table_sym.clone());
        resolved_vtable_entries.push((owner, trait_name, table_sym));
    }
    for (owner, trait_name, table_sym) in resolved_vtable_entries {
        let Some(header_sym) = vtable_symbols.get(&owner) else {
            continue;
        };
        if header_sym != &table_sym {
            let entry = vtable_trait_redirects.entry(trait_name).or_default();
            let pair = (header_sym.clone(), table_sym);
            if !entry.contains(&pair) {
                entry.push(pair);
            }
        }
    }

    // Hardcode critical logging symbols
    let logger_debug = sanitize_mangled("compiler__common__config__Logger.debug".to_string());
    map.entry("Logger.debug".to_string())
        .or_insert_with(|| logger_debug.clone());
    map.entry("debug".to_string()).or_insert_with(|| logger_debug.clone());

    let logger_trace = sanitize_mangled("compiler__common__config__Logger.trace".to_string());
    map.entry("Logger.trace".to_string())
        .or_insert_with(|| logger_trace.clone());
    map.entry("trace".to_string()).or_insert_with(|| logger_trace.clone());

    let boot_debug = sanitize_mangled("compiler__driver__driver_types__BootLogger.debug".to_string());
    map.entry("BootLogger.debug".to_string())
        .or_insert_with(|| boot_debug.clone());

    let boot_trace = sanitize_mangled("compiler__driver__driver_types__BootLogger.trace".to_string());
    map.entry("BootLogger.trace".to_string())
        .or_insert_with(|| boot_trace.clone());

    let driver_compile = sanitize_mangled("compiler__driver__driver__CompilerDriver.compile".to_string());
    map.entry("CompilerDriver.compile".to_string())
        .or_insert_with(|| driver_compile.clone());

    let compile_result_get_errors =
        sanitize_mangled("compiler__driver__driver_types__CompileResult.get_errors".to_string());
    map.entry("CompileResult.get_errors".to_string())
        .or_insert_with(|| compile_result_get_errors.clone());
    map.entry("get_errors".to_string())
        .or_insert_with(|| compile_result_get_errors.clone());

    borrowed_params.value_kinds = value_kinds.into_iter().filter_map(|(name, kind)| Some((name, kind?))).collect();
    let module_public_imports: HashMap<String, Vec<(Vec<String>, simple_parser::ast::ImportTarget)>> = metadata
        .iter()
        .map(|item| {
            let rows = item
                .public_imports
                .iter()
                .map(|(segments, target, _)| (segments.clone(), target.clone()))
                .collect();
            (item.prefix.clone(), rows)
        })
        .collect();
    let resolve_borrowed_row = |callee_prefix: &str, row: Vec<Option<crate::hir::lower::BorrowedParam>>| {
        row.into_iter()
            .map(|slot| {
                slot.map(|param| match param {
                    crate::hir::lower::BorrowedParam::Named(name) => resolve_borrowed_param_in_module(
                        callee_prefix,
                        &name,
                        &name,
                        &owned_value_kinds,
                        &type_aliases,
                        &module_uses,
                        &module_public_imports,
                        &type_raw_to_mangled,
                        &re_exports,
                        &borrowed_params.value_kinds,
                        &mut HashSet::new(),
                    ),
                    other => other,
                })
            })
            .collect()
    };
    for (callee_prefix, mangled, row) in pending_borrowed_functions {
        borrowed_params
            .functions
            .insert(mangled, resolve_borrowed_row(&callee_prefix, row));
    }
    for (callee_prefix, mangled, row) in pending_borrowed_methods {
        borrowed_params
            .methods
            .insert(mangled, resolve_borrowed_row(&callee_prefix, row));
    }

    // A bare payload owner that has multiple definitions is not safe to
    // resolve through the global name table. Erase the whole field, including
    // nested wrappers, so discovery order cannot invent an owner.
    let duplicate_enum_names = duplicate_enum_defs.clone();
    let mut ambiguous_type_owners = duplicate_enum_defs;
    ambiguous_type_owners.extend(duplicate_struct_defs.keys().cloned());
    for variants in enum_defs.values_mut() {
        for (_, payload) in variants {
            if let Some(fields) = payload {
                for field in fields {
                    if type_mentions_ambiguous_owner(field, &ambiguous_type_owners) {
                        *field = simple_parser::Type::Simple("Any".to_string());
                    }
                }
            }
        }
    }

    // Drop ambiguous (empty-name sentinel) entries before returning.
    fn_return_types.retain(|_, ty| !matches!(ty, simple_parser::Type::Simple(s) if s.is_empty()));
    readonly_params.retain(|_, row| !row.is_empty());
    // Match the same unique symbol selected for native linkage. Never borrow
    // defaults from another type with the same bare owner/method name.
    let method_param_defaults = raw_to_mangled.iter().filter_map(|(raw, owners)| {
        if !raw.contains('.') || owners.len() != 1 { return None; }
        mangled_method_defaults.get(&owners[0]).map(|defaults| (raw.clone(), defaults.clone()))
    }).collect();
    interface_param_defaults.extend(mangled_method_defaults.iter().map(|(k, v)| (k.clone(), v.clone())));
    ImportMapResult {
        runtime_shadow_exports,
        method_param_defaults,
        inherited_default_symbols,
        interface_param_defaults,
        interface_decls,
        map,
        ambiguous,
        all_mangled: raw_to_mangled,
        re_exports,
        trait_impls,
        trait_method_names,
        vtable_type_owners,
        vtable_symbols,
        vtable_trait_redirects,
        struct_defs,
        struct_field_defaults,
        unique_struct_owners,
        struct_module_owners,
        duplicate_struct_defs,
        enum_defs,
        duplicate_enum_names,
        enum_runtime_names,
        enum_runtime_collision,
        data_exports,
        global_data_symbols,
        data_literals,
        free_fn_symbols,
        public_fn_symbols,
        fn_arities,
        fn_return_types,
        borrowed_params,
        readonly_params,
    }
}

fn type_mentions_ambiguous_owner(ty: &simple_parser::Type, ambiguous: &std::collections::HashSet<String>) -> bool {
    use simple_parser::Type;

    match ty {
        Type::Simple(name) | Type::DynTrait(name) | Type::UnitWithRepr { name, .. } => ambiguous.contains(name),
        Type::Generic { name, args } => {
            ambiguous.contains(name) || args.iter().any(|arg| type_mentions_ambiguous_owner(arg, ambiguous))
        }
        Type::Capability { inner, .. }
        | Type::Pointer { inner, .. }
        | Type::Optional(inner)
        | Type::Array { element: inner, .. }
        | Type::Simd { element: inner, .. } => type_mentions_ambiguous_owner(inner, ambiguous),
        Type::Tuple(fields) | Type::Union(fields) => fields
            .iter()
            .any(|field| type_mentions_ambiguous_owner(field, ambiguous)),
        Type::LabeledTuple(fields) => fields
            .iter()
            .any(|field| type_mentions_ambiguous_owner(&field.ty, ambiguous)),
        Type::Function { params, ret } => {
            params
                .iter()
                .any(|param| type_mentions_ambiguous_owner(param, ambiguous))
                || ret
                    .as_deref()
                    .is_some_and(|ret| type_mentions_ambiguous_owner(ret, ambiguous))
        }
        Type::Constructor { target, args } => {
            type_mentions_ambiguous_owner(target, ambiguous)
                || args
                    .as_ref()
                    .is_some_and(|args| args.iter().any(|arg| type_mentions_ambiguous_owner(arg, ambiguous)))
        }
        Type::TypeBinding { value, .. } => type_mentions_ambiguous_owner(value, ambiguous),
        Type::SelfType | Type::ConstKeySet { .. } | Type::DependentKeys { .. } => false,
    }
}

/// Record a type's declared field `= default` expressions under the same
/// canonical owner key `record_struct_fields` uses (first definition wins).
fn record_struct_field_defaults<'a>(
    struct_field_defaults: &mut std::collections::HashMap<String, std::collections::HashMap<String, simple_parser::ast::Expr>>,
    module_prefix: &str,
    name: &str,
    fields: impl Iterator<Item = (&'a String, &'a Option<simple_parser::ast::Expr>)>,
) {
    let owner = format!("{}__{}", module_prefix, name);
    if struct_field_defaults.contains_key(&owner) {
        return;
    }
    let defaults: std::collections::HashMap<String, simple_parser::ast::Expr> = fields
        .filter_map(|(field_name, default)| default.as_ref().map(|d| (field_name.clone(), d.clone())))
        .collect();
    if !defaults.is_empty() {
        struct_field_defaults.insert(owner, defaults);
    }
}

/// Two kinds under one name leave `None`.
fn record_value_kind(kinds: &mut std::collections::HashMap<String, Option<bool>>, name: &str, is_value: bool) {
    let kind = kinds.entry(name.to_string()).or_insert(Some(is_value));
    if *kind != Some(is_value) {
        *kind = None;
    }
}

/// Resolve a callee's `&mut Named` parameter in the callee's own module,
/// following local structs/classes/enums/type aliases and imported types/aliases
/// (including `as` renames and facade re-exports) instead of relying on a flat
/// project-wide bare-name map.
/// Bug: `seed_native_mut_reference_to_aliased_struct_stops_2026-12-25`
#[allow(clippy::too_many_arguments)]
fn resolve_borrowed_param_in_module(
    module_prefix: &str,
    name: &str,
    original_name: &str,
    owned_value_kinds: &std::collections::HashMap<(String, String), bool>,
    type_aliases: &std::collections::HashMap<(String, String), simple_parser::Type>,
    module_uses: &std::collections::HashMap<String, Vec<(Vec<String>, simple_parser::ast::ImportTarget)>>,
    module_public_imports: &std::collections::HashMap<String, Vec<(Vec<String>, simple_parser::ast::ImportTarget)>>,
    type_raw_to_mangled: &std::collections::HashMap<String, Vec<String>>,
    re_exports: &std::collections::HashMap<String, std::collections::HashMap<String, String>>,
    fallback_value_kinds: &std::collections::HashMap<String, bool>,
    visited: &mut std::collections::HashSet<(String, String)>,
) -> crate::hir::lower::BorrowedParam {
    use crate::hir::lower::BorrowedParam;
    use simple_parser::Type;

    if !visited.insert((module_prefix.to_string(), name.to_string())) {
        return BorrowedParam::Named(original_name.to_string());
    }
    if let Some(&is_value) = owned_value_kinds.get(&(module_prefix.to_string(), name.to_string())) {
        return if is_value {
            BorrowedParam::InPlace
        } else {
            BorrowedParam::WriteBack
        };
    }
    if let Some(target_ty) = type_aliases.get(&(module_prefix.to_string(), name.to_string())) {
        return match target_ty {
            Type::Array { .. } => BorrowedParam::InPlace,
            Type::Simple(next) | Type::Generic { name: next, .. } => resolve_borrowed_param_in_module(
                module_prefix,
                next,
                original_name,
                owned_value_kinds,
                type_aliases,
                module_uses,
                module_public_imports,
                type_raw_to_mangled,
                re_exports,
                fallback_value_kinds,
                visited,
            ),
            Type::Optional(_)
            | Type::Tuple(_)
            | Type::Function { .. }
            | Type::Pointer { .. }
            | Type::Capability { .. }
            | Type::Union(_)
            | Type::DynTrait(_)
            | Type::UnitWithRepr { .. }
            | Type::SelfType
            | Type::Simd { .. } => BorrowedParam::WriteBack,
            _ => BorrowedParam::Other,
        };
    }
    if matches!(
        name,
        "i8" | "i16"
            | "i32"
            | "i64"
            | "int"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "uint"
            | "f32"
            | "f64"
            | "float"
            | "bool"
            | "text"
            | "str"
            | "String"
            | "char"
            | "byte"
            | "nil"
            | "void"
            | "usize"
            | "isize"
            | "Option"
            | "Result"
            | "Dict"
            | "Map"
            | "Set"
    ) {
        return BorrowedParam::WriteBack;
    }

    fn collect_imported_source_names<'a>(
        target: &'a simple_parser::ast::ImportTarget,
        local: &str,
        explicit: &mut Vec<&'a str>,
        has_glob: &mut bool,
    ) {
        match target {
            simple_parser::ast::ImportTarget::Single(n) if n == local => explicit.push(n.as_str()),
            simple_parser::ast::ImportTarget::Aliased { name, alias } if alias == local => {
                explicit.push(name.as_str())
            }
            simple_parser::ast::ImportTarget::Group(items) => {
                for item in items {
                    collect_imported_source_names(item, local, explicit, has_glob);
                }
            }
            simple_parser::ast::ImportTarget::Glob => *has_glob = true,
            _ => {}
        }
    }

    let find_target_module = |source_name: &str, segments: &[String]| -> Option<(String, String)> {
        let norm_segments: Vec<&str> = segments
            .iter()
            .map(|s| if s == "std" { "lib" } else { s.as_str() })
            .collect();
        if let Some(mangled) = resolve_import_name_strict(source_name, &norm_segments, type_raw_to_mangled, re_exports)
        {
            if let Some(prefix) = mangled.strip_suffix(&format!("__{source_name}")) {
                return Some((prefix.to_string(), source_name.to_string()));
            }
            if let Some((prefix, sym)) = mangled.rsplit_once("__") {
                return Some((prefix.to_string(), sym.to_string()));
            }
        }
        // Fallback for a facade module that re-exports a type alias (which is
        // not registered in `re_exports`, only in `module_public_imports`).
        let expected_prefix = norm_segments.join("__");
        let stripped_prefix = (norm_segments.len() > 1).then(|| norm_segments[1..].join("__"));
        for candidate_prefix in std::iter::once(expected_prefix).chain(stripped_prefix) {
            if module_public_imports.contains_key(&candidate_prefix)
                || owned_value_kinds.contains_key(&(candidate_prefix.clone(), source_name.to_string()))
                || type_aliases.contains_key(&(candidate_prefix.clone(), source_name.to_string()))
            {
                return Some((candidate_prefix, source_name.to_string()));
            }
        }
        None
    };

    let mut explicit_targets: std::collections::BTreeSet<(String, String)> = std::collections::BTreeSet::new();
    let mut glob_targets: std::collections::BTreeSet<(String, String)> = std::collections::BTreeSet::new();
    for (segments, target) in module_uses
        .get(module_prefix)
        .into_iter()
        .flatten()
        .chain(module_public_imports.get(module_prefix).into_iter().flatten())
    {
        let mut explicit = Vec::new();
        let mut has_glob = false;
        collect_imported_source_names(target, name, &mut explicit, &mut has_glob);
        for source_name in explicit {
            if let Some(found) = find_target_module(source_name, segments) {
                explicit_targets.insert(found);
            }
        }
        if has_glob {
            if let Some(found) = find_target_module(name, segments) {
                glob_targets.insert(found);
            }
        }
    }
    let chosen = if explicit_targets.len() == 1 {
        explicit_targets.into_iter().next()
    } else if explicit_targets.is_empty() && glob_targets.len() == 1 {
        glob_targets.into_iter().next()
    } else {
        None
    };
    if let Some((target_prefix, target_name)) = chosen {
        return resolve_borrowed_param_in_module(
            &target_prefix,
            &target_name,
            original_name,
            owned_value_kinds,
            type_aliases,
            module_uses,
            module_public_imports,
            type_raw_to_mangled,
            re_exports,
            fallback_value_kinds,
            visited,
        );
    }

    if let Some(&is_value) = fallback_value_kinds.get(name) {
        return if is_value {
            BorrowedParam::InPlace
        } else {
            BorrowedParam::WriteBack
        };
    }
    BorrowedParam::Named(original_name.to_string())
}

fn record_struct_fields(
    struct_defs: &mut std::collections::HashMap<String, Vec<(String, simple_parser::Type)>>,
    unique_struct_owners: &mut std::collections::HashMap<String, String>,
    duplicate_struct_defs: &mut std::collections::HashMap<String, Vec<Vec<(String, simple_parser::Type)>>>,
    module_prefix: &str,
    name: &str,
    fields: Vec<(String, simple_parser::Type)>,
) {
    if fields.is_empty() {
        return;
    }

    let owner = format!("{}__{}", module_prefix, name);
    if struct_defs.contains_key(&owner) {
        return;
    }

    // Preserve a bare spelling only while it names exactly one nominal owner.
    // On the first collision, retain the old layouts solely for untyped legacy
    // fallback; typed field resolution must use `owner` instead.
    if let Some(previous_owner) = unique_struct_owners.remove(name) {
        if let Some(previous_fields) = struct_defs.get(&previous_owner).cloned() {
            duplicate_struct_defs
                .entry(name.to_string())
                .or_insert_with(|| vec![previous_fields]);
        }
    }
    if let Some(variants) = duplicate_struct_defs.get_mut(name) {
        if !variants.iter().any(|candidate| candidate == &fields) {
            variants.push(fields.clone());
        }
    } else {
        unique_struct_owners.insert(name.to_string(), owner.clone());
    }
    struct_defs.insert(owner, fields);
}

/// Build a per-module use map from AST `use` statements.
pub(crate) fn build_use_map_from_ast(
    ast: &simple_parser::ast::Module,
    all_mangled: &std::collections::HashMap<String, Vec<String>>,
    re_exports: &std::collections::HashMap<String, std::collections::HashMap<String, String>>,
) -> std::collections::HashMap<String, String> {
    let empty = std::collections::HashSet::new();
    build_use_map_with_glob_ambiguities(ast, all_mangled, re_exports, &empty, &empty, &empty).0
}

/// Build a per-module use map and report bare free functions brought in by two
/// or more star imports (`use a.*` + `use b.*`) with distinct definitions.
///
/// Precedence matches the seed interpreter, seed JIT, core interpreter, and
/// self-hosted HIR (Decision 31 / bug
/// `two_star_imports_of_one_name_pick_one_silently_2026-12-26`):
/// 1. Explicit named/aliased import (`use m.{f}` / `use m.{f as g}`) always
///    beats star imports regardless of statement order.
/// 2. Two star-import routes to the same definition (e.g. a re-export facade)
///    collapse to that single definition.
/// 3. Among multiple star-import providers, `pub fn` beats non-`pub fn`
///    regardless of import order.
/// 4. Remaining multi-provider free functions are excluded from `use_map` and
///    recorded in the returned ambiguity map so any actual reference fails
///    compilation instead of silently taking the last import.
/// 5. Private (`_`-prefixed) data globals from glob imports are bound ONLY when
///    a single distinct provider matches across all glob imports and no
///    explicit import claims the name; multi-provider private globals stay out
///    of `use_map` so ambiguity guards remain fail-closed.
pub(crate) fn build_use_map_with_glob_ambiguities(
    ast: &simple_parser::ast::Module,
    all_mangled: &std::collections::HashMap<String, Vec<String>>,
    re_exports: &std::collections::HashMap<String, std::collections::HashMap<String, String>>,
    free_fn_symbols: &std::collections::HashSet<String>,
    public_fn_symbols: &std::collections::HashSet<String>,
    global_data_symbols: &std::collections::HashSet<String>,
) -> (
    std::collections::HashMap<String, String>,
    std::collections::HashMap<String, Vec<String>>,
) {
    let mut use_map = std::collections::HashMap::new();
    let mut explicit_names = std::collections::HashSet::new();
    let mut glob_fn_providers: std::collections::HashMap<String, Vec<String>> = std::collections::HashMap::new();
    let mut glob_private_data_providers: std::collections::HashMap<String, Vec<String>> =
        std::collections::HashMap::new();
    let mut scan = UseMapScan::default();

    super::discovery::visit_ast_nodes(&ast.items, &mut |item| match item {
        simple_parser::ast::Node::UseStmt(use_stmt) => {
            collect_use_imports(
                &use_stmt.path.segments,
                &use_stmt.target,
                all_mangled,
                re_exports,
                free_fn_symbols,
                global_data_symbols,
                &mut use_map,
                &mut explicit_names,
                &mut glob_fn_providers,
                &mut glob_private_data_providers,
                &mut scan,
            );
        }
        simple_parser::ast::Node::ExportUseStmt(export_use) => {
            collect_use_imports(
                &export_use.path.segments,
                &export_use.target,
                all_mangled,
                re_exports,
                free_fn_symbols,
                global_data_symbols,
                &mut use_map,
                &mut explicit_names,
                &mut glob_fn_providers,
                &mut glob_private_data_providers,
                &mut scan,
            );
        }
        simple_parser::ast::Node::MultiUse(multi_use) => {
            for (path, target) in &multi_use.imports {
                collect_use_imports(
                    &path.segments,
                    target,
                    all_mangled,
                    re_exports,
                    free_fn_symbols,
                    global_data_symbols,
                    &mut use_map,
                    &mut explicit_names,
                    &mut glob_fn_providers,
                    &mut glob_private_data_providers,
                    &mut scan,
                );
            }
        }
        _ => {}
    });

    let mut glob_ambiguous: std::collections::HashMap<String, Vec<String>> = std::collections::HashMap::new();
    for (raw_name, mut providers) in glob_fn_providers {
        if explicit_names.contains(&raw_name) {
            continue;
        }
        if providers.len() > 1 {
            let public_only: Vec<String> = providers
                .iter()
                .filter(|mangled| public_fn_symbols.contains(*mangled))
                .cloned()
                .collect();
            if !public_only.is_empty() {
                providers = public_only;
            }
        }
        if providers.len() == 1 {
            use_map.insert(raw_name, providers.into_iter().next().unwrap());
        } else if providers.len() > 1 {
            use_map.remove(&raw_name);
            providers.sort();
            glob_ambiguous.insert(raw_name, providers);
        }
    }

    for (raw_name, providers) in glob_private_data_providers {
        if explicit_names.contains(&raw_name) {
            continue;
        }
        if providers.len() == 1 {
            use_map.insert(raw_name, providers.into_iter().next().unwrap());
        } else if providers.len() > 1 {
            use_map.remove(&raw_name);
        }
    }

    (use_map, glob_ambiguous)
}

#[allow(clippy::too_many_arguments)]
fn collect_use_imports(
    path_segments: &[String],
    target: &simple_parser::ast::ImportTarget,
    all_mangled: &std::collections::HashMap<String, Vec<String>>,
    re_exports: &std::collections::HashMap<String, std::collections::HashMap<String, String>>,
    free_fn_symbols: &std::collections::HashSet<String>,
    global_data_symbols: &std::collections::HashSet<String>,
    use_map: &mut std::collections::HashMap<String, String>,
    explicit_names: &mut std::collections::HashSet<String>,
    glob_fn_providers: &mut std::collections::HashMap<String, Vec<String>>,
    glob_private_data_providers: &mut std::collections::HashMap<String, Vec<String>>,
    scan: &mut UseMapScan,
) {
    let segments: Vec<&str> = path_segments
        .iter()
        .map(|s| if s == "std" { "lib" } else { s.as_str() })
        .collect();

    match target {
        simple_parser::ast::ImportTarget::Single(name) => {
            if let Some(mangled) = resolve_import_name(name, &segments, all_mangled, re_exports) {
                use_map.insert(name.clone(), mangled);
                explicit_names.insert(name.clone());
            }
            // A module-only import (`import std.env.variables`) is encoded as
            // path `std.env` plus Single(`variables`). Preserve collision-safe
            // qualified call ownership for `variables.env_get(...)` instead
            // of exposing the ambiguous bare `env_get` name.
            let mut module_segments = segments.clone();
            module_segments.push(name.as_str());
            let module_scope = StrictImportScope::new(&module_segments, re_exports);
            for raw_name in scan.module_keys(&module_scope, name, all_mangled) {
                if let Some(mangled) = module_scope.resolve(&raw_name, all_mangled) {
                    use_map.insert(format!("{name}.{raw_name}"), mangled);
                }
            }
            let prefix = format!("{}.", name);
            for (raw_name, _candidates) in all_mangled.iter() {
                if raw_name.starts_with(&prefix) {
                    if let Some(mangled) = resolve_import_name(raw_name, &segments, all_mangled, re_exports) {
                        use_map.insert(raw_name.clone(), mangled);
                    }
                }
            }
            // Also resolve bare function names that belong to this module.
            // When a module exports free functions (e.g. `use std.common.ctype` imports
            // `is_digit`), the bare name "is_digit" is NOT keyed as "ctype.is_digit" in
            // all_mangled, so the prefix loop above misses it.  Walk all bare (non-dotted)
            // names and use resolve_import_name_strict with the current use-path segments
            // to find ones that uniquely belong to this module.
            // Every Single item of one `use a.b.{x, y}` group shares these segments and
            // the scan only fills absent keys, so a repeat pass is a no-op.
            let use_scope = StrictImportScope::new(&segments, re_exports);
            let bare_names = if scan.bare_scanned.insert(use_scope.joined.clone()) {
                Some(all_mangled)
            } else {
                None
            };
            for (raw_name, candidates) in bare_names.into_iter().flatten() {
                // Skip dotted names (already handled above) and names already resolved.
                if raw_name.contains('.') || use_map.contains_key(raw_name) {
                    continue;
                }
                // Private (`_`-prefixed) helpers must never leak through an
                // unrelated selective import's bare multi-candidate scan
                // (`use other.{other_value}` must not bind `other`'s private
                // `_sffi_env_get`; mirroring `Glob`, private names must be
                // imported explicitly by name).
                // seed_native_private_helper_of_other_module_called_2026-12-24
                if raw_name.starts_with('_') {
                    continue;
                }
                // This scan brings in names the `use` did not write. A
                // text-only builtin must be imported BY NAME to shadow the
                // builtin: with a free `byte_len` in the imported module and
                // any second `byte_len` in the project, `use m.{other}` put a
                // bare `byte_len` in this module's use map and an untyped
                // `x.byte_len()` bound to it
                // (seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28).
                if matches!(raw_name.as_str(), "byte_len" | "char_count") {
                    continue;
                }
                // Only act when there are multiple candidates — single-candidate names
                // are already unambiguous and don't need the module-scoped override.
                if candidates.len() <= 1 {
                    continue;
                }
                if let Some(mangled) = use_scope.resolve(raw_name, all_mangled) {
                    use_map.insert(raw_name.clone(), mangled);
                }
            }
        }
        simple_parser::ast::ImportTarget::Aliased { name, alias } => {
            if let Some(mangled) = resolve_import_name(name, &segments, all_mangled, re_exports) {
                use_map.insert(alias.clone(), mangled);
                explicit_names.insert(alias.clone());
            }
            // Whole-module alias (`use std.game2d as g`): key the module's
            // free functions as `g.<fn>` so `g.run(...)` resolves exactly as
            // `game2d.run(...)` does in the Single arm, instead of failing
            // lowering with `Unknown variable: g` (whole-module de-JIT).
            // doc/08_tracking/bug/jit_lowering_module_alias_and_panic_2026-07-02.md
            let mut module_segments = segments.clone();
            module_segments.push(name.as_str());
            let module_scope = StrictImportScope::new(&module_segments, re_exports);
            for raw_name in scan.module_keys(&module_scope, name, all_mangled) {
                if let Some(mangled) = module_scope.resolve(&raw_name, all_mangled) {
                    use_map.insert(format!("{alias}.{raw_name}"), mangled);
                }
            }
        }
        simple_parser::ast::ImportTarget::Group(items) => {
            for item in items {
                collect_use_imports(
                    path_segments,
                    item,
                    all_mangled,
                    re_exports,
                    free_fn_symbols,
                    global_data_symbols,
                    use_map,
                    explicit_names,
                    glob_fn_providers,
                    glob_private_data_providers,
                    scan,
                );
            }
        }
        simple_parser::ast::ImportTarget::Glob => {
            let glob_scope = StrictImportScope::new(&segments, re_exports);
            for raw_name in all_mangled.keys() {
                if raw_name.starts_with('_') {
                    if !global_data_symbols.is_empty() && raw_name.len() > 1 && !raw_name.contains('.') {
                        if let Some(mangled) = glob_scope.resolve(raw_name, all_mangled) {
                            if global_data_symbols.contains(&mangled) && !free_fn_symbols.contains(&mangled) {
                                let providers = glob_private_data_providers.entry(raw_name.clone()).or_default();
                                if !providers.contains(&mangled) {
                                    providers.push(mangled);
                                }
                            }
                        }
                    }
                    continue;
                }
                if let Some(mangled) = glob_scope.resolve(raw_name, all_mangled) {
                    if !raw_name.contains('.') && free_fn_symbols.contains(&mangled) {
                        let providers = glob_fn_providers.entry(raw_name.clone()).or_default();
                        if !providers.contains(&mangled) {
                            providers.push(mangled);
                        }
                    } else if !explicit_names.contains(raw_name) {
                        use_map.insert(raw_name.clone(), mangled);
                    }
                }
            }
        }
    }
}

fn resolve_import_name(
    func_name: &str,
    use_segments: &[&str],
    all_mangled: &std::collections::HashMap<String, Vec<String>>,
    re_exports: &std::collections::HashMap<String, std::collections::HashMap<String, String>>,
) -> Option<String> {
    if let Some(resolved) = resolve_import_name_strict(func_name, use_segments, all_mangled, re_exports) {
        return Some(resolved);
    }

    let candidates = all_mangled.get(func_name)?;
    (candidates.len() == 1).then(|| candidates[0].clone())
}

/// `resolve_import_name_strict` with every per-`use_segments` lookup hoisted
/// out. `collect_use_imports` resolves each whole-table key of `all_mangled`
/// against one use path; recomputing the joins, the re-export map lookups and
/// the five family `format!`s per key made a single `use` cost O(table) heavy
/// allocations, so files with many `use` lines spent minutes in `pre_hir` on
/// the full-CLI closure (bug seed_native_build_per_file_compile_minutes_windows).
#[derive(Default)]
struct UseMapScan {
    /// Joined use paths whose bare multi-candidate scan already ran.
    bare_scanned: std::collections::HashSet<String>,
    /// Lazily built: normalised mangled part -> bare `all_mangled` keys with
    /// an owner containing that part (the same split `mangled_matches_use_path`
    /// uses). A module-only import `use a.m` can only own keys listed under `m`.
    part_index: Option<std::collections::HashMap<String, Vec<String>>>,
}

impl UseMapScan {
    /// Bare keys `scope.resolve` can map for module import `name`: owners that
    /// carry `name` as a part, plus re-export entries. Falls back to every bare
    /// key when `name` could be split or produced by owner normalisation.
    fn module_keys(
        &mut self,
        scope: &StrictImportScope<'_, '_>,
        name: &str,
        all_mangled: &std::collections::HashMap<String, Vec<String>>,
    ) -> Vec<String> {
        let bare = |key: &&String| !key.contains('.');
        // A segment with a leading/trailing `_` (`impl_`, `mod_`, a parent ending
        // in `_dot`) fuses with the `__` separator, so splitting an owner yields
        // `impl` / `_m` rather than `impl_` / `m`. Parts are indexed and looked up
        // with edge underscores trimmed; that only widens the candidate keys, and
        // `scope.resolve` still decides each one.
        let lookup = name.trim_matches('_');
        if lookup.is_empty() || name.contains("__") || name.contains('.') || name.contains("dot") {
            return all_mangled.keys().filter(bare).cloned().collect();
        }
        let index = self.part_index.get_or_insert_with(|| {
            let mut index: std::collections::HashMap<String, Vec<String>> = std::collections::HashMap::new();
            for (raw_name, owners) in all_mangled.iter().filter(|(key, _)| bare(key)) {
                let mut parts = std::collections::HashSet::new();
                for owner in owners {
                    let normalized = owner.replace("_dot_", "__").replace('.', "__");
                    parts.extend(normalized.split("__").map(|part| part.trim_matches('_').to_string()));
                }
                for part in parts {
                    index.entry(part).or_default().push(raw_name.clone());
                }
            }
            index
        });
        let mut keys: std::collections::BTreeSet<String> = index.get(lookup).into_iter().flatten().cloned().collect();
        for re_export in scope.direct.iter().chain(scope.stripped.iter()).chain(scope.families.iter()) {
            keys.extend(re_export.keys().filter(|key| all_mangled.contains_key(*key) && bare(key)).cloned());
        }
        keys.into_iter().collect()
    }
}

struct StrictImportScope<'s, 'r> {
    segments: &'s [&'s str],
    joined: String,
    direct: Option<&'r std::collections::HashMap<String, String>>,
    stripped: Option<&'r std::collections::HashMap<String, String>>,
    families: Vec<&'r std::collections::HashMap<String, String>>,
    /// Every owner-matching route needs the last use segment as a mangled
    /// part. When it has no `_`, the normalisation in `mangled_matches_use_path`
    /// cannot synthesise it, so a candidate lacking it as a substring is a miss.
    required_part: Option<&'s str>,
}

impl<'s, 'r> StrictImportScope<'s, 'r> {
    fn new(
        segments: &'s [&'s str],
        re_exports: &'r std::collections::HashMap<String, std::collections::HashMap<String, String>>,
    ) -> Self {
        let joined = segments.join("__");
        let direct = re_exports.get(&joined);
        let stripped = if segments.len() > 1 {
            re_exports.get(&segments[1..].join("__"))
        } else {
            None
        };
        let families = match segments.split_first() {
            Some((root, rest)) if *root == "lib" && !rest.is_empty() => {
                let rest = rest.join("__");
                FAMILY_ROOTS
                    .iter()
                    .filter_map(|family| re_exports.get(&format!("lib__{family}__{rest}")))
                    .collect()
            }
            _ => Vec::new(),
        };
        Self {
            segments,
            joined,
            direct,
            stripped,
            families,
            required_part: segments.last().copied().filter(|last| !last.is_empty() && !last.contains('_')),
        }
    }

    fn resolve(&self, func_name: &str, all_mangled: &std::collections::HashMap<String, Vec<String>>) -> Option<String> {
        if let Some(hit) = self.direct.and_then(|m| m.get(func_name)) {
            return Some(hit.clone());
        }
        if let Some(hit) = self.stripped.and_then(|m| m.get(func_name)) {
            return Some(hit.clone());
        }
        let mut owners = self.families.iter().filter_map(|m| m.get(func_name));
        if let Some(first) = owners.next() {
            if owners.all(|owner| owner == first) {
                return Some(first.clone());
            }
        }
        let candidates = all_mangled.get(func_name)?;
        if let Some(part) = self.required_part {
            if !candidates.iter().any(|candidate| candidate.contains(part)) {
                return None;
            }
        }
        let matching = matching_import_owners_joined(func_name, self.segments, &self.joined, candidates);
        (matching.len() == 1).then(|| matching[0].clone())
    }
}

const FAMILY_ROOTS: [&str; 5] = [
    "common",
    "nogc_async_mut",
    "nogc_sync_mut",
    "gc_async_mut",
    "nogc_async_mut_noalloc",
];

fn resolve_import_name_strict(
    func_name: &str,
    use_segments: &[&str],
    all_mangled: &std::collections::HashMap<String, Vec<String>>,
    re_exports: &std::collections::HashMap<String, std::collections::HashMap<String, String>>,
) -> Option<String> {
    StrictImportScope::new(use_segments, re_exports).resolve(func_name, all_mangled)
}

fn collect_target_names(target: &simple_parser::ast::ImportTarget, names: &mut Vec<String>) {
    match target {
        simple_parser::ast::ImportTarget::Single(name) => names.push(name.clone()),
        simple_parser::ast::ImportTarget::Aliased { alias, .. } => names.push(alias.clone()),
        simple_parser::ast::ImportTarget::Group(items) => {
            for item in items {
                collect_target_names(item, names);
            }
        }
        simple_parser::ast::ImportTarget::Glob => {}
    }
}

fn collect_target_bindings(target: &simple_parser::ast::ImportTarget, bindings: &mut Vec<(String, String)>) {
    match target {
        simple_parser::ast::ImportTarget::Single(name) => bindings.push((name.clone(), name.clone())),
        simple_parser::ast::ImportTarget::Aliased { name, alias } => {
            bindings.push((alias.clone(), name.clone()));
        }
        simple_parser::ast::ImportTarget::Group(items) => {
            for item in items {
                collect_target_bindings(item, bindings);
            }
        }
        simple_parser::ast::ImportTarget::Glob => {}
    }
}

fn import_target_exports_name(target: &simple_parser::ast::ImportTarget, wanted: &str) -> bool {
    match target {
        simple_parser::ast::ImportTarget::Single(name) => name == wanted,
        simple_parser::ast::ImportTarget::Aliased { alias, .. } => alias == wanted,
        simple_parser::ast::ImportTarget::Group(items) => {
            items.iter().any(|item| import_target_exports_name(item, wanted))
        }
        simple_parser::ast::ImportTarget::Glob => true,
    }
}

/// Owner candidates for `func_name` imported via `use_segments`, taken from the
/// build-wide `all_mangled` table only. This half of owner resolution does not
/// depend on the re-export fixed point, so `build_import_map` computes it once
/// per binding and repeats only the `owner_sets` forwarding lookups.
fn mangled_import_owner_candidates(
    func_name: &str,
    use_segments: &[&str],
    all_mangled: &std::collections::HashMap<String, Vec<String>>,
) -> std::collections::BTreeSet<String> {
    all_mangled
        .get(func_name)
        .map(|candidates| matching_import_owners(func_name, use_segments, candidates))
        .into_iter()
        .flatten()
        .cloned()
        .collect()
}

/// A declaration in the exact imported module wins over a nested module whose
/// path merely contains the imported segments as a subsequence. Keep the
/// historical subsequence route for tier/facade spellings only when no exact
/// owner exists. This scans just the candidates for one imported name.
fn matching_import_owners<'a>(
    func_name: &str,
    use_segments: &[&str],
    candidates: &'a [String],
) -> Vec<&'a String> {
    matching_import_owners_joined(func_name, use_segments, &use_segments.join("__"), candidates)
}

/// `matching_import_owners` with `use_segments.join("__")` supplied by the caller.
fn matching_import_owners_joined<'a>(
    func_name: &str,
    use_segments: &[&str],
    joined: &str,
    candidates: &'a [String],
) -> Vec<&'a String> {
    if !use_segments.is_empty() {
        let exact_name = format!("{joined}__{func_name}");
        if let Some(exact) = candidates.iter().find(|candidate| *candidate == &exact_name) {
            return vec![exact];
        }
        // Some build roots prepend a project namespace. Use that suffix only
        // after an exact full owner miss: a nested `loader__loader__owner`
        // otherwise also ends in `__loader__owner` and would reintroduce the
        // very collision this precedence fixes.
        let exact_suffix = format!("__{exact_name}");
        let suffix_matches: Vec<_> = candidates
            .iter()
            .filter(|candidate| candidate.ends_with(&exact_suffix))
            .collect();
        if !suffix_matches.is_empty() {
            return suffix_matches;
        }
    }
    candidates
        .iter()
        .filter(|candidate| mangled_matches_use_path(candidate, use_segments))
        .collect()
}

fn mangled_matches_use_path(mangled: &str, use_segments: &[&str]) -> bool {
    let normalized = mangled.replace("_dot_", "__").replace('.', "__");
    let parts: Vec<&str> = normalized.split("__").collect();
    if subsequence_match_parts(&parts, use_segments) {
        return true;
    }
    if use_segments.len() > 1 {
        return subsequence_match_parts(&parts, &use_segments[1..]);
    }
    false
}

fn subsequence_match_parts(parts: &[&str], segments: &[&str]) -> bool {
    let mut seg_idx = 0;
    for part in parts {
        if seg_idx < segments.len() && *part == segments[seg_idx] {
            seg_idx += 1;
        }
    }
    seg_idx == segments.len()
}

/// Extract variable name from a Let statement's pattern.
fn extract_let_name(pattern: &simple_parser::Pattern) -> Option<String> {
    match pattern {
        simple_parser::Pattern::Identifier(n) => Some(n.clone()),
        simple_parser::Pattern::MutIdentifier(n) => Some(n.clone()),
        simple_parser::Pattern::Typed { pattern: inner, .. } => extract_let_name(inner),
        _ => None,
    }
}

#[cfg(test)]
mod numeric_receiver_resolution_tests {
    use super::resolve_name_variants;
    use std::collections::HashMap;

    #[test]
    fn numeric_receiver_does_not_bind_bare_custom_conversion() {
        let empty = HashMap::new();
        let colliding = HashMap::from([(
            "to_i64".to_string(),
            "services__vfs__vfs_boot_init__VfsFileSize.to_i64".to_string(),
        )]);
        for owner in ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64"] {
            let call = format!("{owner}.to_i64");
            assert_eq!(resolve_name_variants(&call, &empty, &colliding), None, "import map: {call}");
            assert_eq!(resolve_name_variants(&call, &colliding, &empty), None, "use map: {call}");
        }
    }

    #[test]
    fn exact_numeric_receiver_import_remains_resolvable() {
        let owned = "core__numeric__u8.to_i64".to_string();
        let import = HashMap::from([("u8__to_i64".to_string(), owned.clone())]);
        assert_eq!(resolve_name_variants("u8.to_i64", &HashMap::new(), &import), Some(owned));
    }

    #[test]
    fn custom_receiver_keeps_its_authored_bare_import() {
        let owned = "services__vfs__vfs_boot_init__VfsFileSize.to_i64".to_string();
        let import = HashMap::from([("to_i64".to_string(), owned.clone())]);
        assert_eq!(resolve_name_variants("VfsFileSize.to_i64", &HashMap::new(), &import), Some(owned));
    }

    #[test]
    fn collection_receiver_still_rejects_bare_import() {
        let import = HashMap::from([("is_empty".to_string(), "unrelated__Sp.is_empty".to_string())]);
        assert_eq!(resolve_name_variants("Array.is_empty", &HashMap::new(), &import), None);
    }

    #[test]
    fn builtin_receiver_does_not_bind_lowercase_joined_free_function() {
        // stage2_test_runner_libunit_project_name_missing_2026-11-27: the
        // closure exports `compiler.frontend.core.types.str_slice`, so the
        // lowercase-joined lookup rebound EVERY text `.slice(a, b)` to it;
        // its code-point `s[a:b]` shifted byte-offset cuts past non-ASCII
        // text and the 00.common manifest parsed "ect:" for "project:".
        let hijack = HashMap::from([(
            "str_slice".to_string(),
            "compiler__frontend__core__types__str_slice".to_string(),
        )]);
        assert_eq!(resolve_name_variants("str.slice", &HashMap::new(), &hijack), None);
        assert_eq!(resolve_name_variants("str.slice", &hijack, &HashMap::new()), None);
        for owner in ["text", "String", "str", "Array", "Dict", "i64", "u8"] {
            let lower_joined = format!("{}_slice", owner.to_lowercase());
            let colliding = HashMap::from([(lower_joined, "unrelated__helper".to_string())]);
            let call = format!("{owner}.slice");
            assert_eq!(resolve_name_variants(&call, &HashMap::new(), &colliding), None, "import map: {call}");
            assert_eq!(resolve_name_variants(&call, &colliding, &HashMap::new()), None, "use map: {call}");
        }
    }

    #[test]
    fn builtin_receiver_does_not_bind_lowercase_no_sep_free_function() {
        let colliding = HashMap::from([("strslice".to_string(), "unrelated__helper".to_string())]);
        assert_eq!(resolve_name_variants("str.slice", &HashMap::new(), &colliding), None);
    }

    #[test]
    fn user_type_keeps_lowercase_joined_factory_resolution() {
        // The constructor/factory convention the lookup exists for:
        // `TreeSitter.create` -> free function `treesitter_create`.
        let owned = "bindings__treesitter__treesitter_create".to_string();
        let import = HashMap::from([("treesitter_create".to_string(), owned.clone())]);
        assert_eq!(resolve_name_variants("TreeSitter.create", &HashMap::new(), &import), Some(owned));
    }
}
