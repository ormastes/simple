//! Import type loading for cross-module type resolution.
//!
//! This module handles loading type definitions from imported modules during HIR lowering,
//! enabling compile-time type checking for imports like `import a.{ShapeError}`.

use simple_parser::ast::{Expr, ImportTarget, ModulePath, Node};
use std::collections::HashSet;
use std::path::{Path, PathBuf};

use super::super::types::{HirType, TypeId};
use super::error::{LowerError, LowerResult};
use super::lowerer::Lowerer;
use crate::CompileError;

/// Type of an imported module global declared without an annotation, for the
/// scalar literal initializers the declaring module also infers
/// (`module_pass.rs`, `Node::Let` / `Node::Static`). Both sides must agree: the
/// declaring module stores a raw i64/bool word for these, and an importer that
/// types the same global ANY reads that word as a tagged value (200 -> 25).
fn unannotated_literal_global_type(value: Option<&Expr>) -> TypeId {
    match value {
        Some(Expr::Bool(_)) => TypeId::BOOL,
        Some(Expr::String(_)) | Some(Expr::FString { .. }) => TypeId::STRING,
        Some(expr) if super::module_lowering::try_const_eval(expr).is_some() => TypeId::I64,
        _ => TypeId::ANY,
    }
}

/// Read + parse an imported module, memoized per process.
///
/// The memo itself is `module_cache::PARSED_SOURCE_CACHE`, which the
/// INTERPRETER's module loader also reads: a file both lanes reach is read once
/// and parsed once instead of twice. It was a private `IMPORTED_MODULE_AST`
/// here until 2026-09-12; the keying (`normalize_path_key`, so alias spellings
/// of one physical file are one unit) and the "memoize unreadable/unparseable
/// as `None`" behaviour are unchanged, only the owner moved.
///
/// `IMPORT_AST_PARSES` still counts the parses THIS lane caused, which is why
/// the lookup and the fill are separate calls.
pub(crate) fn parsed_imported_module(path: &std::path::Path) -> Option<std::sync::Arc<simple_parser::ast::Module>> {
    let target = crate::pipeline::cfg_strip::cfg_target();
    if let Some(hit) = crate::interpreter::shared_source_lookup_for_target(path, target.clone()) {
        crate::perf_counters::bump(&crate::perf_counters::IMPORT_AST_HITS, 1);
        return hit.ast();
    }
    crate::perf_counters::bump(&crate::perf_counters::IMPORT_AST_PARSES, 1);
    crate::interpreter::shared_source_for_target(path, target).ast()
}

impl Lowerer {
    /// Resolve the type of an unannotated imported module global (`val`/`static`).
    /// Matches `module_pass.rs`: scalar literals first, then the callee's
    /// declared return type when initialized by a call (`val WORD = f()`).
    /// Bug: seed_native_imported_untyped_val_read_as_any_2026-12-25
    fn resolve_imported_global_init_type(&mut self, value: Option<&Expr>, preceding_items: &[Node]) -> TypeId {
        let lit = unannotated_literal_global_type(value);
        if lit != TypeId::ANY {
            return lit;
        }
        if let Some(Expr::Call { callee, .. }) = value {
            if let Expr::Identifier(fn_name) = callee.as_ref() {
                for item in preceding_items {
                    let ret_opt = match item {
                        Node::Function(func_def) if func_def.name == *fn_name => Some(&func_def.return_type),
                        Node::Extern(extern_fn) if extern_fn.name == *fn_name => Some(&extern_fn.return_type),
                        _ => None,
                    };
                    if let Some(ret_opt) = ret_opt {
                        let resolved = self.resolve_type_opt(ret_opt).unwrap_or(TypeId::ANY);
                        if resolved != TypeId::ANY {
                            return resolved;
                        }
                    }
                }
            }
        }
        TypeId::ANY
    }

    fn record_imported_type_owner_with_key(&mut self, name: &str, key: Option<&PathBuf>) {
        if let Some(key) = key {
            self.imported_type_owners
                .entry(name.to_string())
                .or_default()
                .insert(key.clone());
        }
    }

    fn record_imported_type_owner(&mut self, name: &str) {
        if let Some(path) = self.current_file.as_deref() {
            let key = crate::interpreter::normalize_path_key(path);
            self.record_imported_type_owner_with_key(name, Some(&key));
        }
    }

    fn record_imported_fn_owner_with_key(&mut self, name: &str, key: Option<&PathBuf>) {
        if let Some(key) = key {
            self.imported_fn_owners
                .entry(name.to_string())
                .or_default()
                .insert(key.clone());
        }
    }

    fn record_imported_fn_owner(&mut self, name: &str) {
        if let Some(path) = self.current_file.as_deref() {
            let key = crate::interpreter::normalize_path_key(path);
            self.record_imported_fn_owner_with_key(name, Some(&key));
        }
    }

    fn collect_default_ctor_names(expr: &Expr, out: &mut Vec<String>) {
        match expr {
            Expr::Call { callee, args } => {
                if let Expr::Identifier(name) = callee.as_ref() {
                    if !out.iter().any(|existing| existing == name) {
                        out.push(name.clone());
                    }
                }
                for arg in args {
                    Self::collect_default_ctor_names(&arg.value, out);
                }
            }
            Expr::Array(items) | Expr::Tuple(items) => {
                for item in items {
                    Self::collect_default_ctor_names(item, out);
                }
            }
            Expr::Dict(entries) => {
                for (k, v) in entries {
                    Self::collect_default_ctor_names(k, out);
                    Self::collect_default_ctor_names(v, out);
                }
            }
            Expr::StructInit { fields, .. } => {
                for (_, v) in fields {
                    Self::collect_default_ctor_names(v, out);
                }
            }
            _ => {}
        }
    }

    fn bind_imported_defaults(&mut self, source: &Path, caller: &Path, target: &ImportTarget) {
        fn selected_names(target: &ImportTarget, contracts: &std::collections::HashMap<String, Vec<Option<Expr>>>, output: &mut Vec<(String, String)>) {
            match target {
                ImportTarget::Glob => output.extend(contracts.keys().map(|n| (n.clone(), n.clone()))),
                ImportTarget::Single(name) => output.push((name.clone(), name.clone())),
                ImportTarget::Aliased { name, alias } => output.push((name.clone(), alias.clone())),
                ImportTarget::Group(items) => {
                    for item in items { selected_names(item, contracts, output); }
                }
            }
        }
        let Some(contracts) = self.imported_fn_param_defaults.get(source) else { return; };
        let mut names = Vec::new();
        selected_names(target, contracts, &mut names);
        if let Some(name_contracts) = self.imported_fn_param_names.get(source).cloned() {
            let copied: Vec<_> = names.iter().filter_map(|(name, alias)| {
                name_contracts.get(name).cloned().map(|n| (alias.clone(), n))
            }).collect();
            self.imported_fn_param_names.entry(caller.to_path_buf()).or_default().extend(copied);
        }
        let selected: Vec<_> = names.into_iter().filter_map(|(name, alias)| {
            contracts.get(&name).cloned().map(|defaults| (alias, defaults))
        }).collect();
        self.imported_fn_param_defaults.entry(caller.to_path_buf()).or_default().extend(selected);
    }

    /// One `Owner.method` default row. First registration wins (a declaration
    /// in the importing module always does). When a same-named `owner` was
    /// already imported from ANOTHER file and the two declarations resolve a
    /// `= CONST` slot to different values, there is no single literal to fill:
    /// the slot gets the bare const name back, so an omitting call is rejected
    /// ("not a call-site constant") instead of taking the first owner's value.
    fn explicit_import_source_name<'a>(target: &'a ImportTarget, exposed: &'a str) -> Option<&'a str> {
        match target {
            ImportTarget::Single(name) if name == exposed => Some(name),
            ImportTarget::Aliased { name, alias } if alias == exposed => Some(name),
            ImportTarget::Group(targets) => targets
                .iter()
                .find_map(|target| Self::explicit_import_source_name(target, exposed)),
            ImportTarget::Glob | ImportTarget::Single(_) | ImportTarget::Aliased { .. } => None,
        }
    }

    fn import_target_has_glob(target: &ImportTarget) -> bool {
        match target {
            ImportTarget::Glob => true,
            ImportTarget::Group(targets) => targets.iter().any(Self::import_target_has_glob),
            ImportTarget::Single(_) | ImportTarget::Aliased { .. } => false,
        }
    }

    fn resolve_literal_const_in_imported_items(
        &self,
        items: &[Node],
        own_consts: &super::module_lowering::ConstLiteralCensus,
        file: Option<&Path>,
        name: &str,
        hops: usize,
    ) -> Result<Option<Expr>, ()> {
        if hops > 8 {
            return Err(());
        }
        if items.iter().any(|item| matches!(item, Node::Function(f) if f.name == name)) {
            return Err(());
        }
        if let Some(declared) = own_consts.get(&(None, name.to_string())) {
            return declared.clone().map(Some).ok_or(());
        }
        let Some(file) = file else {
            return Ok(None);
        };
        let Some(resolver) = self.module_resolver.as_ref() else {
            return Ok(None);
        };
        let file_key = crate::interpreter::normalize_path_key(file);
        let mut edges: Vec<(&simple_parser::ast::ModulePath, &ImportTarget)> = Vec::new();
        for item in items {
            match item {
                Node::UseStmt(u) => edges.push((&u.path, &u.target)),
                Node::MultiUse(m) => {
                    for (path, target) in &m.imports {
                        edges.push((path, target));
                    }
                }
                Node::ExportUseStmt(e) if !e.path.segments.is_empty() => edges.push((&e.path, &e.target)),
                _ => {}
            }
        }
        let mut explicit_found: Option<Expr> = None;
        let mut saw_explicit = false;
        for (path, target) in &edges {
            let Some(source_name) = Self::explicit_import_source_name(target, name) else {
                continue;
            };
            if saw_explicit {
                return Err(());
            }
            saw_explicit = true;
            let Ok(resolved) = self.resolve_imported_module_path(resolver, file, path, target) else {
                return Ok(None);
            };
            if crate::interpreter::normalize_path_key(&resolved.path) == file_key {
                return Err(());
            }
            let Some(module) = parsed_imported_module(&resolved.path) else {
                return Ok(None);
            };
            let next_consts = super::module_lowering::const_literal_census(&module.items);
            explicit_found = self.resolve_literal_const_in_imported_items(
                &module.items,
                &next_consts,
                Some(&resolved.path),
                source_name,
                hops + 1,
            )?;
        }
        if saw_explicit {
            return Ok(explicit_found);
        }
        if name.starts_with('_') {
            return Ok(None);
        }
        let mut glob_found: Option<Expr> = None;
        for (path, target) in &edges {
            if !Self::import_target_has_glob(target) {
                continue;
            }
            let Ok(resolved) = self.resolve_imported_module_path(resolver, file, path, target) else {
                continue;
            };
            if crate::interpreter::normalize_path_key(&resolved.path) == file_key {
                continue;
            }
            let Some(module) = parsed_imported_module(&resolved.path) else {
                continue;
            };
            let next_consts = super::module_lowering::const_literal_census(&module.items);
            if let Some(literal) = self.resolve_literal_const_in_imported_items(
                &module.items,
                &next_consts,
                Some(&resolved.path),
                name,
                hops + 1,
            )? {
                if glob_found.is_some() {
                    return Err(());
                }
                glob_found = Some(literal);
            }
        }
        Ok(glob_found)
    }

    fn resolve_imported_call_site_defaults(
        &self,
        items: &[Node],
        own_consts: &super::module_lowering::ConstLiteralCensus,
        declaration_file: Option<&Path>,
        params: &[simple_parser::ast::Parameter],
    ) -> Vec<Option<Expr>> {
        params
            .iter()
            .map(|param| match &param.default {
                Some(Expr::Identifier(name))
                    if name != "None" && !params.iter().any(|other| other.name == *name) =>
                {
                    match self.resolve_literal_const_in_imported_items(items, own_consts, declaration_file, name, 0) {
                        Ok(Some(literal)) => Some(literal),
                        _ => param.default.clone(),
                    }
                }
                default => default.clone(),
            })
            .collect()
    }

    fn record_imported_method_default_row(
        &mut self,
        owner: &str,
        method: &str,
        user_params: &[simple_parser::ast::Parameter],
        items: &[Node],
        own_consts: &super::module_lowering::ConstLiteralCensus,
        declaration_file: Option<&Path>,
    ) {
        let resolved = self.resolve_imported_call_site_defaults(items, own_consts, declaration_file, user_params);
        let here = self.current_file.as_deref().map(crate::interpreter::normalize_path_key);
        let other_owner = self
            .imported_type_owners
            .get(owner)
            .is_some_and(|owners| owners.iter().any(|path| Some(path) != here.as_ref()));
        match self.fn_param_defaults.entry(format!("{owner}.{method}")) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(resolved);
            }
            std::collections::hash_map::Entry::Occupied(mut row) if other_owner => {
                for (slot, (param, new)) in row.get_mut().iter_mut().zip(user_params.iter().zip(resolved)) {
                    if matches!(param.default, Some(Expr::Identifier(_))) && *slot != new {
                        *slot = param.default.clone();
                    }
                }
            }
            std::collections::hash_map::Entry::Occupied(_) => {}
        }
    }

    fn collect_trait_names(items: &[Node]) -> HashSet<&str> {
        let mut names = HashSet::new();
        for it in items {
            if let Node::Trait(t) = it {
                names.insert(t.name.as_str());
            }
        }
        names
    }

    fn imported_param_rows_with_traits(
        params: &[simple_parser::ast::Parameter],
        trait_names: &HashSet<&str>,
    ) -> (Vec<Option<String>>, Vec<bool>, Vec<bool>) {
        if params.iter().any(|p| p.variadic) {
            return (Vec::new(), Vec::new(), Vec::new());
        }
        let type_row = params
            .iter()
            .map(|p| Self::simple_param_type_name(p.ty.as_ref()))
            .collect();
        let opt_row = params
            .iter()
            .map(|p| Self::is_optional_param_type(p.ty.as_ref()))
            .collect();
        let trait_row = params
            .iter()
            .map(|p| match p.ty.as_ref() {
                Some(simple_parser::ast::Type::DynTrait(_)) => true,
                Some(simple_parser::ast::Type::Simple(name)) => trait_names.contains(name.as_str()),
                _ => false,
            })
            .collect();
        (type_row, opt_row, trait_row)
    }

    fn imported_param_rows(
        params: &[simple_parser::ast::Parameter],
        items: &[Node],
    ) -> (Vec<Option<String>>, Vec<bool>, Vec<bool>) {
        if params.iter().any(|p| p.variadic) {
            return (Vec::new(), Vec::new(), Vec::new());
        }
        let type_row = params
            .iter()
            .map(|p| Self::simple_param_type_name(p.ty.as_ref()))
            .collect();
        let opt_row = params
            .iter()
            .map(|p| Self::is_optional_param_type(p.ty.as_ref()))
            .collect();
        let has_simple = params
            .iter()
            .any(|p| matches!(p.ty.as_ref(), Some(simple_parser::ast::Type::Simple(_))));
        let trait_names = if has_simple {
            Self::collect_trait_names(items)
        } else {
            HashSet::new()
        };
        let trait_row = params
            .iter()
            .map(|p| match p.ty.as_ref() {
                Some(simple_parser::ast::Type::DynTrait(_)) => true,
                Some(simple_parser::ast::Type::Simple(name)) => trait_names.contains(name.as_str()),
                _ => false,
            })
            .collect();
        (type_row, opt_row, trait_row)
    }

    /// Record an imported type's method parameter defaults under the same
    /// `Owner.method` key `collect_fn_param_defaults` uses for local types, so
    /// a cross-module method call with omitted trailing arguments is filled
    /// (`lower_method_call`) instead of passing an unset argument slot.
    /// `or_insert`: a declaration in the importing module always wins.
    fn record_imported_method_defaults(
        &mut self,
        owner: &str,
        methods: &[simple_parser::ast::FunctionDef],
        items: &[Node],
        own_consts: &super::module_lowering::ConstLiteralCensus,
        declaration_file: Option<&Path>,
    ) {
        self.record_initializer_new(owner, methods);
        for method in methods {
            let user_params = if method.params.first().is_some_and(|p| p.name == "self") {
                &method.params[1..]
            } else {
                &method.params[..]
            };
            let is_variadic = user_params.iter().any(|p| p.variadic);
            let explicit_traits = (!is_variadic).then(|| Self::imported_param_rows(user_params, items).2);
            self.record_method_param_type_names_with_traits(
                owner,
                &method.name,
                user_params,
                method.is_static,
                explicit_traits.as_deref(),
            );
            if user_params.iter().any(|p| p.default.is_some()) {
                self.record_imported_method_default_row(owner, &method.name, user_params, items, own_consts, declaration_file);
            }
        }
    }

    /// The non-abstract methods of `trait_name` that this module's calls on
    /// `type_name` bind to an INHERITED default. The decision is the native
    /// project binder's (`imports.rs` `inherit_trait_defaults`, by declaring
    /// identity): a default is listed only when this module binds
    /// `Type.method` to one of its inherited-default symbols, so a type's own
    /// method of that name -- declared in any file -- and a same-named
    /// unrelated type never get the default's signature. With no binder table
    /// (outside a native project) nothing is inherited. The trait is looked up
    /// in the declaring file, then among the traits that file imports.
    fn inherited_trait_defaults(
        &self,
        type_name: &str,
        trait_name: &str,
        block_methods: &[simple_parser::ast::FunctionDef],
        items: &[Node],
        declaration_file: &std::path::Path,
    ) -> Vec<simple_parser::ast::FunctionDef> {
        let (Some(symbols), Some(bindings)) = (self.inherited_default_symbols.as_ref(), self.qualified_import_functions.as_ref())
        else {
            return Vec::new();
        };
        let binds_inherited = |method: &str| {
            bindings
                .get(&format!("{type_name}.{method}"))
                .is_some_and(|bound| symbols.contains(bound))
        };
        let imported_decl;
        let trait_def = match items.iter().find_map(|item| match item {
            Node::Trait(t) if t.name == trait_name => Some(t),
            _ => None,
        }) {
            Some(local) => local,
            None => match self.trait_declaration_in_file(trait_name, Some(declaration_file)) {
                Some(decl) => {
                    imported_decl = decl;
                    &imported_decl.declaration
                }
                None => return Vec::new(),
            },
        };
        trait_def
            .methods
            .iter()
            .filter(|m| !m.is_abstract && !block_methods.iter().any(|own| own.name == m.name) && binds_inherited(&m.name))
            .cloned()
            .collect()
    }

    /// Signatures of the trait defaults an imported type inherits through an
    /// `impl Trait for T` block, a struct trait header (`struct T(Trait):`, an
    /// `@implements(Trait)` attribute) or a `class T with Trait`. Without them a
    /// default returning `f64` was read across modules as a raw int word. Rows
    /// never replace a signature already registered (an own method always
    /// wins); a default whose signature names a type this importer cannot
    /// resolve stays unknown, as before.
    fn register_inherited_trait_default_signatures(
        &mut self,
        type_name: &str,
        trait_names: &[String],
        block_methods: &[simple_parser::ast::FunctionDef],
        items: &[Node],
        declaration_file: &std::path::Path,
        own_consts: &super::module_lowering::ConstLiteralCensus,
        declared_aliases: &std::collections::HashMap<String, simple_parser::ast::Type>,
    ) {
        for trait_name in trait_names {
            let inherited = self.inherited_trait_defaults(type_name, trait_name, block_methods, items, declaration_file);
            if inherited.is_empty() {
                continue;
            }
            self.record_imported_method_defaults(type_name, &inherited, items, own_consts, Some(declaration_file));
            self.register_imported_methods_param_types(type_name, None, &[], &inherited, declared_aliases);
            for method in &inherited {
                let Ok(ret_ty) = self.resolve_type_opt(&method.return_type) else { continue };
                let method_full_name = format!("{}.{}", type_name, method.name);
                self.globals.entry(method_full_name.clone()).or_insert(ret_ty);
                self.method_return_types.entry(method_full_name.clone()).or_insert(ret_ty);
                self.imported_function_names.insert(method_full_name);
            }
        }
    }

    /// Field `= default`s of an IMPORTED struct/class as a constructing module
    /// may lower them. `register_struct`/`register_class` record the defaults
    /// verbatim, and an omitted field is lowered in the CONSTRUCTING module's
    /// scope, where a bare global of the declaring file is an untyped name:
    /// `y: i64 = B` with `val B = 11` stored 1 (a tagged-value decode of the
    /// raw word). A default that is the bare name of a scalar-literal
    /// `const`/`val` of the declaring file (and no function of that name)
    /// becomes that literal -- the same rule `imported_call_site_defaults`
    /// applies to imported free-function defaults. Any other default is kept.
    fn resolve_imported_field_defaults(
        &mut self,
        type_name: &str,
        items: &[Node],
        own_consts: &super::module_lowering::ConstLiteralCensus,
        declaration_file: Option<&Path>,
    ) {
        let mut updates: Vec<(String, Expr)> = Vec::new();
        {
            let Some(defaults) = self.struct_field_defaults.get(type_name) else {
                return;
            };
            for (field_name, default) in defaults {
                let Expr::Identifier(name) = default else {
                    continue;
                };
                if name == "None" {
                    continue;
                }
                if let Ok(Some(literal)) = self.resolve_literal_const_in_imported_items(items, own_consts, declaration_file, name, 0) {
                    updates.push((field_name.clone(), literal));
                }
            }
        }
        if let Some(defaults) = self.struct_field_defaults.get_mut(type_name) {
            for (field_name, literal) in updates {
                defaults.insert(field_name, literal);
            }
        }
    }

    /// Parameter names and defaults of an imported enum or trait method: lets a
    /// named-argument method call bind by name (and fill omitted defaults).
    fn record_imported_method_names(
        &mut self,
        owner: &str,
        methods: &[simple_parser::ast::FunctionDef],
        items: &[Node],
        own_consts: &super::module_lowering::ConstLiteralCensus,
        declaration_file: Option<&Path>,
    ) {
        for method in methods {
            let user_params = if method.params.first().is_some_and(|p| p.name == "self") {
                &method.params[1..]
            } else {
                &method.params[..]
            };
            self.record_method_param_names(owner, &method.name, user_params);
            if user_params.iter().any(|p| p.default.is_some()) {
                self.record_imported_method_default_row(owner, &method.name, user_params, items, own_consts, declaration_file);
            }
        }
    }

    pub(super) fn hir_types_structurally_equal(
        &self,
        a: TypeId,
        b: TypeId,
        visited: &mut std::collections::HashSet<(TypeId, TypeId)>,
        depth: usize,
    ) -> bool {
        if a == b {
            return true;
        }
        if depth > 16 {
            return false;
        }
        if !visited.insert((a, b)) {
            return true;
        }
        let (Some(ta), Some(tb)) = (self.module.types.get(a), self.module.types.get(b)) else {
            return false;
        };
        let eq_bindings = |ma: &std::collections::HashMap<String, TypeId>,
                           mb: &std::collections::HashMap<String, TypeId>,
                           visited: &mut std::collections::HashSet<(TypeId, TypeId)>| {
            ma.len() == mb.len()
                && ma.iter().all(|(k, &va)| {
                    mb.get(k)
                        .is_some_and(|&vb| self.hir_types_structurally_equal(va, vb, visited, depth + 1))
                })
        };
        match (ta, tb) {
            (HirType::Void, HirType::Void)
            | (HirType::Bool, HirType::Bool)
            | (HirType::Any, HirType::Any)
            | (HirType::Char, HirType::Char)
            | (HirType::String, HirType::String)
            | (HirType::Nil, HirType::Nil)
            | (HirType::Unknown, HirType::Unknown) => true,
            (
                HirType::Int {
                    bits: ba,
                    signedness: sa,
                },
                HirType::Int {
                    bits: bb,
                    signedness: sb,
                },
            ) => ba == bb && sa == sb,
            (HirType::Float { bits: ba }, HirType::Float { bits: bb }) => ba == bb,
            (
                HirType::Pointer {
                    kind: ka,
                    capability: ca,
                    inner: ia,
                },
                HirType::Pointer {
                    kind: kb,
                    capability: cb,
                    inner: ib,
                },
            ) => ka == kb && ca == cb && self.hir_types_structurally_equal(*ia, *ib, visited, depth + 1),
            (
                HirType::Array {
                    element: ea,
                    size: sa,
                },
                HirType::Array {
                    element: eb,
                    size: sb,
                },
            ) => sa == sb && self.hir_types_structurally_equal(*ea, *eb, visited, depth + 1),
            (
                HirType::Simd {
                    lanes: la,
                    element: ea,
                },
                HirType::Simd {
                    lanes: lb,
                    element: eb,
                },
            ) => la == lb && self.hir_types_structurally_equal(*ea, *eb, visited, depth + 1),
            (HirType::Tuple(ea), HirType::Tuple(eb)) => {
                ea.len() == eb.len()
                    && ea
                        .iter()
                        .zip(eb.iter())
                        .all(|(&x, &y)| self.hir_types_structurally_equal(x, y, visited, depth + 1))
            }
            (HirType::LabeledTuple(ea), HirType::LabeledTuple(eb)) => {
                ea.len() == eb.len()
                    && ea.iter().zip(eb.iter()).all(|((la, xa), (lb, yb))| {
                        la == lb && self.hir_types_structurally_equal(*xa, *yb, visited, depth + 1)
                    })
            }
            (HirType::Dict { key: ka, value: va }, HirType::Dict { key: kb, value: vb }) => {
                self.hir_types_structurally_equal(*ka, *kb, visited, depth + 1)
                    && self.hir_types_structurally_equal(*va, *vb, visited, depth + 1)
            }
            (HirType::Function { params: pa, ret: ra }, HirType::Function { params: pb, ret: rb }) => {
                self.borrowed_params_agree(a, b)
                    && pa.len() == pb.len()
                    && pa
                        .iter()
                        .zip(pb.iter())
                        .all(|(&x, &y)| self.hir_types_structurally_equal(x, y, visited, depth + 1))
                    && self.hir_types_structurally_equal(*ra, *rb, visited, depth + 1)
            }
            (
                HirType::Struct {
                    name: na,
                    fields: fa,
                    has_snapshot: hsa,
                    generic_params: gpa,
                    is_generic_template: iga,
                    type_bindings: tba,
                },
                HirType::Struct {
                    name: nb,
                    fields: fb,
                    has_snapshot: hsb,
                    generic_params: gpb,
                    is_generic_template: igb,
                    type_bindings: tbb,
                },
            ) => {
                na == nb
                    && hsa == hsb
                    && gpa == gpb
                    && iga == igb
                    && eq_bindings(tba, tbb, visited)
                    && fa.len() == fb.len()
                    && fa.iter().zip(fb.iter()).all(|((fna, fta), (fnb, ftb))| {
                        fna == fnb && self.hir_types_structurally_equal(*fta, *ftb, visited, depth + 1)
                    })
            }
            (
                HirType::Enum {
                    name: na,
                    variants: va,
                    generic_params: gpa,
                    is_generic_template: iga,
                    type_bindings: tba,
                },
                HirType::Enum {
                    name: nb,
                    variants: vb,
                    generic_params: gpb,
                    is_generic_template: igb,
                    type_bindings: tbb,
                },
            ) => {
                na == nb
                    && gpa == gpb
                    && iga == igb
                    && eq_bindings(tba, tbb, visited)
                    && va.len() == vb.len()
                    && va.iter().zip(vb.iter()).all(|((vna, vfa), (vnb, vfb))| {
                        vna == vnb
                            && match (vfa, vfb) {
                                (None, None) => true,
                                (Some(pa), Some(pb)) => {
                                    pa.len() == pb.len()
                                        && pa
                                            .iter()
                                            .zip(pb.iter())
                                            .all(|(&x, &y)| self.hir_types_structurally_equal(x, y, visited, depth + 1))
                                }
                                _ => false,
                            }
                    })
            }
            (
                HirType::UnitType {
                    name: na,
                    repr: ra,
                    bits: ba,
                    signedness: sa,
                    is_float: fa,
                    constraints: ca,
                },
                HirType::UnitType {
                    name: nb,
                    repr: rb,
                    bits: bb,
                    signedness: sb,
                    is_float: fb,
                    constraints: cb,
                },
            ) => {
                na == nb
                    && ba == bb
                    && sa == sb
                    && fa == fb
                    && ca == cb
                    && self.hir_types_structurally_equal(*ra, *rb, visited, depth + 1)
            }
            (HirType::Union { variants: va }, HirType::Union { variants: vb }) => {
                va.len() == vb.len()
                    && va
                        .iter()
                        .zip(vb.iter())
                        .all(|(&x, &y)| self.hir_types_structurally_equal(x, y, visited, depth + 1))
            }
            (HirType::Promise { inner: ia }, HirType::Promise { inner: ib }) => {
                self.hir_types_structurally_equal(*ia, *ib, visited, depth + 1)
            }
            (
                HirType::Mixin {
                    name: na,
                    type_params: tpa,
                    is_generic_template: iga,
                    ..
                },
                HirType::Mixin {
                    name: nb,
                    type_params: tpb,
                    is_generic_template: igb,
                    ..
                },
            ) => na == nb && tpa == tpb && iga == igb,
            (
                HirType::Bitfield {
                    name: na,
                    backing: ba,
                    fields: fa,
                    generic_params: gpa,
                    is_generic_template: iga,
                    type_bindings: tba,
                },
                HirType::Bitfield {
                    name: nb,
                    backing: bb,
                    fields: fb,
                    generic_params: gpb,
                    is_generic_template: igb,
                    type_bindings: tbb,
                },
            ) => {
                na == nb
                    && gpa == gpb
                    && iga == igb
                    && eq_bindings(tba, tbb, visited)
                    && self.hir_types_structurally_equal(*ba, *bb, visited, depth + 1)
                    && fa.len() == fb.len()
                    && fa.iter().zip(fb.iter()).all(|(x, y)| {
                        x.name == y.name
                            && x.bit_offset == y.bit_offset
                            && x.bit_width == y.bit_width
                            && x.is_reserved == y.is_reserved
                            && self.hir_types_structurally_equal(x.ty, y.ty, visited, depth + 1)
                    })
            }
            (HirType::ExternClass { name: na }, HirType::ExternClass { name: nb }) => na == nb,
            _ => false,
        }
    }

    fn hir_param_lists_structurally_equal(&self, a: &[TypeId], b: &[TypeId]) -> bool {
        if a.len() != b.len() {
            return false;
        }
        let mut visited = std::collections::HashSet::new();
        a.iter()
            .zip(b.iter())
            .all(|(&xa, &xb)| self.hir_types_structurally_equal(xa, xb, &mut visited, 0))
    }

    fn record_imported_method_param_type(&mut self, key: String, params: Vec<TypeId>) {
        if self.imported_method_param_collisions.contains(&key) {
            return;
        }
        if let Some(existing) = self.module.imported_method_param_types.get(&key) {
            if !self.hir_param_lists_structurally_equal(existing, &params) {
                self.imported_method_param_collisions.insert(key.clone());
                self.module.imported_method_param_types.remove(&key);
            }
            return;
        }
        self.module.imported_method_param_types.insert(key, params);
    }

    fn register_imported_methods_param_types(
        &mut self,
        owner: &str,
        owner_type_id: Option<TypeId>,
        owner_generic_params: &[String],
        methods: &[simple_parser::ast::FunctionDef],
        declared_aliases: &std::collections::HashMap<String, simple_parser::ast::Type>,
    ) {
        self.register_generic_identity_methods(owner, owner_generic_params, methods);
        let prev_class = self.current_class_type;
        if let Some(id) = owner_type_id.or_else(|| self.module.types.lookup(owner)) {
            self.current_class_type = Some(id);
        }
        let prev_impl_generics = if owner_generic_params.is_empty() {
            None
        } else {
            let mut merged = self.active_impl_generic_params.clone();
            for gp in owner_generic_params {
                if !merged.contains(gp) {
                    merged.push(gp.clone());
                }
            }
            Some(std::mem::replace(&mut self.active_impl_generic_params, merged))
        };

        for method in methods {
            let user_params = if method.params.first().is_some_and(|p| p.name == "self") {
                &method.params[1..]
            } else {
                &method.params[..]
            };
            let key = format!("{}.{}", owner, method.name);
            if user_params.iter().any(|p| p.variadic) {
                self.imported_method_param_collisions.insert(key.clone());
                self.module.imported_method_param_types.remove(&key);
                continue;
            }
            let prev_fn_generics =
                std::mem::replace(&mut self.active_fn_generic_params, method.generic_params.clone());
            let param_types: Vec<TypeId> = user_params
                .iter()
                .map(|p| {
                    let expanded = p.ty.as_ref().map(|t| {
                        if declared_aliases.is_empty() {
                            t.clone()
                        } else {
                            Self::expand_declared_aliases(t, declared_aliases, 0)
                        }
                    });
                    self.signature_param_type(expanded.as_ref())
                })
                .collect();
            self.active_fn_generic_params = prev_fn_generics;
            self.record_imported_method_param_type(key, param_types);
        }

        if let Some(prev) = prev_impl_generics {
            self.active_impl_generic_params = prev;
        }
        self.current_class_type = prev_class;
    }

    fn import_target_cache_key(target: &ImportTarget) -> String {
        format!("{:?}", target)
    }

    fn import_target_exports_name(target: &ImportTarget, name: &str) -> bool {
        match target {
            ImportTarget::Glob => true,
            ImportTarget::Single(item) => item == name,
            ImportTarget::Aliased { name: item, alias } => item == name || alias == name,
            ImportTarget::Group(items) => items.iter().any(|item| Self::import_target_exports_name(item, name)),
        }
    }

    fn import_target_intersects(requested: &ImportTarget, available: &ImportTarget) -> bool {
        let mut requested_names = Vec::new();
        Self::requested_import_names(requested, &mut requested_names);
        if requested_names.is_empty() {
            return true;
        }

        requested_names
            .iter()
            .any(|name| Self::import_target_exports_name(available, name))
    }

    fn resolve_import_target_module_path(module_path: &ModulePath, target: &ImportTarget) -> Option<ModulePath> {
        match target {
            ImportTarget::Single(name) | ImportTarget::Aliased { name, .. } => {
                let mut module_segments = module_path.segments.clone();
                module_segments.push(name.clone());
                Some(ModulePath::new(module_segments))
            }
            _ => None,
        }
    }

    fn is_non_addressable_root_import(module_path: &ModulePath, target: &ImportTarget) -> bool {
        module_path.segments.is_empty() && matches!(target, ImportTarget::Group(_) | ImportTarget::Glob)
    }

    /// The file of the module that module import `recv` names, when that
    /// module declares a struct or class called `member`.
    pub(super) fn module_import_type_file(&mut self, recv: &str, member: &str) -> Option<PathBuf> {
        if !self.module_import_type_names.contains_key(recv) {
            let found = (|| {
                let module = self.module_import_paths.get(recv)?;
                let (resolver, current_file) = (self.module_resolver.as_ref()?, self.current_file.as_ref()?);
                let resolved = self
                    .resolve_imported_module_path(resolver, current_file, module, &ImportTarget::Glob)
                    .ok()?;
                let ast = parsed_imported_module(&resolved.path)?;
                let names: HashSet<String> = ast
                    .items
                    .iter()
                    .filter_map(|item| match item {
                        Node::Class(c) => Some(c.name.clone()),
                        Node::Struct(s) => Some(s.name.clone()),
                        _ => None,
                    })
                    .collect();
                Some((resolved.path, names))
            })();
            self.module_import_type_names.insert(recv.to_string(), found);
        }
        let (file, names) = self.module_import_type_names.get(recv)?.as_ref()?;
        names.contains(member).then(|| file.clone())
    }

    pub(super) fn resolve_imported_module_path(
        &self,
        resolver: &crate::module_resolver::ModuleResolver,
        current_file: &std::path::Path,
        module_path: &ModulePath,
        target: &ImportTarget,
    ) -> LowerResult<crate::module_resolver::ResolvedModule> {
        let target_key = match target {
            ImportTarget::Single(name) | ImportTarget::Aliased { name, .. } => Some(name.clone()),
            ImportTarget::Group(_) | ImportTarget::Glob => None,
        };
        let memo_key = (
            current_file.to_path_buf(),
            module_path.segments.clone(),
            target_key,
        );
        if let Some(hit) = self.resolved_import_paths.borrow().get(&memo_key) {
            return Ok(hit.clone());
        }
        let resolved = self.resolve_imported_module_path_uncached(resolver, current_file, module_path, target)?;
        self.resolved_import_paths.borrow_mut().insert(memo_key, resolved.clone());
        Ok(resolved)
    }

    fn resolve_imported_module_path_uncached(
        &self,
        resolver: &crate::module_resolver::ModuleResolver,
        current_file: &std::path::Path,
        module_path: &ModulePath,
        target: &ImportTarget,
    ) -> LowerResult<crate::module_resolver::ResolvedModule> {
        if let Some(candidate_path) = Self::resolve_import_target_module_path(module_path, target) {
            if let Ok(resolved) = resolver.resolve(&candidate_path, current_file) {
                return Ok(resolved);
            }
        }

        resolver
            .resolve(module_path, current_file)
            .map_err(|e| LowerError::ModuleResolution(format!("{:?}", e)))
    }

    fn load_reexported_symbols_from_items(&mut self, items: &[Node], target: &ImportTarget) -> LowerResult<usize> {
        let mut imported_count = 0;

        for item in items {
            match item {
                Node::UseStmt(use_stmt) => {
                    if Self::import_target_intersects(target, &use_stmt.target) {
                        let prev_suppress = self.glob_private_suppress_depth;
                        self.glob_private_suppress_depth += 1;
                        let loaded = self.load_imported_types_checked(&use_stmt.path, &use_stmt.target);
                        self.glob_private_suppress_depth = prev_suppress;
                        if loaded? {
                            imported_count += 1;
                        }
                    }
                }
                Node::MultiUse(multi_use) => {
                    for (path, nested_target) in &multi_use.imports {
                        if Self::import_target_intersects(target, nested_target) {
                            let prev_suppress = self.glob_private_suppress_depth;
                            self.glob_private_suppress_depth += 1;
                            let loaded = self.load_imported_types_checked(path, nested_target);
                            self.glob_private_suppress_depth = prev_suppress;
                            if loaded? {
                                imported_count += 1;
                            }
                        }
                    }
                }
                Node::ExportUseStmt(export_use) => {
                    if export_use.path.segments.is_empty() {
                        continue;
                    }
                    if Self::import_target_intersects(target, &export_use.target) {
                        let mut selection = Vec::new();
                        Self::forward_private_extern_selection(
                            &self.private_extern_selection,
                            &export_use.target,
                            &mut selection,
                        );
                        let suppress_glob_private = !Self::import_target_has_glob(target);
                        let prev_suppress = self.glob_private_suppress_depth;
                        if suppress_glob_private {
                            self.glob_private_suppress_depth += 1;
                        }
                        let loaded = self.load_imported_types_with_private_externs_checked(
                            &export_use.path,
                            &export_use.target,
                            selection,
                        );
                        self.glob_private_suppress_depth = prev_suppress;
                        if loaded? {
                            imported_count += 1;
                        }
                    }
                }
                _ => {}
            }
        }

        Ok(imported_count)
    }

    fn forward_private_extern_selection(outer: &[String], target: &ImportTarget, out: &mut Vec<String>) {
        match target {
            ImportTarget::Single(name) if outer.contains(name) => out.push(name.clone()),
            ImportTarget::Aliased { name, alias } if outer.contains(alias) => out.push(name.clone()),
            ImportTarget::Group(targets) => {
                for target in targets {
                    Self::forward_private_extern_selection(outer, target, out);
                }
            }
            _ => {}
        }
    }

    fn preregister_imported_type_placeholder(&mut self, item: &Node) {
        match item {
            Node::Class(class_def) => {
                self.module
                    .type_value_kinds
                    .entry(class_def.name.clone())
                    .or_insert(class_def.is_value_type);
                if self.module.types.lookup(&class_def.name).is_none() {
                    self.module.types.register_named(
                        class_def.name.clone(),
                        HirType::Struct {
                            name: class_def.name.clone(),
                            fields: vec![],
                            has_snapshot: false,
                            generic_params: class_def.generic_params.clone(),
                            is_generic_template: class_def.is_generic_template,
                            type_bindings: std::collections::HashMap::new(),
                        },
                    );
                }
            }
            Node::Struct(struct_def) => {
                self.module
                    .type_value_kinds
                    .entry(struct_def.name.clone())
                    .or_insert(true);
                if self.module.types.lookup(&struct_def.name).is_none() {
                    self.module.types.register_named(
                        struct_def.name.clone(),
                        HirType::Struct {
                            name: struct_def.name.clone(),
                            fields: vec![],
                            has_snapshot: false,
                            generic_params: struct_def.generic_params.clone(),
                            is_generic_template: struct_def.is_generic_template,
                            type_bindings: std::collections::HashMap::new(),
                        },
                    );
                }
            }
            Node::Bitfield(bitfield_def) => {
                if self.module.types.lookup(&bitfield_def.name).is_none() {
                    self.module.types.register_named(
                        bitfield_def.name.clone(),
                        HirType::Bitfield {
                            name: bitfield_def.name.clone(),
                            backing: TypeId::U64,
                            fields: vec![],
                            generic_params: Vec::new(),
                            is_generic_template: false,
                            type_bindings: std::collections::HashMap::new(),
                        },
                    );
                }
            }
            Node::Enum(enum_def) => {
                if self.module.types.lookup(&enum_def.name).is_none() {
                    self.module.types.register_named(
                        enum_def.name.clone(),
                        HirType::Enum {
                            name: enum_def.name.clone(),
                            variants: vec![],
                            generic_params: enum_def.generic_params.clone(),
                            is_generic_template: enum_def.is_generic_template,
                            type_bindings: std::collections::HashMap::new(),
                        },
                    );
                }
            }
            Node::Trait(trait_def) => {
                self.module.types.register_alias(trait_def.name.clone(), TypeId::ANY);
            }
            _ => {}
        }
    }

    fn requested_import_names(target: &ImportTarget, out: &mut Vec<String>) {
        match target {
            ImportTarget::Glob => {}
            ImportTarget::Single(name) => out.push(name.clone()),
            ImportTarget::Aliased { name, .. } => out.push(name.clone()),
            ImportTarget::Group(targets) => {
                for nested in targets {
                    Self::requested_import_names(nested, out);
                }
            }
        }
    }

    fn aliased_import_pairs(target: &ImportTarget, out: &mut Vec<(String, String)>) {
        match target {
            ImportTarget::Glob | ImportTarget::Single(_) => {}
            ImportTarget::Aliased { name, alias } => out.push((name.clone(), alias.clone())),
            ImportTarget::Group(targets) => {
                for nested in targets {
                    Self::aliased_import_pairs(nested, out);
                }
            }
        }
    }

    fn item_defines_symbol(item: &Node, name: &str) -> bool {
        match item {
            Node::Class(class_def) => class_def.name == name,
            Node::Struct(struct_def) => struct_def.name == name,
            Node::Bitfield(bitfield_def) => bitfield_def.name == name,
            Node::Enum(enum_def) => enum_def.name == name,
            Node::Function(func_def) => func_def.name == name,
            Node::FunctionAlias(func_alias) => func_alias.name == name,
            Node::TypeAlias(type_alias) => type_alias.name == name,
            Node::ClassAlias(class_alias) => class_alias.name == name,
            Node::Trait(trait_def) => trait_def.name == name,
            Node::Static(static_stmt) => static_stmt.name == name,
            Node::Const(const_stmt) => const_stmt.name == name,
            Node::Let(let_stmt) => Self::extract_pattern_name(&let_stmt.pattern).as_deref() == Some(name),
            Node::Extern(extern_fn) => extern_fn.name == name,
            Node::ExportUseStmt(export_use) => Self::import_target_exports_name(&export_use.target, name),
            Node::InternalExportDecl(decl) => decl.symbols.iter().any(|sym| sym == name),
            _ => false,
        }
    }

    fn item_defines_type_like_symbol(item: &Node, name: &str) -> bool {
        match item {
            Node::Class(class_def) => class_def.name == name,
            Node::Struct(struct_def) => struct_def.name == name,
            Node::Bitfield(bitfield_def) => bitfield_def.name == name,
            Node::Enum(enum_def) => enum_def.name == name,
            Node::TypeAlias(type_alias) => type_alias.name == name,
            Node::ClassAlias(class_alias) => class_alias.name == name,
            Node::Trait(trait_def) => trait_def.name == name,
            _ => false,
        }
    }

    fn item_defines_callable_symbol(item: &Node, name: &str) -> bool {
        match item {
            Node::Function(func_def) => func_def.name == name,
            Node::FunctionAlias(func_alias) => func_alias.name == name,
            Node::Extern(extern_fn) => extern_fn.name == name,
            Node::ExportUseStmt(export_use) => Self::import_target_exports_name(&export_use.target, name),
            Node::InternalExportDecl(decl) => decl.symbols.iter().any(|sym| sym == name),
            _ => false,
        }
    }

    fn is_private_runtime_extern(ext: &simple_parser::ast::ExternDef) -> bool {
        !ext.visibility.is_public()
            && super::module_lowering::extern_attribute_link_target(&ext.attributes)
                .is_some_and(|link| link != ext.name)
    }

    fn export_source_name<'a>(target: &'a ImportTarget, exposed: &'a str) -> Option<&'a str> {
        match target {
            ImportTarget::Glob if !exposed.starts_with('_') => Some(exposed),
            ImportTarget::Single(name) if name == exposed => Some(name),
            ImportTarget::Aliased { name, alias } if alias == exposed => Some(name),
            ImportTarget::Group(targets) => targets.iter().find_map(|target| Self::export_source_name(target, exposed)),
            _ => None,
        }
    }

    /// Track the actual declaration through an export facade. Looking only
    /// at the shared HIR globals can bind a hidden alias to another module's
    /// public namesake while copying its metadata to the renamed spelling.
    fn find_private_extern_origin(
        &self,
        items: &[Node],
        file: &Path,
        name: &str,
        seen: &mut HashSet<(PathBuf, String)>,
    ) -> Option<bool> {
        if seen.len() >= 64 || !seen.insert((file.to_path_buf(), name.to_string())) {
            return None;
        }
        for item in items {
            if !matches!(item, Node::ExportUseStmt(_) | Node::InternalExportDecl(_))
                && Self::item_defines_symbol(item, name)
            {
                return Some(matches!(item, Node::Extern(ext) if Self::is_private_runtime_extern(ext)));
            }
        }

        let resolver = self.module_resolver.as_ref()?;
        let mut found_private = false;
        for item in items {
            let Node::ExportUseStmt(export) = item else { continue };
            let Some(source) = Self::export_source_name(&export.target, name) else { continue };
            if export.path.segments.is_empty() {
                continue;
            }
            let Ok(resolved) = self.resolve_imported_module_path(resolver, file, &export.path, &export.target) else {
                continue;
            };
            let Some(module) = parsed_imported_module(&resolved.path) else { continue };
            match self.find_private_extern_origin(&module.items, &resolved.path, source, seen) {
                Some(false) => return Some(false),
                Some(true) => found_private = true,
                None => {}
            }
        }
        found_private.then_some(true)
    }

    fn materialize_import_aliases(&mut self, items: &[Node], target: &ImportTarget, file: &Path) {
        let mut aliases = Vec::new();
        Self::aliased_import_pairs(target, &mut aliases);

        for (original_name, alias_name) in aliases {
            if alias_name == original_name {
                continue;
            }
            if !items.iter().any(|item| Self::item_defines_symbol(item, &original_name)) {
                continue;
            }

            if !self.private_extern_selection.contains(&original_name)
                && self.find_private_extern_origin(items, file, &original_name, &mut HashSet::new()) == Some(true)
            {
                self.hidden_private_extern_aliases.insert(alias_name);
                continue;
            }

            let is_type_like = items
                .iter()
                .any(|item| Self::item_defines_type_like_symbol(item, &original_name));
            if is_type_like {
                if let Some(type_id) = self.module.types.lookup(&original_name) {
                    // The type-level alias is what lets a dependency's own
                    // signatures (`fn make() -> Alias`) resolve, so it is
                    // registered at every depth.
                    self.module.types.register_alias(alias_name.clone(), type_id);
                    self.register_type_alias_mapping(alias_name.clone(), original_name.clone());
                    // A module global, however, becomes a per-module symbol
                    // (`<importer>__Alias`) at native codegen. A dependency's
                    // private alias published here left every TRANSITIVE
                    // importer referencing an undefined `<importer>__Alias`
                    // (79 such symbols from builtin_blocks_helpers'
                    // `JsonValue as BlockJsonValue` in the core-C Stage 2 link).
                    if self.dependency_import_depth == 0 {
                        self.direct_type_aliases
                            .insert(alias_name.clone(), (original_name.clone(), type_id));
                        self.globals.insert(alias_name.clone(), type_id);
                    }
                }

                // Trait parameters retain their authored name as a MIR hint
                // even though the type registry aliases them to `Any`.  Keep
                // the imported method table reachable under that authored
                // alias, otherwise `use m.{Gateway as CacheGateway}` followed
                // by `fn consume(g: CacheGateway): g.store()` cannot recover
                // the vtable slot and degrades to a bare static `store` call.
                if let Some(trait_info) = self.module.trait_infos.get(&original_name).cloned() {
                    // Alias bindings overwrite consistently with type aliases
                    // and globals. The cloned record retains its canonical
                    // `name`; inference deduplicates by that name while MIR
                    // can resolve the authored alias key directly.
                    self.module.trait_infos.insert(alias_name.clone(), trait_info);
                }
            }

            // A dependency's own alias (`use m.{f as g}` inside an imported
            // module) is private to that module. Publishing its callable
            // metadata under the bare alias retyped the lowered module's own
            // `g`: `crypto_text_to_bytes as text_to_bytes` (`[i64]`) in a
            // dependency made an explicitly imported `text_to_bytes` (`[u8]`)
            // read packed bytes as 8-byte words.
            if self.dependency_import_depth > 0 {
                continue;
            }
            if let Some(symbol_ty) = self.globals.get(&original_name).copied() {
                self.globals.insert(alias_name.clone(), symbol_ty);
            }
            if let Some(return_ty) = self.method_return_types.get(&original_name).copied() {
                self.method_return_types.insert(alias_name.clone(), return_ty);
            }

            if let Some(declared) = self.declared_function_returns.get(&original_name).cloned() {
                self.declared_function_returns.insert(alias_name.clone(), declared);
            }

            let is_callable = items
                .iter()
                .any(|item| Self::item_defines_callable_symbol(item, &original_name));
            if is_callable {
                self.register_function_alias(alias_name.clone(), original_name.clone());
                if self.imported_function_names.contains(&original_name) {
                    self.imported_function_names.insert(alias_name.clone());
                }
                if let Some(fn_ty) = self.imported_function_value_types.get(&original_name).copied() {
                    self.imported_function_value_types.insert(alias_name.clone(), fn_ty);
                }
                let imported_rows = items.iter().find_map(|item| match item {
                    Node::Function(func_def) if func_def.name == original_name => {
                        Some(Self::imported_param_rows(&func_def.params, items))
                    }
                    _ => None,
                });
                let resolved_rows = imported_rows.or_else(|| {
                    (!self.own_declared_function_names.contains(&original_name)).then(|| {
                        let type_row = self.fn_param_type_names.get(&original_name)?.clone();
                        let opt_row = self.fn_param_optional_slots.get(&original_name).cloned().unwrap_or_default();
                        let trait_row = self.fn_param_trait_slots.get(&original_name).cloned().unwrap_or_default();
                        Some((type_row, opt_row, trait_row))
                    })?
                });
                let project_borrowed = self
                    .qualified_import_functions
                    .as_ref()
                    .and_then(|m| m.get(&alias_name))
                    .and_then(|target| {
                        self.project_borrowed_params
                            .as_ref()
                            .and_then(|p| p.functions.get(target))
                    })
                    .cloned();
                let borrowed = project_borrowed.or_else(|| {
                    items.iter().find_map(|item| match item {
                        Node::Function(f) if f.name == original_name => {
                            Some(Self::borrowed_param_row(&f.params, &f.generic_params))
                        }
                        _ => None,
                    })
                });
                if let Some(row) = borrowed.or_else(|| self.fn_param_borrowed.get(&original_name).cloned()) {
                    if !self.own_declared_function_names.contains(&alias_name) {
                        self.fn_param_borrowed.insert(alias_name.clone(), row.clone());
                    }
                    if let Some(target) = self.qualified_import_functions.as_ref().and_then(|m| m.get(&alias_name)) {
                        self.fn_param_borrowed.insert(target.clone(), row);
                    }
                }
                if let Some((type_row, opt_row, trait_row)) = resolved_rows {
                    if !self.own_declared_function_names.contains(&alias_name) {
                        self.merge_fn_param_signature_rows(alias_name.clone(), &type_row, &opt_row, &trait_row);
                    }
                    if let Some(target) = self
                        .qualified_import_functions
                        .as_ref()
                        .and_then(|functions| functions.get(&alias_name))
                        .cloned()
                    {
                        self.merge_fn_param_signature_rows(target, &type_row, &opt_row, &trait_row);
                    }
                }
                if is_callable && !self.own_declared_function_names.contains(&alias_name) {
                    if let Some(target) = self
                        .qualified_import_functions
                        .as_ref()
                        .and_then(|m| m.get(&alias_name))
                        .cloned()
                    {
                        self.record_imported_readonly_params(&alias_name, &target);
                    } else {
                        self.poison_imported_readonly_params(&alias_name);
                    }
                }
                self.record_generic_identity_param_alias(&original_name, &alias_name);
                if self.extern_fn_names.contains(&original_name) {
                    self.extern_fn_names.insert(alias_name.clone());
                }
                if self.erased_runtime_value_fns.contains(&original_name)
                    || super::module_lowering::is_erased_runtime_value_extern(&original_name)
                {
                    self.erased_runtime_value_fns.insert(alias_name.clone());
                }
                if self.pure_functions.contains(&original_name) {
                    self.pure_functions.insert(alias_name.clone());
                }
                if self.immutable_globals.contains(&original_name) {
                    self.immutable_globals.insert(alias_name);
                }
            }
        }
    }

    fn file_might_define_requested_symbol(path: &std::path::Path, requested_names: &[String]) -> bool {
        if requested_names.is_empty() {
            return true;
        }

        let Some(source) = crate::interpreter::probe_source_cached(path, u64::MAX) else {
            return false;
        };

        crate::pipeline::module_loader::source_might_define_requested_symbol(&source, requested_names)
    }

    fn bind_imported_trait_declarations(&mut self, source: &std::path::Path, caller: &std::path::Path, target: &ImportTarget) {
        let source = crate::interpreter::normalize_path_key(source);
        let caller = crate::interpreter::normalize_path_key(caller);
        let declarations = self.trait_declared_owners.get(&source).cloned().unwrap_or_default();
        let mut aliases = Vec::new();
        Self::aliased_import_pairs(target, &mut aliases);
        for (name, declaration) in declarations {
            if self.should_import_symbol(&name, target) {
                let names: Vec<_> = aliases.iter().filter(|(original, _)| original == &name)
                    .map(|(_, alias)| alias.clone()).collect();
                let bindings = self.trait_declared_owners.entry(caller.clone()).or_default();
                if names.is_empty() {
                    bindings.insert(name, declaration);
                } else {
                    for alias in names { bindings.insert(alias, declaration.clone()); }
                }
            }
        }
    }

    /// Remember the enum an import load registered, under every import still on
    /// the active load stack, so a cached re-import can re-assert it.
    fn record_loaded_enum(&mut self, name: &str, ty: HirType, file: &std::path::Path) {
        for key in &self.import_key_stack {
            self.enum_loads
                .entry(key.clone())
                .or_default()
                .push((name.to_string(), ty.clone(), file.to_path_buf()));
        }
    }

    /// Whether an imported enum declaration may be (re)registered under its bare
    /// name. A name some `use` of the module being lowered requests explicitly is
    /// owned by the first file that declares it during that import; a same-named
    /// enum from another file (e.g. a dependency's own `use`) is refused.
    fn claim_imported_enum_name(&mut self, name: &str, declaration_file: &std::path::Path) -> bool {
        if !self.direct_enum_wanted.contains(name) {
            return true;
        }
        match self.direct_enum_owners.get(name) {
            Some(owner) => owner == declaration_file,
            None => {
                self.direct_enum_owners.insert(name.to_string(), declaration_file.to_path_buf());
                true
            }
        }
    }

    /// A cached explicit import still owns the enum names it requests: another
    /// load may have re-registered a same-named enum since, so restore this one.
    fn reassert_cached_enums(&mut self, import_key: &(PathBuf, String), target: &ImportTarget) {
        let mut requested = Vec::new();
        Self::requested_import_names(target, &mut requested);
        for name in requested {
            let found = self
                .enum_loads
                .get(import_key)
                .and_then(|loads| loads.iter().rev().find(|(loaded, ..)| *loaded == name))
                .map(|(_, ty, file)| (ty.clone(), file.clone()));
            if let Some((ty, file)) = found {
                self.module.types.update_named(name.clone(), ty);
                self.direct_enum_owners.insert(name, file);
            }
        }
    }

    fn register_imported_symbols_from_items(&mut self, items: &[Node], target: &ImportTarget, declaration_file: &std::path::Path) -> LowerResult<usize> {
        let mut imported_count = 0;
        let decl_key = crate::interpreter::normalize_path_key(declaration_file);
        let current_key = self.current_file.as_deref().map(|p| {
            if p == declaration_file {
                decl_key.clone()
            } else {
                crate::interpreter::normalize_path_key(p)
            }
        });

        // Intra-file Pass 0: Pre-register ALL struct/class/enum names from this
        // file as empty placeholders, and register scalar unit erasures once per unit.
        let own_consts = super::module_lowering::const_literal_census(items);
        if self.preregistered_unit_placeholders.insert(decl_key.clone()) {
            for item in items {
                self.preregister_imported_type_placeholder(item);
                if let Node::Unit(unit_def) = item {
                    self.register_record_unit_scalar(unit_def);
                }
            }
        }

        let trait_names = Self::collect_trait_names(items);
        let declared_aliases = Self::declared_type_aliases(items);
        // Intra-file Pass 1: Full registration of imported symbols with field resolution
        for (item_idx, item) in items.iter().enumerate() {
            match item {
                Node::Class(class_def) => {
                    if self.should_import_symbol(&class_def.name, target) {
                        let class_type_id = if declared_aliases.is_empty() {
                            self.register_class(class_def)?
                        } else {
                            let mut scoped = class_def.clone();
                            Self::expand_field_aliases(&mut scoped.fields, &declared_aliases);
                            self.register_class(&scoped)?
                        };
                        self.globals.insert(class_def.name.clone(), class_type_id);
                        self.record_imported_type_owner_with_key(&class_def.name, current_key.as_ref());
                        self.resolve_imported_field_defaults(&class_def.name, items, &own_consts, Some(declaration_file));
                        self.record_imported_method_defaults(&class_def.name, &class_def.methods, items, &own_consts, Some(declaration_file));
                        self.register_imported_methods_param_types(
                            &class_def.name,
                            Some(class_type_id),
                            &class_def.generic_params,
                            &class_def.methods,
                            &declared_aliases,
                        );
                        let class_traits: Vec<String> = class_def.mixins.iter().map(|m| m.name.clone()).collect();
                        self.register_inherited_trait_default_signatures(
                            &class_def.name,
                            &class_traits,
                            &class_def.methods,
                            items,
                            declaration_file,
                            &own_consts,
                            &declared_aliases,
                        );
                        imported_count += 1;
                    }
                }
                Node::Enum(enum_def) => {
                    if self.should_import_symbol(&enum_def.name, target) && self.claim_imported_enum_name(&enum_def.name, declaration_file) {
                        self.record_imported_method_names(&enum_def.name, &enum_def.methods, items, &own_consts, Some(declaration_file));
                        self.record_enum_payload_field_names(enum_def);
                        let variants = enum_def
                            .variants
                            .iter()
                            .map(|v| {
                                let fields = v.fields.as_ref().map(|enum_fields| {
                                    enum_fields
                                        .iter()
                                        .map(|f| self.resolve_type(&f.ty).unwrap_or(TypeId::VOID))
                                        .collect()
                                });
                                (v.name.clone(), fields)
                            })
                            .collect();
                        // Use update_named to update the placeholder created in Pass 0
                        // (keeps the same TypeId so earlier references stay valid)
                        let enum_type = HirType::Enum {
                            name: enum_def.name.clone(),
                            variants,
                            generic_params: enum_def.generic_params.clone(),
                            is_generic_template: enum_def.is_generic_template,
                            type_bindings: std::collections::HashMap::new(),
                        };
                        let updated_enum_id = self.module.types.update_named(enum_def.name.clone(), enum_type.clone());
                        let int_values = crate::hir::compute_enum_variant_int_values(&enum_def.variants);
                        self.module.types.set_enum_variant_int_values(updated_enum_id, int_values);
                        self.record_loaded_enum(&enum_def.name, enum_type, declaration_file);
                        // Enum BODY methods: mirror the `Node::Impl` branch
                        // below for return types only. Without this an
                        // imported `SdnValue.get(k) -> SdnValue?` answered ANY
                        // to `lookup_method_return_type`, so `case Some(x)`
                        // over it bound `x: ANY` and the next `x.get(k2)` was
                        // routed by codegen to `rt_index_get` (nil on a user
                        // enum) instead of the user method. Additive: never
                        // fails the import (ANY on an unresolvable type).
                        // doc/08_tracking/bug/jit_option_of_enum_payload_double_unwrap_2026-08-24.md
                        self.register_enum_method_return_types(enum_def);
                        self.register_imported_methods_param_types(
                            &enum_def.name,
                            self.module.types.lookup(&enum_def.name),
                            &enum_def.generic_params,
                            &enum_def.methods,
                            &declared_aliases,
                        );
                        imported_count += 1;
                    }
                }
                Node::Struct(struct_def) => {
                    if self.should_import_symbol(&struct_def.name, target) {
                        let struct_type_id = if declared_aliases.is_empty() {
                            self.register_struct(struct_def)?
                        } else {
                            let mut scoped = struct_def.clone();
                            Self::expand_field_aliases(&mut scoped.fields, &declared_aliases);
                            self.register_struct(&scoped)?
                        };
                        self.globals.insert(struct_def.name.clone(), struct_type_id);
                        self.record_imported_type_owner_with_key(&struct_def.name, current_key.as_ref());
                        self.resolve_imported_field_defaults(&struct_def.name, items, &own_consts, Some(declaration_file));
                        self.record_imported_method_defaults(&struct_def.name, &struct_def.methods, items, &own_consts, Some(declaration_file));
                        self.register_imported_methods_param_types(
                            &struct_def.name,
                            Some(struct_type_id),
                            &struct_def.generic_params,
                            &struct_def.methods,
                            &declared_aliases,
                        );
                        let struct_traits: Vec<String> = struct_def
                            .attributes
                            .iter()
                            .filter(|a| a.name == "implements")
                            .filter_map(|a| a.args.as_ref()?.first())
                            .filter_map(|arg| match arg {
                                Expr::Identifier(name) => Some(name.clone()),
                                _ => None,
                            })
                            .collect();
                        self.register_inherited_trait_default_signatures(
                            &struct_def.name,
                            &struct_traits,
                            &struct_def.methods,
                            items,
                            declaration_file,
                            &own_consts,
                            &declared_aliases,
                        );
                        imported_count += 1;
                    } else if !struct_def.is_generic_template {
                        // Unimported value struct referenced by an imported function
                        // signature (`use m.{pair}` without `Pair`): populate the
                        // placeholder's field layout in `self.module.types` without
                        // exposing `Pair` in `self.globals`, so MIR `copy_if_value_type`
                        // knows its byte size and nested value fields.
                        let is_empty_placeholder = self
                            .module
                            .types
                            .lookup(&struct_def.name)
                            .and_then(|tid| self.module.types.get(tid))
                            .is_some_and(|t| matches!(t, HirType::Struct { fields, .. } if fields.is_empty()));
                        if is_empty_placeholder {
                            let mut scoped_fields = struct_def.fields.clone();
                            if !declared_aliases.is_empty() {
                                Self::expand_field_aliases(&mut scoped_fields, &declared_aliases);
                            }
                            let resolved_fields: Vec<(String, TypeId)> = scoped_fields
                                .iter()
                                .map(|f| (f.name.clone(), self.resolve_type(&f.ty).unwrap_or(TypeId::ANY)))
                                .collect();
                            if !resolved_fields.is_empty() {
                                self.module.types.update_named(
                                    struct_def.name.clone(),
                                    HirType::Struct {
                                        name: struct_def.name.clone(),
                                        fields: resolved_fields,
                                        has_snapshot: struct_def.attributes.iter().any(|a| a.name == "snapshot"),
                                        generic_params: struct_def.generic_params.clone(),
                                        is_generic_template: false,
                                        type_bindings: std::collections::HashMap::new(),
                                    },
                                );
                            }
                        }
                    }
                }
                Node::Bitfield(bitfield_def) => {
                    if self.should_import_symbol(&bitfield_def.name, target) {
                        let bitfield_type_id = self.register_bitfield(bitfield_def)?;
                        self.globals.insert(bitfield_def.name.clone(), bitfield_type_id);
                        imported_count += 1;
                    }
                }
                Node::Function(func_def) => {
                    if self.should_import_symbol(&func_def.name, target) {
                        if super::module_lowering::is_erased_runtime_value_wrapper(func_def) {
                            self.erased_runtime_value_fns.insert(func_def.name.clone());
                        }
                        // A default naming a scalar-literal `const`/`val` in the
                        // callee's module scope (declared locally or imported via
                        // `use`/`export use`) is recorded as that literal; any
                        // non-literal, shadowed, or ambiguous default stays rejected.
                        let defaults = self.resolve_imported_call_site_defaults(
                            items,
                            &own_consts,
                            Some(declaration_file),
                            &func_def.params,
                        );
                        self.record_imported_fn_owner_with_key(&func_def.name, current_key.as_ref());
                        let mut aliases = Vec::new();
                        Self::aliased_import_pairs(target, &mut aliases);
                        for (orig, alias) in &aliases {
                            if orig == &func_def.name && alias != orig {
                                self.record_imported_fn_owner_with_key(alias, current_key.as_ref());
                            }
                        }
                        let mut default_ctor_names = Vec::new();
                        for default_expr in defaults.iter().flatten() {
                            Self::collect_default_ctor_names(default_expr, &mut default_ctor_names);
                        }
                        for ctor_name in default_ctor_names {
                            if self.should_import_symbol(&ctor_name, target) {
                                continue;
                            }
                            let mut matched = false;
                            for ctor_item in items {
                                match ctor_item {
                                    Node::Struct(struct_def) if struct_def.name == ctor_name => {
                                        matched = true;
                                        self.record_imported_type_owner_with_key(&ctor_name, current_key.as_ref());
                                        let conflicting_owner = self
                                            .imported_type_owners
                                            .get(&ctor_name)
                                            .is_some_and(|owners| owners.iter().any(|p| p != &decl_key));
                                        let already_complete = matches!(
                                            self.module.types.lookup(&ctor_name).and_then(|id| self.module.types.get(id)),
                                            Some(HirType::Struct { fields, .. }) if !fields.is_empty()
                                        );
                                        if !self.own_declared_type_names.contains(&ctor_name)
                                            && !conflicting_owner
                                            && !already_complete
                                        {
                                            let struct_type_id = if declared_aliases.is_empty() {
                                                self.register_struct(struct_def)?
                                            } else {
                                                let mut scoped = struct_def.clone();
                                                Self::expand_field_aliases(&mut scoped.fields, &declared_aliases);
                                                self.register_struct(&scoped)?
                                            };
                                            self.globals.insert(ctor_name.clone(), struct_type_id);
                                            self.record_imported_method_defaults(&ctor_name, &struct_def.methods, items, &own_consts, Some(declaration_file));
                                        }
                                        break;
                                    }
                                    Node::Class(class_def) if class_def.name == ctor_name => {
                                        matched = true;
                                        self.record_imported_type_owner_with_key(&ctor_name, current_key.as_ref());
                                        let conflicting_owner = self
                                            .imported_type_owners
                                            .get(&ctor_name)
                                            .is_some_and(|owners| owners.iter().any(|p| p != &decl_key));
                                        let already_complete = matches!(
                                            self.module.types.lookup(&ctor_name).and_then(|id| self.module.types.get(id)),
                                            Some(HirType::Struct { fields, .. }) if !fields.is_empty()
                                        );
                                        if !self.own_declared_type_names.contains(&ctor_name)
                                            && !conflicting_owner
                                            && !already_complete
                                        {
                                            let class_type_id = if declared_aliases.is_empty() {
                                                self.register_class(class_def)?
                                            } else {
                                                let mut scoped = class_def.clone();
                                                Self::expand_field_aliases(&mut scoped.fields, &declared_aliases);
                                                self.register_class(&scoped)?
                                            };
                                            self.globals.insert(ctor_name.clone(), class_type_id);
                                            self.record_imported_method_defaults(&ctor_name, &class_def.methods, items, &own_consts, Some(declaration_file));
                                        }
                                        break;
                                    }
                                    _ => {}
                                }
                            }
                            let _ = matched;
                        }
                        if let Some(key) = &current_key {
                            self.imported_fn_param_defaults
                                .entry(key.clone()).or_default()
                                .insert(func_def.name.clone(), defaults);
                            self.imported_fn_param_names
                                .entry(key.clone()).or_default()
                                .insert(func_def.name.clone(), if func_def.params.iter().any(|p| p.variadic) { Vec::new() } else { func_def.params.iter().map(|p| p.name.clone()).collect() });
                        }
                        let ret_ty = self.resolve_type_opt(&func_def.return_type)?;
                        self.globals.insert(func_def.name.clone(), ret_ty);
                        self.method_return_types.insert(func_def.name.clone(), ret_ty);
                        self.imported_function_names.insert(func_def.name.clone());
                        // A parameter whose type does not resolve in this unit
                        // (generic, or a type the import does not bring in) is
                        // carried as ANY: the value still has the right arity.
                        let params: Vec<TypeId> = func_def
                            .params
                            .iter()
                            .map(|p| self.signature_param_type(p.ty.as_ref()))
                            .collect();
                        // UFCS row (`recv.f(args)` -> `f(recv, args)`), same gates
                        // as a same-module function, plus a first parameter that
                        // resolves here; two imports of one name are ambiguous.
                        let first_param_ty = params.first().copied().unwrap_or(TypeId::ANY);
                        let ufcs_sig = (func_def.generic_params.is_empty()
                            && !func_def.params.iter().any(|p| p.variadic)
                            && first_param_ty != TypeId::ANY
                            && ret_ty != TypeId::ANY)
                            .then(|| {
                                let min_arity = func_def.params.iter().filter(|p| p.default.is_none()).count();
                                (min_arity, func_def.params.len(), first_param_ty, ret_ty)
                            });
                        self.imported_free_fn_ufcs_sigs
                            .entry(func_def.name.clone())
                            .and_modify(|slot| {
                                if *slot != ufcs_sig {
                                    *slot = None;
                                }
                            })
                            .or_insert(ufcs_sig);
                        let fn_ty = self.module.types.register(HirType::Function { params, ret: ret_ty });
                        let mangled_for_borrowed = (self.dependency_import_depth == 0)
                            .then(|| {
                                self.qualified_import_functions
                                    .as_ref()
                                    .and_then(|functions| functions.get(&func_def.name))
                                    .cloned()
                            })
                            .flatten();
                        let imported_borrowed = mangled_for_borrowed
                            .as_ref()
                            .and_then(|mangled| {
                                self.project_borrowed_params
                                    .as_ref()
                                    .and_then(|p| p.functions.get(mangled))
                            })
                            .cloned()
                            .unwrap_or_else(|| Self::borrowed_param_row(&func_def.params, &func_def.generic_params));
                        if imported_borrowed.iter().any(Option::is_some) {
                            self.fn_type_borrowed_params.insert(fn_ty, imported_borrowed.clone());
                        }
                        self.imported_function_value_types.insert(func_def.name.clone(), fn_ty);
                        if !self.own_declared_function_names.contains(&func_def.name) {
                            let (type_row, opt_row, trait_row) =
                                Self::imported_param_rows_with_traits(&func_def.params, &trait_names);
                            self.merge_fn_param_signature_rows(func_def.name.clone(), &type_row, &opt_row, &trait_row);
                            self.fn_param_borrowed.insert(func_def.name.clone(), imported_borrowed.clone());
                            if self.dependency_import_depth == 0 {
                                if let Some(mangled) = mangled_for_borrowed {
                                    self.record_imported_readonly_params(&func_def.name, &mangled);
                                    self.fn_param_borrowed.insert(mangled.clone(), imported_borrowed);
                                    self.merge_fn_param_signature_rows(mangled, &type_row, &opt_row, &trait_row);
                                } else {
                                    self.poison_imported_readonly_params(&func_def.name);
                                }
                            }
                        }
                        if func_def.is_pure() {
                            self.pure_functions.insert(func_def.name.clone());
                        }
                        imported_count += 1;
                    }
                }
                Node::TypeAlias(type_alias) => {
                    if self.should_import_symbol(&type_alias.name, target) {
                        self.register_type_alias(type_alias)?;
                        imported_count += 1;
                    }
                }
                Node::ClassAlias(class_alias) => {
                    if self.should_import_symbol(&class_alias.name, target) {
                        self.register_type_alias_mapping(class_alias.name.clone(), class_alias.target.clone());
                        let alias_ty = class_alias
                            .target_type
                            .clone()
                            .unwrap_or_else(|| simple_parser::ast::Type::Simple(class_alias.target.clone()));
                        if let Ok(base_type) = self.resolve_type(&alias_ty) {
                            if base_type != TypeId::ANY {
                                self.module.types.register_alias(class_alias.name.clone(), base_type);
                            }
                        }
                        imported_count += 1;
                    }
                }
                Node::FunctionAlias(func_alias) => {
                    if self.should_import_symbol(&func_alias.name, target) {
                        self.register_function_alias(func_alias.name.clone(), func_alias.target.clone());
                        imported_count += 1;
                    }
                }
                Node::Trait(trait_def) => {
                    if self.should_import_symbol(&trait_def.name, target) {
                        self.register_trait_in_file(trait_def, Some(declaration_file))?;
                        self.record_imported_method_defaults(&trait_def.name, &trait_def.methods, items, &own_consts, Some(declaration_file));
                        self.record_trait_defaulted_methods(&trait_def.methods);
                        imported_count += 1;
                    }
                }
                Node::Static(_) | Node::Const(_) | Node::Let(_) => {
                    if let Some((name, ty, is_immutable)) =
                        self.resolve_imported_global_decl(item, &items[..item_idx])
                    {
                        if self.should_import_symbol(&name, target) {
                            if is_immutable {
                                self.immutable_globals.insert(name.clone());
                            } else {
                                self.immutable_globals.remove(&name);
                            }
                            self.globals.insert(name, ty);
                            imported_count += 1;
                        } else if self.dependency_import_depth == 0
                            && self.glob_private_suppress_depth == 0
                            && Self::import_target_has_glob(target)
                            && name.starts_with('_')
                            && name.len() > 1
                        {
                            self.record_glob_private_global(name, ty, is_immutable, declaration_file);
                        }
                    }
                }
                Node::Impl(impl_block) => {
                    let type_name = Self::impl_target_type_name(&impl_block.target_type);

                    if let Some(ref type_name) = type_name {
                        let import_for_trait = impl_block
                            .trait_name
                            .as_deref()
                            .is_some_and(|tn| self.should_import_symbol(tn, target));
                        if self.should_import_symbol(type_name, target) || import_for_trait {
                            self.record_imported_method_defaults(type_name, &impl_block.methods, items, &own_consts, Some(declaration_file));
                            let saved_scope = self.enter_impl_signature_scope(impl_block, type_name);
                            let loop_res: LowerResult<()> = (|| {
                                self.register_imported_methods_param_types(
                                    type_name,
                                    None,
                                    &[],
                                    &impl_block.methods,
                                    &declared_aliases,
                                );
                                for method in &impl_block.methods {
                                    let ret_ty = self.resolve_type_opt(&method.return_type)?;
                                    let method_full_name = format!("{}.{}", type_name, method.name);
                                    self.globals.insert(method_full_name.clone(), ret_ty);
                                    self.method_return_types.insert(method_full_name.clone(), ret_ty);
                                    // Mark as imported function so MIR lowering skips it as a global
                                    // (prevents IncompatibleDeclaration when codegen declares it as data)
                                    self.imported_function_names.insert(method_full_name);
                                    if method.is_pure() {
                                        self.pure_functions.insert(format!("{}.{}", type_name, method.name));
                                    }
                                }
                                Ok(())
                            })();
                            self.restore_impl_signature_scope(saved_scope);
                            loop_res?;
                            if let Some(trait_name) = &impl_block.trait_name {
                                self.register_inherited_trait_default_signatures(
                                    type_name,
                                    std::slice::from_ref(trait_name),
                                    &impl_block.methods,
                                    items,
                                    declaration_file,
                                    &own_consts,
                                    &declared_aliases,
                                );
                            }
                            imported_count += 1;
                        }
                    }
                }
                Node::Extern(extern_fn) => {
                    if self.should_import_symbol(&extern_fn.name, target) {
                        if Self::is_private_runtime_extern(extern_fn)
                            && !self.private_extern_selection.contains(&extern_fn.name)
                        {
                            self.hidden_private_extern_aliases.insert(extern_fn.name.clone());
                            self.skipped_private_extern_declarations += 1;
                            continue;
                        }
                        let ret_ty = self.resolve_type_opt(&extern_fn.return_type)?;
                        self.globals.insert(extern_fn.name.clone(), ret_ty);
                        self.method_return_types.insert(extern_fn.name.clone(), ret_ty);
                        // Imported externs participate in function-value lowering via
                        // HIR globals, but they are still function symbols and must be
                        // tracked as such so later MIR/LLVM stages do not redeclare
                        // them as data globals.
                        self.extern_fn_names.insert(extern_fn.name.clone());
                        // Carry the declared parameter types across the import so
                        // MIR call coercion sees the real slots for imported
                        // externs too (raw scalar -> Any boxing). See
                        // `HirModule::extern_param_types`.
                        let param_types = extern_fn
                            .params
                            .iter()
                            .map(|p| self.resolve_type_opt(&p.ty))
                            .collect::<Result<Vec<_>, _>>()?;
                        let fn_params: Vec<TypeId> = extern_fn
                            .params
                            .iter()
                            .map(|p| self.signature_param_type(p.ty.as_ref()))
                            .collect();
                        let fn_ty = self.module.types.register(HirType::Function {
                            params: fn_params,
                            ret: ret_ty,
                        });
                        self.imported_function_value_types
                            .insert(extern_fn.name.clone(), fn_ty);
                        self.module.record_extern_system_abi(
                            &extern_fn.name,
                            &extern_fn.attributes,
                            &param_types,
                            ret_ty,
                        );
                        self.module.extern_param_types.insert(extern_fn.name.clone(), param_types);
                        self.register_extern_link_alias(extern_fn, Some(declaration_file));
                        imported_count += 1;
                    }
                }
                _ => {}
            }
        }

        // Intra-file Pass 2: Transitive type resolution
        // After Pass 1 fully registers imported types, some of their fields may
        // reference types that are still placeholders (0 fields). For example,
        // if layout.spl imports {StyleProps} from css.spl, StyleProps gets fully
        // registered with its fields, but StyleProps.border has type BorderProps
        // which is still a placeholder. This pass finds those placeholder
        // dependencies and fully registers them too.
        // Repeat until no new types are registered (handles multi-level chains
        // like StyleProps -> BorderProps -> BoxEdges). Bounded to 10 iterations.
        let mut transitive_processed: std::collections::HashSet<String> = std::collections::HashSet::new();
        for _iteration in 0..10 {
            // Collect names of types that need full registration:
            // They are referenced by a field of a fully-registered struct,
            // but are themselves still placeholders (0 fields).
            let mut needs_registration: Vec<String> = Vec::new();

            // Only names DEFINED in `items` can ever be registered below, so if
            // none of them is still an unprocessed empty placeholder the
            // whole-registry reachability scan cannot make progress. Skipping
            // it avoids an O(|registry|) walk per imported file (the registry
            // is ~8k types deep into a compiler build).
            let any_candidate = items.iter().any(|item| {
                let name = match item {
                    Node::Class(c) => &c.name,
                    Node::Struct(s) => &s.name,
                    Node::Enum(e) => &e.name,
                    _ => return false,
                };
                if transitive_processed.contains(name) {
                    return false;
                }
                match self.module.types.lookup(name).and_then(|id| self.module.types.get(id)) {
                    Some(HirType::Struct { fields, .. }) => fields.is_empty(),
                    Some(HirType::Enum { variants, .. }) => variants.is_empty(),
                    Some(_) => false,
                    None => true,
                }
            });
            if !any_candidate {
                break;
            }

            let mut pending = Vec::new();
            for (_tid, hir_ty) in self.module.types.iter() {
                if let HirType::Struct { fields, .. } = hir_ty {
                    pending.extend(fields.iter().map(|(_, ty)| *ty));
                }
            }
            // Container edges retain declaration dependencies too: importing
            // ElfObject must complete its [ElfSymbol] element layout from THIS
            // declaration file, not guess among same-named global layouts.
            // TypeIds may form cycles (including recursive containers), so visit
            // each registry node once per registration pass.
            let mut visited = std::collections::HashSet::new();
            while let Some(ty) = pending.pop() {
                if !visited.insert(ty) {
                    continue;
                }
                match self.module.types.get(ty) {
                    Some(HirType::Struct { name, fields, .. }) => {
                        if fields.is_empty() && !transitive_processed.contains(name) {
                            needs_registration.push(name.clone());
                        }
                    }
                    Some(HirType::Enum { name, variants, .. }) => {
                        if variants.is_empty() && !transitive_processed.contains(name) {
                            needs_registration.push(name.clone());
                        }
                        pending.extend(variants.iter().filter_map(|(_, payload)| payload.as_ref()).flatten().copied());
                    }
                    Some(HirType::Array { element, .. } | HirType::Simd { element, .. }) => pending.push(*element),
                    Some(HirType::Pointer { inner, .. } | HirType::Promise { inner }) => pending.push(*inner),
                    Some(HirType::Tuple(elements) | HirType::Union { variants: elements }) => pending.extend(elements.iter().copied()),
                    Some(HirType::LabeledTuple(fields)) => pending.extend(fields.iter().map(|(_, ty)| *ty)),
                    Some(HirType::Dict { key, value }) => pending.extend([*key, *value]),
                    Some(HirType::Function { params, ret }) => {
                        pending.extend(params.iter().copied());
                        pending.push(*ret);
                    }
                    _ => {}
                }
            }

            needs_registration.sort();
            needs_registration.dedup();

            if needs_registration.is_empty() {
                break; // All transitive dependencies resolved
            }

            let mut registered_any = false;
            let mut newly_registered_types = std::collections::HashSet::new();
            for name in &needs_registration {
                transitive_processed.insert(name.clone());
                // Find the matching definition in the imported items and fully register it
                for item in items {
                    match item {
                        Node::Class(class_def) if class_def.name == *name => {
                            if let Ok(type_id) = self.register_class(class_def) {
                                self.globals.insert(class_def.name.clone(), type_id);
                                self.register_imported_methods_param_types(
                                    &class_def.name,
                                    Some(type_id),
                                    &class_def.generic_params,
                                    &class_def.methods,
                                    &declared_aliases,
                                );
                                newly_registered_types.insert(class_def.name.clone());
                                registered_any = true;
                            }
                        }
                        Node::Struct(struct_def) if struct_def.name == *name => {
                            if let Ok(type_id) = self.register_struct(struct_def) {
                                self.globals.insert(struct_def.name.clone(), type_id);
                                self.register_imported_methods_param_types(
                                    &struct_def.name,
                                    Some(type_id),
                                    &struct_def.generic_params,
                                    &struct_def.methods,
                                    &declared_aliases,
                                );
                                newly_registered_types.insert(struct_def.name.clone());
                                registered_any = true;
                            }
                        }
                        Node::Enum(enum_def) if enum_def.name == *name => {
                            self.record_enum_payload_field_names(enum_def);
                            let variants = enum_def
                                .variants
                                .iter()
                                .map(|v| {
                                    let fields = v.fields.as_ref().map(|enum_fields| {
                                        enum_fields
                                            .iter()
                                            .map(|f| self.resolve_type(&f.ty).unwrap_or(TypeId::VOID))
                                            .collect()
                                    });
                                    (v.name.clone(), fields)
                                })
                                .collect();
                            let updated_enum_id = self.module.types.update_named(
                                enum_def.name.clone(),
                                HirType::Enum {
                                    name: enum_def.name.clone(),
                                    variants,
                                    generic_params: enum_def.generic_params.clone(),
                                    is_generic_template: enum_def.is_generic_template,
                                    type_bindings: std::collections::HashMap::new(),
                                },
                            );
                            let int_values = crate::hir::compute_enum_variant_int_values(&enum_def.variants);
                            self.module.types.set_enum_variant_int_values(updated_enum_id, int_values);
                            // Same as the direct-import branch above: a
                            // transitively registered enum keeps its body
                            // methods' return types too.
                            self.register_enum_method_return_types(enum_def);
                            self.register_imported_methods_param_types(
                                &enum_def.name,
                                self.module.types.lookup(&enum_def.name),
                                &enum_def.generic_params,
                                &enum_def.methods,
                                &declared_aliases,
                            );
                            newly_registered_types.insert(enum_def.name.clone());
                            registered_any = true;
                        }
                        _ => {}
                    }
                }
            }
            if !newly_registered_types.is_empty() {
                for item in items {
                    if let Node::Impl(impl_block) = item {
                        if let Some(ref type_name) = Self::impl_target_type_name(&impl_block.target_type) {
                            if newly_registered_types.contains(type_name) {
                                let saved_scope = self.enter_impl_signature_scope(impl_block, type_name);
                                self.register_imported_methods_param_types(
                                    type_name,
                                    None,
                                    &[],
                                    &impl_block.methods,
                                    &declared_aliases,
                                );
                                self.restore_impl_signature_scope(saved_scope);
                            }
                        }
                    }
                }
            }

            if !registered_any {
                break; // No progress — remaining placeholders aren't in this file
            }
        }

        imported_count += self.load_reexported_symbols_from_items(items, target)?;
        // Capture this declaration file's trait signature before another import
        // can overwrite a colliding short trait name in the legacy registry.
        for item in items {
            if let Node::Function(f) = item {
                if self.should_import_symbol(&f.name, target) {
                    self.register_generic_identity_param(&f.name, f);
                    let dispatch = match &f.return_type {
                        Some(simple_parser::ast::Type::Simple(name)) => self.trait_declaration_in_file(name, Some(declaration_file)),
                        _ => None,
                    };
                    self.declared_function_returns.insert(f.name.clone(), dispatch);
                }
            }
        }
        self.materialize_import_aliases(items, target, declaration_file);

        Ok(imported_count)
    }

    fn load_imported_symbols_from_package_siblings(
        &mut self,
        package_init_path: &std::path::Path,
        target: &ImportTarget,
    ) -> LowerResult<usize> {
        let Some(package_dir) = package_init_path.parent() else {
            return Ok(0);
        };

        let mut requested_names = Vec::new();
        Self::requested_import_names(target, &mut requested_names);

        let mut sibling_files: Vec<PathBuf> = match std::fs::read_dir(package_dir) {
            Ok(entries) => entries
                .filter_map(|entry| entry.ok().map(|e| e.path()))
                .filter(|path| {
                    path.extension().is_some_and(|ext| ext == "spl")
                        && path
                            .file_name()
                            .is_some_and(|name| name != "__init__.spl" && name != "mod_stub.spl")
                        && path.is_file()
                        && Self::file_might_define_requested_symbol(path, &requested_names)
                })
                .collect(),
            Err(_) => return Ok(0),
        };

        sibling_files.sort();

        let mut imported_count = 0;
        for sibling_path in sibling_files {
            // Same unit identity as `load_imported_types`: one physical file is one
            // entry, whichever spelling the package scan produced.
            let sibling_key = crate::interpreter::normalize_path_key(&sibling_path);
            if self.loaded_modules.contains(&sibling_key) {
                continue;
            }
            self.loaded_modules.insert(sibling_key);

            // Shared memo, but the two failure messages are reproduced verbatim
            // from the cached text: the cache keeps the io/parse error's
            // `Display` rather than the error itself, precisely so a borrowed
            // entry yields the same diagnostic a private read+parse did.
            let sibling_module = match crate::interpreter::shared_source_for_target(
                &sibling_path, crate::pipeline::cfg_strip::cfg_target(),
            ) {
                crate::interpreter::SharedSource::Parsed { ast: Ok(ast), .. } => ast,
                crate::interpreter::SharedSource::Parsed { ast: Err(e), .. } => {
                    return Err(LowerError::ModuleResolution(format!(
                        "Failed to parse sibling module: {}",
                        e
                    )));
                }
                crate::interpreter::SharedSource::ReadError(e) => {
                    return Err(LowerError::ModuleResolution(format!(
                        "Failed to read sibling module file {:?}: {}",
                        sibling_path, e
                    )));
                }
            };

            let prev_suppress = self.glob_private_suppress_depth;
            self.glob_private_suppress_depth += 1;
            let sibling_res = self.register_imported_symbols_from_items(&sibling_module.items, target, &sibling_path);
            self.glob_private_suppress_depth = prev_suppress;
            imported_count += sibling_res?;
            let declarations = self.trait_declared_owners.get(&crate::interpreter::normalize_path_key(&sibling_path))
                .cloned().unwrap_or_default();
            for (name, declaration) in declarations {
                if self.should_import_symbol(&name, target) {
                    // Keep authored export names here; the outer package-to-
                    // caller handoff applies selective aliases exactly once.
                    self.trait_declared_owners.entry(crate::interpreter::normalize_path_key(package_init_path))
                        .or_default().insert(name, declaration);
                }
            }
        }

        Ok(imported_count)
    }

    /// Pre-register struct/class/enum names from an imported module as placeholder types.
    ///
    /// This is the first pass of a two-pass import loading strategy:
    /// 1. Pre-register all type names (this method) — empty placeholders
    /// 2. Full import loading (load_imported_types) — resolves field types
    ///
    /// The two-pass approach fixes cross-module type ordering bugs where module A
    /// defines a struct with a field whose type is defined in module B. Without
    /// pre-registration, when A is loaded first, B's types aren't available yet
    /// and field types resolve to VOID.
    ///
    /// Example: dom.spl defines `BeDomNode { style: StyleProps }` where
    /// `StyleProps` is in css.spl. Pre-registering ensures StyleProps exists
    /// as a placeholder when BeDomNode's fields are resolved.
    pub(super) fn preregister_imported_type_names(
        &mut self,
        module_path: &ModulePath,
        target: &ImportTarget,
    ) -> LowerResult<()> {
        if Self::is_non_addressable_root_import(module_path, target) {
            return Ok(());
        }

        // Only proceed if we have a module resolver
        let (resolver, current_file) = match (&self.module_resolver, &self.current_file) {
            (Some(r), Some(f)) => (r, f),
            _ => return Ok(()),
        };

        // Resolve module path to filesystem location
        let resolved = match self.resolve_imported_module_path(resolver, current_file, module_path, target) {
            Ok(r) => r,
            Err(_) => return Ok(()), // Silently skip unresolvable modules
        };

        // Placeholders depend only on the unit's items (and its package
        // siblings), are added only when absent and are never removed, so
        // a unit already pre-registered has nothing left to add.
        if !self.preregistered_units.insert(crate::interpreter::normalize_path_key(&resolved.path)) {
            return Ok(());
        }

        // Read and parse the module file (memoized per process: this site
        // re-parsed the same imported module once per `use` that names it).
        let Some(imported_module) = parsed_imported_module(&resolved.path) else {
            return Ok(());
        };

        let previous_file = self.current_file.clone();
        self.current_file = Some(resolved.path.clone());

        // Pre-register type names as empty placeholders
        for item in &imported_module.items {
            self.preregister_imported_type_placeholder(item);
        }

        // Also pre-register types from sibling files in the same package
        if resolved.path.file_name().is_some_and(|name| name == "__init__.spl") {
            let _ = self.preregister_type_names_from_package_siblings(&resolved.path, target);
        }

        self.current_file = previous_file;

        Ok(())
    }

    /// Pre-register type names from sibling files in a package directory.
    fn preregister_type_names_from_package_siblings(
        &mut self,
        package_init_path: &std::path::Path,
        target: &ImportTarget,
    ) -> LowerResult<()> {
        let Some(package_dir) = package_init_path.parent() else {
            return Ok(());
        };

        let mut sibling_files: Vec<PathBuf> = match std::fs::read_dir(package_dir) {
            Ok(entries) => entries
                .filter_map(|entry| entry.ok().map(|e| e.path()))
                .filter(|path| {
                    path.extension().is_some_and(|ext| ext == "spl")
                        && path
                            .file_name()
                            .is_some_and(|name| name != "__init__.spl" && name != "mod_stub.spl")
                        && path.is_file()
                })
                .collect(),
            Err(_) => return Ok(()),
        };
        sibling_files.sort();

        for sibling_path in sibling_files {
            // Same memo as `load_imported_types`, so a sibling this lane (or
            // the interpreter) already read is not read and parsed again. Both
            // failure modes still skip the file silently, as before.
            let Some(sibling_module) = parsed_imported_module(&sibling_path) else {
                continue;
            };

            for item in &sibling_module.items {
                self.preregister_imported_type_placeholder(item);
            }
        }

        Ok(())
    }

    /// Load type definitions from an imported module into the globals symbol table.
    ///
    /// This enables compile-time type checking for imports like:
    /// ```simple
    /// import verification.models.tensor_dimensions.{ShapeError, Dim}
    /// ```
    ///
    /// The function:
    /// 1. Resolves the module path to a filesystem location
    /// 2. Parses the .spl file
    /// 3. Extracts type definitions (classes, enums, structs)
    /// 4. Adds them to self.globals HashMap
    ///
    /// # Arguments
    /// * `module_path` - The module path from the import statement
    /// * `target` - The import target (what symbols to import)
    ///
    /// # Returns
    /// Ok(()) if successful, Err if module can't be loaded or parsed
    pub(super) fn load_imported_types(&mut self, module_path: &ModulePath, target: &ImportTarget) -> LowerResult<()> {
        self.load_imported_types_with_private_externs(module_path, target, Vec::new())
    }

    pub(super) fn load_imported_types_checked(
        &mut self,
        module_path: &ModulePath,
        target: &ImportTarget,
    ) -> LowerResult<bool> {
        self.load_imported_types_with_private_externs_checked(module_path, target, Vec::new())
    }

    fn load_imported_types_with_private_externs_checked(
        &mut self,
        module_path: &ModulePath,
        target: &ImportTarget,
        private_selection: Vec<String>,
    ) -> LowerResult<bool> {
        match self.load_imported_types_with_private_externs(module_path, target, private_selection) {
            Ok(()) => Ok(true),
            Err(e) => super::module_lowering::handle_load_imported_types_error(&module_path.segments, e),
        }
    }

    /// Pass 0.5a + 0.5b: Pre-register imported type names, then load full
    /// imported types before declaration registration.
    pub(super) fn load_module_pass_imports(&mut self, items: &[Node]) -> LowerResult<()> {
        for item in items {
            match item {
                Node::UseStmt(use_stmt) => {
                    if let ImportTarget::Single(name) | ImportTarget::Aliased { name, .. } = &use_stmt.target {
                        let exposed = match &use_stmt.target {
                            ImportTarget::Aliased { alias, .. } => alias,
                            _ => name,
                        };
                        if let Some(module) = Self::resolve_import_target_module_path(&use_stmt.path, &use_stmt.target) {
                            self.module_import_paths.insert(exposed.clone(), module);
                        }
                    }
                    let _ = self.preregister_imported_type_names(&use_stmt.path, &use_stmt.target);
                }
                Node::ExportUseStmt(export_use) if !export_use.path.segments.is_empty() => {
                    let _ = self.preregister_imported_type_names(&export_use.path, &export_use.target);
                }
                _ => {}
            }
        }

        for item in items {
            match item {
                Node::ExportUseStmt(export_use) if !export_use.path.segments.is_empty() => {
                    self.load_imported_types_checked(&export_use.path, &export_use.target)?;
                }
                Node::UseStmt(use_stmt) => {
                    self.load_imported_types_checked(&use_stmt.path, &use_stmt.target)?;
                }
                _ => {}
            }
        }
        self.reassert_direct_type_aliases();

        Ok(())
    }

    /// Loading imports shares one bare-name type table between the module being
    /// lowered and its dependencies, so a dependency's own `class Core` rebinds
    /// a `use m.{Shared as Core}` made here. The module's own `use` decides
    /// what the name means in its body.
    fn reassert_direct_type_aliases(&mut self) {
        let mut aliases: Vec<_> = self.direct_type_aliases.iter().map(|(a, (o, t))| (a.clone(), o.clone(), *t)).collect();
        aliases.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        for (alias, original, type_id) in aliases {
            let mapped = self.resolve_type_alias(&alias) == Some(original.as_str());
            if mapped && self.module.types.lookup(&alias) == Some(type_id) {
                continue;
            }
            self.module.types.register_alias(alias.clone(), type_id);
            self.globals.insert(alias.clone(), type_id);
            if !mapped {
                self.register_type_alias_mapping(alias, original);
            }
        }
    }

    fn load_imported_types_with_private_externs(
        &mut self,
        module_path: &ModulePath,
        target: &ImportTarget,
        mut private_selection: Vec<String>,
    ) -> LowerResult<()> {
        if self.dependency_import_depth == 0 && self.import_stack.is_empty() {
            Self::requested_import_names(target, &mut private_selection);
        }
        private_selection.sort_unstable();
        private_selection.dedup();
        if Self::is_non_addressable_root_import(module_path, target) {
            return Ok(());
        }
        if self.dependency_import_depth == 0 {
            // An explicit `use` of a name (re)claims it for the load below.
            let mut requested = Vec::new();
            Self::requested_import_names(target, &mut requested);
            for name in requested {
                self.direct_enum_owners.remove(&name);
                self.direct_enum_wanted.insert(name);
            }
        }

        // Only proceed if we have a module resolver
        let (resolver, current_file) = match (&self.module_resolver, &self.current_file) {
            (Some(r), Some(f)) => (r, f),
            _ => {
                // No module resolver available - skip type loading
                return Ok(());
            }
        };

        // Resolve module path to filesystem location
        let resolved = self.resolve_imported_module_path(resolver, current_file, module_path, target)?;

        // Identity of the UNIT, not of the spelling that reached it: `src/std/x.spl`
        // and `src/lib/x.spl` are one file, and so are the relative and absolute
        // forms of either. `import_stack` and `current_file` deliberately keep the
        // raw path -- they feed cycle reports and `base_dir` resolution.
        let unit_key = crate::interpreter::normalize_path_key(&resolved.path);
        let caller_key = crate::interpreter::normalize_path_key(current_file);
        let import_key = (unit_key.clone(), Self::import_target_cache_key(target));
        // Dependency and wildcard metadata loads can populate this cache
        // before a real selective import. Replay only affected import keys,
        // and at most once per distinct visibility selection.
        let private_key = (!private_selection.is_empty()).then(|| {
            (unit_key.clone(), format!("{}\u{1}private:{private_selection:?}", import_key.1))
        });
        let cached_private_exclusion = self.private_extern_replay_imports.contains(&import_key);
        let needs_private_replay = cached_private_exclusion
            && private_key.as_ref().is_some_and(|key| !self.loaded_import_targets.contains(key));
        if self.loaded_import_targets.contains(&import_key) && !needs_private_replay {
            if cached_private_exclusion {
                // A containing facade must retain an exclusion from a cached dependency.
                self.skipped_private_extern_declarations += 1;
            }
            if self.dependency_import_depth == 0 {
                self.reassert_cached_enums(&import_key, target);
                if self.glob_private_suppress_depth == 0 && Self::import_target_has_glob(target) {
                    let mut visited = HashSet::new();
                    self.collect_glob_private_globals_from_cached_module(&resolved.path, target, &mut visited);
                }
            }
            self.bind_imported_defaults(&unit_key, &caller_key, target);
            self.bind_imported_trait_declarations(&unit_key, &caller_key, target);
            // The cached load may have been a dependency-only load, which keeps
            // aliases private. A load on behalf of the module being lowered
            // (its own `use`, or a facade re-export it requested) must still
            // bind them. Idempotent when the cached load already did.
            if self.dependency_import_depth == 0 || self.qualified_import_functions.is_some() {
                if let Some(imported_module) = parsed_imported_module(&resolved.path) {
                    if self.dependency_import_depth == 0 {
                        let mut aliases = Vec::new();
                        Self::aliased_import_pairs(target, &mut aliases);
                        if !aliases.is_empty() {
                            let previous_selection = std::mem::replace(&mut self.private_extern_selection, private_selection);
                            self.materialize_import_aliases(&imported_module.items, target, &resolved.path);
                            self.private_extern_selection = previous_selection;
                        }
                    }
                    self.record_top_level_qualified_fn_param_rows(&imported_module.items, target, module_path, &resolved.path);
                }
            }
            return Ok(());
        }

        // Prevent circular imports while still allowing the same module to be
        // materialized later for a different target symbol group.
        //
        // `loaded_modules` is the ACTIVE import path, not a visited set: entries
        // are inserted before recursing and removed after. So reaching a module
        // that is already in it means we have walked an import cycle. That has
        // always been detected here; it was just absorbed silently. Record it so
        // the cycle is reportable, then keep the existing tolerate-and-continue
        // behaviour.
        //
        // `ModuleResolver::check_circular_dependencies` was the intended report
        // path but is unreachable: its `ImportGraph` is only ever fed by
        // `record_import`, whose sole callers are unit tests, so the production
        // graph is permanently empty and the check is a guaranteed `Ok(())`.
        // This is where the real graph is walked, so this is where the cycle is
        // observable.
        if self.loaded_modules.contains(&unit_key) {
            self.record_import_cycle(&resolved.path);
            return Ok(());
        }
        self.loaded_modules.insert(unit_key.clone());
        self.import_stack.push(resolved.path.clone());
        self.import_key_stack.push(import_key.clone());

        if resolved.path.extension().is_some_and(|ext| ext == "smf") {
            let result = self.load_types_from_smf(&resolved.path, target);
            self.import_stack.pop();
            self.import_key_stack.pop();
            self.loaded_modules.remove(&unit_key);
            if result.is_ok() {
                self.loaded_import_targets.insert(import_key);
            }
            return result;
        }

        // Read and parse the module file (memoized per process, same rationale
        // as the pre-register site above).
        let imported_module = parsed_imported_module(&resolved.path).ok_or_else(|| {
            LowerError::ModuleResolution(format!("Failed to read or parse module file {:?}", resolved.path))
        })?;

        let previous_file = self.current_file.clone();
        self.current_file = Some(resolved.path.clone());

        let previous_selection = std::mem::replace(&mut self.private_extern_selection, private_selection);
        let skipped_before = self.skipped_private_extern_declarations;
        let deps_key = (unit_key.clone(), self.private_extern_selection.clone());

        let result = (|| {
            if let Some(&deps_had_skipped) = self.loaded_unit_deps.get(&deps_key) {
                if deps_had_skipped {
                    self.skipped_private_extern_declarations += 1;
                }
            } else {
                // Transitive type NAMES first, mirroring the entry module's Pass
                // 0.5a in module_pass.rs. Without this, only the ENTRY module's
                // `use` statements ever pre-registered names, so a symbol whose
                // signature mentions a type the IMPORTED module itself imports
                // (`trait InputBackend: me poll_mouse() -> MouseEvent?` in a module
                // that does `use input.event.{MouseEvent}`) failed with
                // `Unknown type: MouseEvent`, the whole import was abandoned with a
                // [WARN], and the value degraded to ANY -- which then fails every
                // later field access. Names only, and `preregister_imported_type_names`
                // is already cycle-safe, so this cannot recurse unboundedly.
                for item in &imported_module.items {
                    match item {
                        Node::UseStmt(use_stmt) => {
                            let _ = self.preregister_imported_type_names(&use_stmt.path, &use_stmt.target);
                        }
                        Node::ExportUseStmt(export_use) if !export_use.path.segments.is_empty() => {
                            let _ = self.preregister_imported_type_names(&export_use.path, &export_use.target);
                        }
                        _ => {}
                    }
                }
                // ...then their full definitions (Pass 0.5b's counterpart). The
                // name alone only yields an EMPTY placeholder struct, so field
                // access on it still fails; the fields have to come across too.
                // Cycle-guarded by `loaded_modules`/`loaded_import_targets` above.
                //
                // These are the imported module's OWN imports: loaded only so its
                // signatures resolve, never as names of the module being lowered.
                let prev_dependency_depth = self.dependency_import_depth;
                self.dependency_import_depth += 1;
                let dep_res: LowerResult<()> = (|| {
                    for item in &imported_module.items {
                        match item {
                            Node::UseStmt(use_stmt) => {
                                self.load_imported_types_checked(&use_stmt.path, &use_stmt.target)?;
                            }
                            Node::ExportUseStmt(export_use) if !export_use.path.segments.is_empty() => {
                                self.load_imported_types_checked(&export_use.path, &export_use.target)?;
                            }
                            _ => {}
                        }
                    }
                    Ok(())
                })();
                self.dependency_import_depth = prev_dependency_depth;
                dep_res?;
                self.loaded_unit_deps
                    .insert(deps_key, self.skipped_private_extern_declarations != skipped_before);
            }

            let imported_count = self.register_imported_symbols_from_items(&imported_module.items, target, &resolved.path)?;
            let prefix = module_path.segments.join(".");
            if !prefix.is_empty() {
                for item in &imported_module.items {
                    if let Node::Function(f) = item {
                        if self.should_import_symbol(&f.name, target) {
                            self.register_generic_identity_param(&format!("{}.{}", prefix, f.name), f);
                            if let Some(short) = module_path.segments.last() {
                                self.register_generic_identity_param(&format!("{}.{}", short, f.name), f);
                            }
                            if let Some(dispatch) = self.declared_function_returns.get(&f.name).cloned() {
                                self.declared_function_returns.insert(format!("{}.{}", prefix, f.name), dispatch);
                            }
                        }
                    }
                }
            }
            if self.dependency_import_depth == 0 || self.qualified_import_functions.is_some() {
                self.record_top_level_qualified_fn_param_rows(&imported_module.items, target, module_path, &resolved.path);
            }

            if imported_count == 0 && resolved.path.file_name().is_some_and(|name| name == "__init__.spl") {
                let _ = self.load_imported_symbols_from_package_siblings(&resolved.path, target)?;
            }

            Ok(())
        })();

        self.private_extern_selection = previous_selection;
        self.current_file = previous_file;
        self.import_stack.pop();
        self.import_key_stack.pop();
        self.loaded_modules.remove(&unit_key);
        if result.is_ok() {
            self.bind_imported_defaults(&unit_key, &caller_key, target);
            self.bind_imported_trait_declarations(&unit_key, &caller_key, target);
            if self.skipped_private_extern_declarations != skipped_before {
                self.private_extern_replay_imports.insert(import_key.clone());
            }
            if let Some(key) = private_key {
                if self.private_extern_replay_imports.contains(&import_key) {
                    self.loaded_import_targets.insert(key);
                }
            }
            self.loaded_import_targets.insert(import_key);
        }
        result
    }

    /// Record the import cycle that closes when `repeated` is re-entered while
    /// it is still on the active import path.
    ///
    /// The recorded cycle is the suffix of the active path starting at the
    /// earlier visit of `repeated`, closed by `repeated` itself, so it reads as
    /// `a -> b -> c -> a`. Duplicates are dropped: the same cycle is reached
    /// once per import target group, and reporting it many times would bury the
    /// distinct cycles.
    fn record_top_level_qualified_fn_param_rows(
        &mut self,
        items: &[Node],
        target: &ImportTarget,
        module_path: &ModulePath,
        declaration_file: &Path,
    ) {
        let effective_path = Self::resolve_import_target_module_path(module_path, target).filter(|candidate| {
            declaration_file
                .file_stem()
                .and_then(|s| s.to_str())
                .is_some_and(|stem| candidate.segments.last().map(String::as_str) == Some(stem))
        });
        let path_segments: &[String] = effective_path
            .as_ref()
            .map(|p| p.segments.as_slice())
            .unwrap_or(&module_path.segments);
        let prefix = path_segments.join(".");
        let mangled_prefix = path_segments.join("__");
        let mut aliases = Vec::new();
        Self::aliased_import_pairs(target, &mut aliases);
        let mut own_consts: Option<super::module_lowering::ConstLiteralCensus> = None;
        for item in items {
            let Node::Function(f) = item else { continue };
            let direct_import = self.dependency_import_depth == 0 && self.should_import_symbol(&f.name, target);
            let qualified = (!prefix.is_empty()).then(|| format!("{}.{}", prefix, f.name));
            let short_qualified = path_segments
                .last()
                .map(|short| format!("{}.{}", short, f.name));
            let alias_qualified: Vec<String> = aliases
                .iter()
                .map(|(_, alias)| format!("{}.{}", alias, f.name))
                .collect();
            let mangled_by_path = (!mangled_prefix.is_empty()).then(|| format!("{}__{}", mangled_prefix, f.name));
            let mangled_by_path_mapped = self.qualified_import_functions.as_ref().is_some_and(|functions| {
                mangled_by_path
                    .as_ref()
                    .is_some_and(|mp| functions.values().any(|v| v == mp))
            });
            let primary_mangled: Option<String> = self
                .qualified_import_functions
                .as_ref()
                .and_then(|functions| qualified.as_ref().and_then(|q| functions.get(q)).cloned())
                .or_else(|| mangled_by_path_mapped.then(|| mangled_by_path.clone()).flatten());
            let key_conflicts_with_other_module = |mangled: Option<&String>| -> bool {
                match (primary_mangled.as_ref(), mangled) {
                    (Some(pm), Some(m)) => pm != m,
                    _ => false,
                }
            };
            let qualified_mapped = mangled_by_path_mapped
                || self.qualified_import_functions.as_ref().is_some_and(|functions| {
                    qualified.as_ref().is_some_and(|q| functions.contains_key(q))
                        || short_qualified.as_ref().is_some_and(|sq| {
                            functions
                                .get(sq)
                                .is_some_and(|m| !key_conflicts_with_other_module(Some(m)))
                        })
                        || alias_qualified.iter().any(|aq| {
                            functions
                                .get(aq)
                                .is_some_and(|m| !key_conflicts_with_other_module(Some(m)))
                        })
                });
            if !direct_import && !qualified_mapped {
                continue;
            }
            let (type_row, opt_row, trait_row) =
                Self::imported_param_rows_with_traits(&f.params, &Self::collect_trait_names(items));
            let mut param_keys: Vec<String> = Vec::new();
            if direct_import && !self.own_declared_function_names.contains(&f.name) {
                if let Some(mangled) = self
                    .qualified_import_functions
                    .as_ref()
                    .and_then(|functions| functions.get(&f.name))
                    .cloned()
                {
                    if !key_conflicts_with_other_module(Some(&mangled)) {
                        self.merge_fn_param_signature_rows(mangled.clone(), &type_row, &opt_row, &trait_row);
                        param_keys.push(mangled);
                    }
                }
            }
            if let Some(q) = qualified.clone() {
                let q_mangled = self
                    .qualified_import_functions
                    .as_ref()
                    .and_then(|functions| functions.get(&q))
                    .cloned();
                if !key_conflicts_with_other_module(q_mangled.as_ref()) {
                    self.merge_fn_param_signature_rows(q.clone(), &type_row, &opt_row, &trait_row);
                    param_keys.push(q.clone());
                    if let Some(mangled) = q_mangled {
                        self.merge_fn_param_signature_rows(mangled.clone(), &type_row, &opt_row, &trait_row);
                        param_keys.push(mangled);
                    }
                }
            }
            if let Some(short_key) = short_qualified.filter(|sq| qualified.as_deref() != Some(sq.as_str())) {
                let short_mangled = self
                    .qualified_import_functions
                    .as_ref()
                    .and_then(|functions| functions.get(&short_key))
                    .cloned();
                let dep_safe = self.dependency_import_depth == 0
                    || (primary_mangled.is_some() && short_mangled == primary_mangled);
                if dep_safe && !key_conflicts_with_other_module(short_mangled.as_ref()) {
                    self.merge_fn_param_signature_rows(short_key.clone(), &type_row, &opt_row, &trait_row);
                    param_keys.push(short_key.clone());
                    if let Some(mangled) = short_mangled {
                        self.merge_fn_param_signature_rows(mangled.clone(), &type_row, &opt_row, &trait_row);
                        param_keys.push(mangled);
                    }
                }
            }
            for aq in alias_qualified {
                let aq_mangled = self
                    .qualified_import_functions
                    .as_ref()
                    .and_then(|functions| functions.get(&aq))
                    .cloned();
                let dep_safe = self.dependency_import_depth == 0
                    || (primary_mangled.is_some() && aq_mangled == primary_mangled);
                if dep_safe && !key_conflicts_with_other_module(aq_mangled.as_ref()) {
                    self.merge_fn_param_signature_rows(aq.clone(), &type_row, &opt_row, &trait_row);
                    param_keys.push(aq.clone());
                    if let Some(mangled) = aq_mangled {
                        self.merge_fn_param_signature_rows(mangled.clone(), &type_row, &opt_row, &trait_row);
                        param_keys.push(mangled);
                    }
                }
            }
            if mangled_by_path_mapped {
                if let Some(mp) = mangled_by_path {
                    self.merge_fn_param_signature_rows(mp.clone(), &type_row, &opt_row, &trait_row);
                    param_keys.push(mp);
                }
            }
            let census = own_consts.get_or_insert_with(|| super::module_lowering::const_literal_census(items));
            let defaults = self.resolve_imported_call_site_defaults(
                items,
                census,
                Some(declaration_file),
                &f.params,
            );
            let names: Vec<String> = if f.params.iter().any(|p| p.variadic) {
                Vec::new()
            } else {
                f.params.iter().map(|p| p.name.clone()).collect()
            };
            for key in param_keys {
                self.fn_param_defaults
                    .entry(key.clone())
                    .or_insert_with(|| defaults.clone());
                self.fn_param_names
                    .entry(key)
                    .or_insert_with(|| names.clone());
            }
        }
    }

    pub(super) fn record_import_cycle(&mut self, repeated: &Path) {
        // `loaded_modules` is keyed by canonical realpath while the stack keeps the
        // raw spellings the reports print, so the position search has to compare
        // identities, not strings -- otherwise a cycle closed through an alias
        // spelling would go unnamed.
        let repeated_key = crate::interpreter::normalize_path_key(repeated);
        let Some(start) = self
            .import_stack
            .iter()
            .position(|p| crate::interpreter::normalize_path_key(p) == repeated_key)
        else {
            // `repeated` is in `loaded_modules` but not on the ordered stack.
            // That happens for the sibling-package scan, which marks modules
            // visited without pushing them; there is no cycle to name.
            return;
        };

        let mut cycle: Vec<PathBuf> = self.import_stack[start..].to_vec();
        cycle.push(repeated.to_path_buf());

        if !self.import_cycles.contains(&cycle) {
            self.import_cycles.push(cycle);
        }
    }

    fn load_types_from_smf(&mut self, smf_path: &Path, target: &ImportTarget) -> LowerResult<()> {
        use simple_common::smf::{SectionType, SmfHeader, SmfSection, SmfSymbol, SymbolType};
        use std::io::{Read, Seek, SeekFrom};

        let mut file = std::fs::File::open(smf_path)
            .map_err(|e| LowerError::ModuleResolution(format!("Failed to open SMF {:?}: {}", smf_path, e)))?;

        let header = SmfHeader::read_trailer(&mut file)
            .map_err(|e| LowerError::ModuleResolution(format!("Failed to read SMF header {:?}: {}", smf_path, e)))?;

        if header.symbol_count == 0 {
            return Ok(());
        }

        let mut string_table = Vec::new();
        if header.section_count > 0 && header.section_table_offset > 0 {
            let sec_size = std::mem::size_of::<SmfSection>();
            if file.seek(SeekFrom::Start(header.section_table_offset)).is_ok() {
                let mut sec_buf = vec![0u8; sec_size * header.section_count as usize];
                if file.read_exact(&mut sec_buf).is_ok() {
                    for i in 0..header.section_count as usize {
                        let section: SmfSection =
                            unsafe { std::ptr::read(sec_buf[i * sec_size..].as_ptr() as *const SmfSection) };
                        if section.section_type == SectionType::StrTab && section.size > 0 {
                            if file.seek(SeekFrom::Start(section.offset)).is_ok() {
                                string_table.resize(section.size as usize, 0u8);
                                let _ = file.read_exact(&mut string_table);
                            }
                            break;
                        }
                    }
                }
            }
        }

        if string_table.is_empty() {
            return Ok(());
        }

        let sym_size = std::mem::size_of::<SmfSymbol>();
        if file.seek(SeekFrom::Start(header.symbol_table_offset)).is_err() {
            return Ok(());
        }
        let mut sym_buf = vec![0u8; sym_size * header.symbol_count as usize];
        if file.read_exact(&mut sym_buf).is_err() {
            return Ok(());
        }

        for i in 0..header.symbol_count as usize {
            let sym: SmfSymbol = unsafe { std::ptr::read(sym_buf[i * sym_size..].as_ptr() as *const SmfSymbol) };

            let name = smf_read_string(&string_table, sym.name_offset as usize);
            if name.is_empty() || !self.should_import_symbol(&name, target) {
                continue;
            }

            match sym.sym_type {
                SymbolType::Type | SymbolType::Trait => {
                    if self.module.types.lookup(&name).is_none() {
                        self.module.types.register_named(
                            name.clone(),
                            HirType::Struct {
                                name: name.clone(),
                                fields: vec![],
                                has_snapshot: false,
                                generic_params: vec![],
                                is_generic_template: sym.is_generic_template(),
                                type_bindings: std::collections::HashMap::new(),
                            },
                        );
                    }
                    let type_id = self.module.types.lookup(&name).unwrap_or(TypeId::ANY);
                    self.globals.insert(name, type_id);
                }
                SymbolType::Function => {
                    self.globals.insert(name.clone(), TypeId::ANY);
                    self.imported_function_names.insert(name);
                }
                SymbolType::Constant => {
                    self.globals.insert(name, TypeId::ANY);
                }
                _ => {}
            }
        }

        Ok(())
    }

    /// Check if a symbol should be imported based on the import target.
    #[allow(clippy::only_used_in_recursion)] // reason: parameter threaded for consistency with sibling function signatures
    /// Non-refined type aliases declared in `items`, keyed by name. Used to
    /// resolve an imported class/struct's field types in the DECLARING
    /// module's alias scope: a selective import (`use m.{Holder}`) does not
    /// bring in a private `type Alias = {text: T}`, so resolving the field in
    /// the importer erased it to `Any`, and dict calls on it (`.contains_key`)
    /// were bound by bare name to unrelated user methods.
    /// doc/08_tracking/bug/stage2_lower_trait_alias_dict_dispatch_segv_2026-10-24.md
    fn declared_type_aliases(items: &[Node]) -> std::collections::HashMap<String, simple_parser::ast::Type> {
        items
            .iter()
            .filter_map(|item| match item {
                Node::TypeAlias(ta) if ta.where_clause.is_none() => Some((ta.name.clone(), ta.ty.clone())),
                _ => None,
            })
            .collect()
    }

    /// Expand declaring-module aliases inside a field type. Depth-bounded so a
    /// self-referential alias cannot recurse forever.
    pub(super) fn expand_declared_aliases(
        ty: &simple_parser::ast::Type,
        aliases: &std::collections::HashMap<String, simple_parser::ast::Type>,
        depth: usize,
    ) -> simple_parser::ast::Type {
        use simple_parser::ast::Type;
        if depth > 16 {
            return ty.clone();
        }
        let rec = |t: &Type| Self::expand_declared_aliases(t, aliases, depth + 1);
        match ty {
            Type::Simple(name) => match aliases.get(name) {
                Some(target) => rec(target),
                None => ty.clone(),
            },
            Type::Generic { name, args } => Type::Generic {
                name: name.clone(),
                args: args.iter().map(rec).collect(),
            },
            Type::Optional(inner) => Type::Optional(Box::new(rec(inner))),
            Type::Array { element, size } => Type::Array {
                element: Box::new(rec(element)),
                size: size.clone(),
            },
            Type::Tuple(elems) => Type::Tuple(elems.iter().map(rec).collect()),
            Type::Union(elems) => Type::Union(elems.iter().map(rec).collect()),
            Type::Pointer { kind, inner } => Type::Pointer {
                kind: *kind,
                inner: Box::new(rec(inner)),
            },
            Type::Capability { capability, inner } => Type::Capability {
                capability: capability.clone(),
                inner: Box::new(rec(inner)),
            },
            Type::Function { params, ret } => Type::Function {
                params: params.iter().map(rec).collect(),
                ret: ret.as_ref().map(|r| Box::new(rec(r))),
            },
            _ => ty.clone(),
        }
    }

    fn expand_field_aliases(
        fields: &mut [simple_parser::ast::Field],
        aliases: &std::collections::HashMap<String, simple_parser::ast::Type>,
    ) {
        for field in fields {
            field.ty = Self::expand_declared_aliases(&field.ty, aliases, 0);
        }
    }

    pub(super) fn resolve_imported_global_decl(
        &mut self,
        item: &Node,
        prior_items: &[Node],
    ) -> Option<(String, TypeId, bool)> {
        match item {
            Node::Static(static_stmt) => {
                let ty = if let Some(ref t) = static_stmt.ty {
                    self.resolve_type(t).unwrap_or(TypeId::ANY)
                } else {
                    self.resolve_imported_global_init_type(Some(&static_stmt.value), prior_items)
                };
                let is_immutable = matches!(static_stmt.mutability, simple_parser::ast::Mutability::Immutable);
                Some((static_stmt.name.clone(), ty, is_immutable))
            }
            Node::Const(const_stmt) => {
                let ty = if let Some(ref t) = const_stmt.ty {
                    self.resolve_type(t).unwrap_or(TypeId::ANY)
                } else if matches!(&const_stmt.value, Expr::Integer(_)) {
                    // Unannotated integer literal const -> infer i64 so comparisons
                    // against imported consts don't fall into the ANY boxing path
                    // (bug: stage4_imported_const_compare)
                    TypeId::I64
                } else if matches!(&const_stmt.value, Expr::String(_) | Expr::FString { .. }) {
                    TypeId::STRING
                } else {
                    TypeId::ANY
                };
                Some((const_stmt.name.clone(), ty, true))
            }
            Node::Let(let_stmt) => {
                let name = Self::extract_pattern_name(&let_stmt.pattern)?;
                let ty = if let Some(ref t) = let_stmt.ty {
                    self.resolve_type(t).unwrap_or(TypeId::ANY)
                } else if let Some(t) = Self::extract_pattern_type(&let_stmt.pattern) {
                    self.resolve_type(t).unwrap_or(TypeId::ANY)
                } else {
                    self.resolve_imported_global_init_type(let_stmt.value.as_ref(), prior_items)
                };
                let is_immutable = matches!(let_stmt.mutability, simple_parser::ast::Mutability::Immutable);
                Some((name, ty, is_immutable))
            }
            _ => None,
        }
    }

    pub(super) fn record_glob_private_global(
        &mut self,
        name: String,
        ty: TypeId,
        is_immutable: bool,
        declaration_file: &std::path::Path,
    ) {
        let canonical = crate::interpreter::normalize_path_key(declaration_file);
        match self.glob_private_globals.entry(name) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(super::lowerer::GlobPrivateGlobal {
                    ty,
                    is_immutable,
                    source_file: canonical,
                    ambiguous: false,
                });
            }
            std::collections::hash_map::Entry::Occupied(mut slot) => {
                let existing = slot.get_mut();
                if existing.source_file != canonical {
                    existing.ambiguous = true;
                } else if existing.ty == TypeId::ANY && ty != TypeId::ANY {
                    existing.ty = ty;
                }
            }
        }
    }

    pub(super) fn promote_glob_private_global(&mut self, name: &str) -> LowerResult<Option<TypeId>> {
        if let Some(&ty) = self.globals.get(name) {
            return Ok(Some(ty));
        }
        let Some(entry) = self.glob_private_globals.get(name).cloned() else {
            return Ok(None);
        };
        if entry.ambiguous {
            return Err(LowerError::Unsupported(format!(
                "ambiguous private global `{name}` must be imported explicitly"
            )));
        }
        self.globals.insert(name.to_string(), entry.ty);
        if entry.is_immutable {
            self.immutable_globals.insert(name.to_string());
        }
        Ok(Some(entry.ty))
    }

    fn collect_glob_private_globals_from_cached_module(
        &mut self,
        module_file: &std::path::Path,
        target: &ImportTarget,
        visited: &mut HashSet<PathBuf>,
    ) {
        let unit_key = crate::interpreter::normalize_path_key(module_file);
        if !visited.insert(unit_key) {
            return;
        }
        let Some(imported_module) = parsed_imported_module(module_file) else {
            return;
        };
        for (item_idx, item) in imported_module.items.iter().enumerate() {
            if let Some((name, ty, is_immutable)) =
                self.resolve_imported_global_decl(item, &imported_module.items[..item_idx])
            {
                if !self.should_import_symbol(&name, target) && name.starts_with('_') && name.len() > 1 {
                    self.record_glob_private_global(name, ty, is_immutable, module_file);
                }
            }
        }
        let previous_file = self.current_file.clone();
        self.current_file = Some(module_file.to_path_buf());
        for item in &imported_module.items {
            if let Node::ExportUseStmt(export_use) = item {
                if export_use.path.segments.is_empty()
                    || !Self::import_target_has_glob(&export_use.target)
                    || !Self::import_target_intersects(target, &export_use.target)
                {
                    continue;
                }
                let resolved_path = match (&self.module_resolver, &self.current_file) {
                    (Some(r), Some(f)) => self
                        .resolve_imported_module_path(r, f, &export_use.path, &export_use.target)
                        .ok()
                        .map(|m| m.path),
                    _ => None,
                };
                if let Some(child_path) = resolved_path {
                    self.collect_glob_private_globals_from_cached_module(&child_path, &export_use.target, visited);
                }
            }
        }
        self.current_file = previous_file;
    }

    fn should_import_symbol(&self, name: &str, target: &ImportTarget) -> bool {
        match target {
            ImportTarget::Glob => !name.starts_with('_'),
            ImportTarget::Single(n) => n == name, // Import if matches
            ImportTarget::Group(targets) => {
                // Check if any target in the group matches
                targets.iter().any(|t| self.should_import_symbol(name, t))
            }
            ImportTarget::Aliased { name: n, .. } => n == name, // Import if matches (will be aliased later)
        }
    }

    /// Record `Enum.method -> declared return type` for every method declared
    /// in an imported enum's BODY. `Node::Impl` blocks already do this (see
    /// the `Node::Impl` branch in `load_imported_types`); enum-body methods
    /// had no equivalent, so `lookup_method_return_type` answered ANY for
    /// them. Additive and never fails the import: an unresolvable return type
    /// records ANY, which is exactly what the lookup returned before.
    fn register_enum_method_return_types(&mut self, enum_def: &simple_parser::ast::EnumDef) {
        for method in &enum_def.methods {
            let ret_ty = self.resolve_type_opt(&method.return_type).unwrap_or(TypeId::ANY);
            let qualified = format!("{}.{}", enum_def.name, method.name);
            self.method_return_types.insert(qualified, ret_ty);
        }
    }
}

fn smf_read_string(table: &[u8], offset: usize) -> String {
    if offset >= table.len() {
        return String::new();
    }
    let end = table[offset..]
        .iter()
        .position(|&b| b == 0)
        .map(|p| offset + p)
        .unwrap_or(table.len());
    String::from_utf8_lossy(&table[offset..end]).into_owned()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::lower::error::LowerError;
    use crate::hir::lower::lowerer::Lowerer;
    use crate::hir::types::{HirExprKind, HirStmt, TypeId};
    use crate::module_resolver::ModuleResolver;
    use crate::test_helpers::create_test_project;
    use simple_parser::Parser;
    use std::fs;

    /// Two spellings of ONE physical file are ONE loader unit.
    ///
    /// The repo reaches the same stdlib file through a symlinked directory
    /// (`src/std` -> `lib`, `src/compiler/common` -> `00.common`) and through
    /// both relative and absolute spellings. Keying the parse memo by the raw
    /// path made each spelling its own unit: one extra read + full re-parse per
    /// alias, and a second registration of the same types into the lowerer.
    /// Object identity is the observable -- one unit means one `Arc`.
    #[test]
    fn alias_spellings_of_one_file_are_one_parsed_unit() {
        let dir = create_test_project();
        let real_dir = dir.path().join("pkg");
        fs::create_dir_all(&real_dir).expect("create pkg dir");
        let m = real_dir.join("types.spl");
        fs::write(&m, "pub struct Aliased:\n    id: i64\n").expect("write module");

        // `src/std` -> `lib` in the repo; the same shape here.
        let link_dir = dir.path().join("pkg_alias");
        #[cfg(unix)]
        std::os::unix::fs::symlink("pkg", &link_dir).expect("symlink alias dir");
        #[cfg(not(unix))]
        return;

        crate::interpreter::clear_module_cache_selective();

        let direct = parsed_imported_module(&m).expect("direct spelling parses");
        let via_symlink = parsed_imported_module(&link_dir.join("types.spl")).expect("symlink spelling parses");
        let via_dotdot = parsed_imported_module(&real_dir.join(".").join("types.spl")).expect("dot spelling parses");

        assert!(
            std::sync::Arc::ptr_eq(&direct, &via_symlink),
            "symlinked spelling must reuse the same parsed unit, not re-parse the file"
        );
        assert!(
            std::sync::Arc::ptr_eq(&direct, &via_dotdot),
            "`.`-relative spelling must reuse the same parsed unit, not re-parse the file"
        );
    }

    #[test]
    fn lowers_field_access_through_reexported_use_shim() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        let app_io = src.join("app").join("io");
        let app_cli = src.join("app").join("cli");
        fs::create_dir_all(&app_io).unwrap();
        fs::create_dir_all(&app_cli).unwrap();

        fs::write(
            app_io.join("process_ops.spl"),
            r#"
struct ProcessResult:
    stdout: text
    stderr: text
    exit_code: i64

fn shell(cmd: text) -> ProcessResult:
    ProcessResult(stdout: cmd, stderr: "", exit_code: 0)
"#,
        )
        .unwrap();
        fs::write(
            app_io.join("mod.spl"),
            "use app.io.process_ops.{ProcessResult, shell}\n",
        )
        .unwrap();
        let main_path = app_cli.join("main.spl");
        fs::write(
            &main_path,
            r#"
use app.io.mod (shell)

fn test() -> i64:
    val result = shell("echo hi")
    result.exit_code
"#,
        )
        .unwrap();

        let source = crate::read_trace::rts(file!(), line!(), &main_path).unwrap();
        let mut parser = Parser::new(&source);
        let ast = parser.parse().expect("parse failed");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
        let mut lowerer = Lowerer::with_module_resolver(resolver, main_path.clone());
        let lowered = lowerer.lower_module(&ast).expect("HIR lowering should succeed");

        let func = lowered
            .functions
            .iter()
            .find(|func| func.name == "test")
            .expect("test function");
        match &func.body[1] {
            HirStmt::Expr(expr) => {
                assert_eq!(expr.ty, TypeId::I64);
                assert!(matches!(expr.kind, HirExprKind::FieldAccess { .. }));
            }
            other => panic!("expected field access expression, got {other:?}"),
        }
    }

    #[test]
    fn aliased_import_call_lowers_to_original_global_symbol() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        let owner = src.join("owner");
        fs::create_dir_all(&owner).unwrap();

        fs::write(owner.join("mmio.spl"), "fn mmio_read64(addr: u64) -> u64:\n    addr\n").unwrap();
        let main_path = src.join("main.spl");
        fs::write(
            &main_path,
            r#"use owner.mmio.{mmio_read64 as hardware_mmio_read64}

fn read_hardware(addr: u64) -> u64:
    hardware_mmio_read64(addr)
"#,
        )
        .unwrap();

        let source = crate::read_trace::rts(file!(), line!(), &main_path).unwrap();
        let mut parser = Parser::new(&source);
        let ast = parser.parse().expect("parse failed");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
        let mut lowerer = Lowerer::with_module_resolver(resolver, main_path);
        let lowered = lowerer.lower_module(&ast).expect("HIR lowering should succeed");
        let func = lowered
            .functions
            .iter()
            .find(|func| func.name == "read_hardware")
            .expect("read_hardware function");
        let body = format!("{:?}", func.body);

        assert!(body.contains("Global(\"mmio_read64\")"), "body: {body}");
        assert!(!body.contains("Global(\"hardware_mmio_read64\")"), "body: {body}");
    }

    /// A type alias a dependency declares for itself (`use owner.{Thing as
    /// Renamed}` in `middle`) is private to that dependency. Before the fix the
    /// transitive signature load published it as a module global of every
    /// importer of `middle`, which native codegen turned into an undefined
    /// `<importer>__Renamed` data import (core-C Stage 2: 79 undefined
    /// `<module>__BlockJsonValue`).
    #[test]
    fn transitive_type_import_alias_stays_private_to_its_module() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        let chain = src.join("chain");
        fs::create_dir_all(&chain).unwrap();
        fs::write(chain.join("owner.spl"), "struct Thing:\n    n: i64\n").unwrap();
        let middle_path = chain.join("middle.spl");
        fs::write(
            &middle_path,
            "use chain.owner.{Thing as Renamed}\n\nfn make_renamed(n: i64) -> Renamed:\n    Renamed(n: n)\n",
        )
        .unwrap();
        let consumer_path = chain.join("consumer.spl");
        fs::write(
            &consumer_path,
            "use chain.middle.{make_renamed}\n\nfn total() -> i64:\n    make_renamed(41).n\n",
        )
        .unwrap();
        // Imports the alias itself AND reaches the same `owner` target through
        // `middle` first, so its own binding is served from the loader cache.
        let both_path = chain.join("both.spl");
        fs::write(
            &both_path,
            "use chain.middle.{make_renamed}\nuse chain.owner.{Thing as Renamed}\n\nfn build() -> Renamed:\n    Renamed(n: make_renamed(1).n)\n",
        )
        .unwrap();

        let lower = |path: &std::path::Path| {
            let source = crate::read_trace::rts(file!(), line!(), path).unwrap();
            let ast = Parser::new(&source).parse().expect("parse failed");
            let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
            Lowerer::with_module_resolver(resolver, path.to_path_buf())
                .lower_module(&ast)
                .unwrap_or_else(|e| panic!("lowering {} failed: {e:?}", path.display()))
        };
        let has_global = |module: &crate::hir::HirModule, name: &str| module.globals.iter().any(|(n, _)| n == name);

        let consumer = lower(&consumer_path);
        assert!(
            !has_global(&consumer, "Renamed"),
            "dependency-private alias leaked as an importer global: {:?}",
            consumer.globals
        );
        let total = consumer.functions.iter().find(|f| f.name == "total").expect("total function");
        let body = format!("{:?}", total.body);
        assert!(body.contains("FieldAccess"), "field access through the aliased return type must resolve: {body}");

        let middle = lower(&middle_path);
        assert!(has_global(&middle, "Renamed"), "the declaring module keeps its alias: {:?}", middle.globals);

        let both = lower(&both_path);
        assert!(has_global(&both, "Renamed"), "an importer's own alias is bound even on a cache hit: {:?}", both.globals);
    }

    #[test]
    fn direct_symbol_import_call_lowers_to_global_symbol() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        let owner = src.join("owner");
        fs::create_dir_all(&owner).unwrap();

        fs::write(
            owner.join("pipeline.spl"),
            "fn compile_specialized_template_default() -> i64:\n    73\n",
        )
        .unwrap();
        let main_path = src.join("main.spl");
        fs::write(
            &main_path,
            "use owner.pipeline.compile_specialized_template_default\n\nfn run() -> i64:\n    compile_specialized_template_default()\n",
        )
        .unwrap();

        let source = crate::read_trace::rts(file!(), line!(), &main_path).unwrap();
        let ast = Parser::new(&source).parse().expect("parse failed");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src);
        let lowered = Lowerer::with_module_resolver(resolver, main_path)
            .lower_module(&ast)
            .expect("direct symbol import should lower");
        let function = lowered
            .functions
            .iter()
            .find(|function| function.name == "run")
            .expect("run function");
        let body = format!("{:?}", function.body);

        assert!(
            body.contains("Global(\"compile_specialized_template_default\")"),
            "body: {body}"
        );
    }

    #[test]
    fn aliased_import_static_method_call_resolves_to_alias_target() {
        // C8-DEEP regression: `use {Real as Alias}` then a static-method /
        // constructor call `Alias.make(...)` must bind the callee to the
        // ALIAS TARGET (`RealWidget.make`), exactly as the type-annotation
        // path (`: Alias`) already resolves it. Before the fix the callee was
        // built from the raw `Alias` token, so `Alias.make` bound to a
        // same-printed-name global type instead of the alias target — which
        // on SimpleOS constructed a real `Fat32Core` where the code expected a
        // `SharedFat32Driver`, yielding a type-confused box and the boot fault
        // storm (see doc/08_tracking/bug/simpleos_native_build_entry_closure_
        // codegen_defects_2026-07-17.md, C8-DEEP).
        let dir = create_test_project();
        let src = dir.path().join("src");
        let owner = src.join("owner");
        fs::create_dir_all(&owner).unwrap();

        fs::write(
            owner.join("widget.spl"),
            "class RealWidget:\n    value: i64\n\nimpl RealWidget:\n    static fn make() -> RealWidget:\n        RealWidget(value: 7)\n",
        )
        .unwrap();
        let main_path = src.join("main.spl");
        fs::write(
            &main_path,
            r#"use owner.widget.{RealWidget as Widget}

fn build() -> Widget:
    Widget.make()
"#,
        )
        .unwrap();

        let source = crate::read_trace::rts(file!(), line!(), &main_path).unwrap();
        let mut parser = Parser::new(&source);
        let ast = parser.parse().expect("parse failed");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
        let mut lowerer = Lowerer::with_module_resolver(resolver, main_path);
        let lowered = lowerer.lower_module(&ast).expect("HIR lowering should succeed");
        let func = lowered
            .functions
            .iter()
            .find(|func| func.name == "build")
            .expect("build function");
        let body = format!("{:?}", func.body);

        assert!(
            body.contains("Global(\"RealWidget.make\")"),
            "static call should resolve alias to target RealWidget.make; body: {body}"
        );
        assert!(
            !body.contains("Global(\"Widget.make\")"),
            "static call still uses unresolved alias name Widget.make; body: {body}"
        );
    }

    #[test]
    fn imported_trait_optional_struct_return_preserves_field_type() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        let input = src.join("input");
        fs::create_dir_all(&input).unwrap();

        fs::write(
            input.join("event.spl"),
            "struct MouseEvent:\n    left_just_pressed: bool\n",
        )
        .unwrap();
        fs::write(
            input.join("backend.spl"),
            r#"use input.event.{MouseEvent}

trait InputBackend:
    me poll_mouse() -> MouseEvent?
"#,
        )
        .unwrap();
        let main_path = src.join("main.spl");
        fs::write(
            &main_path,
            r#"use input.backend.{InputBackend}

fn pressed(backend: InputBackend) -> bool:
    if val event = backend.poll_mouse():
        return event.left_just_pressed
    false
"#,
        )
        .unwrap();

        let source = crate::read_trace::rts(file!(), line!(), &main_path).unwrap();
        let mut parser = Parser::new(&source);
        let ast = parser.parse().expect("parse failed");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
        let mut lowerer = Lowerer::with_module_resolver(resolver, main_path);
        let lowered = lowerer
            .lower_module(&ast)
            .expect("HIR lowering should preserve MouseEvent?");
        let pressed = lowered
            .functions
            .iter()
            .find(|func| func.name == "pressed")
            .expect("pressed function");
        let body = format!("{:?}", pressed.body);

        // `HirExprKind::FieldAccess` carries a `field_index`, never the field
        // NAME (contract since cfe0506e336), so grepping the Debug output for
        // "left_just_pressed" could only ever match the FAILURE shape, where
        // the access degraded to a named dynamic call. Assert the shape the
        // test name describes instead: `event.left_just_pressed` lowers to a
        // FieldAccess on MouseEvent's only field, typed bool.
        let returned = pressed
            .body
            .iter()
            .find_map(|stmt| match stmt {
                HirStmt::If { then_block, .. } => then_block.iter().find_map(|inner| match inner {
                    HirStmt::Return(Some(value)) => Some(value),
                    _ => None,
                }),
                _ => None,
            })
            .unwrap_or_else(|| panic!("optional trait result must return a field access: {body}"));
        let HirExprKind::FieldAccess { field_index, .. } = &returned.kind else {
            panic!("optional trait result field must lower as a field access: {body}");
        };
        assert_eq!(*field_index, 0, "MouseEvent.left_just_pressed is field 0: {body}");
        assert_eq!(returned.ty, TypeId::BOOL, "field type must survive the import: {body}");

        let trait_info = lowered
            .trait_infos
            .get("InputBackend")
            .expect("selectively imported trait must retain its method table");
        let poll = trait_info
            .methods
            .get("poll_mouse")
            .expect("imported trait method metadata");
        assert_eq!(poll.vtable_slot, 0, "declaration order defines the imported vtable slot");

        let mir = crate::mir::lower_to_mir(&lowered).expect("imported trait call must lower to MIR");
        let pressed = mir.functions.iter().find(|func| func.name == "pressed").expect("pressed MIR function");
        assert!(
            pressed
                .blocks
                .iter()
                .flat_map(|block| &block.instructions)
                .any(|instruction| matches!(instruction, crate::mir::MirInst::MethodCallVirtual { vtable_slot: 0, .. })),
            "Any-aliased imported trait receiver must dispatch through its declared vtable slot"
        );
        assert!(
            pressed.blocks.iter().flat_map(|block| &block.instructions).all(|instruction| {
                !matches!(instruction, crate::mir::MirInst::MethodCallStatic { func_name, .. } if func_name == "poll_mouse")
            }),
            "imported trait call must not degrade to an unresolved bare static method"
        );
    }

    #[test]
    fn aliased_imported_trait_preserves_method_metadata_for_virtual_dispatch() {
        use crate::hir::{HirExprKind, HirStmt};
        use crate::module_resolver::ModuleResolver;
        use simple_parser::Parser;
        use std::fs;

        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("src");
        let input = src.join("input");
        fs::create_dir_all(&input).unwrap();
        fs::write(input.join("backend.spl"), "trait InputBackend:\n    fn poll() -> i64\n").unwrap();
        let main_path = src.join("main.spl");
        fs::write(
            &main_path,
            r#"use input.backend.{InputBackend as BackendAlias}

fn read(backend: BackendAlias) -> i64:
    backend.poll()
"#,
        )
        .unwrap();

        let source = crate::read_trace::rts(file!(), line!(), &main_path).unwrap();
        let mut parser = Parser::new(&source);
        let ast = parser.parse().expect("parse failed");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
        let mut lowerer = Lowerer::with_module_resolver(resolver, main_path);
        let lowered = lowerer
            .lower_module(&ast)
            .expect("aliased trait import must lower to HIR");

        let alias_info = lowered
            .trait_infos
            .get("BackendAlias")
            .expect("aliased imported trait must retain its method table");
        assert_eq!(
            alias_info.get_vtable_slot("poll"),
            Some(0),
            "alias must preserve the declaration-order vtable slot"
        );

        let read = lowered
            .functions
            .iter()
            .find(|func| func.name == "read")
            .expect("read function");
        assert!(
            read.body
                .iter()
                .any(|stmt| matches!(stmt, HirStmt::Expr(expr) if matches!(expr.kind, HirExprKind::MethodCall { .. }))),
            "fixture must contain the imported trait method call"
        );

        let mir = crate::mir::lower_to_mir(&lowered).expect("aliased imported trait call must lower to MIR");
        let read = mir
            .functions
            .iter()
            .find(|func| func.name == "read")
            .expect("read MIR function");
        assert!(
            read.blocks
                .iter()
                .flat_map(|block| &block.instructions)
                .any(|instruction| matches!(
                    instruction,
                    crate::mir::MirInst::MethodCallVirtual { vtable_slot: 0, .. }
                )),
            "aliased imported trait receiver must dispatch through slot zero"
        );
        assert!(
            read.blocks.iter().flat_map(|block| &block.instructions).all(|instruction| {
                !matches!(instruction, crate::mir::MirInst::MethodCallStatic { func_name, .. } if func_name == "poll")
            }),
            "aliased imported trait call must not degrade to a bare static method"
        );
    }

    #[test]
    fn aliased_imported_trait_from_variant_folder_preserves_selected_slots() {
        let fixtures = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../test/01_unit/compiler/module_resolver/fixtures/variants/lib/crypto")
            .canonicalize()
            .expect("checked-in variant fixtures");
        // The selected overlay and the default both define CryptoBackend, but
        // available has a different slot. This catches accidental fallback to
        // a base directory even if the authored alias and method name survive.
        for (selection, expected_slot) in [("openssl", 1), ("default", 0)] {
            let dir = create_test_project();
            let src = dir.path().join("src");
            let main_path = src.join("main.spl");
            let source = r#"use crypto.backend.{CryptoBackend as SelectedBackend}
use crypto.provider.{name}

fn selected_name() -> text:
    name()

fn available(backend: SelectedBackend) -> bool:
    backend.available()
"#;
            fs::write(&main_path, source).unwrap();
            let ast = Parser::new(source).parse().expect("variant consumer parses");
            let resolver = ModuleResolver::new(dir.path().to_path_buf(), src).with_var_roots(vec![
                fixtures.join(selection),
                fixtures.join("default"),
            ]);
            let mut lowerer = Lowerer::with_module_resolver(resolver, main_path);
            let lowered = lowerer.lower_module(&ast).expect("cross-folder variant import lowers");
            let metadata = lowered.trait_infos.get("SelectedBackend").expect("alias metadata");
            assert_eq!(metadata.name, "CryptoBackend");
            assert_eq!(metadata.get_vtable_slot("available"), Some(expected_slot));
            assert_eq!(metadata.get_method("available").unwrap().return_type, TypeId::BOOL);
            let mir = crate::mir::lower_to_mir(&lowered).expect("variant call lowers to MIR");
            let available = mir.functions.iter().find(|function| function.name == "available").unwrap();
            assert!(available.blocks.iter().flat_map(|block| &block.instructions).any(|instruction| {
                matches!(instruction, crate::mir::MirInst::MethodCallVirtual { vtable_slot, .. }
                    if *vtable_slot == expected_slot)
            }), "{selection} must use its selected declaration's vtable slot");
            assert!(available.blocks.iter().flat_map(|block| &block.instructions).all(|instruction| {
                !matches!(instruction, crate::mir::MirInst::MethodCallStatic { func_name, .. }
                    if func_name == "available")
            }), "variant trait must not degrade to a bare static method");
        }
    }

    #[test]
    fn import_target_intersection_matches_group_reexports() {
        let requested = ImportTarget::Single("shell".to_string());
        let available = ImportTarget::Group(vec![
            ImportTarget::Single("process_output".to_string()),
            ImportTarget::Single("shell".to_string()),
        ]);
        assert!(Lowerer::import_target_intersects(&requested, &available));
    }

    /// Lower `main` (importing `owner/ufcs.spl` = `lib`) and return the
    /// debug text of function `name`'s body.
    fn lowered_body_with_import(lib: &str, main: &str, name: &str) -> String {
        let dir = create_test_project();
        let src = dir.path().join("src");
        let owner = src.join("owner");
        fs::create_dir_all(&owner).unwrap();
        fs::write(owner.join("ufcs.spl"), lib).unwrap();
        let main_path = src.join("main.spl");
        fs::write(&main_path, main).unwrap();
        let source = crate::read_trace::rts(file!(), line!(), &main_path).unwrap();
        let ast = Parser::new(&source).parse().expect("parse failed");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src);
        let lowered = Lowerer::with_module_resolver(resolver, main_path)
            .lower_module(&ast)
            .expect("HIR lowering should succeed");
        let func = lowered.functions.iter().find(|f| f.name == name).expect("function lowered");
        format!("{:?}", func.body)
    }

    /// `recv.f(args)` where `f` is an IMPORTED free function lowers to the
    /// direct call `f(recv, args)`, like a same-module free function; the
    /// seed JIT has no runtime UFCS (`Function 'UBox.u_double' not found`).
    /// doc/08_tracking/bug/seed_jit_ufcs_imported_free_fn_unresolved_2026-12-15.md
    #[test]
    fn ufcs_of_imported_free_fn_lowers_to_direct_call() {
        let lib = "pub struct UBox:\n    n: i64\npub fn u_double(b: UBox) -> i64:\n    b.n * 2\npub fn u_add(b: UBox, k: i64) -> i64:\n    b.n + k\n";
        let main = "use owner.ufcs.{UBox, u_double, u_add}\nfn read(b: UBox) -> i64:\n    b.u_double() + b.u_add(4)\n";
        let body = lowered_body_with_import(lib, main, "read");
        assert!(!body.contains("method: \"u_double\""), "{body}");
        assert!(!body.contains("method: \"u_add\""), "{body}");
        assert!(body.contains("Global(\"u_double\")") && body.contains("Global(\"u_add\")"), "{body}");
    }

    /// A method of the receiver type wins over an imported free function of
    /// the same name, and a same-module declaration wins over the import.
    #[test]
    fn ufcs_of_imported_free_fn_keeps_method_and_local_precedence() {
        let lib = "pub struct UBox:\n    n: i64\nimpl UBox:\n    fn u_double() -> i64:\n        self.n * 3\npub fn u_double(b: UBox) -> i64:\n    b.n * 2\n";
        let main = "use owner.ufcs.{UBox, u_double}\nfn read(b: UBox) -> i64:\n    b.u_double()\n";
        let body = lowered_body_with_import(lib, main, "read");
        assert!(body.contains("method: \"u_double\""), "{body}");

        let lib = "pub struct UBox:\n    n: i64\npub fn u_twice(b: UBox) -> i64:\n    b.n * 2\n";
        let main = "use owner.ufcs.{UBox}\nfn u_twice(b: UBox) -> text:\n    \"local\"\nfn read(b: UBox) -> text:\n    b.u_twice()\n";
        let body = lowered_body_with_import(lib, main, "read");
        assert!(body.contains("Global(\"u_twice\")"), "{body}");
    }

    #[test]
    fn private_glob_import_keeps_public_symbols_only() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        let owner = src.join("owner");
        fs::create_dir_all(&owner).unwrap();
        fs::write(
            owner.join("state.spl"),
            "var _yield_cache: i64 = 0\nval public_value: i64 = 7\nfn public_api() -> i64:\n    public_value\n",
        )
        .unwrap();
        let main_path = src.join("main.spl");
        fs::write(
            &main_path,
            "use owner.state.*\nfn read_public() -> i64:\n    public_api()\n",
        )
        .unwrap();

        let source = crate::read_trace::rts(file!(), line!(), &main_path).unwrap();
        let ast = Parser::new(&source).parse().expect("parse failed");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src);
        let lowered = Lowerer::with_module_resolver(resolver, main_path)
            .lower_module(&ast)
            .expect("HIR lowering should succeed");

        assert!(lowered.imported_function_names.contains("public_api"));
        assert!(lowered.globals.iter().any(|(name, _)| name == "public_value"));
        assert!(!lowered.globals.iter().any(|(name, _)| name == "_yield_cache"));
    }

    #[test]
    fn private_glob_import_promotes_written_global_with_declared_type() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        let owner = src.join("owner");
        fs::create_dir_all(&owner).unwrap();
        fs::write(
            owner.join("state.spl"),
            "var _tab: Dict<text, i64> = {}\nvar _unused: i64 = 0\npub fn count() -> i64:\n    _tab.len()\n",
        )
        .unwrap();
        let filler_path = src.join("filler.spl");
        fs::write(
            &filler_path,
            "use owner.state.*\npub fn fill():\n    _tab = {}\n    _tab[\"a\"] = 1\n",
        )
        .unwrap();

        let source = crate::read_trace::rts(file!(), line!(), &filler_path).unwrap();
        let ast = Parser::new(&source).parse().expect("parse failed");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src);
        let lowered = Lowerer::with_module_resolver(resolver, filler_path)
            .lower_module(&ast)
            .expect("HIR lowering should succeed");

        let tab_ty = lowered
            .globals
            .iter()
            .find_map(|(name, ty)| (name == "_tab").then_some(*ty))
            .expect("_tab must be promoted into lowered.globals on write");
        assert!(
            matches!(lowered.types.get(tab_ty), Some(HirType::Dict { .. })),
            "expected Dict type for promoted _tab, got {:?}",
            lowered.types.get(tab_ty)
        );
        assert!(
            !lowered.globals.iter().any(|(name, _)| name == "_unused"),
            "unreferenced private global _unused must stay absent from lowered.globals"
        );
        let fill_fn = lowered
            .functions
            .iter()
            .find(|f| f.name == "fill")
            .expect("fill function must exist");
        let body = format!("{:?}", fill_fn.body);
        assert!(
            body.contains("Assign { target: HirExpr { kind: Global(\"_tab\")"),
            "expected Assign to Global(\"_tab\"), got: {body}"
        );
        assert!(
            !body.contains("Let { local_index:"),
            "write to glob-imported private global must not mint a local Let: {body}"
        );
    }

    #[test]
    fn private_glob_import_promotes_index_write_without_prior_assign() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        fs::write(src.join("owner.spl"), "var _tab: Dict<text, i64> = {}\n").unwrap();
        let filler_path = src.join("filler.spl");
        fs::write(
            &filler_path,
            "use owner.*\npub fn put():\n    _tab[\"a\"] = 1\n",
        )
        .unwrap();

        let source = crate::read_trace::rts(file!(), line!(), &filler_path).unwrap();
        let ast = Parser::new(&source).parse().expect("parse failed");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src);
        let lowered = Lowerer::with_module_resolver(resolver, filler_path)
            .lower_module(&ast)
            .expect("HIR lowering should succeed");

        let tab_ty = lowered
            .globals
            .iter()
            .find_map(|(name, ty)| (name == "_tab").then_some(*ty))
            .expect("_tab must be promoted on index write");
        assert!(matches!(lowered.types.get(tab_ty), Some(HirType::Dict { .. })));
    }

    #[test]
    fn private_glob_import_ambiguous_glob_fails_closed() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        let app = src.join("app");
        fs::create_dir_all(&app).unwrap();
        fs::write(app.join("left.spl"), "var _tab: i64 = 1\n").unwrap();
        fs::write(app.join("right.spl"), "var _tab: i64 = 2\n").unwrap();

        let write_path = src.join("ambig_write.spl");
        fs::write(
            &write_path,
            "use app.left.*\nuse app.right.*\npub fn touch():\n    _tab = 9\n",
        )
        .unwrap();
        let ast = Parser::new(&fs::read_to_string(&write_path).unwrap()).parse().unwrap();
        let err = Lowerer::with_module_resolver(ModuleResolver::new(dir.path().to_path_buf(), src.clone()), write_path)
            .lower_module(&ast)
            .unwrap_err();
        assert!(err.to_string().contains("ambiguous private global `_tab`"), "{err}");

        let read_path = src.join("ambig_read.spl");
        fs::write(
            &read_path,
            "use app.left.*\nuse app.right.*\npub fn read() -> i64:\n    _tab\n",
        )
        .unwrap();
        let ast = Parser::new(&fs::read_to_string(&read_path).unwrap()).parse().unwrap();
        let err = Lowerer::with_module_resolver(ModuleResolver::new(dir.path().to_path_buf(), src), read_path)
            .lower_module(&ast)
            .unwrap_err();
        assert!(err.to_string().contains("ambiguous private global `_tab`"), "{err}");
    }

    #[test]
    fn private_glob_import_respects_shadowing_immutability_and_export_use() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        fs::write(
            src.join("inner.spl"),
            "var _tab: Dict<text, i64> = {}\nval _CONST: i64 = 42\n",
        )
        .unwrap();
        fs::write(src.join("facade.spl"), "export use inner.*\n").unwrap();
        fs::write(src.join("private_holder.spl"), "use inner.*\npub fn ping() -> i64:\n    0\n").unwrap();

        // 1-hop `export use` facade promotes `_tab` with its real Dict type.
        let via_facade = src.join("via_facade.spl");
        fs::write(&via_facade, "use facade.*\npub fn fill():\n    _tab = {}\n").unwrap();
        let ast = Parser::new(&fs::read_to_string(&via_facade).unwrap()).parse().unwrap();
        let lowered = Lowerer::with_module_resolver(
            ModuleResolver::new(dir.path().to_path_buf(), src.clone()),
            via_facade,
        )
        .lower_module(&ast)
        .expect("export use facade should promote _tab");
        assert!(lowered.globals.iter().any(|(name, _)| name == "_tab"));

        // Non-exported `use` inside `private_holder` must NOT leak `inner._tab`.
        let via_private = src.join("via_private.spl");
        fs::write(&via_private, "use private_holder.*\npub fn local_only():\n    _tab = 7\n").unwrap();
        let ast = Parser::new(&fs::read_to_string(&via_private).unwrap()).parse().unwrap();
        let lowered = Lowerer::with_module_resolver(
            ModuleResolver::new(dir.path().to_path_buf(), src.clone()),
            via_private,
        )
        .lower_module(&ast)
        .expect("non-exported use must not leak _tab");
        assert!(!lowered.globals.iter().any(|(name, _)| name == "_tab"));

        // Immutable `val _CONST = 42` rejects writes once promoted.
        let write_const = src.join("write_const.spl");
        fs::write(&write_const, "use inner.*\npub fn mutate():\n    _CONST = 99\n").unwrap();
        let ast = Parser::new(&fs::read_to_string(&write_const).unwrap()).parse().unwrap();
        let err = Lowerer::with_module_resolver(
            ModuleResolver::new(dir.path().to_path_buf(), src.clone()),
            write_const,
        )
        .lower_module(&ast)
        .unwrap_err();
        assert!(err.to_string().contains("cannot assign to const '_CONST'"), "{err}");

        // Function-local `var _tab` shadows glob-imported `_tab` without promoting it.
        let local_shadow = src.join("local_shadow.spl");
        fs::write(
            &local_shadow,
            "use inner.*\npub fn f() -> i64:\n    var _tab: i64 = 1\n    _tab = 5\n    _tab\n",
        )
        .unwrap();
        let ast = Parser::new(&fs::read_to_string(&local_shadow).unwrap()).parse().unwrap();
        let lowered = Lowerer::with_module_resolver(
            ModuleResolver::new(dir.path().to_path_buf(), src),
            local_shadow,
        )
        .lower_module(&ast)
        .expect("local shadowing should succeed");
        assert!(!lowered.globals.iter().any(|(name, _)| name == "_tab"));
    }

    #[test]
    fn private_glob_import_selective_facade_does_not_leak_private_globals() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        fs::write(
            src.join("inner.spl"),
            "var _tab: i64 = 100\npub fn some_public_fn() -> i64:\n    _tab\n",
        )
        .unwrap();
        fs::write(src.join("facade.spl"), "export use inner.*\n").unwrap();
        fs::write(
            src.join("other.spl"),
            "var _tab: i64 = 200\npub fn other_fn() -> i64:\n    _tab\n",
        )
        .unwrap();

        let main_path = src.join("main.spl");
        fs::write(
            &main_path,
            "use facade.{some_public_fn}\nuse other.{other_fn}\npub fn run() -> i64:\n    _tab = 7\n    _tab + some_public_fn() + other_fn()\n",
        )
        .unwrap();
        let ast = Parser::new(&fs::read_to_string(&main_path).unwrap()).parse().unwrap();
        let lowered = Lowerer::with_module_resolver(ModuleResolver::new(dir.path().to_path_buf(), src), main_path)
            .lower_module(&ast)
            .expect("selective import through export use * must not leak private globals");

        assert!(
            !lowered.globals.iter().any(|(name, _)| name == "_tab"),
            "_tab must NOT be promoted through selective facade import"
        );
        let run_fn = lowered.functions.iter().find(|f| f.name == "run").unwrap();
        let body = format!("{:?}", run_fn.body);
        assert!(
            body.contains("Let { local_index:"),
            "selective import must keep `_tab = 7` as a fresh local: {body}"
        );
    }

    #[test]
    fn private_glob_import_local_var_shadows_imported_val_and_freestanding_init_allowed() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        fs::write(src.join("mod_a.spl"), "val SHARED_X: i64 = 1\n").unwrap();

        let main_path = src.join("main.spl");
        fs::write(
            &main_path,
            "use mod_a.*\nvar SHARED_X: i64 = 2\npub fn update() -> i64:\n    SHARED_X = 3\n    SHARED_X\n",
        )
        .unwrap();
        let ast = Parser::new(&fs::read_to_string(&main_path).unwrap()).parse().unwrap();
        let lowered = Lowerer::with_module_resolver(
            ModuleResolver::new(dir.path().to_path_buf(), src.clone()),
            main_path,
        )
        .lower_module(&ast)
        .expect("local mutable var shadowing imported val must be assignable");
        assert!(!lowered.immutable_globals.contains("SHARED_X"));

        // Synthesized freestanding `__module_init_*` function assigning runtime-init `val FIRST`
        let free_path = src.join("freestanding_init.spl");
        fs::write(
            &free_path,
            "fn make_first() -> i64:\n    41\nval FIRST: i64 = make_first()\nfn __module_init_test_dynamic():\n    FIRST = make_first()\n",
        )
        .unwrap();
        let ast = Parser::new(&fs::read_to_string(&free_path).unwrap()).parse().unwrap();
        let lowered = Lowerer::with_module_resolver(ModuleResolver::new(dir.path().to_path_buf(), src), free_path)
            .lower_module(&ast)
            .expect("synthesized __module_init_* must be allowed to initialize immutable val");
        assert!(lowered.dynamic_init_globals.contains("FIRST"));
    }

    /// An unannotated module `val` must have the SAME global type in an
    /// importer as in its declaring module. The declaring module infers i64 /
    /// bool / text from the literal and stores the raw word; an importer that
    /// typed it ANY read that raw word as a tagged RuntimeValue, so native
    /// `val CAP = 200` arrived as 25 (200 >> 3) — devhub history truncated at
    /// 25 rows (devhub_native_sqlcipher_history_truncated_at_25_rows_2026-11-14).
    #[test]
    fn imported_unannotated_literal_val_keeps_declaring_module_type() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        fs::write(
            src.join("limits.spl"),
            "val UNTYPED_CAP = 200\nval DERIVED_CAP = 8 * 25\nval ENABLED = true\nval LABEL = \"cap\"\nstatic STATIC_CAP = 200\n",
        )
        .unwrap();
        let main_path = src.join("main.spl");
        fs::write(
            &main_path,
            "use limits.{UNTYPED_CAP, DERIVED_CAP, ENABLED, LABEL, STATIC_CAP}\nfn clamp(x: i64) -> i64:\n    if x > UNTYPED_CAP:\n        return UNTYPED_CAP\n    x\n",
        )
        .unwrap();

        let source = crate::read_trace::rts(file!(), line!(), &main_path).unwrap();
        let ast = Parser::new(&source).parse().expect("parse failed");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src);
        let lowered = Lowerer::with_module_resolver(resolver, main_path)
            .lower_module(&ast)
            .expect("HIR lowering should succeed");

        let global_type = |wanted: &str| {
            lowered
                .globals
                .iter()
                .find(|(name, _)| name == wanted)
                .map(|(_, ty)| *ty)
                .unwrap_or_else(|| panic!("{wanted} must be an importer global"))
        };
        assert_eq!(global_type("UNTYPED_CAP"), TypeId::I64);
        assert_eq!(global_type("DERIVED_CAP"), TypeId::I64);
        assert_eq!(global_type("ENABLED"), TypeId::BOOL);
        assert_eq!(global_type("LABEL"), TypeId::STRING);
        assert_eq!(global_type("STATIC_CAP"), TypeId::I64);
    }

    /// Bug: seed_native_imported_untyped_val_read_as_any_2026-12-25
    /// An unannotated `val WORD = f()` must keep `f`'s declared scalar return
    /// type in an importer even when `f` itself is not imported.
    #[test]
    fn imported_unannotated_call_val_keeps_callee_return_type() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        fs::write(
            src.join("vals.spl"),
            "fn make_word() -> i64:\n    7\n\nfn make_flag() -> bool:\n    true\n\nval WORD = make_word()\nval FLAG = make_flag()\nstatic STAT_WORD = make_word()\n",
        )
        .unwrap();
        let main_path = src.join("main.spl");
        fs::write(
            &main_path,
            "use vals.{WORD, FLAG, STAT_WORD}\nfn read_word() -> i64:\n    WORD + 2\n",
        )
        .unwrap();

        let source = crate::read_trace::rts(file!(), line!(), &main_path).unwrap();
        let ast = Parser::new(&source).parse().expect("parse failed");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
        let lowered = Lowerer::with_module_resolver(resolver, main_path)
            .lower_module(&ast)
            .expect("HIR lowering should succeed");

        let global_type = |wanted: &str| {
            lowered
                .globals
                .iter()
                .find(|(name, _)| name == wanted)
                .map(|(_, ty)| *ty)
                .unwrap_or_else(|| panic!("missing imported global {wanted}"))
        };
        let vals_src = fs::read_to_string(src.join("vals.spl")).unwrap();
        let vals_ast = Parser::new(&vals_src).parse().expect("parse vals failed");
        let producer = Lowerer::new()
            .lower_module(&vals_ast)
            .expect("producer HIR lowering should succeed");
        let producer_type = |wanted: &str| {
            producer
                .globals
                .iter()
                .find(|(name, _)| name == wanted)
                .map(|(_, ty)| *ty)
                .unwrap_or_else(|| panic!("missing producer global {wanted}"))
        };
        assert_eq!(producer_type("WORD"), TypeId::I64);
        assert_eq!(producer_type("FLAG"), TypeId::BOOL);
        assert_eq!(producer_type("STAT_WORD"), TypeId::I64);
        assert_eq!(global_type("WORD"), producer_type("WORD"));
        assert_eq!(global_type("FLAG"), producer_type("FLAG"));
        assert_eq!(global_type("STAT_WORD"), producer_type("STAT_WORD"));
    }

    #[test]
    fn imported_unannotated_call_val_stays_any_for_forward_or_shadowed_callee() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        fs::write(
            src.join("vals.spl"),
            "val FORWARD = later_fn()\nstatic STATIC_FORWARD = later_fn()\n\nfn later_fn() -> i64:\n    9\n",
        )
        .unwrap();
        let main_path = src.join("main.spl");
        fs::write(
            &main_path,
            "fn later_fn() -> bool:\n    false\n\nuse vals.{FORWARD, STATIC_FORWARD}\n",
        )
        .unwrap();

        let vals_src = fs::read_to_string(src.join("vals.spl")).unwrap();
        let vals_ast = Parser::new(&vals_src).parse().expect("parse vals failed");
        let producer = Lowerer::new()
            .lower_module(&vals_ast)
            .expect("producer HIR lowering should succeed");
        let producer_type = |wanted: &str| {
            producer
                .globals
                .iter()
                .find(|(name, _)| name == wanted)
                .map(|(_, ty)| *ty)
                .unwrap_or_else(|| panic!("missing producer global {wanted}"))
        };
        assert_eq!(producer_type("FORWARD"), TypeId::ANY);
        assert_eq!(producer_type("STATIC_FORWARD"), TypeId::ANY);

        let source = crate::read_trace::rts(file!(), line!(), &main_path).unwrap();
        let ast = Parser::new(&source).parse().expect("parse failed");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src);
        let lowered = Lowerer::with_module_resolver(resolver, main_path)
            .lower_module(&ast)
            .expect("HIR lowering should succeed");

        let global_type = |wanted: &str| {
            lowered
                .globals
                .iter()
                .find(|(name, _)| name == wanted)
                .map(|(_, ty)| *ty)
                .unwrap_or_else(|| panic!("missing imported global {wanted}"))
        };
        assert_eq!(global_type("FORWARD"), TypeId::ANY);
        assert_eq!(global_type("STATIC_FORWARD"), TypeId::ANY);
    }

    #[test]
    fn empty_group_or_glob_imports_are_non_addressable_roots() {
        let module_path = ModulePath::new(vec![]);
        let group_target = ImportTarget::Group(vec![ImportTarget::Single("PersistentTrie".to_string())]);

        assert!(Lowerer::is_non_addressable_root_import(&module_path, &group_target));
        assert!(Lowerer::is_non_addressable_root_import(
            &module_path,
            &ImportTarget::Glob
        ));
        assert!(!Lowerer::is_non_addressable_root_import(
            &module_path,
            &ImportTarget::Single("persistent_trie".to_string())
        ));
    }
    #[test]
    fn returned_trait_locals_keep_exact_dispatch_owner_without_capability_hints() {
        use crate::mir::MirInst;
        let fixtures = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../test/fixtures/returned_trait_owner");
        let dir = create_test_project();
        let src = dir.path().join("src");
        for file in ["definition.spl", "alternate_definition.spl", "provider.spl", "alternate.spl"] {
            fs::copy(fixtures.join(file), src.join(file)).unwrap();
        }
        let mut provider = fs::read_to_string(src.join("provider.spl")).unwrap();
        provider.push_str("\nfn optional() -> Reader?:\n    nil\n");
        fs::write(src.join("provider.spl"), provider).unwrap();
        let mut source = fs::read_to_string(fixtures.join("main.spl")).unwrap();
        source.push_str(r#"
use provider.{optional}
fn first():
    7
fn unannotated_shadow():
    val value = first()
fn local_callable(make_first: fn() -> i64) -> i64:
    val value = make_first()
    value
fn wrapped():
    val maybe = optional()
fn dynamic(value: Any):
    val copied = value
fn primitive() -> i64:
    val number: i64 = 7
    number
fn passthrough(value: SelectedReader) -> SelectedReader:
    value
fn implless_declared(value: SelectedReader) -> i64:
    val returned = passthrough(value)
    returned.read()
fn unknown_receiver(value: Any) -> i64:
    value.read()
"#);
        let path = src.join("main.spl");
        fs::write(&path, &source).unwrap();
        let ast = Parser::new(&source).parse().expect("parse trait return consumer");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
        let mut lowerer = Lowerer::with_module_resolver(resolver, path);
        let lowered = lowerer.lower_module(&ast).expect("lower trait return consumer");
        assert!(lowered.impls.is_empty(), "consumer contains no concrete trait implementation");
        let main = lowered.functions.iter().find(|f| f.name == "main").unwrap();
        // The caller imports each trait first; function-only provider imports
        // then rebind that cached declaration into their own lexical scopes.
        for (name, file, slot) in [("first_value", "definition.spl", 0), ("second_value", "alternate_definition.spl", 1),
            ("explicit_first", "definition.spl", 0), ("explicit_second", "alternate_definition.spl", 1)] {
            let local = main.locals.iter().find(|l| l.name == name).unwrap();
            assert!(local.type_name_hint.is_none(), "DI/security hints unchanged");
            let snapshot = local.trait_dispatch_owner.as_ref().expect("exact receiver table");
            let owner = crate::interpreter::normalize_path_key(&src.join(file));
            assert_eq!(snapshot.owner, format!("{}::Reader", owner.to_string_lossy()));
            assert_eq!(snapshot.info.get_vtable_slot("read"), Some(slot));
        }
        for name in ["wrapped", "dynamic", "primitive", "unannotated_shadow", "local_callable"] {
            let f = lowered.functions.iter().find(|f| f.name == name).unwrap();
            assert!(f.locals.iter().all(|l| l.trait_dispatch_owner.is_none()), "unexpected owner for {name}");
            assert!(f.locals.iter().all(|l| l.type_name_hint.is_none()));
        }
        let mir = crate::mir::lower_to_mir(&lowered).expect("lower virtual calls");
        let f = mir.functions.iter().find(|f| f.name == "main").unwrap();
        let slots: Vec<_> = f.blocks.iter().flat_map(|b| &b.instructions).filter_map(|i| {
            if let MirInst::MethodCallVirtual {vtable_slot, ..} = i { Some(*vtable_slot) } else { None }
        }).collect();
        assert_eq!(slots, vec![0, 1, 0, 1]);
        assert!(!f.blocks.iter().flat_map(|b| &b.instructions)
            .any(|i| matches!(i, MirInst::MethodCallStatic {func_name, ..} if func_name.ends_with("read"))));
        let declared = mir.functions.iter().find(|f| f.name == "implless_declared").unwrap();
        assert!(declared.blocks.iter().flat_map(|b| &b.instructions)
            .any(|i| matches!(i, MirInst::MethodCallVirtual {vtable_slot: 0, ..})),
            "declared trait return preserves the same impl-less ABI policy as a typed parameter");
        let unknown = mir.functions.iter().find(|f| f.name == "unknown_receiver").unwrap();
        assert!(!unknown.blocks.iter().flat_map(|b| &b.instructions)
            .any(|i| matches!(i, MirInst::MethodCallVirtual {..})),
            "plain Any must retain unknown/duck dispatch rather than gaining a declared slot");
        assert!(unknown.blocks.iter().flat_map(|b| &b.instructions)
            .any(|i| matches!(i, MirInst::MethodCallStatic {func_name, ..} if func_name == "read")));
    }

}

#[cfg(test)]
mod imported_module_ast_memo_tests {
    use super::*;
    use std::sync::atomic::Ordering;

    /// Mechanism pin for the imported-module re-parse.
    ///
    /// Pre-fix, `preregister_imported_type_names` and `load_imported_types` each
    /// did `read_to_string` + a full `Parser::parse` on EVERY `use` naming the
    /// module. A call-site read trace on a lint of a TWO-LINE file counted 2,672
    /// reads at the first site and 611 at the second, out of 3,522 traced reads;
    /// `10.frontend/core/ast.spl` was parsed 749 + 121 times. End to end that was
    /// 3,819 successful `.spl` `openat` over 423 distinct files, which the memo
    /// takes to 676.
    ///
    /// Pinned by COUNT, not wall clock: this box runs at load 40+, where a time
    /// budget is noise. N visits to one path must yield exactly ONE parse.
    #[test]
    fn repeated_import_of_the_same_module_parses_it_exactly_once() {
        if !crate::test_helpers::in_isolated_test_process(
            module_path!(),
            "repeated_import_of_the_same_module_parses_it_exactly_once",
        ) {
            return;
        }
        crate::perf_counters::set_enabled(true);
        crate::interpreter::clear_parsed_source_cache();
        crate::perf_counters::IMPORT_AST_PARSES.store(0, Ordering::Relaxed);
        crate::perf_counters::IMPORT_AST_HITS.store(0, Ordering::Relaxed);

        let dir = std::env::temp_dir().join(format!("import-ast-memo-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("temp dir");
        let m = dir.join("m.spl");
        std::fs::write(&m, "pub struct Widget:\n    id: i64\n").expect("write m");

        for _ in 0..20 {
            let ast = parsed_imported_module(&m).expect("module parses");
            // Memoization must hand back the SAME parsed items, not an empty stub.
            assert!(!ast.items.is_empty(), "memoized AST lost its items");
        }
        assert_eq!(
            crate::perf_counters::IMPORT_AST_PARSES.load(Ordering::Relaxed),
            1,
            "expected exactly one parse per distinct module path"
        );
        assert_eq!(
            crate::perf_counters::IMPORT_AST_HITS.load(Ordering::Relaxed),
            19,
            "expected every repeat import to be a memo hit"
        );

        // An unparseable/unreadable module memoizes its failure too — pre-fix both
        // sites re-read and re-parsed it on every visit.
        let before = crate::perf_counters::IMPORT_AST_PARSES.load(Ordering::Relaxed);
        let missing = dir.join("does_not_exist.spl");
        for _ in 0..10 {
            assert!(parsed_imported_module(&missing).is_none());
        }
        assert_eq!(
            crate::perf_counters::IMPORT_AST_PARSES.load(Ordering::Relaxed) - before,
            1,
            "a failed import must be memoized, not retried per visit"
        );

        std::fs::write(&m, "fn broken(\n").expect("mutate module");
        crate::interpreter::clear_module_cache_selective();
        assert!(parsed_imported_module(&m).is_none(), "edited module must be reparsed");

        std::fs::remove_file(&m).expect("delete module");
        crate::interpreter::clear_module_cache_selective();
        assert!(parsed_imported_module(&m).is_none(), "deleted module must stay absent");

        std::fs::write(&m, "pub struct Recreated:\n    id: i64\n").expect("recreate module");
        crate::interpreter::clear_module_cache_selective();
        assert!(
            parsed_imported_module(&m).is_some(),
            "recreated module must be reparsed"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }


}

#[cfg(test)]
mod private_alias_dict_tests {
    use crate::hir::lower::lowerer::Lowerer;
    use crate::module_resolver::ModuleResolver;
    use crate::test_helpers::create_test_project;
    use simple_parser::Parser;
    use std::fs;

    /// Cross-module private dict alias: `type TraitsByName = {text: i64}` is
    /// private to the declaring module, a class field typed with it is read
    /// from an importing module, and an unrelated imported class declares a
    /// same-named `contains_key`. The membership call must lower to the
    /// tag-dispatched dict builtin (`rt_contains`), never to the user method.
    /// doc/08_tracking/bug/stage2_lower_trait_alias_dict_dispatch_segv_2026-10-24.md
    fn lower_private_alias_dict_probe(main_src: &str) -> (crate::hir::HirModule, crate::mir::MirModule) {
        let dir = create_test_project();
        let src = dir.path().join("src");
        let owner = src.join("owner");
        fs::create_dir_all(&owner).unwrap();
        fs::write(
            owner.join("types.spl"),
            "type TraitsByName = {text: i64}\n\nclass Holder:\n    traits: TraitsByName\n    plain: {text: i64}\n",
        )
        .unwrap();
        fs::write(
            owner.join("adaptive.spl"),
            "class AdaptiveMap:\n    profile: i64\n\nimpl AdaptiveMap:\n    fn contains_key(key: text) -> bool:\n        self.profile > 0\n",
        )
        .unwrap();
        let main_path = src.join("main.spl");
        fs::write(&main_path, main_src).unwrap();
        let source = crate::read_trace::rts(file!(), line!(), &main_path).unwrap();
        let ast = Parser::new(&source).parse().expect("parse failed");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src);
        let hir = Lowerer::with_module_resolver(resolver, main_path)
            .lower_module(&ast)
            .expect("private alias consumer lowers");
        let mir = crate::mir::lower_to_mir(&hir).expect("private alias consumer lowers to MIR");
        (hir, mir)
    }

    fn assert_dict_membership_not_user_method(mir: &crate::mir::MirModule, func: &str) {
        let f = mir
            .functions
            .iter()
            .find(|f| f.name == func || f.name.ends_with(&format!(".{func}")))
            .unwrap_or_else(|| panic!("{func} MIR function"));
        let insts: Vec<_> = f.blocks.iter().flat_map(|b| &b.instructions).collect();
        let dump = format!("{insts:?}");
        assert!(
            insts.iter().all(|i| !matches!(i, crate::mir::MirInst::MethodCallStatic { func_name, .. }
                if func_name.contains('.') && func_name.ends_with("contains_key"))),
            "dict membership through a private alias must not bind a nominal contains_key: {dump}"
        );
        assert!(
            dump.contains("rt_contains"),
            "dict membership must reach the tag-dispatched builtin rt_contains: {dump}"
        );
    }

    #[test]
    fn private_alias_dict_field_membership_in_free_function() {
        let (_hir, mir) = lower_private_alias_dict_probe(
            "use owner.types.{Holder}\nuse owner.adaptive.{AdaptiveMap}\n\nfn probe(h: Holder) -> bool:\n    h.traits.contains_key(\"x\")\n",
        );
        assert_dict_membership_not_user_method(&mir, "probe");
    }

    #[test]
    fn private_alias_dict_field_resolves_to_dict_in_importer() {
        let (hir, _mir) = lower_private_alias_dict_probe(
            "use owner.types.{Holder}\n\nfn probe(h: Holder) -> bool:\n    h.traits.contains_key(\"x\")\n",
        );
        let holder = hir.types.lookup("Holder").expect("Holder registered");
        let Some(crate::hir::HirType::Struct { fields, .. }) = hir.types.get(holder) else {
            panic!("Holder must be a struct type: {:?}", hir.types.get(holder));
        };
        let (_, traits_ty) = fields.iter().find(|(n, _)| n == "traits").expect("traits field");
        assert!(
            matches!(hir.types.get(*traits_ty), Some(crate::hir::HirType::Dict { .. })),
            "private alias field must resolve to its Dict target in the importer, got {:?}",
            hir.types.get(*traits_ty)
        );
    }

    #[test]
    fn private_alias_dict_field_membership_in_imported_class_method() {
        let (_hir, mir) = lower_private_alias_dict_probe(
            "use owner.types.{Holder}\nuse owner.adaptive.{AdaptiveMap}\n\nimpl Holder:\n    fn has_trait(name: text) -> bool:\n        self.traits.contains_key(name)\n",
        );
        assert_dict_membership_not_user_method(&mir, "has_trait");
    }

    /// Alias re-imported by the declaring module from a THIRD module: the
    /// declaring-scope expansion does not see it, so the field stays erased.
    /// MIR must still emit the bare builtin name, never `void.contains_key`.
    #[test]
    fn transitively_imported_alias_field_membership_stays_builtin() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        let owner = src.join("owner");
        fs::create_dir_all(&owner).unwrap();
        fs::write(owner.join("aliases.spl"), "type TraitsByName = {text: i64}\n").unwrap();
        fs::write(
            owner.join("types.spl"),
            "use owner.aliases.{TraitsByName}\n\nclass Holder:\n    traits: TraitsByName\n",
        )
        .unwrap();
        fs::write(
            owner.join("adaptive.spl"),
            "class AdaptiveMap:\n    profile: i64\n\nimpl AdaptiveMap:\n    fn contains_key(key: text) -> bool:\n        self.profile > 0\n",
        )
        .unwrap();
        let main_path = src.join("main.spl");
        fs::write(
            &main_path,
            "use owner.types.{Holder}\nuse owner.adaptive.{AdaptiveMap}\n\nfn probe(h: Holder) -> bool:\n    h.traits.contains_key(\"x\")\n",
        )
        .unwrap();
        let source = crate::read_trace::rts(file!(), line!(), &main_path).unwrap();
        let ast = Parser::new(&source).parse().expect("parse failed");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src);
        let hir = Lowerer::with_module_resolver(resolver, main_path)
            .lower_module(&ast)
            .expect("transitive alias consumer lowers");
        let mir = crate::mir::lower_to_mir(&hir).expect("transitive alias consumer lowers to MIR");
        let f = mir.functions.iter().find(|f| f.name == "probe").expect("probe");
        let insts: Vec<_> = f.blocks.iter().flat_map(|b| &b.instructions).collect();
        let dump = format!("{insts:?}");
        assert!(
            insts.iter().all(|i| !matches!(i, crate::mir::MirInst::MethodCallStatic { func_name, .. }
                if func_name.contains('.') && func_name.ends_with("contains_key"))),
            "erased receiver must not carry a nominal contains_key qualifier: {dump}"
        );
    }

    #[test]
    fn loaded_unit_deps_binds_distinct_targets_and_preserves_transitive_types() {
        let dir = create_test_project();
        let src = dir.path().join("src");
        fs::create_dir_all(&src).unwrap();
        fs::write(src.join("dep.spl"), "class DepBox:\n    val_x: i64\n").unwrap();
        fs::write(
            src.join("mid.spl"),
            "use dep.{DepBox}\n\nfn mid_make(n: i64) -> DepBox:\n    DepBox(val_x: n)\n\nfn mid_add(a: i64, b: i64) -> i64:\n    a + b\n",
        )
        .unwrap();
        let main_path = src.join("main.spl");
        fs::write(
            &main_path,
            "use mid.{mid_make}\nuse mid.{mid_add}\n\nfn probe(x: i64) -> i64:\n    val box = mid_make(x)\n    mid_add(box.val_x, 1)\n",
        )
        .unwrap();
        let source = crate::read_trace::rts(file!(), line!(), &main_path).unwrap();
        let ast = Parser::new(&source).parse().expect("parse failed");
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), src);
        let hir = Lowerer::with_module_resolver(resolver, main_path)
            .lower_module(&ast)
            .expect("distinct targets from cached unit deps lower cleanly");
        assert!(hir.functions.iter().any(|f| f.name == "probe"));
    }
}
