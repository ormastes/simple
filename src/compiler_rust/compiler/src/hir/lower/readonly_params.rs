//! Conservative AST-level read-only / non-retaining parameter summaries for
//! cross-module native compilation (`seed_struct_deep_copied_for_imported_reader_2026-12-26`).
//!
//! A parameter `pos` is marked `true` only when the function is a single,
//! non-generic, non-ABI-overridden free function in its module AND its entire
//! body is strictly pure (no assignments, no arbitrary calls, no non-whitelisted
//! methods, no closures/async/spawn/yield/await) AND parameter `pos` (including
//! any local projection or pattern binding derived from it) can only be read as
//! scalars or queried via unshadowed builtin collection methods on proven
//! builtin receiver types.
//!
//! Any unknown type, shadowed builtin method, glob import, duplicate definition,
//! mutation, escape, or unsupported AST construct fails closed (`false`).

use std::collections::{HashMap, HashSet};

use simple_parser::ast::{
    Block, Expr, FunctionDef, ImportTarget, MatchArm, Node, Pattern,
};
use simple_parser::Type;

const READONLY_ZERO_ARG_METHODS: &[&str] = &["len", "is_empty"];
const READONLY_ONE_ARG_METHODS: &[&str] = &[
    "contains_key",
    "has",
    "has_key",
    "contains",
    "index_of",
    "last_index_of",
];

fn is_readonly_builtin_method(method: &str, arg_count: usize) -> bool {
    (arg_count == 0 && READONLY_ZERO_ARG_METHODS.contains(&method))
        || (arg_count == 1 && READONLY_ONE_ARG_METHODS.contains(&method))
}

fn collect_pattern_idents(pattern: &Pattern, out: &mut HashSet<String>) {
    match pattern {
        Pattern::Identifier(name) | Pattern::MutIdentifier(name) | Pattern::MoveIdentifier(name) => {
            out.insert(name.clone());
        }
        Pattern::Typed { pattern, .. } => collect_pattern_idents(pattern, out),
        Pattern::Tuple(items) | Pattern::Array(items) | Pattern::Or(items) => {
            for item in items {
                collect_pattern_idents(item, out);
            }
        }
        Pattern::Struct { fields, .. } => {
            for (_, field_pat) in fields {
                collect_pattern_idents(field_pat, out);
            }
        }
        Pattern::Enum { payload: Some(items), .. } => {
            for item in items {
                collect_pattern_idents(item, out);
            }
        }
        _ => {}
    }
}

/// Exact bare runtime FFI deallocators whose sole effect on argument 0 is
/// releasing a sole-held handle (`rt_array_free`, `rt_array_free_deep`,
/// `rt_dict_free`, `rt_string_free`, `rt_free`, `rt_rc_release_value`).
/// Matches exact bare runtime names only (no `.` / `::` / `__` suffix
/// stripping and no user-function names).
/// Bug: seed_copies_array_argument_released_later_2026-12-24.
pub(crate) fn is_runtime_release_callee(callee: &str) -> bool {
    matches!(
        callee,
        "rt_array_free"
            | "rt_array_free_deep"
            | "rt_array_free_deep_numbers"
            | "rt_dict_free"
            | "rt_string_free"
            | "rt_free"
            | "rt_rc_release_value"
            | "rt_num_box_rc_release"
    )
}

/// File-local type and shadowing facts used to prove parameters read-only
/// without cross-module type resolution or false positives.
pub(crate) struct FileReadonlyIndex {
    fn_counts: HashMap<String, usize>,
    local_fns: HashSet<String>,
    imported_names: HashSet<String>,
    struct_fields: HashMap<String, Option<HashMap<String, Type>>>,
    struct_methods: HashMap<String, HashSet<String>>,
    enum_variants: HashMap<String, Option<HashMap<String, Vec<Type>>>>,
    local_type_names: HashSet<String>,
    shadowed_builtins: HashSet<String>,
    has_glob_import: bool,
}

impl FileReadonlyIndex {
    pub(crate) fn from_items(items: &[Node]) -> Self {
        let mut idx = Self {
            fn_counts: HashMap::new(),
            local_fns: HashSet::new(),
            imported_names: HashSet::new(),
            struct_fields: HashMap::new(),
            struct_methods: HashMap::new(),
            enum_variants: HashMap::new(),
            local_type_names: HashSet::new(),
            shadowed_builtins: HashSet::new(),
            has_glob_import: false,
        };
        for item in items {
            match item {
                Node::Function(f) => {
                    *idx.fn_counts.entry(f.name.clone()).or_insert(0) += 1;
                    idx.local_fns.insert(f.name.clone());
                    idx.shadowed_builtins.insert(f.name.clone());
                }
                Node::FunctionAlias(fa) => {
                    *idx.fn_counts.entry(fa.name.clone()).or_insert(0) += 1;
                    idx.local_fns.insert(fa.name.clone());
                    idx.shadowed_builtins.insert(fa.name.clone());
                }
                Node::Extern(e) => {
                    *idx.fn_counts.entry(e.name.clone()).or_insert(0) += 1;
                    idx.shadowed_builtins.insert(e.name.clone());
                    if crate::hir::lower::module_lowering::extern_attribute_link_target(&e.attributes)
                        .is_some_and(|t| t != e.name)
                    {
                        idx.local_fns.insert(e.name.clone());
                    }
                }
                Node::Let(ls) => {
                    collect_pattern_idents(&ls.pattern, &mut idx.local_fns);
                    collect_pattern_idents(&ls.pattern, &mut idx.shadowed_builtins);
                }
                Node::Const(c) => {
                    idx.local_fns.insert(c.name.clone());
                    idx.shadowed_builtins.insert(c.name.clone());
                }
                Node::Static(s) => {
                    idx.local_fns.insert(s.name.clone());
                    idx.shadowed_builtins.insert(s.name.clone());
                }
                Node::Macro(m) => {
                    idx.local_fns.insert(m.name.clone());
                    idx.shadowed_builtins.insert(m.name.clone());
                }
                Node::Struct(s) => {
                    idx.local_type_names.insert(s.name.clone());
                    let fields: HashMap<String, Type> =
                        s.fields.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
                    idx.record_struct(&s.name, s.generic_params.is_empty(), fields);
                    let methods = idx.struct_methods.entry(s.name.clone()).or_default();
                    for m in &s.methods {
                        methods.insert(m.name.clone());
                    }
                }
                Node::Class(c) => {
                    idx.local_type_names.insert(c.name.clone());
                    let fields: HashMap<String, Type> =
                        c.fields.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
                    idx.record_struct(&c.name, c.generic_params.is_empty(), fields);
                    let methods = idx.struct_methods.entry(c.name.clone()).or_default();
                    for m in &c.methods {
                        methods.insert(m.name.clone());
                    }
                }
                Node::Enum(e) => {
                    idx.local_type_names.insert(e.name.clone());
                    let mut variants = HashMap::new();
                    let mut ok = e.generic_params.is_empty();
                    for v in &e.variants {
                        let tys = v
                            .fields
                            .as_ref()
                            .map(|fs| fs.iter().map(|f| f.ty.clone()).collect())
                            .unwrap_or_default();
                        if variants.insert(v.name.clone(), tys).is_some() {
                            ok = false;
                        }
                    }
                    idx.enum_variants
                        .entry(e.name.clone())
                        .and_modify(|slot| *slot = None)
                        .or_insert(ok.then_some(variants));
                }
                Node::TypeAlias(ta) => {
                    idx.local_type_names.insert(ta.name.clone());
                }
                Node::ClassAlias(ca) => {
                    idx.local_type_names.insert(ca.name.clone());
                }
                Node::Newtype(nt) => {
                    idx.local_type_names.insert(nt.name.clone());
                }
                Node::Actor(a) => {
                    idx.local_type_names.insert(a.name.clone());
                }
                Node::Bitfield(b) => {
                    idx.local_type_names.insert(b.name.clone());
                }
                Node::ExternClass(ec) => {
                    idx.local_type_names.insert(ec.name.clone());
                }
                Node::Impl(imp) => {
                    if let Type::Simple(name) = &imp.target_type {
                        let methods = idx.struct_methods.entry(name.clone()).or_default();
                        for m in &imp.methods {
                            methods.insert(m.name.clone());
                        }
                    }
                }
                Node::Extend(ext) => {
                    let methods = idx.struct_methods.entry(ext.target_type.clone()).or_default();
                    for m in &ext.methods {
                        methods.insert(m.name.clone());
                    }
                }
                Node::UseStmt(u) => idx.record_import_target(&u.target),
                Node::ExportUseStmt(u) => idx.record_import_target(&u.target),
                Node::CommonUseStmt(u) => idx.record_import_target(&u.target),
                Node::MultiUse(mu) => {
                    for (_, target) in &mu.imports {
                        idx.record_import_target(target);
                    }
                }
                Node::AutoImportStmt(a) => {
                    idx.shadowed_builtins.insert(a.macro_name.clone());
                }
                _ => {}
            }
        }
        idx
    }

    fn record_struct(&mut self, name: &str, non_generic: bool, fields: HashMap<String, Type>) {
        self.struct_fields
            .entry(name.to_string())
            .and_modify(|slot| *slot = None)
            .or_insert(non_generic.then_some(fields));
    }

    fn record_import_target(&mut self, target: &ImportTarget) {
        match target {
            ImportTarget::Single(name) => {
                self.imported_names.insert(name.clone());
                self.shadowed_builtins.insert(name.clone());
            }
            ImportTarget::Aliased { alias, .. } => {
                self.imported_names.insert(alias.clone());
                self.shadowed_builtins.insert(alias.clone());
            }
            ImportTarget::Group(items) => {
                for item in items {
                    self.record_import_target(item);
                }
            }
            ImportTarget::Glob => {
                self.has_glob_import = true;
            }
        }
    }

    fn is_method_shadowed(&self, method: &str) -> bool {
        self.has_glob_import || self.shadowed_builtins.contains(method)
    }

    fn is_scalar_type(&self, ty: &Type) -> bool {
        match ty {
            Type::Simple(name) => {
                !self.local_type_names.contains(name)
                    && matches!(
                        name.as_str(),
                        "i8" | "i16"
                            | "i32"
                            | "i64"
                            | "u8"
                            | "u16"
                            | "u32"
                            | "u64"
                            | "isize"
                            | "usize"
                            | "f32"
                            | "f64"
                            | "bool"
                            | "char"
                            | "Int"
                            | "Float"
                            | "Bool"
                            | "Char"
                            | "nil"
                    )
            }
            Type::Tuple(elems) => elems.iter().all(|e| self.is_scalar_type(e)),
            _ => false,
        }
    }

    fn is_proven_builtin_collection(&self, ty: &Type) -> bool {
        match ty {
            Type::Array { .. } => true,
            Type::Simple(name) => {
                !self.local_type_names.contains(name)
                    && matches!(name.as_str(), "text" | "str" | "String" | "List" | "Dict")
            }
            Type::Generic { name, .. } => {
                !self.local_type_names.contains(name)
                    && matches!(name.as_str(), "Array" | "List" | "Dict")
            }
            _ => false,
        }
    }

    fn struct_field_type(&self, ty: &Type, field: &str) -> Option<Type> {
        let Type::Simple(name) = ty else {
            return None;
        };
        if self
            .struct_methods
            .get(name)
            .is_some_and(|methods| methods.contains(field))
        {
            return None;
        }
        self.struct_fields
            .get(name)
            .and_then(|fields| fields.as_ref())
            .and_then(|fields| fields.get(field))
            .cloned()
    }

    fn enum_variant_payload(&self, ty: &Type, pat_enum_name: &str, variant: &str) -> Option<&[Type]> {
        let Type::Simple(name) = ty else {
            return None;
        };
        if !pat_enum_name.is_empty() && pat_enum_name != name {
            return None;
        }
        self.enum_variants
            .get(name)
            .and_then(|vs| vs.as_ref())
            .and_then(|vs| vs.get(variant))
            .map(|v| v.as_slice())
    }

    /// Returns a per-parameter read-only/non-retaining summary aligned with
    /// `f.params` (only for free functions with no `self` parameter).
    pub(crate) fn function_readonly_params(&self, f: &FunctionDef) -> Vec<bool> {
        let n = f.params.len();
        if n == 0 {
            // No parameter to describe. The one `true` says that a call changes
            // no value of the program; without it the caller is taken to change
            // anything, and copies its own array parameters first.
            return if self.is_scope_begin_fn(f) { vec![true] } else { Vec::new() };
        }
        if n == 1 && self.is_sole_release_fn(f) {
            return vec![true];
        }
        let all_false = || vec![false; n];
        if f.is_abstract
            || f.is_generator
            || f.is_me_method
            || f.body.statements.is_empty()
            || f.contract.is_some()
            || f.bounds_block.is_some()
            || f.return_constraint.is_some()
            || !f.generic_params.is_empty()
            || !f.where_clause.is_empty()
            || !f.decorators.is_empty()
            || f.attributes
                .iter()
                .any(|a| !matches!(a.name.as_str(), "inline" | "pure" | "allow" | "doc" | "cfg"))
            || self.fn_counts.get(&f.name).copied().unwrap_or(0) != 1
            || crate::hir::lower::module_lowering::ast_function_abi_override(f).is_some()
            || f.params.iter().any(|p| p.name == "self" || p.variadic || p.inject)
        {
            return all_false();
        }

        // Seed all parameter types (for resolving non-tainted receivers only).
        let mut param_tys: HashMap<String, Option<Type>> = HashMap::new();
        for p in &f.params {
            param_tys.insert(p.name.clone(), p.ty.clone());
        }

        // Whole-body purity check: if the function body performs any write,
        // arbitrary call, or non-whitelisted method call, fail closed for ALL
        // parameters so no alias mutation through another param or global is
        // possible.
        let mut out = Vec::with_capacity(n);
        for p in &f.params {
            if p.mutability.is_mutable() {
                out.push(false);
                continue;
            }
            let Some(ty) = p.ty.clone() else {
                out.push(false);
                continue;
            };
            let mut env = Env {
                types: param_tys.clone(),
                tainted: HashSet::new(),
            };
            env.tainted.insert(p.name.clone());
            env.types.insert(p.name.clone(), Some(ty));
            out.push(self.check_stmts(&f.body.statements, &mut env));
        }
        out
    }

    /// AST-verified unary sole-owner array/handle release wrapper (such as
    /// `host_heap.spl`'s `heap_release_sole_u32_array`, `heap_release_sole_u8_array`,
    /// and `heap_release_sole_array<T>`): takes one non-`mut` array parameter,
    /// returns `()` / void / nil, and its body only checks scalar predicates
    /// (e.g. `param.len() == 0`) and invokes an unshadowed unary runtime
    /// deallocator (`rt_array_free(param)`, etc.).
    /// Fails closed on mutations, extra params, non-void returns, glob imports,
    /// or shadowed local/imported release names.
    fn is_sole_release_fn(&self, f: &FunctionDef) -> bool {
        if f.params.len() != 1 || !self.is_plain_runtime_wrapper(f) {
            return false;
        }
        let ret_is_unit = match &f.return_type {
            None => true,
            Some(Type::Tuple(v)) => v.is_empty(),
            Some(Type::Simple(s)) => matches!(s.as_str(), "void" | "nil"),
            _ => false,
        };
        if !ret_is_unit {
            return false;
        }
        let p = &f.params[0];
        if p.mutability.is_mutable() || p.name == "self" || p.variadic || p.inject {
            return false;
        }
        let Some(ty) = p.ty.clone() else {
            return false;
        };
        if !matches!(ty, Type::Array { .. }) {
            return false;
        }
        let mut env = Env {
            types: HashMap::new(),
            tainted: HashSet::new(),
        };
        env.tainted.insert(p.name.clone());
        env.types.insert(p.name.clone(), Some(ty));
        let mut saw_release = false;
        self.check_sole_release_stmts(&f.body.statements, &p.name, &env, &mut saw_release) && saw_release
    }

    /// Wrapper whose whole body opens a transient heap scope: that starts the
    /// tracking of later allocations and changes no existing value.
    fn is_scope_begin_fn(&self, f: &FunctionDef) -> bool {
        const BEGIN: &str = "rt_transient_array_scope_begin";
        if !f.params.is_empty()
            || !f.generic_params.is_empty()
            || self.local_fns.contains(BEGIN)
            || self.imported_names.contains(BEGIN)
            || self.local_type_names.contains(BEGIN)
            || !self.is_plain_runtime_wrapper(f)
        {
            return false;
        }
        let mut body = f.body.statements.as_slice();
        while let [Node::Expression(Expr::UnsafeBlock(inner, _))] = body {
            body = inner.as_slice();
        }
        matches!(body, [Node::Expression(Expr::Call { callee, args })]
            if args.is_empty() && matches!(callee.as_ref(), Expr::Identifier(name) if name == BEGIN))
    }

    /// One plain free function without a contract, an ABI override or an
    /// annotation that could add code around its body.
    fn is_plain_runtime_wrapper(&self, f: &FunctionDef) -> bool {
        if self.has_glob_import
            || f.is_abstract
            || f.is_generator
            || f.is_me_method
            || f.body.statements.is_empty()
            || f.contract.is_some()
            || f.bounds_block.is_some()
            || f.return_constraint.is_some()
            || !f.where_clause.is_empty()
            || self.fn_counts.get(&f.name).copied().unwrap_or(0) != 1
            || crate::hir::lower::module_lowering::ast_function_abi_override(f).is_some()
        {
            return false;
        }
        let allowed_annotation = |name: &str| {
            matches!(
                name,
                "unsafe"
                    | "representation_boundary"
                    | "inline"
                    | "always_inline"
                    | "pure"
                    | "allow"
                    | "doc"
                    | "cfg"
            )
        };
        if f.attributes.iter().any(|a| !allowed_annotation(&a.name))
            || f.decorators
                .iter()
                .any(|d| !matches!(&d.name, Expr::Identifier(name) if allowed_annotation(name)))
        {
            return false;
        }
        true
    }

    fn check_sole_release_stmts(
        &self,
        stmts: &[Node],
        param_name: &str,
        env: &Env,
        saw_release: &mut bool,
    ) -> bool {
        for stmt in stmts {
            match stmt {
                Node::Pass(_) => {}
                Node::Return(r) => {
                    if !matches!(&r.value, None | Some(Expr::Nil)) {
                        return false;
                    }
                }
                Node::If(ifs) => {
                    if ifs.is_suspend || ifs.let_pattern.is_some() {
                        return false;
                    }
                    if !self.check_expr_scalar(&ifs.condition, env)
                        || !self.check_sole_release_stmts(&ifs.then_block.statements, param_name, env, saw_release)
                    {
                        return false;
                    }
                    for (pat, cond, blk) in &ifs.elif_branches {
                        if pat.is_some()
                            || !self.check_expr_scalar(cond, env)
                            || !self.check_sole_release_stmts(&blk.statements, param_name, env, saw_release)
                        {
                            return false;
                        }
                    }
                    if let Some(else_blk) = &ifs.else_block {
                        if !self.check_sole_release_stmts(&else_blk.statements, param_name, env, saw_release) {
                            return false;
                        }
                    }
                }
                Node::Expression(Expr::String(_)) => {}
                Node::Expression(Expr::UnsafeBlock(inner, _)) => {
                    if !self.check_sole_release_stmts(inner, param_name, env, saw_release) {
                        return false;
                    }
                }
                Node::Expression(Expr::Call { callee, args }) => {
                    let Expr::Identifier(callee_name) = callee.as_ref() else {
                        return false;
                    };
                    if !is_runtime_release_callee(callee_name)
                        || self.local_fns.contains(callee_name)
                        || self.imported_names.contains(callee_name)
                        || self.local_type_names.contains(callee_name)
                        || args.len() != 1
                        || args[0].name.is_some()
                    {
                        return false;
                    }
                    let Expr::Identifier(arg_name) = &args[0].value else {
                        return false;
                    };
                    if arg_name != param_name {
                        return false;
                    }
                    *saw_release = true;
                }
                _ => return false,
            }
        }
        true
    }

    fn check_block(&self, block: &Block, env: &mut Env) -> bool {
        let mut scoped = env.clone();
        self.check_stmts(&block.statements, &mut scoped)
    }

    fn check_stmts(&self, stmts: &[Node], env: &mut Env) -> bool {
        for stmt in stmts {
            match stmt {
                Node::Expression(e) => {
                    if !self.check_expr_scalar(e, env) {
                        return false;
                    }
                }
                Node::Return(r) => {
                    if r.value.as_ref().is_some_and(|e| !self.check_expr_scalar(e, env)) {
                        return false;
                    }
                }
                Node::If(ifs) => {
                    if ifs.is_suspend || ifs.let_pattern.is_some() {
                        return false;
                    }
                    if !self.check_expr_scalar(&ifs.condition, env)
                        || !self.check_block(&ifs.then_block, env)
                    {
                        return false;
                    }
                    for (pat, cond, blk) in &ifs.elif_branches {
                        if pat.is_some()
                            || !self.check_expr_scalar(cond, env)
                            || !self.check_block(blk, env)
                        {
                            return false;
                        }
                    }
                    if let Some(else_blk) = &ifs.else_block {
                        if !self.check_block(else_blk, env) {
                            return false;
                        }
                    }
                }
                Node::Match(ms) => {
                    if ms.is_suspend {
                        return false;
                    }
                    if !self.check_match(&ms.subject, &ms.arms, env) {
                        return false;
                    }
                }
                Node::Let(ls) => {
                    if ls.mutability.is_mutable() || ls.is_ghost || ls.is_suspend {
                        return false;
                    }
                    let Some(val) = &ls.value else {
                        return false;
                    };
                    let Pattern::Identifier(name) = &ls.pattern else {
                        return false;
                    };
                    if env.tainted.contains(name) {
                        return false;
                    }
                    if self.check_expr_scalar(val, env) {
                        // Safe non-tainted (or tainted-scalar) binding; keep declared type if present.
                        if let Some(ty) = ls.ty.clone() {
                            env.types.insert(name.clone(), Some(ty));
                        } else {
                            env.types.remove(name);
                        }
                    } else if let Some((tainted, ty)) = self.resolve_place(val, env) {
                        if !tainted {
                            return false;
                        }
                        env.tainted.insert(name.clone());
                        env.types.insert(name.clone(), ls.ty.clone().or(ty));
                    } else {
                        return false;
                    }
                }
                Node::For(fs) => {
                    if fs.is_suspend || !fs.invariants.is_empty() {
                        return false;
                    }
                    let Pattern::Identifier(name) = &fs.pattern else {
                        return false;
                    };
                    if env.tainted.contains(name) {
                        return false;
                    }
                    let mut body_env = env.clone();
                    if self.check_expr_scalar(&fs.iterable, env) {
                        body_env.types.remove(name);
                    } else if let Some((true, Some(Type::Array { element, .. }))) =
                        self.resolve_place(&fs.iterable, env)
                    {
                        body_env.tainted.insert(name.clone());
                        body_env.types.insert(name.clone(), Some(*element));
                    } else {
                        return false;
                    }
                    if !self.check_block(&fs.body, &mut body_env) {
                        return false;
                    }
                }
                Node::Break(b) => {
                    if b.value.as_ref().is_some_and(|e| !self.check_expr_scalar(e, env)) {
                        return false;
                    }
                }
                Node::Continue(_) | Node::Pass(_) => {}
                _ => return false,
            }
        }
        true
    }

    fn check_match(&self, subject: &Expr, arms: &[MatchArm], env: &mut Env) -> bool {
        let Some((subj_tainted, subj_ty)) = self.resolve_place(subject, env) else {
            // Non-place subject is allowed only if it is already proven scalar/clean.
            if !self.check_expr_scalar(subject, env) {
                return false;
            }
            for arm in arms {
                let mut arm_env = env.clone();
                if !self.bind_pattern(&arm.pattern, false, None, &mut arm_env) {
                    return false;
                }
                if arm
                    .guard
                    .as_ref()
                    .is_some_and(|g| !self.check_expr_scalar(g, &arm_env))
                {
                    return false;
                }
                if !self.check_block(&arm.body, &mut arm_env) {
                    return false;
                }
            }
            return true;
        };
        for arm in arms {
            let mut arm_env = env.clone();
            if !self.bind_pattern(&arm.pattern, subj_tainted, subj_ty.as_ref(), &mut arm_env) {
                return false;
            }
            if arm
                .guard
                .as_ref()
                .is_some_and(|g| !self.check_expr_scalar(g, &arm_env))
            {
                return false;
            }
            if !self.check_block(&arm.body, &mut arm_env) {
                return false;
            }
        }
        true
    }

    fn bind_pattern(
        &self,
        pat: &Pattern,
        tainted: bool,
        ty: Option<&Type>,
        env: &mut Env,
    ) -> bool {
        match pat {
            Pattern::Wildcard | Pattern::Rest => true,
            Pattern::Literal(e) => self.check_expr_scalar(e, env),
            Pattern::Range { start, end, .. } => {
                self.check_expr_scalar(start, env) && self.check_expr_scalar(end, env)
            }
            Pattern::Identifier(name) => {
                if env.tainted.contains(name) {
                    return false;
                }
                if tainted {
                    env.tainted.insert(name.clone());
                    env.types.insert(name.clone(), ty.cloned());
                } else {
                    env.types.insert(name.clone(), ty.cloned());
                }
                true
            }
            Pattern::Enum {
                name,
                variant,
                payload,
            } => {
                let Some(payload_pats) = payload.as_ref() else {
                    return true;
                };
                if !tainted {
                    return payload_pats
                        .iter()
                        .all(|p| self.bind_pattern(p, false, None, env));
                }
                let Some(enum_ty) = ty else {
                    return false;
                };
                let Some(field_tys) = self.enum_variant_payload(enum_ty, name, variant) else {
                    return false;
                };
                if field_tys.len() != payload_pats.len() {
                    return false;
                }
                payload_pats
                    .iter()
                    .zip(field_tys.iter())
                    .all(|(p, fty)| self.bind_pattern(p, true, Some(fty), env))
            }
            Pattern::Struct { name, fields } => {
                if !tainted {
                    return fields
                        .iter()
                        .all(|(_, p)| self.bind_pattern(p, false, None, env));
                }
                let Some(struct_ty @ Type::Simple(sname)) = ty else {
                    return false;
                };
                if !name.is_empty() && name != sname {
                    return false;
                }
                fields.iter().all(|(fname, p)| {
                    self.struct_field_type(struct_ty, fname)
                        .is_some_and(|fty| self.bind_pattern(p, true, Some(&fty), env))
                })
            }
            Pattern::Tuple(pats) => {
                if !tainted {
                    return pats.iter().all(|p| self.bind_pattern(p, false, None, env));
                }
                let Some(Type::Tuple(tys)) = ty else {
                    return false;
                };
                if tys.len() != pats.len() {
                    return false;
                }
                pats.iter()
                    .zip(tys.iter())
                    .all(|(p, fty)| self.bind_pattern(p, true, Some(fty), env))
            }
            Pattern::Typed {
                pattern,
                ty: pat_ty,
            } => self.bind_pattern(pattern, tainted, Some(pat_ty), env),
            Pattern::MutIdentifier(_)
            | Pattern::MoveIdentifier(_)
            | Pattern::Array(_)
            | Pattern::Or(_) => false,
        }
    }

    /// Resolves a pure place expression (`p`, `p.f`, `p[i]`, `p.0`) and checks
    /// every index subexpression is scalar/safe. Returns `(is_tainted, type)`.
    fn resolve_place(&self, expr: &Expr, env: &Env) -> Option<(bool, Option<Type>)> {
        match expr {
            Expr::Identifier(name) => {
                let tainted = env.tainted.contains(name);
                let ty = env.types.get(name).cloned().flatten();
                Some((tainted, ty))
            }
            Expr::FieldAccess { receiver, field } => {
                let (tainted, recv_ty) = self.resolve_place(receiver, env)?;
                let field_ty = recv_ty
                    .as_ref()
                    .and_then(|t| self.struct_field_type(t, field));
                Some((tainted, field_ty))
            }
            Expr::Index { receiver, index } => {
                if !self.check_expr_scalar(index, env) {
                    return None;
                }
                let (tainted, recv_ty) = self.resolve_place(receiver, env)?;
                let elem_ty = match recv_ty {
                    Some(Type::Array { element, .. }) => Some(*element),
                    _ => None,
                };
                Some((tainted, elem_ty))
            }
            Expr::TupleIndex { receiver, index } => {
                let (tainted, recv_ty) = self.resolve_place(receiver, env)?;
                let elem_ty = match recv_ty {
                    Some(Type::Tuple(elems)) => elems.get(*index).cloned(),
                    _ => None,
                };
                Some((tainted, elem_ty))
            }
            _ => None,
        }
    }

    /// Checks that `expr` is strictly pure (no writes, no arbitrary calls) and
    /// cannot yield or leak a tainted buffer.
    fn check_expr_scalar(&self, expr: &Expr, env: &Env) -> bool {
        match expr {
            Expr::Integer(_)
            | Expr::Float(_)
            | Expr::TypedInteger(_, _)
            | Expr::TypedFloat(_, _)
            | Expr::String(_)
            | Expr::TypedString(_, _)
            | Expr::Bool(_)
            | Expr::Nil
            | Expr::Symbol(_)
            | Expr::Atom(_)
            | Expr::Path(_) => true,
            Expr::Identifier(name) => {
                !env.tainted.contains(name)
                    || env
                        .types
                        .get(name)
                        .and_then(|t| t.as_ref())
                        .is_some_and(|t| self.is_scalar_type(t))
            }
            Expr::FieldAccess { .. } | Expr::Index { .. } | Expr::TupleIndex { .. } => {
                let Some((tainted, ty)) = self.resolve_place(expr, env) else {
                    return false;
                };
                !tainted || ty.as_ref().is_some_and(|t| self.is_scalar_type(t))
            }
            Expr::MethodCall {
                receiver,
                method,
                args,
                generic_args,
            } => {
                if !generic_args.is_empty()
                    || !is_readonly_builtin_method(method, args.len())
                    || self.is_method_shadowed(method)
                {
                    return false;
                }
                if !args.iter().all(|a| self.check_expr_scalar(&a.value, env)) {
                    return false;
                }
                let Some((_, Some(recv_ty))) = self.resolve_place(receiver, env) else {
                    return false;
                };
                self.is_proven_builtin_collection(&recv_ty)
            }
            Expr::Binary { left, right, .. } => {
                self.check_expr_scalar(left, env) && self.check_expr_scalar(right, env)
            }
            Expr::Unary { operand, .. } => self.check_expr_scalar(operand, env),
            Expr::If {
                let_pattern,
                condition,
                then_branch,
                else_branch,
            } => {
                let_pattern.is_none()
                    && self.check_expr_scalar(condition, env)
                    && self.check_expr_scalar(then_branch, env)
                    && else_branch
                        .as_ref()
                        .is_none_or(|e| self.check_expr_scalar(e, env))
            }
            Expr::Match { subject, arms } => {
                let mut scoped = env.clone();
                self.check_match(subject, arms, &mut scoped)
            }
            Expr::Tuple(elems) | Expr::Array(elems) => {
                elems.iter().all(|e| self.check_expr_scalar(e, env))
            }
            Expr::Cast { expr, .. } => self.check_expr_scalar(expr, env),
            Expr::DoBlock(stmts) => {
                let mut scoped = env.clone();
                self.check_stmts(stmts, &mut scoped)
            }
            Expr::Range { start, end, .. } => {
                start.as_ref().is_none_or(|e| self.check_expr_scalar(e, env))
                    && end.as_ref().is_none_or(|e| self.check_expr_scalar(e, env))
            }
            _ => false,
        }
    }
}

#[derive(Clone)]
struct Env {
    types: HashMap<String, Option<Type>>,
    tainted: HashSet<String>,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn analyze(src: &str, fn_name: &str) -> Vec<bool> {
        let mut parser = simple_parser::Parser::new(src);
        let module = parser.parse().expect("parse fixture");
        let idx = FileReadonlyIndex::from_items(&module.items);
        let f = module
            .items
            .iter()
            .find_map(|n| match n {
                Node::Function(f) if f.name == fn_name => Some(f),
                _ => None,
            })
            .expect("function found");
        idx.function_readonly_params(f)
    }

    const LIB: &str = r#"
pub enum K:
    Lit(v: i64)
    Bin(a: [N], b: [N])
pub struct N:
    kind: K
    id: i64
pub struct B:
    stmts: [N]
    id: i64
pub fn stmt_count(b: B) -> i64: b.stmts.len()
pub fn kid_count(k: K) -> i64:
    match k:
        case K.Bin(a, _): a.len()
        case _: 0
pub fn scalar_id(b: B) -> i64: b.id
pub fn alias_len(b: B) -> i64:
    val s = b.stmts
    s.len()
pub fn alias_escape(b: B) -> [N]:
    val s = b.stmts
    s
pub fn return_field(b: B) -> [N]: b.stmts
pub fn return_param(b: B) -> B: b
pub fn return_elem(b: B) -> N: b.stmts[0]
pub fn push_it(b: B) -> i64:
    b.stmts.push(b.stmts[0])
    0
pub fn assign_it(b: B) -> i64:
    b.id = 1
    0
pub fn call_other(b: B) -> i64: scalar_id(b)
pub fn capture_it(b: B) -> i64:
    val f = \: b.stmts.len()
    0
pub fn mut_param(mut b: B) -> i64: b.id
pub fn unknown_ty(x: Foreign) -> i64: x.stmts.len()
pub fn generic_fn<T>(x: T) -> i64: 0
pub fn mixed_write(a: B, c: B) -> i64:
    c.id = 2
    a.stmts.len()
"#;

    #[test]
    fn proves_struct_and_enum_readers_readonly() {
        assert_eq!(analyze(LIB, "stmt_count"), vec![true]);
        assert_eq!(analyze(LIB, "kid_count"), vec![true]);
        assert_eq!(analyze(LIB, "scalar_id"), vec![true]);
        assert_eq!(analyze(LIB, "alias_len"), vec![true]);
    }

    #[test]
    fn fails_closed_for_writes_escapes_unknowns_and_generics() {
        assert_eq!(analyze(LIB, "alias_escape"), vec![false]);
        assert_eq!(analyze(LIB, "return_field"), vec![false]);
        assert_eq!(analyze(LIB, "return_param"), vec![false]);
        assert_eq!(analyze(LIB, "return_elem"), vec![false]);
        assert_eq!(analyze(LIB, "push_it"), vec![false]);
        assert_eq!(analyze(LIB, "assign_it"), vec![false]);
        assert_eq!(analyze(LIB, "call_other"), vec![false]);
        assert_eq!(analyze(LIB, "capture_it"), vec![false]);
        assert_eq!(analyze(LIB, "mut_param"), vec![false]);
        assert_eq!(analyze(LIB, "unknown_ty"), vec![false]);
        assert_eq!(analyze(LIB, "generic_fn"), vec![false]);
        assert_eq!(analyze(LIB, "mixed_write"), vec![false, false]);
    }

    #[test]
    fn fails_closed_when_len_shadowed_or_glob_imported() {
        let shadowed = r#"
pub struct B:
    stmts: [i64]
fn len(xs: [i64]) -> i64: 0
pub fn stmt_count(b: B) -> i64: b.stmts.len()
"#;
        assert_eq!(analyze(shadowed, "stmt_count"), vec![false]);

        let glob = r#"
use other.*
pub struct B:
    stmts: [i64]
pub fn stmt_count(b: B) -> i64: b.stmts.len()
"#;
        assert_eq!(analyze(glob, "stmt_count"), vec![false]);
    }

    #[test]
    fn fails_closed_on_duplicate_fn_duplicate_struct_or_field_method() {
        let dup_struct = r#"
pub struct B:
    stmts: [i64]
pub struct B:
    stmts: [i64]
pub fn stmt_count(b: B) -> i64: b.stmts.len()
"#;
        assert_eq!(analyze(dup_struct, "stmt_count"), vec![false]);

        let dup_fn = r#"
pub struct B:
    stmts: [i64]
pub fn stmt_count(b: B) -> i64: b.stmts.len()
pub fn stmt_count(b: B) -> i64: 0
"#;
        assert_eq!(analyze(dup_fn, "stmt_count"), vec![false]);

        let method_conflict = r#"
pub struct B:
    stmts: [i64]
    fn stmts(self) -> [i64]: self.stmts
pub fn stmt_count(b: B) -> i64: b.stmts.len()
"#;
        assert_eq!(analyze(method_conflict, "stmt_count"), vec![false]);
    }

    #[test]
    fn only_a_wrapper_that_opens_a_transient_scope_changes_nothing() {
        let lib = r#"
extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_end() -> bool
var opened = 0
pub fn begin_v1() -> bool:
    unsafe(capabilities: [ffi]):
        rt_transient_array_scope_begin()
pub fn end_v1() -> bool: rt_transient_array_scope_end()
pub fn begin_and_count() -> bool:
    opened = opened + 1
    rt_transient_array_scope_begin()
pub fn reset():
    opened = 0
"#;
        assert_eq!(analyze(lib, "begin_v1"), vec![true]);
        for other in ["end_v1", "begin_and_count", "reset"] {
            assert!(analyze(lib, other).is_empty(), "{other}");
        }
        let shadowed = "fn rt_transient_array_scope_begin() -> bool: true\npub fn begin_v1() -> bool: rt_transient_array_scope_begin()\n";
        assert!(analyze(shadowed, "begin_v1").is_empty());
    }

    #[test]
    fn verifies_sole_release_wrappers_and_rejects_mutating_or_shadowed_ones() {
        let host_heap_like = r#"
extern fn rt_array_free<T>(array: [T])

@unsafe(reason: "sole owner", capabilities: [ffi])
pub fn heap_release_sole_u32_array(pixels: [u32]) -> ():
    """Docstring."""
    if pixels.len() == 0:
        return
    unsafe(capabilities: [ffi]):
        rt_array_free(pixels)

@unsafe(reason: "sole owner", capabilities: [ffi])
@representation_boundary(kind: "ffi", reason: "generic", capabilities: ["ffi"])
pub fn heap_release_sole_array<T>(array: [T]) -> ():
    if array.len() == 0:
        return
    unsafe(capabilities: [ffi]):
        rt_array_free(array)
"#;
        assert_eq!(analyze(host_heap_like, "heap_release_sole_u32_array"), vec![true]);
        assert_eq!(analyze(host_heap_like, "heap_release_sole_array"), vec![true]);

        // Mutating, 2-arg, returning, or local-shadowed `rt_array_free` must fail closed.
        let evil = r#"
pub fn heap_release_sole_u32_array(xs: [u32]):
    xs[0] = 99 as u32

pub fn two_arg_release(xs: [u32], v: u32):
    xs[0] = v

pub fn returning_release(xs: [u32]) -> [u32]:
    rt_array_free(xs)
    xs
"#;
        assert_eq!(analyze(evil, "heap_release_sole_u32_array"), vec![false]);
        assert_eq!(analyze(evil, "two_arg_release"), vec![false, false]);
        assert_eq!(analyze(evil, "returning_release"), vec![false]);

        let shadowed_rt = r#"
fn rt_array_free(xs: [u32]):
    xs[0] = 1 as u32

pub fn wrap_shadowed(xs: [u32]):
    rt_array_free(xs)
"#;
        assert_eq!(analyze(shadowed_rt, "wrap_shadowed"), vec![false]);

        let imported_rt = r#"
use evil.{rt_array_free}

pub fn wrap_imported_rt(xs: [u32]):
    rt_array_free(xs)
"#;
        assert_eq!(analyze(imported_rt, "wrap_imported_rt"), vec![false]);

        // Non-fn shadowing: val/const/static/export-use/link-aliased extern/struct ctor.
        let val_shadow = r#"
fn clobber(xs: [u32]):
    xs[0] = 99 as u32
val rt_array_free = clobber

pub fn wrap_val_shadow(xs: [u32]):
    rt_array_free(xs)
"#;
        assert_eq!(analyze(val_shadow, "wrap_val_shadow"), vec![false]);

        let export_use_shadow = r#"
export use evil.{rt_array_free}

pub fn wrap_export_use(xs: [u32]):
    rt_array_free(xs)
"#;
        assert_eq!(analyze(export_use_shadow, "wrap_export_use"), vec![false]);

        let link_alias_shadow = r#"
@extern("runtime", "rt_array_clear")
extern fn rt_array_free(xs: [u32])

pub fn wrap_link_alias(xs: [u32]):
    rt_array_free(xs)
"#;
        assert_eq!(analyze(link_alias_shadow, "wrap_link_alias"), vec![false]);

        let struct_ctor_shadow = r#"
struct rt_array_free:
    buf: [u32]

pub fn wrap_ctor_shadow(xs: [u32]):
    rt_array_free(xs)
"#;
        assert_eq!(analyze(struct_ctor_shadow, "wrap_ctor_shadow"), vec![false]);
    }
}
