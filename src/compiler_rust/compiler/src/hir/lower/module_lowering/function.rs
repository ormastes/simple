use simple_parser as ast;
use simple_parser::ast::ReferenceCapability;

use crate::hir::lifetime::{ReferenceOrigin, ScopeKind};
use crate::hir::lower::context::FunctionContext;
use crate::hir::lower::error::{LowerError, LowerResult, LOWERING_TYPE_ERROR_TAG, SCALAR_FOR_STRUCT_SLOT_MARKER};
use crate::hir::lower::lowerer::{Lowerer, WordArraySlot};
use crate::hir::types::{
    BinOp, ConcurrencyMode, FunctionLayoutHint, HirContract, HirExpr, HirExprKind, HirFunction, HirStmt, HirType,
    LayoutAnchor, LayoutPhase, LocalVar, PointerKind, Signedness, TypeId,
};

/// Runtime FFI functions whose `i64` return word carries an erased tagged
/// `RuntimeValue` (struct/class/enum/tuple/text/int), not a guaranteed scalar.
pub(crate) fn is_erased_runtime_value_extern(name: &str) -> bool {
    matches!(
        name,
        "rt_enum_payload" | "rt_tuple_get" | "rt_array_get" | "rt_dict_get" | "rt_index_get"
    )
}

fn ast_expr_calls_erased_runtime_value_extern(expr: &ast::Expr) -> bool {
    match expr {
        ast::Expr::Call { callee, .. } => {
            let base = match callee.as_ref() {
                ast::Expr::GenericInst { expr, .. } => expr.as_ref(),
                other => other,
            };
            matches!(base, ast::Expr::Identifier(name) if is_erased_runtime_value_extern(name))
        }
        ast::Expr::UnsafeBlock(stmts, _) | ast::Expr::DoBlock(stmts) => {
            ast_nodes_tail_calls_erased_runtime_value_extern(stmts)
        }
        _ => false,
    }
}

fn ast_nodes_tail_calls_erased_runtime_value_extern(nodes: &[ast::Node]) -> bool {
    match nodes.last() {
        Some(ast::Node::Expression(e)) => ast_expr_calls_erased_runtime_value_extern(e),
        Some(ast::Node::Return(ret)) => ret.value.as_ref().is_some_and(ast_expr_calls_erased_runtime_value_extern),
        _ => false,
    }
}

/// Whether `f` is a thin wrapper whose tail expression directly calls an
/// erased-RuntimeValue extern (`rt_enum_payload`, `rt_tuple_get`, etc.),
/// optionally inside an `unsafe:` block or `return` statement.
pub(crate) fn is_erased_runtime_value_wrapper(f: &ast::FunctionDef) -> bool {
    ast_nodes_tail_calls_erased_runtime_value_extern(&f.body.statements)
}

pub(crate) enum AstFnAbiOverride {
    Export(String),
    ExternRuntime(String),
}

fn extract_string_lit_expr(expr: &ast::Expr) -> Option<String> {
    match expr {
        ast::Expr::String(s) => Some(s.clone()),
        ast::Expr::FString { parts, .. } => {
            let mut out = String::new();
            for p in parts {
                match p {
                    ast::FStringPart::Literal(lit) => out.push_str(lit),
                    _ => return None,
                }
            }
            Some(out)
        }
        _ => None,
    }
}

/// Link target named by an `@extern(...)` attribute: `@extern("runtime", "sym")`
/// or `@extern(name: "sym")` (ABI kind absent or runtime/c/C). Shared by the
/// bodied stub form (`FunctionDef`) and the body-less declaration form
/// (`ExternDef`, todo 1128 part 2). `None` for a plain `@extern`, a non-runtime
/// ABI kind such as `"bare"`/`"browser"`, or a non-literal target.
pub(crate) fn extern_attribute_link_target(attributes: &[ast::Attribute]) -> Option<String> {
    // `extern` is a known attribute name, so source `@extern(...)` is parsed
    // through `parse_at_as_attribute` into the item attributes, never decorators
    // (todo 1128): positional args are flat exprs, and `name: "sym"` lands in
    // `named_args` with only an Identifier placeholder in `args`.
    for attr in attributes.iter().filter(|a| a.name == "extern") {
        // Same acceptance as the decorator path: a leading ABI kind other than
        // runtime/c/C (e.g. "bare", "browser") is not a runtime binding, even
        // with `name:`. A bare `name:` placeholder Identifier yields None.
        let kind = attr.args.as_deref().and_then(|a| a.first()).and_then(extract_string_lit_expr);
        if !matches!(kind.as_deref(), None | Some("runtime" | "c" | "C")) {
            continue;
        }
        if let Some(target) = attr
            .named_args
            .iter()
            .flatten()
            .find(|(k, _)| k == "name")
            .and_then(|(_, v)| extract_string_lit_expr(v))
        {
            return Some(target);
        }
        if let Some([kind, target, ..]) = attr.args.as_deref() {
            if matches!(extract_string_lit_expr(kind).as_deref(), Some("runtime" | "c" | "C")) {
                if let Some(target) = extract_string_lit_expr(target) {
                    return Some(target);
                }
            }
        }
    }
    None
}

pub(crate) fn ast_extern_runtime_target(f: &ast::FunctionDef) -> Option<String> {
    for dec in &f.decorators {
        if let ast::Expr::Identifier(name) = &dec.name {
            if name == "extern" {
                if let Some(args) = &dec.args {
                    if args.len() >= 2 {
                        let kind = extract_string_lit_expr(&args[0].value);
                        if matches!(kind.as_deref(), Some("runtime" | "c" | "C")) {
                            if let Some(target) = extract_string_lit_expr(&args[1].value) {
                                return Some(target);
                            }
                        }
                    } else if let Some(first) = args.first() {
                        if first.name.as_deref() == Some("name") {
                            if let Some(target) = extract_string_lit_expr(&first.value) {
                                return Some(target);
                            }
                        }
                    }
                }
            }
        }
    }
    // `extern` is a known attribute name, so source `@extern(...)` is parsed
    // through `parse_at_as_attribute` into `f.attributes`, never `f.decorators`
    // (todo 1128).
    if let Some(target) = extern_attribute_link_target(&f.attributes) {
        return Some(target);
    }
    None
}

pub(crate) fn ast_function_abi_override(f: &ast::FunctionDef) -> Option<AstFnAbiOverride> {
    if let Some(target) = ast_extern_runtime_target(f) {
        return Some(AstFnAbiOverride::ExternRuntime(target));
    }
    for dec in &f.decorators {
        if let ast::Expr::Identifier(name) = &dec.name {
            if name == "export" {
                if let Some(args) = &dec.args {
                    for arg in args {
                        if arg.name.as_deref() == Some("name") {
                            if let Some(custom) = extract_string_lit_expr(&arg.value) {
                                return Some(AstFnAbiOverride::Export(custom));
                            }
                        }
                    }
                }
                return Some(AstFnAbiOverride::Export(f.name.clone()));
            }
            if name == "global" {
                return Some(AstFnAbiOverride::Export(f.name.clone()));
            }
        }
    }
    for attr in &f.attributes {
        if attr.name == "export" {
            if let Some(named) = &attr.named_args {
                for (k, v) in named {
                    if k == "name" {
                        if let Some(custom) = extract_string_lit_expr(v) {
                            return Some(AstFnAbiOverride::Export(custom));
                        }
                    }
                }
            }
            return Some(AstFnAbiOverride::Export(f.name.clone()));
        }
        if attr.name == "global" {
            return Some(AstFnAbiOverride::Export(f.name.clone()));
        }
    }
    None
}

fn collect_fn_abi_attributes(f: &ast::FunctionDef, attributes: &mut Vec<String>) {
    if let Some(override_kind) = ast_function_abi_override(f) {
        match override_kind {
            AstFnAbiOverride::Export(sym) => {
                if sym != f.name {
                    let entry = format!("export_c_name={sym}");
                    if !attributes.contains(&entry) {
                        attributes.push(entry);
                    }
                }
            }
            AstFnAbiOverride::ExternRuntime(sym) => {
                if !f.body.statements.is_empty() {
                    attributes.push("extern_runtime_bodied".to_string());
                }
                let entry = format!("extern_runtime_name={sym}");
                if !attributes.contains(&entry) {
                    attributes.push(entry);
                }
            }
        }
    }
}

/// Whether an unannotated function body produces a value at its boundary.
///
/// Missing return annotations are gradual (`Any`), not `()`.  We still keep
/// genuinely procedural bodies void so an omitted annotation on a setter or
/// registration hook does not manufacture a value-returning ABI.
fn body_produces_value(body: &[HirStmt]) -> bool {
    fn stmt_produces_value(stmt: &HirStmt) -> bool {
        match stmt {
            HirStmt::Return(Some(_)) => true,
            // The "no arm matched" tail of a statement match diverges; it
            // must not turn a procedural body into a value-returning one
            // (it stands where a missing `else` used to be).
            HirStmt::Expr(expr) if expr.is_match_exhausted_panic() => false,
            HirStmt::Expr(expr) => expr.ty != TypeId::VOID,
            HirStmt::If {
                then_block,
                else_block: Some(else_block),
                ..
            } => body_produces_value(then_block) && body_produces_value(else_block),
            _ => false,
        }
    }

    body.last().is_some_and(stmt_produces_value) || body.iter().any(|stmt| matches!(stmt, HirStmt::Return(Some(_))))
}

/// A float flowing into an integer slot (parameter or declared return) is a
/// type error: the program must write `as iN` / `.to_iN()`, which saturates
/// identically on every engine. int -> float widening stays implicit.
/// doc/08_tracking/bug/float_passed_to_int_typed_param_or_return_engines_disagree_2026-11-24.md
pub(crate) fn is_float_into_int(expected: TypeId, found: TypeId) -> bool {
    matches!(found, TypeId::F32 | TypeId::F64) && is_numeric_type(expected) && !matches!(expected, TypeId::F32 | TypeId::F64)
}

fn numeric_type_name(t: TypeId) -> &'static str {
    match t {
        TypeId::I8 => "i8",
        TypeId::I16 => "i16",
        TypeId::I32 => "i32",
        TypeId::I64 => "i64",
        TypeId::U8 => "u8",
        TypeId::U16 => "u16",
        TypeId::U32 => "u32",
        TypeId::U64 => "u64",
        TypeId::F32 => "f32",
        _ => "f64",
    }
}

fn is_primitive_array_elem(ty: TypeId) -> bool {
    is_numeric_type(ty) || matches!(ty, TypeId::BOOL | TypeId::CHAR | TypeId::STRING)
}

fn primitive_array_elem_name(t: TypeId) -> Option<&'static str> {
    match t {
        TypeId::I8 => Some("i8"),
        TypeId::I16 => Some("i16"),
        TypeId::I32 => Some("i32"),
        TypeId::I64 => Some("i64"),
        TypeId::U8 => Some("u8"),
        TypeId::U16 => Some("u16"),
        TypeId::U32 => Some("u32"),
        TypeId::U64 => Some("u64"),
        TypeId::F32 => Some("f32"),
        TypeId::F64 => Some("f64"),
        TypeId::BOOL => Some("bool"),
        TypeId::CHAR => Some("char"),
        TypeId::STRING => Some("text"),
        _ => None,
    }
}

fn is_numeric_type(ty: TypeId) -> bool {
    matches!(
        ty,
        TypeId::I8
            | TypeId::I16
            | TypeId::I32
            | TypeId::I64
            | TypeId::U8
            | TypeId::U16
            | TypeId::U32
            | TypeId::U64
            | TypeId::F32
            | TypeId::F64
    )
}

impl Lowerer {
    /// Whether two TypeIds denote the same type for the declared-return
    /// check.
    ///
    /// TypeIds are MODULE-REGISTRY-LOCAL: `TypeRegistry::register` always
    /// allocates a fresh id, and `register_named` interns by name only per
    /// registry (every `HirModule` owns its own registry). The same named
    /// type therefore legitimately carries DIFFERENT TypeIds at its
    /// declaration site and at a body's trailing-expression site -- within
    /// one module via the structural-registration paths, and across modules
    /// via the per-module registries. Raw TypeId equality rejected 542
    /// app files this way the day this check landed (all previously valid
    /// programs). Compare semantically instead.
    ///
    /// A TypeId that does not resolve in this module's registry belongs to
    /// another module's registry; module-local ids are meaningless across
    /// registries, so those comparisons are admitted. The check's sound
    /// scope is intra-module comparisons, which is also where the
    /// native-struct return ABI risk it was added for lives.
    pub(crate) fn hir_types_compatible(&self, expected: TypeId, found: TypeId) -> bool {
        if expected == TypeId::ANY || found == TypeId::ANY || expected == found {
            return true;
        }
        // `nil` is the language's bottom literal: trailing `nil` arms (and
        // `-> T?` declarations) coerce per gradual typing, and both the
        // self-hosted compiler and the interpreter have always admitted them.
        if expected == TypeId::NIL || found == TypeId::NIL {
            return true;
        }
        // `void` is the dual bottom: a `-> unit`-annotated function may end
        // in a value expression, and a value-declared function may end in a
        // void statement call (the interpreter ignores the value slot and
        // the pre-check compiler admitted every such body).
        if expected == TypeId::VOID || found == TypeId::VOID {
            return true;
        }
        if is_numeric_type(expected) && is_numeric_type(found) {
            return !is_float_into_int(expected, found);
        }
        match (
            self.module.types.get(expected),
            self.module.types.get(found),
        ) {
            (Some(expected_ty), Some(found_ty)) => {
                // Immutable shared references are value-transparent in
                // Simple: a `shared &T` returned where `T` is declared is
                // accepted by the self-hosted reference compiler and the
                // interpreter alike (e.g. text methods invoked on shared
                // receivers). Admit them interchangeably; mutable/unique
                // references keep strict structural equality.
                if let (
                    HirType::Pointer {
                        kind: PointerKind::Shared,
                        capability: ReferenceCapability::Shared,
                        inner,
                    },
                    _,
                ) = (expected_ty, found_ty)
                {
                    if self.type_ids_compatible(*inner, found) {
                        return true;
                    }
                }
                if let (
                    _,
                    HirType::Pointer {
                        kind: PointerKind::Shared,
                        capability: ReferenceCapability::Shared,
                        inner,
                    },
                ) = (expected_ty, found_ty)
                {
                    if self.type_ids_compatible(expected, *inner) {
                        return true;
                    }
                }
                // `T?` is pointer-form while `Some(x)` of a typed array/dict is an
                // `Option` enum with payload `T`: same optional, admit either way.
                if let (HirType::Pointer { inner, .. }, HirType::Enum { name, .. })
                | (HirType::Enum { name, .. }, HirType::Pointer { inner, .. }) = (expected_ty, found_ty)
                {
                    if name == "Option" {
                        let option_ty = if matches!(expected_ty, HirType::Enum { .. }) { expected } else { found };
                        if let Some(payload) = self.option_enum_payload(option_ty) {
                            if self.type_ids_compatible(*inner, payload) {
                                return true;
                            }
                        }
                    }
                }
                // An array literal `[a, b, c]` coerces to a declared
                // 3-tuple when the elements pairwise match (the self-hosted
                // compiler and the interpreter both accept this spelling).
                if let (
                    HirType::Tuple(expected_elements),
                    HirType::Array {
                        element: found_element,
                        size: Some(found_size),
                    },
                ) = (expected_ty, found_ty)
                {
                    if expected_elements.len() == *found_size
                        && expected_elements
                            .iter()
                            .all(|element| self.type_ids_compatible(*element, *found_element))
                    {
                        return true;
                    }
                }
                let compatible = self.hir_type_variants_compatible(expected_ty, found_ty);
                if !compatible && std::env::var_os("SIMPLE_SEED_RETURN_TYPE_DEBUG").is_some() {
                    eprintln!(
                        "return-type pair rejected: expected={expected:?} {expected_ty:?} found={found:?} {found_ty:?}"
                    );
                }
                compatible
            }
            _ => true,
        }
    }

    /// Whether the seed's static typing is authoritative for a hard error
    /// here. It is, for plain primitive pairs. Aggregate typing in the
    /// gradual corners (trailing `match` arm unification, cross-module
    /// re-registration, ANY-field fallback copies) is KNOWN to diverge from
    /// the self-hosted reference compiler: an aggregate on either side of
    /// an otherwise-incompatible comparison downgrades the check to a
    /// warning instead of rejecting the program (see
    /// validate_declared_return_type).
    fn hir_type_is_plain(ty: &HirType) -> bool {
        matches!(
            ty,
            HirType::Void
                | HirType::Bool
                | HirType::Any
                | HirType::Char
                | HirType::Int { .. }
                | HirType::Float { .. }
                | HirType::String
                | HirType::Nil
                | HirType::Unknown
        )
    }

    fn type_ids_compatible(&self, expected: TypeId, found: TypeId) -> bool {
        self.hir_types_compatible(expected, found)
    }

    /// Structural comparison of two registry-resolved types. Named
    /// aggregates compare by NAME: field layouts legitimately differ between
    /// an ANY-field fallback registration (see `resolve_type`'s
    /// global_struct_defs path) and a fully-typed declaration, and
    /// duplicate-layout names are erased to ANY upstream.
    fn hir_type_variants_compatible(&self, expected: &HirType, found: &HirType) -> bool {
        use HirType::*;
        match (expected, found) {
            (Void, Void) | (Bool, Bool) | (Any, Any) | (Char, Char) | (String, String)
            | (Nil, Nil) | (Unknown, Unknown) => true,
            (
                Int {
                    bits: expected_bits,
                    signedness: expected_sign,
                },
                Int {
                    bits: found_bits,
                    signedness: found_sign,
                },
            ) => expected_bits == found_bits && expected_sign == found_sign,
            (Float { bits: expected_bits }, Float { bits: found_bits }) => expected_bits == found_bits,
            (
                Pointer {
                    kind: expected_kind,
                    capability: expected_cap,
                    inner: expected_inner,
                },
                Pointer {
                    kind: found_kind,
                    capability: found_cap,
                    inner: found_inner,
                },
            ) => {
                expected_kind == found_kind
                    && expected_cap == found_cap
                    && self.type_ids_compatible(*expected_inner, *found_inner)
            }
            (
                Array {
                    element: expected_element,
                    size: expected_size,
                },
                Array {
                    element: found_element,
                    size: found_size,
                },
            ) => {
                // An empty array literal (`[]`) defaults its element type to
                // i32 during inference but coerces to any array type -- the
                // pre-check compiler accepted every trailing `if/else` with
                // an `[]` arm, and the interpreter still does. Otherwise a
                // dynamic array declaration (size None) admits any fixed-size
                // array of the same element (Simple array literals coerce
                // pervasively between fixed and dynamic spellings), while a
                // fixed-size declaration still requires the exact size.
                *expected_size == Some(0)
                    || *found_size == Some(0)
                    || ((expected_size.is_none() || expected_size == found_size)
                        && self.type_ids_compatible(*expected_element, *found_element))
            }
            (
                Simd {
                    lanes: expected_lanes,
                    element: expected_element,
                },
                Simd {
                    lanes: found_lanes,
                    element: found_element,
                },
            ) => {
                expected_lanes == found_lanes
                    && self.type_ids_compatible(*expected_element, *found_element)
            }
            (Tuple(expected_elements), Tuple(found_elements)) => {
                expected_elements.len() == found_elements.len()
                    && expected_elements
                        .iter()
                        .zip(found_elements.iter())
                        .all(|(a, b)| self.type_ids_compatible(*a, *b))
            }
            (LabeledTuple(expected_fields), LabeledTuple(found_fields)) => {
                expected_fields.len() == found_fields.len()
                    && expected_fields
                        .iter()
                        .zip(found_fields.iter())
                        .all(|((expected_name, expected_ty), (found_name, found_ty))| {
                            expected_name == found_name && self.type_ids_compatible(*expected_ty, *found_ty)
                        })
            }
            (
                Dict {
                    key: expected_key,
                    value: expected_value,
                },
                Dict {
                    key: found_key,
                    value: found_value,
                },
            ) => {
                self.type_ids_compatible(*expected_key, *found_key)
                    && self.type_ids_compatible(*expected_value, *found_value)
            }
            (
                Function {
                    params: expected_params,
                    ret: expected_ret,
                },
                Function {
                    params: found_params,
                    ret: found_ret,
                },
            ) => {
                expected_params.len() == found_params.len()
                    && expected_params
                        .iter()
                        .zip(found_params.iter())
                        .all(|(a, b)| self.type_ids_compatible(*a, *b))
                    && self.type_ids_compatible(*expected_ret, *found_ret)
            }
            (Struct { name: expected_name, .. }, Struct { name: found_name, .. }) => {
                expected_name == found_name
            }
            (Enum { name: expected_name, .. }, Enum { name: found_name, .. }) => {
                expected_name == found_name
            }
            (UnitType { name: expected_name, .. }, UnitType { name: found_name, .. }) => {
                expected_name == found_name
            }
            (Union { variants: expected_variants }, Union { variants: found_variants }) => {
                expected_variants.len() == found_variants.len()
                    && expected_variants
                        .iter()
                        .zip(found_variants.iter())
                        .all(|(a, b)| self.type_ids_compatible(*a, *b))
            }
            (Promise { inner: expected_inner }, Promise { inner: found_inner }) => {
                self.type_ids_compatible(*expected_inner, *found_inner)
            }
            (Mixin { name: expected_name, .. }, Mixin { name: found_name, .. }) => {
                expected_name == found_name
            }
            (Bitfield { name: expected_name, .. }, Bitfield { name: found_name, .. }) => {
                expected_name == found_name
            }
            (ExternClass { name: expected_name }, ExternClass { name: found_name }) => {
                expected_name == found_name
            }
            _ => false,
        }
    }

    /// Whether `ty` is a primitive scalar (`Int | Float | Bool | Char | UnitType`).
    pub(crate) fn is_primitive_scalar_type(&self, ty: TypeId) -> bool {
        matches!(
            self.module.types.get(ty),
            Some(
                HirType::Int { .. }
                    | HirType::Float { .. }
                    | HirType::Bool
                    | HirType::Char
                    | HirType::UnitType { .. }
            )
        )
    }

    /// Whether `expr` carries an erased tagged `RuntimeValue` word extracted
    /// from a runtime FFI payload accessor (`rt_enum_payload`, `rt_tuple_get`,
    /// etc.), a thin SFFI wrapper around one, or an unannotated local holding
    /// such a value.
    pub(crate) fn is_erased_runtime_value_expr(&self, expr: &HirExpr, ctx: Option<&FunctionContext>) -> bool {
        match &expr.kind {
            HirExprKind::Call { func, .. } => {
                if let HirExprKind::Global(sym) = &func.kind {
                    is_erased_runtime_value_extern(sym) || self.erased_runtime_value_fns.contains(sym)
                } else {
                    false
                }
            }
            HirExprKind::Local(idx) => ctx.is_some_and(|c| c.erased_runtime_value_locals.contains(idx)),
            HirExprKind::Cast { expr: inner, .. } => self.is_erased_runtime_value_expr(inner, ctx),
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                matches!(stmts.last(), Some(HirStmt::Expr(e)) if self.is_erased_runtime_value_expr(e, ctx))
            }
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => {
                self.is_erased_runtime_value_expr(then_branch, ctx)
                    && self.is_erased_runtime_value_expr(else_branch, ctx)
            }
            _ => false,
        }
    }

    /// Reject a primitive scalar value flowing into a class or struct slot.
    /// Without this check, the seed JIT compiles a call like `shown(5)` where
    /// `shown(e: Exact)` expects a class/struct pointer, dereferencing the raw
    /// scalar bits as an object pointer and crashing with SIGSEGV.
    pub(crate) fn reject_scalar_for_struct_slot(
        &self,
        expected: TypeId,
        value: &HirExpr,
        slot: &str,
        ctx: Option<&FunctionContext>,
    ) -> LowerResult<()> {
        let slot_ty = self.option_payload(expected).unwrap_or(expected);
        let Some(HirType::Struct { name, .. }) = self.module.types.get(slot_ty) else {
            return Ok(());
        };
        if self.suffix_guessed_return_types.contains(&value.ty) {
            return Ok(());
        }
        if self.is_erased_runtime_value_expr(value, ctx) {
            return Ok(());
        }
        if matches!(
            value.kind,
            HirExprKind::Binary { op, .. } if matches!(op, BinOp::PipeForward | BinOp::LayerConnect | BinOp::Parallel)
        ) {
            return Ok(());
        }
        if self.guessed_scalar_in_function.get()
            && !matches!(
                value.kind,
                HirExprKind::Integer(_) | HirExprKind::Float(_) | HirExprKind::Bool(_)
            )
        {
            return Ok(());
        }
        if let HirExprKind::Global(symbol) = &value.kind {
            if self.declared_function_value_types.contains_key(symbol)
                || self.imported_function_value_types.contains_key(symbol)
                || self.module.functions.iter().any(|f| f.name == *symbol)
            {
                return Ok(());
            }
        }
        let found = match self.module.types.get(value.ty) {
            Some(HirType::Int { bits, signedness }) => {
                format!(
                    "{}{bits}",
                    if matches!(signedness, Signedness::Unsigned) { "u" } else { "i" }
                )
            }
            Some(HirType::Float { bits }) => format!("f{bits}"),
            Some(HirType::Bool) => "bool".to_string(),
            Some(HirType::Char) => "char".to_string(),
            Some(HirType::UnitType { name: unit_name, .. }) => unit_name.clone(),
            _ => return Ok(()),
        };
        let kind = if self.module.type_is_value_kind(name) == Some(true) {
            "struct"
        } else {
            "class"
        };
        Err(LowerError::Unsupported(format!(
            "{LOWERING_TYPE_ERROR_TAG} {SCALAR_FOR_STRUCT_SLOT_MARKER} type mismatch: {slot} is declared as {kind} `{name}` but receives `{found}`"
        )))
    }

    /// Reject a float argument bound to an integer-typed parameter (see
    /// `is_float_into_int`). Called beside `reject_callable_for_enum_slot` at
    /// every call site whose parameter types are resolved.
    pub(crate) fn reject_float_for_int_slot(&self, expected: TypeId, value: &HirExpr, slot: &str) -> LowerResult<()> {
        self.reject_float_for_method_slot(expected, false, value, slot)
    }

    /// The same for a slot of a method row, whose type name drops the `?`: a
    /// join with a nil arm fits a parameter declared `T?`.
    pub(crate) fn reject_float_for_method_slot(
        &self,
        expected: TypeId,
        optional: bool,
        value: &HirExpr,
        slot: &str,
    ) -> LowerResult<()> {
        if !optional {
            self.reject_nil_join_for_scalar_slot(expected, value, slot)?;
        }
        self.reject_array_element_mismatch(expected, value, slot)?;
        if !is_float_into_int(expected, value.ty) || self.guessed_float_in_function.get() {
            return Ok(());
        }
        let name = numeric_type_name;
        let int = name(expected);
        Err(LowerError::Unsupported(format!(
            "{LOWERING_TYPE_ERROR_TAG} type mismatch: {slot} is declared as `{int}` but receives `{}`; convert explicitly with `as {int}` or `.to_{int}()`",
            name(value.ty)
        )))
    }

    /// Reject an unguarded optional (`T?` / `Option<T>`) flowing into a declared
    /// plain scalar slot (number, `bool`, `char`, `text`) or into an element of
    /// an array of plain scalars (`seed_optional_accepted_in_plain_scalar_slot_2026-12-23`,
    /// decision 34: `E1003 E-OPTION-UNGUARDED-ASSIGN`). Presence-guarded locals
    /// (`if o.?:`, `if o != nil:`, early-return `if o.is_none(): return`) are
    /// opened instead of rejected; `unsafe` blocks and `bool` existence tests
    /// (`o.?`) are exempt. Non-scalar plain slots keep the optional
    /// `SIMPLE_DEBUG_OPTION_SLOT=1` census logging.
    pub(crate) fn census_option_slot(
        &self,
        expected: TypeId,
        value: &HirExpr,
        slot: &str,
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        if let (HirExprKind::Array(items), Some(HirType::Array { element, .. })) =
            (&value.kind, self.module.types.get(expected))
        {
            for item in items {
                self.census_option_slot(*element, item, &format!("element of {slot}"), ctx)?;
            }
            return Ok(());
        }
        let plain = expected != TypeId::ANY && !self.is_option_type(expected);
        let same =
            !self.suffix_guessed_return_types.contains(&value.ty) && self.option_payload(value.ty) == Some(expected);
        if !plain || !(same || self.is_option_into_scalar(expected, value.ty)) {
            return Ok(());
        }
        let guarded = matches!(
            &value.kind,
            HirExprKind::Local(index)
                if ctx.presence_guarded.contains(index) || ctx.narrowed_view_payloads.contains_key(index)
        );
        if std::env::var_os("SIMPLE_DEBUG_OPTION_SLOT").is_some() {
            let state = match &value.kind {
                HirExprKind::Local(_) if guarded => "guarded",
                HirExprKind::Local(_) => "unguarded",
                _ => "expression",
            };
            eprintln!(
                "[option-slot] {}:{} {}: {slot} is `{}` {state}",
                self.body_diagnostic_file(),
                self.current_function_line.unwrap_or(0),
                self.current_function_name.as_deref().unwrap_or("<module>"),
                self.signature_type_name(expected)
            );
        }
        let plain_scalar = matches!(
            self.module.types.get(expected),
            Some(HirType::Bool | HirType::Char | HirType::Int { .. } | HirType::Float { .. } | HirType::String)
        );
        if !plain_scalar
            || guarded
            || ctx.unsafe_depth != 0
            || (expected == TypeId::BOOL && super::super::expr::control::hir_is_existence_test(value))
        {
            return Ok(());
        }
        let target_name = self.scalar_type_name(expected);
        let val_name = self
            .option_payload(value.ty)
            .map(|p| format!("{}?", self.scalar_type_name(p)))
            .unwrap_or_else(|| "any?".to_string());
        let line = self.current_function_line.unwrap_or(0);
        Err(LowerError::Unsupported(format!(
            "{} E-OPTION-UNGUARDED-ASSIGN: optional value of type `{val_name}` assigned to the non-optional type `{target_name}` ({slot}) without a presence guard; check `!= nil` / `.is_none()` first or call `.unwrap()` / `?? <default>` ({}, line {line})",
            super::super::error::LOWERING_TYPE_ERROR_TAG,
            self.body_diagnostic_file(),
        )))
    }

    /// [`Self::census_option_slot`] for the arguments of a user method.
    pub(crate) fn census_option_method_args(
        &self,
        receiver: TypeId,
        method: &str,
        args: &[HirExpr],
        positional: bool,
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        let Some(HirType::Struct { name: owner, .. }) = self.module.types.get(receiver) else {
            return Ok(());
        };
        if !positional {
            return Ok(());
        }
        let key = format!("{}.{method}", owner.rsplit('.').next().unwrap_or(owner));
        let Some(names) = self.method_param_type_names.get(&key) else {
            return Ok(());
        };
        let optional = self.method_param_optional_slots.get(&key);
        for (i, (arg, name)) in args.iter().zip(names).enumerate() {
            let slot = name.as_deref().and_then(|name| self.module.types.lookup(name));
            if let (Some(slot), Some(false)) = (slot, optional.and_then(|row| row.get(i))) {
                self.census_option_slot(slot, arg, &format!("argument {} of `{key}`", i + 1), ctx)?;
            }
        }
        Ok(())
    }

    /// A `[u8]` array bound to a slot of another numeric element type (`[i64]`,
    /// `[u32]`, ...). A `[u8]` is byte-packed, so a word-typed slot does not
    /// hold its elements: reads used to return 0 for a 255 byte on the JIT,
    /// and word writes into it are refused. The language has no array element
    /// coercion. Only the byte-packed source is rejected: a word array into a
    /// `[u8]` slot narrows like scalar `i64` -> `u8`, which is accepted today
    /// (separate owner question). An array literal is exempt: its elements take
    /// the slot's type. An optional slot (`[i64]?`) and an optional value
    /// (`[u8]?`, either spelling) are checked as their payloads, and a nested
    /// one (`[[i64]]`) by its leaf element. A parameter spelled `Option<[T]>`
    /// rows like `[T]?`; a builtin `push`/`append` element and a trait method
    /// on a field receiver (`self.store.put(b)`) are checked like any other
    /// word-array slot. An untyped `list` relay still erases the element type
    /// and is NOT covered (u8_array_into_word_array_residual_shapes_2026-11-28,
    /// residual (5)).
    /// doc: seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27,
    /// u8_array_into_word_array_unchecked_slots_2026-11-28
    pub(crate) fn reject_array_element_mismatch(&self, expected: TypeId, value: &HirExpr, slot: &str) -> LowerResult<()> {
        let result = self.reject_array_element_mismatch_unlocated(expected, value, slot);
        self.locate_in_function(result)
    }

    /// Append the defining module and the enclosing function's line to an
    /// `Unsupported` diagnostic raised without a statement span (`HirExpr`
    /// carries none), so the error names source rather than only the spec.
    pub(crate) fn locate_in_function(&self, result: LowerResult<()>) -> LowerResult<()> {
        result.map_err(|error| match (error, self.current_function_line) {
            (LowerError::Unsupported(message), Some(line)) => LowerError::Unsupported(format!(
                "{message} ({}, in function at line {line})",
                self.body_diagnostic_file()
            )),
            (other, _) => other,
        })
    }

    fn reject_array_element_mismatch_unlocated(&self, expected: TypeId, value: &HirExpr, slot: &str) -> LowerResult<()> {
        // Same type, a scalar, or a flat literal: nothing to reject. Checked
        // before any other lookup, since this runs on every typed slot. A
        // literal is looked into even when it took the slot's type, since
        // its rows may be `[u8]` values.
        let literal = matches!(value.kind, HirExprKind::Array(_));
        if expected == value.ty && !literal {
            return Ok(());
        }
        let expected = self.option_payload(expected).unwrap_or(expected);
        let (depth, leaf) = self.array_shape(expected);
        self.count_array_pair(depth, leaf, value, slot);
        if !self.is_primitive_array_value(value) {
            return Ok(());
        }
        self.reject_u8_array_into(&WordArraySlot { name: String::new(), depth, leaf }, value, slot)
    }

    /// Census for decision 20 (an array type is invariant in its element type):
    /// with `SIMPLE_DEBUG_ARRAY_PAIR` set, prints each slot that takes an array
    /// of another numeric element type. A `[u8]` value is refused already
    /// (`reject_u8_array_into`). `[f64]` into `[i64]` reads the float words, the
    /// pairs of integers read the right numbers in the seed. They become errors
    /// when the sites in src are repaired. A literal takes the slot's type.
    fn count_array_pair(&self, depth: usize, leaf: TypeId, value: &HirExpr, slot: &str) {
        if depth == 0
            || !is_numeric_type(leaf)
            || matches!(value.kind, HirExprKind::Array(_) | HirExprKind::ArrayRepeat { .. })
            || std::env::var_os("SIMPLE_DEBUG_ARRAY_PAIR").is_none()
        {
            return;
        }
        let value_ty = self.option_payload(value.ty).unwrap_or(value.ty);
        let (found_depth, found) = self.array_shape(value_ty);
        if found_depth == depth && found != leaf && found != TypeId::U8 && is_numeric_type(found) {
            eprintln!(
                "[array-pair] {} {}: {slot} is `{open}{}{close}` and receives `{open}{}{close}`",
                self.body_diagnostic_file(),
                self.current_function_name.as_deref().unwrap_or("<module>"),
                numeric_type_name(leaf),
                numeric_type_name(found),
                open = "[".repeat(depth),
                close = "]".repeat(depth),
            );
        }
    }

    /// `reject_array_element_mismatch` for a statement slot: the diagnostic
    /// names the defining module and the statement's line.
    pub(crate) fn reject_array_element_mismatch_at(
        &self,
        expected: TypeId,
        value: &HirExpr,
        slot: &str,
        line: usize,
    ) -> LowerResult<()> {
        self.reject_array_element_mismatch_unlocated(expected, value, slot).map_err(|error| match error {
            LowerError::Unsupported(message) => {
                LowerError::Unsupported(format!("{message} ({}, line {line})", self.body_diagnostic_file()))
            }
            other => other,
        })
    }

    /// Array nesting depth and leaf element type: `[[u8]]` is `(2, u8)`, a
    /// non-array is depth 0.
    fn array_shape(&self, mut ty: TypeId) -> (usize, TypeId) {
        let mut depth = 0;
        while let Some(HirType::Array { element, .. }) = self.module.types.get(ty) {
            ty = *element;
            depth += 1;
        }
        (depth, ty)
    }

    /// `value` is an array of a primitive element type (at any nesting depth),
    /// or a nested array literal holding one. An optional value (`[T]?` in
    /// either spelling) is looked at through its payload. A flat literal is
    /// not: its elements take the slot's type.
    pub(crate) fn array_argument_needs_slot_check(&self, value: &HirExpr) -> bool {
        matches!(value.kind, HirExprKind::Array(_) | HirExprKind::ArrayRepeat { .. })
            || self.is_primitive_array_value(value)
    }

    pub(crate) fn is_primitive_array_value(&self, value: &HirExpr) -> bool {
        if is_primitive_array_elem(value.ty) || value.ty == TypeId::ANY {
            return false;
        }
        let probe = self.option_payload(value.ty).unwrap_or(value.ty);
        let (depth, leaf) = self.array_shape(probe);
        match &value.kind {
            HirExprKind::Array(items) => {
                depth > 1 && items.iter().any(|item| self.is_primitive_array_value(item))
            }
            _ => depth > 0 && is_primitive_array_elem(leaf),
        }
    }

    /// The array check against a declared primitive-array shape (Decision 20:
    /// array types are invariant in their element type). Used directly for a
    /// slot known only from its AST spelling (a callee declared later in the
    /// file, a method or trait row). Untyped literals, `[T]`, `list`, and
    /// widening single elements stay allowed.
    pub(crate) fn reject_u8_array_into(&self, want: &WordArraySlot, value: &HirExpr, slot: &str) -> LowerResult<()> {
        if want.depth == 0 || !is_primitive_array_elem(want.leaf) {
            return Ok(());
        }
        let narrow = matches!(want.leaf, TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::U8 | TypeId::U16 | TypeId::U32);
        // The literal's scalar elements take the slot's type. Nested arrays
        // must also retain the declared element representation.
        let check_element = |item: &HirExpr| {
            if want.depth > 1 {
                let row = WordArraySlot { name: String::new(), depth: want.depth - 1, leaf: want.leaf };
                self.reject_u8_array_into(&row, item, slot)
            } else if is_numeric_type(want.leaf) {
                self.reject_out_of_range_literal(want.leaf, item, slot)
            } else {
                Ok(())
            }
        };
        match &value.kind {
            HirExprKind::Array(items) => {
                if narrow || want.depth > 1 {
                    for item in items {
                        check_element(item)?;
                    }
                }
                return Ok(());
            }
            HirExprKind::ArrayRepeat { value, .. } => return check_element(value),
            _ => {}
        }
        let value_ty = self.option_payload(value.ty).unwrap_or(value.ty);
        let (found_depth, found_leaf) = self.array_shape(value_ty);
        if found_depth != want.depth || found_leaf == want.leaf || !is_primitive_array_elem(found_leaf) {
            return Ok(());
        }
        // Seed-only compatibility: `hir/lower/expr/mod.rs` intentionally types
        // `text.bytes()` / `text.to_bytes()` as `[i64]` for
        // `seed_bytes_u8_boxtag_2026-07-17` (`rt_string_bytes` returns boxed ints),
        // while Simple source canonically treats `.bytes()` as `[u8]`. Keep
        // rejecting `[u8]` -> `[i64]` (packed-byte reads-an-eighth bug) and all
        // other primitive array crossings; pure-Simple typecheck enforces full
        // `[i64]` <-> `[u8]` invariance.
        if want.leaf == TypeId::U8 && found_leaf == TypeId::I64 {
            return Ok(());
        }
        let want_name = primitive_array_elem_name(want.leaf).unwrap_or("unknown");
        let found_name = primitive_array_elem_name(found_leaf).unwrap_or("unknown");
        let (open, close) = ("[".repeat(want.depth), "]".repeat(want.depth));
        Err(LowerError::Unsupported(format!(
            "{LOWERING_TYPE_ERROR_TAG} type mismatch: {slot} is declared as `{open}{want_name}{close}` but receives `{open}{found_name}{close}`; arrays do not convert element types, build a new array with `.map(\\x: x as {want_name})`"
        )))
    }

    /// The primitive-array shape of a parameter spelled `[T]` or `List<T>` with
    /// a primitive `T` (`int`/`float` included), nested (`[[T]]`) or optional
    /// (`[T]?`); `None` for every other shape (aliases, generics, `list`).
    pub(crate) fn numeric_array_param_element(&self, param: &simple_parser::ast::Parameter) -> Option<WordArraySlot> {
        use simple_parser::ast::Type;
        let mut ty = match param.ty.as_ref()? {
            Type::Optional(inner) => inner.as_ref(),
            // The `Option<[T]>` spelling parses as a Generic, not Optional.
            Type::Generic { name, args } if name == "Option" && args.len() == 1 => &args[0],
            other => other,
        };
        let mut depth = 0;
        loop {
            ty = match ty {
                Type::Array { element, .. } => element.as_ref(),
                Type::Generic { name, args } if (name == "List" || name == "list") && args.len() == 1 => &args[0],
                Type::Simple(name) if depth > 0 => {
                    let leaf = self.module.types.lookup(name).filter(|t| is_primitive_array_elem(*t))?;
                    return Some(WordArraySlot { name: param.name.clone(), depth, leaf });
                }
                _ => return None,
            };
            depth += 1;
        }
    }

    /// `numeric_array_param_element` for each parameter, or an empty row for a
    /// variadic parameter list (same keying rule as `fn_param_type_names`).
    pub(crate) fn numeric_array_param_row(&self, params: &[simple_parser::ast::Parameter]) -> Vec<Option<WordArraySlot>> {
        if params.iter().any(|p| p.variadic) {
            return Vec::new();
        }
        params.iter().map(|p| self.numeric_array_param_element(p)).collect()
    }

    /// Run `reject_u8_array_into` over call arguments against a row of
    /// declared word-array parameters. `ast_args` carries the argument names
    /// when the call is still in source order (a named argument is matched to
    /// its parameter by name); `None` when `args` is already in slot order.
    pub(crate) fn reject_u8_arrays_in_row(
        &self,
        row: &[Option<WordArraySlot>],
        ast_args: Option<&[simple_parser::ast::Argument]>,
        args: &[HirExpr],
        callee: &str,
    ) -> LowerResult<()> {
        for (i, arg) in args.iter().enumerate() {
            let named = ast_args.and_then(|a| a.get(i)).and_then(|a| a.name.as_deref());
            let (index, want) = match named {
                Some(name) => match row.iter().position(|p| p.as_ref().is_some_and(|p| p.name == name)) {
                    Some(index) => (index, row[index].as_ref()),
                    None => continue,
                },
                None => (i, row.get(i).and_then(|p| p.as_ref())),
            };
            if let Some(want) = want {
                let slot = format!("argument {} of `{callee}`", index + 1);
                self.count_array_pair(want.depth, want.leaf, arg, &slot);
                self.locate_in_function(self.reject_u8_array_into(want, arg, &slot))?;
            }
        }
        Ok(())
    }

    /// The builtin `push`/`append` element slot: the receiver is an array
    /// whose ELEMENT type is itself a word array (`[[i64]].push(b)`), and
    /// the pushed value is a `[u8]` array of that nesting. An untyped empty
    /// receiver is not checked here: its element type was just refined from
    /// the pushed value (the caller runs this after that refinement).
    pub(crate) fn reject_u8_array_push_element(
        &self,
        receiver_element: TypeId,
        value: &HirExpr,
        method: &str,
    ) -> LowerResult<()> {
        let (depth, leaf) = self.array_shape(receiver_element);
        if depth == 0 || !is_primitive_array_elem(leaf) {
            return Ok(());
        }
        let slot = format!("element type of the receiver of `{method}`");
        self.locate_in_function(self.reject_u8_array_into(&WordArraySlot { name: String::new(), depth, leaf }, value, &slot))
    }

    /// `T?` returned where a concrete scalar is declared. The seed's Option
    /// typing is authoritative here (a declared `-> T?` or `Dict.get`), and
    /// admitting it hands the caller the Option heap word. `bool` is left out:
    /// a bool return slot already decodes truthiness (`rt_value_truthy`, the
    /// `_json_bool` shape pinned in branch_coverage/types.rs), so no heap word
    /// escapes there.
    pub(crate) fn is_option_into_scalar(&self, expected: TypeId, found: TypeId) -> bool {
        let scalar = matches!(
            self.module.types.get(expected),
            Some(HirType::Char | HirType::Int { .. } | HirType::Float { .. } | HirType::String)
        );
        // A type the untyped-receiver suffix search borrowed is not the
        // program's declared type (see `suffix_guessed_return_types`).
        let guessed = self.suffix_guessed_return_types.contains(&found);
        // Any payload: an Option word reaches the scalar slot whatever `T` is
        // (`Option<f64>` into `-> i64` printed garbage when narrowed to `T`).
        scalar && !guessed && self.is_option_type(found)
    }

    /// `T?` (shared-pointer form) or an `Option<..>` enum, payload known or not.
    pub(in crate::hir::lower) fn is_option_type(&self, ty: TypeId) -> bool {
        self.module.types.optional_inner(ty).is_some()
            || matches!(self.module.types.get(ty), Some(HirType::Enum { name, .. }) if name == "Option")
    }

    /// Payload of a `T?` (shared-pointer form) or an `Option<T>` enum.
    pub(in crate::hir::lower) fn option_payload(&self, ty: TypeId) -> Option<TypeId> {
        if let Some(inner) = self.module.types.optional_inner(ty) {
            return Some(inner);
        }
        match self.module.types.get(ty) {
            Some(HirType::Enum { name, type_bindings, .. }) if name == "Option" => type_bindings.get("T").copied(),
            _ => None,
        }
    }

    pub(in crate::hir::lower) fn scalar_type_name(&self, ty: TypeId) -> String {
        match self.module.types.get(ty) {
            _ if ty == TypeId::ANY => "any".to_string(),
            Some(HirType::Bool) => "bool".to_string(),
            Some(HirType::Char) => "char".to_string(),
            Some(HirType::String) => "text".to_string(),
            Some(HirType::Float { bits }) => format!("f{bits}"),
            Some(HirType::Int { bits, signedness }) => {
                format!("{}{bits}", if matches!(signedness, crate::hir::Signedness::Unsigned) { "u" } else { "i" })
            }
            other => format!("{other:?}"),
        }
    }

    pub(crate) fn validate_declared_return_type(&self, expected: TypeId, found: TypeId) -> LowerResult<()> {
        // Before the compatibility check: `T?` shares the shared-pointer
        // representation, which `hir_types_compatible` admits as `T`.
        if self.is_option_into_scalar(expected, found) {
            let want = self.scalar_type_name(expected);
            let got = self.option_payload(found).map(|p| self.scalar_type_name(p)).unwrap_or_else(|| "any".to_string());
            let func = self.current_function_name.clone().unwrap_or_default();
            return Err(LowerError::Unsupported(format!(
                "{LOWERING_TYPE_ERROR_TAG} type mismatch: `{func}` is declared to return `{want}` but returns `{got}?`; unwrap with `?? <default>` or declare `-> {want}?`"
            )));
        }
        if self.hir_types_compatible(expected, found) {
            return Ok(());
        }
        // float -> int return: owner-approved fatal type error (2026-11-24).
        // Other primitive pairs stay the untagged `TypeMismatch` below, which
        // still falls back to the interpreter on `run`.
        if is_float_into_int(expected, found) {
            let func = self.current_function_name.clone().unwrap_or_default();
            return Err(LowerError::Unsupported(format!(
                "{LOWERING_TYPE_ERROR_TAG} type mismatch: `{func}` is declared to return `{}` but returns `{}`; convert explicitly with `as {}`",
                self.scalar_type_name(expected),
                self.scalar_type_name(found),
                self.scalar_type_name(expected)
            )));
        }
        // Aggregate on either side: the seed's aggregate typing in the
        // gradual corners (trailing `match` arm unification, cross-module
        // re-registration, ANY-field fallback copies) diverges from the
        // self-hosted reference compiler, so an aggregate mismatch cannot be
        // a hard error without rejecting valid programs (observed live:
        // 542 files the day this check landed). Downgrade to a warning; the
        // hard-error scope is primitive-vs-primitive pairs, where the seed's
        // typing IS authoritative.
        let downgrade_to_warning = match (
            self.module.types.get(expected),
            self.module.types.get(found),
        ) {
            (Some(expected_ty), Some(found_ty)) => {
                !Self::hir_type_is_plain(expected_ty) || !Self::hir_type_is_plain(found_ty)
            }
            _ => true,
        };
        if downgrade_to_warning {
            eprintln!(
                "warning: declared return type mismatch admitted (seed aggregate typing not authoritative): expected={expected:?} {:?} found={found:?} {:?}",
                self.module.types.get(expected),
                self.module.types.get(found)
            );
            return Ok(());
        }
        if std::env::var_os("SIMPLE_SEED_RETURN_TYPE_DEBUG").is_some() {
            eprintln!(
                "return-type mismatch debug: expected={expected:?} {:?} found={found:?} {:?}",
                self.module.types.get(expected),
                self.module.types.get(found)
            );
        }
        Err(LowerError::TypeMismatch { expected, found })
    }

    /// While SIMPLE_CHAR_LITERAL_LEXER is off, `'q'` is parsed as a 1-char
    /// string literal. Admit only that exact literal at `-> char` return sites
    /// instead of opening `STRING -> CHAR` in global `hir_types_compatible`.
    pub(crate) fn is_single_char_literal_for_char(&self, expected: TypeId, expr: &HirExpr) -> bool {
        expected == TypeId::CHAR
            && expr.ty == TypeId::STRING
            && matches!(&expr.kind, HirExprKind::String(s) if s.chars().count() == 1)
    }

    /// Payload of a declared `T?` (shared-pointer form) or `Option<T>` enum.
    pub(in crate::hir::lower) fn optional_declared_payload(&self, ty: TypeId) -> Option<TypeId> {
        self.option_payload(ty).or_else(|| self.option_enum_payload(ty))
    }

    fn is_none_global_name(name: &str) -> bool {
        matches!(name, "None" | "Option::None" | "Option.None" | "Option_dot_None")
    }

    fn is_some_global_name(name: &str) -> bool {
        matches!(name, "Some" | "Option::Some" | "Option.Some" | "Option_dot_Some")
    }

    fn is_synthetic_result_projection(expr: &HirExpr) -> bool {
        matches!(
            &expr.kind,
            HirExprKind::If {
                condition,
                then_branch,
                else_branch: Some(else_branch),
            } if matches!(&condition.kind, HirExprKind::BuiltinCall { name, .. } if name == "rt_enum_check_variant")
                && matches!(&then_branch.kind, HirExprKind::BuiltinCall { name, .. } if name == "rt_enum_payload")
                && matches!(else_branch.kind, HirExprKind::Nil)
        )
    }

    /// True when some value path of `expr` yields a written `nil` / `None`,
    /// ignoring `x.?` existence tests when flowing into a `bool` return slot
    /// and synthetic `Result.ok`/`Result.err` payload projections.
    pub(in crate::hir::lower) fn expr_has_nil_return_path(expr: &HirExpr, bool_slot: bool) -> bool {
        if (bool_slot && super::super::expr::control::hir_is_existence_test(expr))
            || Self::is_synthetic_result_projection(expr)
        {
            return false;
        }
        match &expr.kind {
            HirExprKind::Nil => true,
            HirExprKind::Local(_) => expr.ty == TypeId::NIL,
            HirExprKind::Global(name) => expr.ty == TypeId::NIL || Self::is_none_global_name(name),
            HirExprKind::Call { func, args }
                if args.is_empty()
                    && matches!(&func.kind, HirExprKind::Global(n) if Self::is_none_global_name(n)) =>
            {
                true
            }
            HirExprKind::LetIn { body, .. } => Self::expr_has_nil_return_path(body, bool_slot),
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => {
                Self::expr_has_nil_return_path(then_branch, bool_slot)
                    || Self::expr_has_nil_return_path(else_branch, bool_slot)
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                Self::stmts_have_nil_return_path(stmts, bool_slot)
            }
            _ => false,
        }
    }

    fn stmts_have_nil_return_path(stmts: &[HirStmt], bool_slot: bool) -> bool {
        match stmts.last() {
            Some(HirStmt::Expr(tail)) => Self::expr_has_nil_return_path(tail, bool_slot),
            Some(HirStmt::If {
                then_block,
                else_block: Some(else_block),
                ..
            }) => {
                Self::stmts_have_nil_return_path(then_block, bool_slot)
                    || Self::stmts_have_nil_return_path(else_block, bool_slot)
            }
            _ => false,
        }
    }

    fn expr_is_option_or_nil_ctor(expr: &HirExpr) -> bool {
        match &expr.kind {
            HirExprKind::Nil => true,
            HirExprKind::Local(_) => expr.ty == TypeId::NIL,
            HirExprKind::Global(name) => expr.ty == TypeId::NIL || Self::is_none_global_name(name),
            HirExprKind::Call { func, args } => match &func.kind {
                HirExprKind::Global(name) if args.is_empty() => Self::is_none_global_name(name),
                HirExprKind::Global(name) if args.len() == 1 => Self::is_some_global_name(name),
                _ => false,
            },
            HirExprKind::LetIn { body, .. } => Self::expr_is_option_or_nil_ctor(body),
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => {
                Self::expr_is_option_or_nil_ctor(then_branch)
                    || Self::expr_is_option_or_nil_ctor(else_branch)
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                Self::stmts_have_option_or_nil_ctor(stmts)
            }
            _ => false,
        }
    }

    fn stmts_have_option_or_nil_ctor(stmts: &[HirStmt]) -> bool {
        match stmts.last() {
            Some(HirStmt::Expr(tail)) => Self::expr_is_option_or_nil_ctor(tail),
            Some(HirStmt::If {
                then_block,
                else_block: Some(else_block),
                ..
            }) => {
                Self::stmts_have_option_or_nil_ctor(then_block)
                    || Self::stmts_have_option_or_nil_ctor(else_block)
            }
            _ => false,
        }
    }

    pub(in crate::hir::lower) fn is_float_or_optional_float(&self, expected: TypeId) -> bool {
        matches!(expected, TypeId::F32 | TypeId::F64)
            || matches!(self.optional_declared_payload(expected), Some(TypeId::F32 | TypeId::F64))
    }

    fn stmts_tail_has_type(stmts: &[HirStmt], target: TypeId) -> bool {
        match stmts.last() {
            Some(HirStmt::Expr(e)) => e.ty == target,
            Some(HirStmt::If {
                then_block,
                else_block: Some(else_block),
                ..
            }) => Self::stmts_tail_has_type(then_block, target) || Self::stmts_tail_has_type(else_block, target),
            _ => false,
        }
    }

    fn updated_coerced_float_ty(
        &self,
        current_ty: TypeId,
        expected: TypeId,
        has_inner_float: bool,
        has_expected_opt: bool,
    ) -> TypeId {
        if matches!(expected, TypeId::F32 | TypeId::F64) {
            return if has_inner_float { expected } else { current_ty };
        }
        let Some(inner_float @ (TypeId::F32 | TypeId::F64)) = self.optional_declared_payload(expected) else {
            return current_ty;
        };
        if has_expected_opt {
            return expected;
        }
        if let Some(opt_inner) = self.optional_declared_payload(current_ty) {
            if is_numeric_type(opt_inner) && opt_inner != inner_float {
                return expected;
            }
        }
        if is_numeric_type(current_ty) && has_inner_float {
            return inner_float;
        }
        if current_ty == TypeId::NIL && has_inner_float {
            return expected;
        }
        current_ty
    }

    /// Convert an integer or mismatched-width float return expression to a
    /// declared `f32`/`f64` (or `f32?`/`f64?`) return type, recursing through
    /// `LetIn`, `If`, `Block`, and `UnsafeBlock` (including trailing `HirStmt::If`).
    pub(in crate::hir::lower) fn coerce_return_float_value(
        &self,
        expr: HirExpr,
        expected: TypeId,
        ctx: &FunctionContext,
    ) -> HirExpr {
        if !self.is_float_or_optional_float(expected) {
            return expr;
        }
        let raw_float_target = matches!(expected, TypeId::F32 | TypeId::F64).then_some(expected);
        let inner_float = raw_float_target
            .or_else(|| self.optional_declared_payload(expected))
            .unwrap_or(expected);
        let opt_expected = raw_float_target.is_none().then_some(expected);
        let HirExpr { kind, mut ty } = expr;
        match kind {
            HirExprKind::Cast { expr: inner, target }
                if raw_float_target == Some(target)
                    && matches!(
                        inner.kind,
                        HirExprKind::Block(_)
                            | HirExprKind::UnsafeBlock { .. }
                            | HirExprKind::If { .. }
                            | HirExprKind::LetIn { .. }
                    ) =>
            {
                let coerced = self.coerce_return_float_value(*inner, expected, ctx);
                if coerced.ty == target {
                    coerced
                } else {
                    HirExpr {
                        kind: HirExprKind::Cast {
                            expr: Box::new(coerced),
                            target,
                        },
                        ty: target,
                    }
                }
            }
            HirExprKind::LetIn { local_idx, value, body } => {
                let body = Box::new(self.coerce_return_float_value(*body, expected, ctx));
                ty = self.updated_coerced_float_ty(
                    ty,
                    expected,
                    body.ty == inner_float,
                    opt_expected == Some(body.ty),
                );
                HirExpr {
                    kind: HirExprKind::LetIn { local_idx, value, body },
                    ty,
                }
            }
            HirExprKind::If {
                condition,
                then_branch,
                else_branch: Some(else_branch),
            } => {
                let then_branch = Box::new(self.coerce_return_float_value(*then_branch, expected, ctx));
                let else_branch = Box::new(self.coerce_return_float_value(*else_branch, expected, ctx));
                ty = self.updated_coerced_float_ty(
                    ty,
                    expected,
                    then_branch.ty == inner_float || else_branch.ty == inner_float,
                    opt_expected.is_some_and(|opt| then_branch.ty == opt || else_branch.ty == opt),
                );
                HirExpr {
                    kind: HirExprKind::If {
                        condition,
                        then_branch,
                        else_branch: Some(else_branch),
                    },
                    ty,
                }
            }
            HirExprKind::Block(mut stmts) => {
                self.coerce_return_float_tail(&mut stmts, expected, ctx);
                ty = self.updated_coerced_float_ty(
                    ty,
                    expected,
                    Self::stmts_tail_has_type(&stmts, inner_float),
                    opt_expected.is_some_and(|opt| Self::stmts_tail_has_type(&stmts, opt)),
                );
                HirExpr {
                    kind: HirExprKind::Block(stmts),
                    ty,
                }
            }
            HirExprKind::UnsafeBlock {
                mut statements,
                capabilities,
            } => {
                self.coerce_return_float_tail(&mut statements, expected, ctx);
                ty = self.updated_coerced_float_ty(
                    ty,
                    expected,
                    Self::stmts_tail_has_type(&statements, inner_float),
                    opt_expected.is_some_and(|opt| Self::stmts_tail_has_type(&statements, opt)),
                );
                HirExpr {
                    kind: HirExprKind::UnsafeBlock {
                        statements,
                        capabilities,
                    },
                    ty,
                }
            }
            other => {
                let leaf = HirExpr { kind: other, ty };
                if self.is_erased_runtime_value_expr(&leaf, Some(ctx))
                    || self.suffix_guessed_return_types.contains(&leaf.ty)
                {
                    return leaf;
                }
                self.coerce_numeric_for_float_slot(leaf, expected)
            }
        }
    }

    fn coerce_return_float_tail(&self, body: &mut [HirStmt], expected: TypeId, ctx: &FunctionContext) {
        match body.last_mut() {
            Some(HirStmt::Expr(expr)) => {
                let value = std::mem::replace(
                    expr,
                    HirExpr {
                        kind: HirExprKind::Nil,
                        ty: TypeId::NIL,
                    },
                );
                *expr = self.coerce_return_float_value(value, expected, ctx);
            }
            Some(HirStmt::If {
                then_block,
                else_block: Some(else_block),
                ..
            }) => {
                self.coerce_return_float_tail(then_block, expected, ctx);
                self.coerce_return_float_tail(else_block, expected, ctx);
            }
            _ => {}
        }
    }

    pub(in crate::hir::lower) fn validate_bool_return_expr(&self, expr: &HirExpr, ctx: &FunctionContext) -> LowerResult<()> {
        if super::super::expr::control::hir_expr_definitely_returns(expr)
            || super::super::expr::control::hir_is_existence_test(expr)
            || Self::is_synthetic_result_projection(expr)
        {
            return Ok(());
        }
        match &expr.kind {
            HirExprKind::LetIn { body, .. } => self.validate_bool_return_expr(body, ctx),
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => {
                self.validate_bool_return_expr(then_branch, ctx)?;
                self.validate_bool_return_expr(else_branch, ctx)
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                self.validate_bool_return_stmts(stmts, ctx)
            }
            _ => {
                if is_numeric_type(expr.ty)
                    && !self.suffix_guessed_return_types.contains(&expr.ty)
                    && !self.is_erased_runtime_value_expr(expr, Some(ctx))
                {
                    let func = self.current_function_name.as_deref().unwrap_or("");
                    return Err(LowerError::Unsupported(format!(
                        "{LOWERING_TYPE_ERROR_TAG} type mismatch: `{func}` is declared to return `bool` but returns `{}`; compare explicitly (e.g. `!= 0`)",
                        self.scalar_type_name(expr.ty)
                    )));
                }
                Ok(())
            }
        }
    }

    fn validate_bool_return_stmts(&self, stmts: &[HirStmt], ctx: &FunctionContext) -> LowerResult<()> {
        match stmts.last() {
            Some(HirStmt::Expr(tail)) => self.validate_bool_return_expr(tail, ctx),
            Some(HirStmt::If {
                then_block,
                else_block: Some(else_block),
                ..
            }) => {
                self.validate_bool_return_stmts(then_block, ctx)?;
                self.validate_bool_return_stmts(else_block, ctx)
            }
            _ => Ok(()),
        }
    }

    fn validate_optional_payload_type(
        &self,
        expected: TypeId,
        expected_payload: TypeId,
        value: &HirExpr,
        wrapped_in_some: bool,
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        let found = value.ty;
        if wrapped_in_some {
            if !self.is_option_type(expected_payload) {
                let nested_option = (!self.suffix_guessed_return_types.contains(&found)
                    && self.is_option_type(found))
                    || Self::expr_is_option_or_nil_ctor(value);
                if nested_option {
                    let func = self.current_function_name.as_deref().unwrap_or("");
                    let want = self.signature_type_name(expected_payload);
                    return Err(LowerError::Unsupported(format!(
                        "{LOWERING_TYPE_ERROR_TAG} type mismatch: `{func}` is declared to return `{want}?` but wraps an optional or `nil` inside `Some(...)`"
                    )));
                }
            } else if let Some(inner_expected) = self.optional_declared_payload(expected_payload) {
                if !matches!(inner_expected, TypeId::ANY | TypeId::VOID | TypeId::NIL) {
                    return self.validate_optional_return_payload(expected_payload, inner_expected, value, ctx);
                }
            }
        }
        if matches!(found, TypeId::ANY | TypeId::VOID | TypeId::NIL)
            || self.suffix_guessed_return_types.contains(&found)
            || self.is_erased_runtime_value_expr(value, Some(ctx))
            || self.is_single_char_literal_for_char(expected_payload, value)
        {
            return Ok(());
        }
        let actual_payload = if self.is_option_type(found) {
            match self.optional_declared_payload(found) {
                Some(inner) if !matches!(inner, TypeId::ANY | TypeId::VOID | TypeId::NIL) => inner,
                _ => return Ok(()),
            }
        } else {
            found
        };
        if self.hir_types_compatible(expected_payload, actual_payload) {
            return Ok(());
        }
        if is_float_into_int(expected_payload, actual_payload) && self.guessed_float_in_function.get() {
            return Ok(());
        }
        self.reject_scalar_for_struct_slot(expected, value, "the return value", Some(ctx))?;

        let both_plain = match (
            self.module.types.get(expected_payload),
            self.module.types.get(actual_payload),
        ) {
            (Some(expected_ty), Some(found_ty)) => {
                Self::hir_type_is_plain(expected_ty) && Self::hir_type_is_plain(found_ty)
            }
            _ => false,
        };
        if both_plain {
            let func = self.current_function_name.as_deref().unwrap_or("");
            let want = self.signature_type_name(expected_payload);
            let got = if self.is_option_type(value.ty) {
                format!("{}?", self.signature_type_name(actual_payload))
            } else {
                self.signature_type_name(value.ty)
            };
            return Err(LowerError::Unsupported(format!(
                "{LOWERING_TYPE_ERROR_TAG} type mismatch: `{func}` is declared to return `{want}?` but returns `{got}`"
            )));
        }
        Ok(())
    }

    fn validate_optional_return_stmts(
        &self,
        expected: TypeId,
        expected_payload: TypeId,
        stmts: &[HirStmt],
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        match stmts.last() {
            Some(HirStmt::Expr(tail)) => {
                self.validate_optional_return_payload(expected, expected_payload, tail, ctx)
            }
            Some(HirStmt::If {
                then_block,
                else_block: Some(else_block),
                ..
            }) => {
                self.validate_optional_return_stmts(expected, expected_payload, then_block, ctx)?;
                self.validate_optional_return_stmts(expected, expected_payload, else_block, ctx)
            }
            _ => Ok(()),
        }
    }

    pub(in crate::hir::lower) fn validate_optional_return_payload(
        &self,
        expected: TypeId,
        expected_payload: TypeId,
        expr: &HirExpr,
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        if super::super::expr::control::hir_expr_definitely_returns(expr)
            || matches!(expr.kind, HirExprKind::Nil)
        {
            return Ok(());
        }
        match &expr.kind {
            HirExprKind::Global(n) if Self::is_none_global_name(n) => Ok(()),
            HirExprKind::Call { func, args }
                if args.is_empty()
                    && matches!(&func.kind, HirExprKind::Global(n) if Self::is_none_global_name(n)) =>
            {
                Ok(())
            }
            HirExprKind::Call { func, args }
                if args.len() == 1
                    && matches!(&func.kind, HirExprKind::Global(n) if Self::is_some_global_name(n)) =>
            {
                self.validate_optional_payload_type(expected, expected_payload, &args[0], true, ctx)
            }
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => {
                self.validate_optional_return_payload(expected, expected_payload, then_branch, ctx)?;
                self.validate_optional_return_payload(expected, expected_payload, else_branch, ctx)
            }
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                self.validate_optional_return_stmts(expected, expected_payload, stmts, ctx)
            }
            HirExprKind::LetIn { body, .. } => {
                self.validate_optional_return_payload(expected, expected_payload, body, ctx)
            }
            _ => self.validate_optional_payload_type(expected, expected_payload, expr, false, ctx),
        }
    }

    /// Validate a named function's explicit or implicit return expression
    /// against its declared return type (`seed_named_function_result_not_converted_or_refused_2026-12-31`).
    pub(crate) fn validate_declared_return_expr(
        &self,
        expected: TypeId,
        expr: &HirExpr,
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        if matches!(expected, TypeId::ANY | TypeId::VOID | TypeId::NIL) {
            return Ok(());
        }
        if super::super::expr::control::hir_expr_definitely_returns(expr) {
            return Ok(());
        }

        let func = self.current_function_name.as_deref().unwrap_or("");
        let allows_nil = self.is_option_type(expected)
            || matches!(
                self.module.types.get(expected),
                Some(HirType::Pointer {
                    kind: PointerKind::RawConst | PointerKind::RawMut,
                    ..
                })
            );
        if !allows_nil && Self::expr_has_nil_return_path(expr, expected == TypeId::BOOL) {
            let want = self.signature_type_name(expected);
            return Err(LowerError::Unsupported(format!(
                "{LOWERING_TYPE_ERROR_TAG} type mismatch: `{func}` is declared to return `{want}` but returns `nil`; declare `-> {want}?` or return a value"
            )));
        }

        if expected == TypeId::BOOL {
            self.validate_bool_return_expr(expr, ctx)?;
        }

        if let Some(expected_payload) = self.optional_declared_payload(expected) {
            if !matches!(expected_payload, TypeId::ANY | TypeId::VOID | TypeId::NIL) {
                self.validate_optional_return_payload(expected, expected_payload, expr, ctx)?;
            }
        }

        if self.is_single_char_literal_for_char(expected, expr) {
            return Ok(());
        }
        self.validate_declared_return_type(expected, expr.ty)
    }

    fn validate_implicit_return_type(&self, body: &[HirStmt], expected: TypeId, ctx: &FunctionContext) -> LowerResult<()> {
        match body.last() {
            Some(HirStmt::Expr(expr)) => {
                self.reject_array_element_mismatch(expected, expr, "the return value")?;
                self.reject_closure_early_return_mismatch(expected, expr, "the return value", ctx)?;
                self.validate_declared_return_expr(expected, expr, ctx)?;
                self.reject_out_of_range_return_literal(expected, expr)
            }
            Some(HirStmt::If {
                then_block,
                else_block: Some(else_block),
                ..
            }) => {
                self.validate_implicit_return_type(then_block, expected, ctx)?;
                self.validate_implicit_return_type(else_block, expected, ctx)
            }
            _ => Ok(()),
        }
    }
}

/// Returns true when a Block represents a stub body that auto-synthesis may replace.
///
/// A body is a stub when it is:
/// - Empty (zero statements), OR
/// - A single `pass` statement (`Node::Pass`), OR
/// - A single bare `pass_todo` / `pass_do_nothing` / `pass_dn` identifier expression, OR
/// - A single `pass_todo(...)` / `pass_do_nothing(...)` / `pass_dn(...)` call expression.
///
/// Any real statement (val binding, return, assignment, …) disqualifies the body
/// so that hand-written registrations are never silently overwritten.
fn is_stub_body(body: &ast::Block) -> bool {
    match body.statements.len() {
        0 => true,
        1 => {
            match &body.statements[0] {
                // `pass` keyword as a statement
                ast::Node::Pass(_) => true,
                ast::Node::Expression(expr) => match expr {
                    // pass_todo("…") / pass_do_nothing() / pass_dn() — call form
                    ast::Expr::Call { callee, .. } => {
                        if let ast::Expr::Identifier(name) = callee.as_ref() {
                            matches!(name.as_str(), "pass_todo" | "pass_do_nothing" | "pass_dn" | "todo")
                        } else {
                            false
                        }
                    }
                    // bare `pass_todo` / `pass_do_nothing` / `pass_dn` with no parens
                    ast::Expr::Identifier(name) => {
                        matches!(name.as_str(), "pass_todo" | "pass_do_nothing" | "pass_dn" | "todo")
                    }
                    _ => false,
                },
                _ => false,
            }
        }
        _ => false,
    }
}

fn type_name_hint(ty: &ast::Type) -> Option<String> {
    match ty {
        ast::Type::Simple(name) | ast::Type::DynTrait(name) => Some(name.clone()),
        ast::Type::Generic { name, .. } => Some(name.clone()),
        ast::Type::Capability { inner, .. } => type_name_hint(inner),
        _ => None,
    }
}

fn normalize_gpu_attr_backend_name(value: &str) -> Option<&'static str> {
    match value.trim().to_ascii_lowercase().as_str() {
        "" | "auto" => Some("auto"),
        "cuda" | "ptx" | "nvptx" | "cuda-ptx" => Some("cuda"),
        "opencl" | "opencl-c" | "opencl-spirv" | "cl" => Some("opencl"),
        "hip" | "hip-cpp" | "hipcc" | "rocm" => Some("hip"),
        _ => None,
    }
}

fn gpu_attr_string_value(expr: &ast::Expr) -> Option<&str> {
    match expr {
        ast::Expr::String(value) => Some(value.as_str()),
        ast::Expr::Identifier(value) => Some(value.as_str()),
        _ => None,
    }
}

/// Asm-embedding contract (doc/05_design/os/hal/asm_embedded_hal_and_dual_run.md
/// A.2): `@section("name")` and `@align(n)` carry an argument that the plain
/// name list drops. Encode them as `section=<name>` / `align=<n>` so the LLVM
/// backend can place the symbol without a new MIR field (same convention as
/// `gpu_target_<backend>` above).
pub(crate) fn append_asm_placement_attribute_metadata(attrs: &mut Vec<String>, attr: &ast::Attribute) {
    match attr.name.as_str() {
        "section" => {
            // A double-quoted literal may parse as a one-part FString.
            let name = match attr.args.as_ref().and_then(|args| args.first()) {
                Some(ast::Expr::String(s)) | Some(ast::Expr::Identifier(s)) => Some(s.clone()),
                Some(ast::Expr::FString { parts, .. }) if parts.len() == 1 => match &parts[0] {
                    ast::FStringPart::Literal(s) => Some(s.clone()),
                    _ => None,
                },
                _ => None,
            };
            if let Some(name) = name {
                if !name.is_empty() {
                    attrs.push(format!("section={name}"));
                }
            }
        }
        "align" => {
            if let Some(ast::Expr::Integer(n)) = attr.args.as_ref().and_then(|args| args.first()) {
                attrs.push(format!("align={n}"));
            }
        }
        _ => {}
    }
}

fn append_gpu_attribute_metadata(attrs: &mut Vec<String>, attr: &ast::Attribute) {
    if attr.name != "gpu" {
        return;
    }

    if !attrs.contains(&"gpu_kernel".to_string()) {
        attrs.push("gpu_kernel".to_string());
    }

    if let Some(args) = &attr.args {
        if let Some(first) = args.first().and_then(gpu_attr_string_value) {
            if let Some(normalized) = normalize_gpu_attr_backend_name(first) {
                attrs.push(format!("gpu_target_{normalized}"));
            }
        }
    }

    if let Some(named_args) = &attr.named_args {
        for (name, value) in named_args {
            if name == "target" {
                if let Some(raw) = gpu_attr_string_value(value) {
                    if let Some(normalized) = normalize_gpu_attr_backend_name(raw) {
                        attrs.push(format!("gpu_target_{normalized}"));
                    }
                }
            }
            if name == "backends" {
                if let Some(raw) = gpu_attr_string_value(value) {
                    for backend in raw.split(',') {
                        if let Some(normalized) = normalize_gpu_attr_backend_name(backend) {
                            attrs.push(format!("gpu_backend_{normalized}"));
                        }
                    }
                }
            }
        }
    }
}

/// Predicates for the AST walk below: `block_any` is true when either
/// predicate holds for any statement or sub-expression it reaches.
pub(crate) struct AstProbe<'a> {
    pub(crate) expr: &'a dyn Fn(&ast::Expr) -> bool,
    pub(crate) node: &'a dyn Fn(&ast::Node) -> bool,
}

fn is_self_identifier(expr: &ast::Expr) -> bool {
    matches!(expr, ast::Expr::Identifier(name) if name == "self")
}

const SELF_PROBE: AstProbe<'static> = AstProbe { expr: &is_self_identifier, node: &|_| false };

pub(crate) fn block_uses_self(body: &ast::Block) -> bool {
    block_any(body, &SELF_PROBE)
}

#[cfg(test)]
fn expr_uses_self(expr: &ast::Expr) -> bool {
    expr_any(expr, &SELF_PROBE)
}

fn block_any(body: &ast::Block, p: &AstProbe) -> bool {
    body.statements.iter().any(|n| node_any(n, p))
}

pub(crate) fn node_any(node: &ast::Node, p: &AstProbe) -> bool {
    if (p.node)(node) {
        return true;
    }
    match node {
        ast::Node::Let(stmt) => stmt.value.as_ref().map(|e| expr_any(e, p)).unwrap_or(false),
        ast::Node::Assignment(stmt) => expr_any(&stmt.target, p) || expr_any(&stmt.value, p),
        ast::Node::Return(stmt) => stmt.value.as_ref().map(|e| expr_any(e, p)).unwrap_or(false),
        ast::Node::If(stmt) => {
            expr_any(&stmt.condition, p)
                || block_any(&stmt.then_block, p)
                || stmt
                    .elif_branches
                    .iter()
                    .any(|(_, condition, block)| expr_any(condition, p) || block_any(block, p))
                || stmt.else_block.as_ref().map(|b| block_any(b, p)).unwrap_or(false)
        }
        ast::Node::Match(stmt) => {
            expr_any(&stmt.subject, p)
                || stmt
                    .arms
                    .iter()
                    .any(|arm| arm.guard.as_ref().map(|e| expr_any(e, p)).unwrap_or(false) || block_any(&arm.body, p))
        }
        ast::Node::For(stmt) => expr_any(&stmt.iterable, p) || block_any(&stmt.body, p),
        ast::Node::While(stmt) => expr_any(&stmt.condition, p) || block_any(&stmt.body, p),
        ast::Node::Loop(stmt) => block_any(&stmt.body, p),
        ast::Node::Expression(expr) => expr_any(expr, p),
        ast::Node::Const(stmt) => expr_any(&stmt.value, p),
        ast::Node::Static(stmt) => expr_any(&stmt.value, p),
        ast::Node::Defer(ast::DeferStmt { body, .. }) | ast::Node::ErrDefer(ast::ErrDeferStmt { body, .. }) => {
            match body {
                ast::DeferBody::Expr(expr) => expr_any(expr, p),
                ast::DeferBody::Block(block) => block_any(block, p),
            }
        }
        ast::Node::Guard(stmt) => {
            stmt.condition.as_ref().map(|e| expr_any(e, p)).unwrap_or(false) || expr_any(&stmt.result, p)
        }
        ast::Node::Assert(ast::AssertStmt { condition, .. })
        | ast::Node::Assume(ast::AssumeStmt { condition, .. })
        | ast::Node::Admit(ast::AdmitStmt { condition, .. }) => expr_any(condition, p),
        ast::Node::Calc(stmt) => stmt.steps.iter().any(|step| expr_any(&step.expr, p)),
        ast::Node::Context(stmt) => expr_any(&stmt.context, p) || block_any(&stmt.body, p),
        ast::Node::With(stmt) => expr_any(&stmt.resource, p) || block_any(&stmt.body, p),
        _ => false,
    }
}

fn args_any(args: &[ast::Argument], p: &AstProbe) -> bool {
    args.iter().any(|arg| expr_any(&arg.value, p))
}

pub(crate) fn expr_any(expr: &ast::Expr, p: &AstProbe) -> bool {
    if (p.expr)(expr) {
        return true;
    }
    match expr {
        ast::Expr::FString { parts, .. } => fstring_parts_any(parts, p),
        ast::Expr::I18nTemplate { parts, args, .. } => {
            fstring_parts_any(parts, p) || args.iter().any(|(_, expr)| expr_any(expr, p))
        }
        ast::Expr::Binary { left, right, .. } => expr_any(left, p) || expr_any(right, p),
        ast::Expr::Unary { operand, .. } => expr_any(operand, p),
        ast::Expr::Cast { expr, .. } => expr_any(expr, p),
        ast::Expr::Call { callee, args } => expr_any(callee, p) || args_any(args, p),
        ast::Expr::MethodCall { receiver, args, .. } => expr_any(receiver, p) || args_any(args, p),
        ast::Expr::FieldAccess { receiver, .. } => expr_any(receiver, p),
        ast::Expr::Index { receiver, index } => expr_any(receiver, p) || expr_any(index, p),
        ast::Expr::TupleIndex { receiver, .. } => expr_any(receiver, p),
        ast::Expr::If {
            condition,
            then_branch,
            else_branch,
            ..
        } => {
            expr_any(condition, p)
                || expr_any(then_branch, p)
                || else_branch.as_ref().map(|expr| expr_any(expr, p)).unwrap_or(false)
        }
        ast::Expr::Match { subject, arms } => {
            expr_any(subject, p)
                || arms
                    .iter()
                    .any(|arm| arm.guard.as_ref().map(|e| expr_any(e, p)).unwrap_or(false) || block_any(&arm.body, p))
        }
        ast::Expr::Tuple(exprs) | ast::Expr::Array(exprs) | ast::Expr::VecLiteral(exprs) => {
            exprs.iter().any(|e| expr_any(e, p))
        }
        ast::Expr::Dict(pairs) => pairs
            .iter()
            .any(|(key, value)| expr_any(key, p) || expr_any(value, p)),
        ast::Expr::ArrayRepeat { value, count } => expr_any(value, p) || expr_any(count, p),
        ast::Expr::GenericInst { expr, .. } => expr_any(expr, p),
        ast::Expr::StructInit { fields, spread, .. } => {
            fields.iter().any(|(_, value)| expr_any(value, p))
                || spread.as_ref().map(|expr| expr_any(expr, p)).unwrap_or(false)
        }
        ast::Expr::Yield(value) => value.as_ref().map(|expr| expr_any(expr, p)).unwrap_or(false),
        ast::Expr::Try(expr)
        | ast::Expr::ForceUnwrap(expr)
        | ast::Expr::ExistsCheck(expr)
        | ast::Expr::Await(expr)
        | ast::Expr::Spawn(expr)
        | ast::Expr::ContractOld(expr) => expr_any(expr, p),
        ast::Expr::UnwrapOrReturn { expr, default } => expr_any(expr, p) || expr_any(default, p),
        ast::Expr::DoBlock(nodes) | ast::Expr::UnsafeBlock(nodes, _) => nodes.iter().any(|n| node_any(n, p)),
        // Every remaining variant that can hold a sub-expression. A `fn`
        // method whose ONLY self use sat inside one of these (e.g. the whole
        // body `self.buckets.get(k) ?? []`) was classified static, so `self`
        // lowered as an unresolved global and the JIT stubbed the body out
        // (BrowserDomEventExecutor.listener_indices_for_target_event,
        // 2026-10-05).
        ast::Expr::Coalesce { expr, default }
        | ast::Expr::UnwrapOr { expr, default }
        | ast::Expr::CastOr { expr, default, .. } => expr_any(expr, p) || expr_any(default, p),
        ast::Expr::UnwrapElse { expr, fallback_fn } | ast::Expr::CastElse { expr, fallback_fn, .. } => {
            expr_any(expr, p) || expr_any(fallback_fn, p)
        }
        ast::Expr::CastOrReturn { expr, .. }
        | ast::Expr::OptionalChain { expr, .. }
        | ast::Expr::New { expr, .. }
        | ast::Expr::Spread(expr)
        | ast::Expr::DictSpread(expr)
        | ast::Expr::StructSpread(expr) => expr_any(expr, p),
        ast::Expr::OptionalMethodCall { receiver, args, .. } => expr_any(receiver, p) || args_any(args, p),
        ast::Expr::FunctionalUpdate { target, args, .. } => expr_any(target, p) || args_any(args, p),
        ast::Expr::Slice {
            receiver,
            start,
            end,
            step,
        } => {
            expr_any(receiver, p)
                || [start, end, step]
                    .iter()
                    .any(|part| part.as_ref().map(|expr| expr_any(expr, p)).unwrap_or(false))
        }
        ast::Expr::Range { start, end, .. } => {
            start.as_ref().map(|expr| expr_any(expr, p)).unwrap_or(false)
                || end.as_ref().map(|expr| expr_any(expr, p)).unwrap_or(false)
        }
        ast::Expr::Lambda { body, .. } => expr_any(body, p),
        ast::Expr::ListComprehension {
            expr,
            iterable,
            condition,
            ..
        } => {
            expr_any(expr, p)
                || expr_any(iterable, p)
                || condition.as_ref().map(|expr| expr_any(expr, p)).unwrap_or(false)
        }
        ast::Expr::DictComprehension {
            key,
            value,
            iterable,
            condition,
            ..
        } => {
            expr_any(key, p)
                || expr_any(value, p)
                || expr_any(iterable, p)
                || condition.as_ref().map(|expr| expr_any(expr, p)).unwrap_or(false)
        }
        ast::Expr::LabeledTuple(fields) => fields.iter().any(|field| expr_any(&field.value, p)),
        ast::Expr::Go { args, body, .. } => args.iter().any(|e| expr_any(e, p)) || expr_any(body, p),
        ast::Expr::Forall { range, predicate, .. } | ast::Expr::Exists { range, predicate, .. } => {
            expr_any(range, p) || expr_any(predicate, p)
        }
        ast::Expr::KernelLaunch {
            kernel,
            grid,
            block,
            stream,
            shared,
            args,
        } => {
            expr_any(kernel, p)
                || expr_any(grid, p)
                || expr_any(block, p)
                || stream.as_deref().is_some_and(|e| expr_any(e, p))
                || shared.as_deref().is_some_and(|e| expr_any(e, p))
                || args_any(args, p)
        }
        _ => false,
    }
}

fn fstring_parts_any(parts: &[ast::FStringPart], p: &AstProbe) -> bool {
    parts.iter().any(|part| match part {
        ast::FStringPart::Literal(_) => false,
        ast::FStringPart::Expr(expr) | ast::FStringPart::DebugExpr(expr) => expr_any(expr, p),
    })
}

#[cfg(test)]
mod implicit_receiver_tests {
    use super::expr_uses_self;
    use simple_parser::ast::Expr;

    #[test]
    fn dict_literals_retain_implicit_receiver_from_keys_and_values() {
        let self_expr = || Expr::Identifier("self".to_string());
        let literal = |value: &str| Expr::String(value.to_string());

        assert!(expr_uses_self(&Expr::Dict(vec![(self_expr(), literal("value"))])));
        assert!(expr_uses_self(&Expr::Dict(vec![(literal("key"), self_expr())])));
        assert!(!expr_uses_self(&Expr::Dict(vec![(literal("key"), literal("value"))])));
    }

    // Repro: `self.buckets.get(k) ?? []` as the whole method body.
    #[test]
    fn coalesce_retains_implicit_receiver() {
        let self_field = || Expr::FieldAccess {
            receiver: Box::new(Expr::Identifier("self".to_string())),
            field: "buckets".to_string(),
        };
        let empty = || Expr::Array(Vec::new());
        assert!(expr_uses_self(&Expr::Coalesce {
            expr: Box::new(self_field()),
            default: Box::new(empty()),
        }));
        assert!(expr_uses_self(&Expr::Coalesce {
            expr: Box::new(empty()),
            default: Box::new(self_field()),
        }));
        assert!(!expr_uses_self(&Expr::Coalesce {
            expr: Box::new(empty()),
            default: Box::new(empty()),
        }));
    }

    // Generalization: the other wrapper shapes that can carry `self`.
    #[test]
    fn wrapper_expressions_retain_implicit_receiver() {
        let self_expr = || Box::new(Expr::Identifier("self".to_string()));
        assert!(expr_uses_self(&Expr::UnwrapOr {
            expr: self_expr(),
            default: Box::new(Expr::Nil),
        }));
        assert!(expr_uses_self(&Expr::OptionalChain {
            expr: self_expr(),
            field: "x".to_string(),
        }));
        assert!(expr_uses_self(&Expr::OptionalMethodCall {
            receiver: self_expr(),
            method: "m".to_string(),
            args: Vec::new(),
        }));
        assert!(expr_uses_self(&Expr::Slice {
            receiver: self_expr(),
            start: None,
            end: None,
            step: None,
        }));
        assert!(expr_uses_self(&Expr::Spread(self_expr())));
        assert!(!expr_uses_self(&Expr::Spread(Box::new(Expr::Nil))));
    }
}

fn driver_manifest_attr(attrs: &[ast::Attribute]) -> Option<&ast::Attribute> {
    attrs
        .iter()
        .find(|attr| attr.name == "driver" || attr.name == "native_lib")
}

/// Extract the `ops=<expr>` named argument from a driver manifest attribute.
///
/// Returns `Some(expr)` when `@driver(...)` or `@native_lib(...)` has an
/// `ops` key in its `named_args`. Returns `None` otherwise.
fn driver_ops_arg(attrs: &[ast::Attribute]) -> Option<ast::Expr> {
    let attr = driver_manifest_attr(attrs)?;
    if let Some(named) = &attr.named_args {
        for (key, val) in named {
            if key == "ops" {
                return Some(val.clone());
            }
        }
    }
    None
}

/// Build the synthesized registration body for a manifest attribute with `ops=X`.
///
/// The generated body is semantically equivalent to the hand-written pattern:
///
/// ```spl
/// val m = DriverManifest.for_driver(<name>, <version>, <class>, <vendor>, <device_ids>)
/// val ops = <ops_expr>
/// return register_static_driver(m, ops)
/// ```
///
/// `fn_name` is used verbatim as the manifest name (the function name, not stripped).
/// Future work: add a `name=` named arg to `@driver(...)` so callers can supply an
/// explicit manifest name instead of having it derived from the registration function.
///
/// The manifest args are lifted directly from the `@driver(...)` attribute's
/// `named_args` list, falling back to positional `args` in declaration order:
///   positional[0] = class, [1] = vendor, [2] = device_ids, [3] = version
/// For `@native_lib(...)`, the manifest uses:
///   DriverManifest.for_native_lib(<name>, <version>)
/// The same order is used by the existing Rust-seed text scanner in `compile.rs`.
fn synthesize_driver_registration_body(
    fn_name: &str,
    attrs: &[ast::Attribute],
    ops_expr: ast::Expr,
    span: ast::Span,
) -> ast::Block {
    // Helper: build a zero-span Argument (positional).
    let pos_arg = |value: ast::Expr| ast::Argument {
        name: None,
        value,
        span,
        label: None,
    };

    // Helper: look up a named arg value from the attribute, then fall back to
    // the positional args list at `fallback_idx`.
    let find_arg = |attr: &ast::Attribute, key: &str, fallback_idx: usize| -> Option<ast::Expr> {
        if let Some(named) = &attr.named_args {
            for (k, v) in named {
                if k == key {
                    return Some(v.clone());
                }
            }
        }
        attr.args.as_ref()?.get(fallback_idx).cloned()
    };

    // Locate the @driver/@native_lib attribute (guaranteed present — caller already checked).
    let manifest_attr = driver_manifest_attr(attrs).unwrap();

    // --- Recover manifest args ---
    // version: @driver positional[3], @native_lib positional[1], or named `version`
    let version_fallback_idx = if manifest_attr.name == "native_lib" { 1 } else { 3 };
    let version_expr = find_arg(manifest_attr, "version", version_fallback_idx)
        .unwrap_or_else(|| ast::Expr::String("0.1".to_string()));

    // --- Build: val m = DriverManifest.for_driver/for_native_lib(...) ---
    let manifest_call = if manifest_attr.name == "native_lib" {
        ast::Expr::MethodCall {
            receiver: Box::new(ast::Expr::Identifier("DriverManifest".to_string())),
            method: "for_native_lib".to_string(),
            args: vec![pos_arg(ast::Expr::String(fn_name.to_string())), pos_arg(version_expr)],
            generic_args: vec![],
        }
    } else {
        // class: positional[0] or named `class`/`dclass`
        let class_expr = find_arg(manifest_attr, "class", 0)
            .or_else(|| find_arg(manifest_attr, "dclass", 0))
            .unwrap_or(ast::Expr::Integer(0));

        // vendor: positional[1] or named `vendor`
        let vendor_expr = find_arg(manifest_attr, "vendor", 1).unwrap_or(ast::Expr::Integer(0));

        // device_ids: positional[2] or named `device`/`devices`
        let device_expr = find_arg(manifest_attr, "device", 2)
            .or_else(|| find_arg(manifest_attr, "devices", 2))
            .unwrap_or_else(|| ast::Expr::Array(vec![]));

        ast::Expr::MethodCall {
            receiver: Box::new(ast::Expr::Identifier("DriverManifest".to_string())),
            method: "for_driver".to_string(),
            args: vec![
                pos_arg(ast::Expr::String(fn_name.to_string())),
                pos_arg(version_expr),
                pos_arg(class_expr),
                pos_arg(vendor_expr),
                pos_arg(device_expr),
            ],
            generic_args: vec![],
        }
    };
    let let_m = ast::Node::Let(ast::LetStmt {
        span,
        pattern: ast::Pattern::Identifier("m".to_string()),
        ty: None,
        value: Some(manifest_call),
        mutability: ast::Mutability::Immutable,
        storage_class: ast::StorageClass::Auto,
        is_ghost: false,
        is_suspend: false,
    });

    // --- Build: val ops = <ops_expr> ---
    let let_ops = ast::Node::Let(ast::LetStmt {
        span,
        pattern: ast::Pattern::Identifier("ops".to_string()),
        ty: None,
        value: Some(ops_expr),
        mutability: ast::Mutability::Immutable,
        storage_class: ast::StorageClass::Auto,
        is_ghost: false,
        is_suspend: false,
    });

    // --- Build: return register_static_driver(m, ops) ---
    let register_call = ast::Expr::Call {
        callee: Box::new(ast::Expr::Identifier("register_static_driver".to_string())),
        args: vec![
            pos_arg(ast::Expr::Identifier("m".to_string())),
            pos_arg(ast::Expr::Identifier("ops".to_string())),
        ],
    };
    let return_stmt = ast::Node::Return(ast::ReturnStmt {
        span,
        value: Some(register_call),
    });

    ast::Block {
        span,
        statements: vec![let_m, let_ops, return_stmt],
    }
}

impl Lowerer {
    /// Parse concurrency mode from function attributes
    /// Returns Actor mode (default) if no attribute is found
    fn parse_concurrency_mode(attrs: &[ast::Attribute]) -> ConcurrencyMode {
        for attr in attrs {
            if attr.name == "concurrency_mode" {
                // #[concurrency_mode(lock_base)]
                if let Some(args) = &attr.args {
                    if let Some(ast::Expr::Identifier(mode)) = args.first() {
                        if let Some(cm) = ConcurrencyMode::from_attr_arg(mode) {
                            return cm;
                        }
                    }
                }
            }
        }
        ConcurrencyMode::Actor // Default
    }

    /// Detect if a function is a constructor
    /// Constructors should always check class invariants, even if private
    ///
    /// A function is considered a constructor if:
    /// - It's a method of a class/struct (owner_type is Some)
    /// - It returns an instance of the owner type
    /// - It doesn't take `self` as first parameter (static factory method)
    fn is_constructor(&self, f: &ast::FunctionDef, owner_type: Option<&str>, return_type: TypeId) -> bool {
        // Must be a method of a class/struct
        let Some(type_name) = owner_type else {
            return false;
        };

        // Must not take self (static method)
        let takes_self = f.params.first().map(|p| p.name == "self").unwrap_or(false);
        if takes_self {
            return false;
        }

        // Must return the owner type
        if let Some(owner_type_id) = self.module.types.lookup(type_name) {
            if return_type == owner_type_id {
                return true;
            }
        }

        // Also check common constructor names as a heuristic
        matches!(f.name.as_str(), "new" | "create" | "default" | "init")
            || f.name.starts_with("from_")
            || f.name.starts_with("with_")
    }

    /// Extract layout hint from #[layout(...)] attributes.
    ///
    /// Supports:
    /// - `#[layout(phase="startup")]` - layout phase annotation
    /// - `#[layout(phase="first_frame")]`
    /// - `#[layout(phase="steady")]`
    /// - `#[layout(phase="cold")]`
    /// - `#[layout(anchor="event_loop")]` - anchor annotation
    /// - `#[layout(pin)]` - pinning flag
    fn extract_layout_hint(&self, attributes: &[ast::Attribute]) -> Option<FunctionLayoutHint> {
        for attr in attributes {
            if attr.name != "layout" {
                continue;
            }

            let mut hint = FunctionLayoutHint::default();
            let mut found_layout = false;

            // Parse attribute arguments like #[layout(phase="startup", pin)]
            if let Some(args) = &attr.args {
                for arg in args {
                    match arg {
                        // Handle named arguments like phase="startup"
                        ast::Expr::Binary {
                            op: ast::BinOp::Eq,
                            left,
                            right,
                        } => {
                            if let ast::Expr::Identifier(key) = left.as_ref() {
                                if let ast::Expr::String(value) = right.as_ref() {
                                    match key.as_str() {
                                        "phase" => {
                                            if let Some(phase) = LayoutPhase::from_str(value) {
                                                hint.phase = phase;
                                                found_layout = true;
                                            }
                                        }
                                        "anchor" => {
                                            if let Some(anchor) = LayoutAnchor::from_str(value) {
                                                hint.anchor = Some(anchor);
                                                found_layout = true;
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                            }
                        }
                        // Handle flag like pin
                        ast::Expr::Identifier(name) if name == "pin" => {
                            hint.pinned = true;
                            found_layout = true;
                        }
                        _ => {}
                    }
                }
            }

            // Also support #[layout = "phase_name"] shorthand
            if let Some(ast::Expr::String(value)) = &attr.value {
                if let Some(phase) = LayoutPhase::from_str(value) {
                    hint.phase = phase;
                    found_layout = true;
                }
            }

            if found_layout {
                return Some(hint);
            }
        }
        None
    }

    /// Lower a function, optionally injecting type invariants for methods
    /// `owner_type`: If this function is a method, the name of the owning type
    pub(super) fn lower_function(
        &mut self,
        f: &ast::FunctionDef,
        owner_type: Option<&str>,
    ) -> LowerResult<HirFunction> {
        // The body saves and restores these fields on its SUCCESS path only;
        // every error return used to skip the restore because the module pass
        // aborted at the first error. The pass now continues past E1003-class
        // verdicts to collect independent type errors across functions
        // (seed_lowering_reports_only_first_type_error_2026-11-26), so an
        // error must leave the lowerer exactly as it found it or the next
        // function would lower against the failed one's context.
        let previous_class_type = self.current_class_type;
        let previous_function_name = self.current_function_name.clone();
        let previous_function_line = self.current_function_line;
        let previous_function_owner = self.current_function_owner.clone();
        // Same owner computation the body uses; the flatten struct-name
        // overlay is selected per owner, so it must be installed before the
        // overlay enter below.
        self.current_function_owner = Self::flatten_owner_of(f.attributes.iter().map(|a| a.name.as_str()));
        let previous_type_scope = self.enter_flatten_struct_scope();
        // Local indices restart per function: an untyped `var xs = []` that is
        // never pushed to must not mark the same index of the next function,
        // or a declared `var z: [u8] = []` there is retyped by its first push.
        let previous_untyped_empty_arrays = std::mem::take(&mut self.untyped_empty_array_locals);
        let previous_undeclared_i64_arrays = std::mem::take(&mut self.undeclared_i64_array_locals);
        let previous_local_fn_imports = std::mem::take(&mut self.local_fn_import_bindings);
        let previous_local_fn_globs = std::mem::take(&mut self.local_fn_glob_sources);
        let previous_local_fn_namespaces = std::mem::take(&mut self.local_fn_module_namespaces);
        let previous_local_fn_saved_global_scope = self.local_fn_saved_global_scope.take();
        let result = self.lower_function_body(f, owner_type);
        self.restore_local_fn_global_scope(result.is_ok());
        self.local_fn_saved_global_scope = previous_local_fn_saved_global_scope;
        self.untyped_empty_array_locals = previous_untyped_empty_arrays;
        self.undeclared_i64_array_locals = previous_undeclared_i64_arrays;
        self.local_fn_import_bindings = previous_local_fn_imports;
        self.local_fn_glob_sources = previous_local_fn_globs;
        self.local_fn_module_namespaces = previous_local_fn_namespaces;
        // Restore unconditionally: the body only restores on its success path,
        // and the module pass may continue with the next function after an
        // E1003-class verdict.
        self.module.types.replace_scope_aliases(previous_type_scope);
        match result {
            Ok(hir_function) => Ok(hir_function),
            Err(error) => {
                self.current_class_type = previous_class_type;
                self.current_function_name = previous_function_name;
                self.current_function_line = previous_function_line;
                self.current_function_owner = previous_function_owner;
                // `lower_function_body` enters the function lifetime scope
                // before any fallible step and exits it only on success;
                // every error path below leaves exactly that one scope open.
                self.lifetime_context.exit_scope();
                Err(error)
            }
        }
    }

    /// Body of [`Lowerer::lower_function`]; see the wrapper for why the
    /// context restores live there and not on this function's error paths.
    fn lower_function_body(
        &mut self,
        f: &ast::FunctionDef,
        owner_type: Option<&str>,
    ) -> LowerResult<HirFunction> {
        // Local IDs restart for every function. Capabilities retained from the
        // previous function would therefore alias unrelated locals that happen
        // to reuse the same numeric ID. Reuse the table allocation but begin a
        // fresh function-local aliasing domain.
        self.capability_env.clear();

        // Set current class type for Self resolution. Builtin parameterized
        // impl targets (`Result<T, E>`, `Option<T>`, `[T]`) are instantiated on
        // demand rather than registered under a bare name in `module.types`, so
        // fall back to the active `impl` target resolved in
        // `enter_impl_signature_scope`.
        let previous_class_type = self.current_class_type;
        if let Some(type_name) = owner_type {
            self.current_class_type = self.module.types.lookup(type_name).or_else(|| {
                self.active_impl_target
                    .as_ref()
                    .and_then(|(impl_name, ty)| (impl_name == type_name).then_some(*ty))
            });
        }

        // Set function name for lifetime error messages
        let func_name = if let Some(owner) = owner_type {
            format!("{}.{}", owner, f.name)
        } else {
            f.name.clone()
        };
        let previous_function_name = self.current_function_name.clone();
        let previous_function_line = self.current_function_line;
        let fn_flatten_owner = Self::flatten_owner_of(f.attributes.iter().map(|a| a.name.as_str()));
        // `current_function_owner` is set (and restored) by `lower_function`,
        // the wrapper; the body only reads it.
        let mut active_generics = self.active_impl_generic_params.clone();
        for gp in &f.generic_params {
            if !active_generics.contains(gp) {
                active_generics.push(gp.clone());
            }
        }
        let generic_bounds = Self::extract_generic_bounds(&f.where_clause);
        let previous_fn_generics = std::mem::replace(&mut self.active_fn_generic_params, active_generics.clone());
        let previous_fn_bounds = std::mem::replace(&mut self.active_fn_generic_bounds, generic_bounds.clone());
        self.current_function_name = Some(func_name.clone());
        // Attribution anchor for the `lenient_types` unresolved-name fallback:
        // `Expr::Identifier` has no span, so the enclosing function's
        // declaration line is the tightest source location available.
        self.current_function_line = Some(f.span.line);
        self.current_stmt_line = Some(f.span.line);
        let previous_guessed_float = self.guessed_float_in_function.replace(false);
        let previous_guessed_scalar = self.guessed_scalar_in_function.replace(false);
        self.lifetime_context.set_function(&func_name);

        // Enter function scope for lifetime tracking
        self.lifetime_context.enter_scope(ScopeKind::Function, Some(f.span));

        let inject = f.decorators.iter().any(|dec| {
            if let ast::Expr::Identifier(name) = &dec.name {
                name == "inject" || name == "sys_inject"
            } else {
                false
            }
        });

        // Parse concurrency mode from attributes
        let concurrency_mode = Self::parse_concurrency_mode(&f.attributes);

        // An absent annotation is not an explicit unit return. Lower the body
        // in a tagged-value context, then distinguish a value-producing body
        // from a genuine procedure after its HIR is available.
        let declared_return_type = f.return_type.as_ref().map(|ty| self.resolve_type(ty)).transpose()?;
        let return_type = declared_return_type.unwrap_or(TypeId::ANY);

        // Determine if this is a method (has self parameter)
        let has_self = f.params.first().map(|p| p.name == "self").unwrap_or(false);
        let body_uses_self = owner_type.is_some() && !has_self && block_uses_self(&f.body);
        let inject_implicit_self = owner_type.is_some() && !has_self && (!f.is_static || body_uses_self);

        // Create appropriate function context based on whether this is a method
        let mut ctx = if has_self || inject_implicit_self {
            FunctionContext::new_method(return_type, f.is_me_method)
        } else {
            FunctionContext::new(return_type)
        };
        ctx.is_gpu_kernel = f.attributes.iter().any(|attr| {
            matches!(
                attr.name.as_str(),
                "gpu" | "gpu_kernel" | "kernel" | "cuda_kernel" | "opencl_kernel"
            )
        }) || f.decorators.iter().any(|dec| {
            matches!(
                &dec.name,
                ast::Expr::Identifier(name)
                    if matches!(
                        name.as_str(),
                        "gpu" | "gpu_kernel" | "kernel" | "cuda_kernel" | "opencl_kernel"
                    )
            )
        });

        if inject_implicit_self {
            let self_ty = self.current_class_type.unwrap_or(TypeId::VOID);
            let self_mutability = if f.is_me_method {
                ast::Mutability::Mutable
            } else {
                ast::Mutability::Immutable
            };
            self.lifetime_context.register_variable(
                "self",
                ReferenceOrigin::Parameter {
                    name: "self".to_string(),
                    index: 0,
                },
            );
            ctx.add_local("self".to_string(), self_ty, self_mutability);
        }

        // Add parameters as locals and check capability compatibility with mode
        for (param_idx, param) in f.params.iter().enumerate() {
            // Register parameter with lifetime context
            let origin = ReferenceOrigin::Parameter {
                name: param.name.clone(),
                index: param_idx,
            };
            self.lifetime_context.register_variable(&param.name, origin);
            let ty = if let Some(t) = &param.ty {
                // Check if parameter has a capability that's incompatible with the mode
                if let ast::Type::Capability { capability, .. } = t {
                    use crate::hir::capability::CapabilityEnv;
                    CapabilityEnv::check_mode_compatibility(*capability, concurrency_mode, &f.name)
                        .map_err(LowerError::Capability)?;
                }
                self.resolve_type(t)?
            } else if param.name == "self" && owner_type.is_some() {
                // Special case: implicit self parameter in methods
                // The parser adds an implicit self parameter with ty: None
                // We infer it as the class type
                self.current_class_type.unwrap_or(TypeId::VOID)
            } else if self.lenient_types {
                TypeId::ANY
            } else {
                return Err(LowerError::MissingParameterType {
                    param: param.name.clone(),
                    function: f.name.clone(),
                });
            };
            // `p: &mut T` is the caller's own value, as `mut p: T` is. The
            // body reads and writes a `T`.
            let borrowed = self.borrowed_mut_inner(ty);
            let ty = borrowed.unwrap_or(ty);
            // A `= None` default is only meaningful on an Option (`T?`)
            // parameter. Rejecting it here, at the declaration, is what lets
            // call sites fill an omitted `None` default as a constant
            // (`is_constant_default`) without ever passing None to a
            // non-optional slot.
            if let (Some(ast::Expr::Identifier(d)), Some(t)) = (&param.default, &param.ty) {
                let optional = matches!(t, ast::Type::Optional(_))
                    || matches!(t, ast::Type::Generic { name, .. } if name == "Option");
                if d == "None" && !optional {
                    return Err(LowerError::Unsupported(format!(
                        "parameter `{}` of `{}` defaults to None but is not declared optional (`T?`)",
                        param.name, f.name
                    )));
                }
            }
            // The parser injects `self` before HIR lowering and records that
            // synthetic parameter as immutable, even for `me` methods.  Once
            // `has_self` is true the mutable implicit-self branch above is not
            // used, so preserve the method contract explicitly here.
            // A free (module-level) `me` function's receiver is its first
            // parameter whatever it is named (`me f(w: T)`): position decides,
            // not the name (ruling on
            // backend_interp_free_me_receiver_not_named_self_2026-12-15).
            let is_me_receiver = param_idx == 0
                && f.is_me_method
                && (param.name == "self" || (owner_type.is_none() && !f.is_static));
            let param_mutability = if is_me_receiver || borrowed.is_some() {
                ast::Mutability::Mutable
            } else {
                param.mutability
            };
            let param_index = ctx.add_local_with_inject_and_type_hint(
                param.name.clone(),
                ty,
                param.ty.as_ref().and_then(type_name_hint),
                param_mutability,
                param.inject,
            );
            ctx.locals[param_index].borrowed_mut = borrowed.is_some();
            self.record_optional_trait_payload(param.ty.as_ref(), param_index, &mut ctx);
            if param.ty.is_none() && ty == TypeId::ANY {
                let origin = format!("unannotated parameter `{}` of `{}`", param.name, f.name);
                ctx.uninferred_locals.insert(param_index, (origin, None));
            }
            if let Some(n) = param.ty.as_ref().and_then(Self::simple_type_name) {
                match self.unit_kind_of_type_name(&n) {
                    Some(kind) => {
                        ctx.local_unit_kinds.insert(param.name.clone(), kind);
                    }
                    None => {
                        ctx.local_type_names.insert(param.name.clone(), n);
                    }
                }
            }
        }
        if let Some(owner) = owner_type {
            if ctx.lookup("self").is_some() {
                ctx.local_type_names.insert("self".to_string(), owner.to_string());
            }
        }

        let params: Vec<LocalVar> = ctx.locals.clone();
        let params_len = params.len();

        // FR-DRIVER-0001: auto-synthesize the registration body when
        //   1. the function has a @driver(..., ops=X) attribute, AND
        //   2. the existing body is a stub (empty or single pass_todo/pass_dn call).
        // This lets drivers declare their registration with just:
        //   @driver(class=DriverClass.Block, vendor=0, device=[0], version="0.1", ops=my_ops)
        //   fn register_my_driver() -> Result<i32, DriverError>:
        //     pass_todo("auto-synthesized")
        // Any real body is left untouched so hand-written registrations keep working.
        let driver_synthesized: Option<ast::Block> = if is_stub_body(&f.body) {
            driver_ops_arg(&f.attributes)
                .map(|ops_expr| synthesize_driver_registration_body(&f.name, &f.attributes, ops_expr, f.span))
        } else {
            None
        };
        let effective_body: &ast::Block = driver_synthesized.as_ref().unwrap_or(&f.body);

        // An implicit tail `match` in a function with a declared non-void
        // return is value-position: exhausting its arms must fail closed, as
        // the interpreter does and as `val r = match ..` already does here.
        // doc/08_tracking/bug/seed_value_match_no_arm_yields_nil_2026-11-02.md
        let saved_value_tail_match = self.value_tail_match.take();
        if declared_return_type.map_or(false, |ty| ty != TypeId::VOID && ty != TypeId::NIL) {
            if let Some(
                tail @ (ast::Node::Match(_)
                | ast::Node::Expression(ast::Expr::Match { .. } | ast::Expr::If { .. })),
            ) = effective_body.statements.last()
            {
                self.value_tail_match = Some(tail as *const ast::Node as usize);
            }
        }
        // A plain (`"""..."""`) string statement is dropped as a docstring,
        // but as the implicit tail of a `-> text` function it IS the return
        // value (the interpreter returns it). Dropping it left the body with no
        // return and the JIT trapped (SIGILL) on the first call, e.g.
        // `cuda_font_atlas_composite_ptx()`. Bug:
        // doc/08_tracking/bug/cuda_available_reexport_ambiguity_drops_jit_2026-11-30.md
        if declared_return_type == Some(TypeId::STRING) {
            if let Some(tail @ ast::Node::Expression(ast::Expr::String(_) | ast::Expr::TypedString(_, _))) =
                effective_body.statements.last()
            {
                self.value_tail_match = Some(tail as *const ast::Node as usize);
            }
        } else if declared_return_type == Some(TypeId::CHAR) {
            if let Some(tail @ ast::Node::Expression(ast::Expr::String(s))) = effective_body.statements.last() {
                if s.chars().count() == 1 {
                    self.value_tail_match = Some(tail as *const ast::Node as usize);
                }
            }
        }
        // A bare name that is the implicit return value of a function whose
        // declared return is a narrowable payload type (struct, tuple, or a
        // non-Option enum — the same kinds `narrow_optional_local` narrows to) is a slot
        // write, not an Option use: a presence guard still narrows it and the
        // tail returns the payload. Any other return type (scalars included)
        // keeps the Option view, so `validate_declared_return_type` still
        // rejects e.g. a guarded `P?` returned through `-> i64` (E1003).
        let mut tail_value_names = std::collections::HashSet::new();
        if declared_return_type.is_some_and(|ty| {
            !self.is_optional_source_type(ty)
                && match self.module.types.get(ty) {
                    Some(HirType::Struct { .. } | HirType::Tuple(_)) => true,
                    Some(HirType::Enum { name, .. }) => name != "Option",
                    _ => false,
                }
        }) {
            super::super::stmt_lowering::collect_tail_value_names(&effective_body.statements, &mut tail_value_names);
        } else if declared_return_type.is_some_and(|ty| self.is_optional_source_type(ty)) {
            // `a.last()` at the end of a `-> T?` function: absent stays absent.
            super::super::stmt_lowering::collect_tail_accessor_values(&effective_body.statements, &mut tail_value_names);
        }
        let saved_tail_value_names = std::mem::replace(&mut self.fn_tail_value_names, tail_value_names);
        // `-> T` with `T` a generic parameter: see `reject_generic_option_return`.
        let generic_return_tails = match f.return_type.as_ref() {
            Some(ast::Type::Simple(name)) if active_generics.contains(name) => {
                let mut tails = std::collections::HashSet::new();
                super::super::stmt_lowering::collect_tail_value_exprs(&effective_body.statements, &mut tails);
                Some(tails)
            }
            _ => None,
        };
        let saved_generic_return_tails = std::mem::replace(&mut self.fn_generic_return_tails, generic_return_tails);
        self.infer_open_lambda_locals(effective_body, declared_return_type, params_len, &mut ctx);
        ctx.has_declared_value_return =
            declared_return_type.is_some_and(|ty| ty != TypeId::VOID && ty != TypeId::NIL);
        ctx.in_tail_block = true;
        let lowered_body = self.lower_block(effective_body, &mut ctx);
        ctx.in_tail_block = false;
        self.fn_generic_return_tails = saved_generic_return_tails;
        self.fn_tail_value_names = saved_tail_value_names;
        self.value_tail_match = saved_value_tail_match;
        let mut body = match lowered_body {
            Ok(body) => body,
            Err(error) => {
                // A whole-module de-JIT names only the entry file; this names
                // the function whose body failed (explicit `return` mismatches
                // and field-inference failures surface here).
                if std::env::var_os("SIMPLE_SEED_RETURN_TYPE_DEBUG").is_some() {
                    eprintln!("lowering error in function {}: {error:?}", func_name);
                }
                self.active_fn_generic_params = previous_fn_generics;
                self.active_fn_generic_bounds = previous_fn_bounds;
                return Err(error);
            }
        };
        let return_type = match declared_return_type {
            Some(ty) => ty,
            None if f.name == "main" => TypeId::VOID,
            None if body_produces_value(&body) => TypeId::ANY,
            None => TypeId::VOID,
        };
        ctx.return_type = return_type;
        self.method_return_types.insert(func_name.clone(), return_type);
        if let Some(verdict) = self.unannotated_return_fns.get_mut(&func_name) {
            *verdict = Some(return_type != TypeId::VOID && !Self::body_ends_in_unit(&body));
        }
        if declared_return_type.is_none() {
            // Keyed by the emitted symbol (`K.h` for a method); the bare name
            // only for a free, non-flatten-owned function, which is what
            // `declared_function_value_types` keys. A same-named method must
            // not replace a free function's result.
            let result = self.unannotated_body_result(&body, &ctx);
            let emitted = match owner_type {
                Some(_) => func_name.clone(),
                None => self.flatten_emitted_symbol(fn_flatten_owner.as_deref(), &f.name),
            };
            if owner_type.is_none() && fn_flatten_owner.is_none() && emitted != f.name {
                self.unannotated_fn_results.insert(f.name.clone(), result.clone());
            }
            self.unannotated_fn_results.insert(emitted, result);
        }

        // Implicit-return counterpart of the `Node::Return` bool coercion in
        // stmt_lowering: a function declared `-> bool` whose trailing
        // expression is `x.?` is in boolean context, so `.?` must lower to the
        // presence predicate rather than the `T?` value form. Otherwise the
        // value escapes through the function boundary and every `if has(..):`
        // caller branches on the non-zero nil sentinel and takes the wrong
        // branch. Most of the 42 owned `-> bool` functions returning a bare
        // `.?` use this implicit form rather than an explicit `return`.
        //
        // Rewritten structurally on the already-lowered HIR rather than by
        // re-lowering the AST: a second `lower_expr` pass over the same tail
        // re-registers whatever that subtree references, which perturbed the
        // JIT's extern set (observed as a new "unresolved external symbol
        // 'rt_index_of'" bailout demoting the whole browser-engine module to
        // the interpreter). This transform allocates nothing and touches no
        // lowering state.
        //
        // The tail is not always a single trailing `HirStmt::Expr`: a `match`
        // lowers to a chain of `HirStmt::If`, leaving the `.?` as the last
        // statement of a nested `then_block`. `coerce_exists_tail_in_place`
        // walks into those arms; see its doc comment for the measurement.
        if ctx.return_type == TypeId::BOOL {
            Lowerer::coerce_exists_tail_in_place(&mut body);
        }
        if declared_return_type.is_some() {
            if let Err(error) = self.validate_implicit_return_type(&body, return_type, &ctx) {
                // The HIR tail carries no span: point at the function instead.
                // Name the DEFINING module, not the entry file, when the
                // function reached this unit through import flattening.
                let error = match error {
                    LowerError::Unsupported(message) => LowerError::Unsupported(format!(
                        "{message} ({}, function at line {})",
                        self.body_diagnostic_file(),
                        f.span.line
                    )),
                    other => other,
                };
                // Unconditional: the error variant carries only two TypeIds, so
                // without this line a strict-JIT refusal names no function.
                eprintln!(
                    "error: declared return type mismatch in function `{}` ({}): {error:?}",
                    func_name,
                    self.body_diagnostic_file()
                );
                return Err(error);
            }
            self.coerce_return_float_tail(&mut body, return_type, &ctx);
        }

        // Detect suspension operators in function body for async/sync validation.
        // Synthesized bodies (from @driver ops= auto-synthesis) never contain
        // suspension operators, so using the original body is correct in all cases.
        let has_suspension = simple_parser::effect_inference::has_suspension_in_body(&f.body);

        // Lower contract if present, or create one for type invariants
        let mut contract = if let Some(ref ast_contract) = f.contract {
            Some(self.lower_contract(ast_contract, &mut ctx)?)
        } else {
            None
        };

        // Inject type invariants for public methods and constructors (CTR-011)
        // Constructors always check invariants (they establish the invariant)
        // Public methods check invariants (they maintain the invariant)
        // Private methods skip invariants (they're internal helpers)
        let is_ctor = self.is_constructor(f, owner_type, return_type);
        if let Some(type_name) = owner_type {
            if is_ctor || f.visibility.is_public() {
                if let Some(type_invariant) = self.module.type_invariants.get(type_name).cloned() {
                    // Add type invariants to function invariants
                    let contract = contract.get_or_insert_with(HirContract::default);
                    for clause in type_invariant.conditions {
                        contract.invariants.push(clause);
                    }
                }
            }
        }

        // CTR-012: Module boundary checking for public functions
        // Check type invariants for parameters and return values that cross module boundaries
        if f.visibility.is_public() && owner_type.is_none() {
            // Check parameter types for invariants (add as preconditions)
            for (param_idx, param) in params.iter().enumerate() {
                if let Some(type_name) = self.module.types.get_type_name(param.ty) {
                    if let Some(type_invariant) = self.module.type_invariants.get(type_name).cloned() {
                        let contract = contract.get_or_insert_with(HirContract::default);
                        for clause in &type_invariant.conditions {
                            // Substitute self (local 0) with the parameter index
                            let substituted_condition = clause.condition.substitute_local(0, param_idx);
                            contract.preconditions.push(crate::hir::types::HirContractClause {
                                condition: substituted_condition,
                                message: clause
                                    .message
                                    .clone()
                                    .or_else(|| Some(format!("Type invariant for parameter '{}'", param.name))),
                            });
                        }
                    }
                }
            }

            // Check return type for invariants (add as postconditions)
            if let Some(type_name) = self.module.types.get_type_name(return_type) {
                if let Some(type_invariant) = self.module.type_invariants.get(type_name).cloned() {
                    let contract = contract.get_or_insert_with(HirContract::default);
                    for clause in &type_invariant.conditions {
                        // Substitute self (local 0) with ContractResult
                        let substituted_condition = clause.condition.substitute_self_with_result();
                        contract.postconditions.push(crate::hir::types::HirContractClause {
                            condition: substituted_condition,
                            message: clause
                                .message
                                .clone()
                                .or_else(|| Some("Type invariant for return value".to_string())),
                        });
                    }
                }
            }
        }

        // VER-011: Handle return constraint for dependent function types
        // Convert `fn f(x: T) -> U where result.len() == x.len():` to a postcondition
        if let Some(ref constraint_expr) = f.return_constraint {
            let constraint_hir = self.lower_expr(constraint_expr, &mut ctx)?;
            let contract = contract.get_or_insert_with(HirContract::default);
            contract.postconditions.push(crate::hir::types::HirContractClause {
                condition: constraint_hir,
                message: Some("Return constraint".to_string()),
            });
        }

        // Extract attributes for AOP predicate matching.
        // Include both #[attr] attributes and @decorator decorators (that aren't effects).
        let mut attributes: Vec<String> = f.attributes.iter().map(|attr| attr.name.clone()).collect();
        for attr in &f.attributes {
            append_gpu_attribute_metadata(&mut attributes, attr);
            append_asm_placement_attribute_metadata(&mut attributes, attr);
        }
        for dec in &f.decorators {
            if let ast::Expr::Identifier(name) = &dec.name {
                if ast::Effect::from_decorator_name(name).is_none() && !attributes.contains(name) {
                    attributes.push(name.clone());
                }
            }
        }
        collect_fn_abi_attributes(f, &mut attributes);

        // Extract layout hint from #[layout(...)] attribute
        let layout_hint = self.extract_layout_hint(&f.attributes);

        // Extract effects from decorators for AOP effect() selector
        let effects: Vec<String> = f
            .decorators
            .iter()
            .filter_map(|dec| {
                // Extract identifier from decorator expression
                if let ast::Expr::Identifier(name) = &dec.name {
                    // Check if it's an effect decorator
                    if ast::Effect::from_decorator_name(name).is_some() {
                        Some(name.clone())
                    } else {
                        None
                    }
                } else {
                    None
                }
            })
            .collect();

        // Get module path (currently use module name, will be enhanced later)
        let module_path = self.module.name.clone().unwrap_or_default();

        // Exit function scope for lifetime tracking
        self.lifetime_context.exit_scope();

        // Restore previous class type
        self.current_class_type = previous_class_type;
        self.current_function_name = previous_function_name;
        self.current_function_line = previous_function_line;
        self.guessed_float_in_function.set(previous_guessed_float);
        self.guessed_scalar_in_function.set(previous_guessed_scalar);
        self.active_fn_generic_params = previous_fn_generics;
        self.active_fn_generic_bounds = previous_fn_bounds;

        // Use qualified name for methods (ClassName.method) for DI compatibility
        let name = if let Some(owner) = owner_type {
            format!("{}.{}", owner, f.name)
        } else {
            self.flatten_emitted_symbol(fn_flatten_owner.as_deref(), &f.name)
        };

        // Determine verification mode from effects
        let verification_mode = crate::hir::VerificationMode::from_effects(&f.effects);

        Ok(HirFunction {
            name,
            span: Some(f.span),
            params,
            locals: ctx.locals[params_len..].to_vec(),
            return_type,
            body,
            visibility: f.visibility,
            contract,
            is_pure: f.is_pure(),
            inject,
            concurrency_mode,
            module_path,
            attributes,
            effects,
            layout_hint,
            verification_mode,
            is_ghost: f.is_ghost(),
            is_sync: f.is_sync,
            has_suspension,
            generic_params: active_generics,
            generic_bounds,
        })
    }
}
