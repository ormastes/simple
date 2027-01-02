use std::collections::HashMap;

use simple_parser::{self as ast, Expr, Module, Node};

use crate::hir::lower::context::FunctionContext;
use crate::hir::lower::error::{LowerError, LowerResult, LOWERING_TYPE_ERROR_TAG};
use crate::hir::lower::lowerer::Lowerer;
use crate::hir::types::{
    ConcurrencyMode, HirAopAdvice, HirArchRule, HirCapabilityItem, HirCapabilityPolicy, HirDiBinding, HirDomainBlock,
    HirExpr, HirExprKind, HirFunction, HirGlobalArrayInit, HirGlobalFieldInit, HirGlobalStructInit, HirImpl,
    HirInjectGraph, HirInjectItem, HirLeanBlock, HirMockDecl, HirModule, HirSandboxItem, HirSandboxPolicy,
    HirSecurityGate, HirSecurityItem, HirSecurityPolicy, HirStmt, HirType, HirUiPolicy, HirUiPolicyItem, TypeId,
    VerificationMode,
};


/// Register `[S]` for each declared value struct `S` when a generic fn returns
/// `[T]` (erased `[ANY]`), so MIR lowering can type the result of an
/// instantiated call `[S]` (it holds the registry read-only and cannot create
/// a type). Appended after every existing id, only for modules with such a
/// function, and only for a struct no `[S]` array already exists for.
/// doc/08_tracking/bug/generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md
fn ensure_struct_array_types(module: &mut HirModule) {
    let returns_erased_array = |f: &HirFunction| {
        !f.generic_params.is_empty()
            && matches!(module.types.get(f.return_type), Some(HirType::Array { element, size: None }) if *element == TypeId::ANY)
    };
    if !module.functions.iter().any(returns_erased_array) {
        return;
    }
    let have: std::collections::HashSet<TypeId> = module
        .types
        .iter()
        .filter_map(|(_, t)| match t {
            HirType::Array { element, size: None } => Some(*element),
            _ => None,
        })
        .collect();
    let mut structs: Vec<TypeId> = module
        .types
        .iter()
        .filter(|(id, t)| {
            matches!(t, HirType::Struct { fields, is_generic_template: false, .. } if !fields.is_empty())
                && !have.contains(id)
        })
        .map(|(id, _)| id)
        .collect();
    structs.sort_by_key(|id| id.0);
    for element in structs {
        module.types.register(HirType::Array { element, size: None });
    }
}
/// Classify a `load_imported_types` failure as tolerated policy/break-glass or fatal.
///
/// Returns `Ok(false)` only when the failure is tolerated:
///
///   * A policy/plumbing condition when compiling a standalone file outside a
///     project with stdlib roots (`stdlib import ... resolves from the project
///     stdlib roots only`). The import could not be preloaded because no
///     stdlib root exists; this stays a warning.
///   * An explicit `SIMPLE_ALLOW_UNRESOLVED_IMPORTS=1` break-glass on an
///     unresolved module path (`cannot resolve import`).
///
/// Every other `load_imported_types` error (unresolved module paths inside a
/// project, syntax/IO errors in an imported module, type/declaration
/// registration failures) fails closed so lowering never proceeds with zero
/// imported types.
pub(in crate::hir::lower) fn handle_load_imported_types_error(
    segments: &[String],
    err: LowerError,
) -> LowerResult<bool> {
    let rendered = err.to_string();
    if rendered.contains("resolves from the project stdlib roots only") {
        if std::env::var_os("SIMPLE_NO_DEPRECATED_WARNINGS").is_none() {
            eprintln!("[WARN] Failed to load imported types from {:?}: {}", segments, rendered);
        }
        return Ok(false);
    }
    if rendered.contains("cannot resolve import") {
        if std::env::var("SIMPLE_ALLOW_UNRESOLVED_IMPORTS").as_deref() == Ok("1") {
            eprintln!(
                "[WARN] unresolved import {:?} tolerated via SIMPLE_ALLOW_UNRESOLVED_IMPORTS: {}",
                segments, rendered
            );
            return Ok(false);
        }
        if matches!(err, LowerError::UnresolvedImport { .. }) {
            return Err(err);
        }
        return Err(LowerError::UnresolvedImport {
            path: segments.join("."),
            reason: rendered,
        });
    }
    Err(err)
}

fn stable_module_name_hash(value: &str) -> i64 {
    let mut hash = 5381u64;
    for byte in value.as_bytes() {
        hash = hash.wrapping_mul(33).wrapping_add(u64::from(*byte));
    }
    let signed = hash as i64;
    if signed < 0 {
        0 - signed.saturating_add(1)
    } else {
        signed
    }
}

/// Build the stable, module-unique name for a dynamic module initializer.
///
/// `d5db947f611` removed this helper (and `stable_module_name_hash`) along with
/// the last caller *inside this file*, but `pipeline::native_project::compiler`
/// had begun importing it from `crate::hir` in a parallel change. Neither side
/// saw the other, so `simple-compiler` stopped compiling entirely — the import
/// survived with nothing to resolve to. Restored here rather than deleting the
/// consumer, because the consumer is the live one: it stamps initializer
/// identity for native project builds.
pub(crate) fn dynamic_module_initializer_name(module_path: &str) -> String {
    let mut sanitized = String::with_capacity(module_path.len());
    let mut has_identity_char = false;
    for ch in module_path.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            sanitized.push(ch);
            has_identity_char = true;
        } else {
            sanitized.push('_');
        }
    }
    if !has_identity_char {
        sanitized = format!("mod_{}", stable_module_name_hash(module_path));
    }
    let name = format!("__module_init_{sanitized}_dynamic");
    assert_ne!(
        name, "__module_init_dynamic",
        "dynamic module initializer must have a stable module identity"
    );
    name
}

pub(crate) fn try_const_eval(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Integer(val) => Some(*val),
        // RuntimeValue nil is the tagged sentinel 0x3. Recording it here keeps
        // scalar Optional globals in .data instead of raw-zero BSS.
        Expr::Nil => Some(3),
        // Suffixed literals (`11i64`, `0xFF_u32`): same constant, typed form.
        // Without this arm, global initializers using suffixed elements (e.g.
        // FONT_ROWS_PACKED's `...i64` table) were silently dropped → zero table.
        Expr::TypedInteger(val, _) => Some(*val),
        Expr::Binary { op, left, right } => {
            let l = try_const_eval(left)?;
            let r = try_const_eval(right)?;
            match op {
                ast::BinOp::Add => l.checked_add(r),
                ast::BinOp::Sub => l.checked_sub(r),
                ast::BinOp::Mul => l.checked_mul(r),
                ast::BinOp::Div => {
                    if r == 0 {
                        None
                    } else {
                        l.checked_div(r)
                    }
                }
                ast::BinOp::Mod => {
                    if r == 0 {
                        None
                    } else {
                        l.checked_rem(r)
                    }
                }
                ast::BinOp::BitAnd => Some(l & r),
                ast::BinOp::BitOr => Some(l | r),
                ast::BinOp::BitXor => Some(l ^ r),
                ast::BinOp::ShiftLeft => Some(l << (r as u32 & 63)),
                ast::BinOp::ShiftRight => Some(l >> (r as u32 & 63)),
                _ => None,
            }
        }
        Expr::Unary { op, operand } => {
            let v = try_const_eval(operand)?;
            match op {
                ast::UnaryOp::Neg => v.checked_neg(),
                ast::UnaryOp::BitNot => Some(!v),
                _ => None,
            }
        }
        _ => None,
    }
}

/// A module variable that the startup code sets, and the globals its
/// initializer reads.
struct DynamicGlobal {
    name: String,
    owner: Option<String>,
    reads: Vec<String>,
}

/// The globals that evaluating `expr` reads. The body of a lambda runs later,
/// and a read inside a called function or a statement block is not seen.
fn collect_global_reads(expr: &HirExpr, out: &mut Vec<String>) {
    match &expr.kind {
        HirExprKind::Global(name) => out.push(name.clone()),
        HirExprKind::Binary { left: a, right: b, .. }
        | HirExprKind::Index { receiver: a, index: b }
        | HirExprKind::ArrayRepeat { value: a, count: b } => {
            collect_global_reads(a, out);
            collect_global_reads(b, out);
        }
        HirExprKind::Unary { operand: inner, .. }
        | HirExprKind::FieldAccess { receiver: inner, .. }
        | HirExprKind::PointerNew { value: inner, .. }
        | HirExprKind::Cast { expr: inner, .. } => collect_global_reads(inner, out),
        HirExprKind::MethodCall { receiver, args, .. } => {
            collect_global_reads(receiver, out);
            args.iter().for_each(|arg| collect_global_reads(arg, out));
        }
        HirExprKind::Call { args: parts, .. }
        | HirExprKind::BuiltinCall { args: parts, .. }
        | HirExprKind::StructInit { fields: parts, .. }
        | HirExprKind::Tuple(parts)
        | HirExprKind::Array(parts)
        | HirExprKind::VecLiteral(parts) => parts.iter().for_each(|part| collect_global_reads(part, out)),
        HirExprKind::Dict(pairs) => pairs.iter().for_each(|(key, value)| {
            collect_global_reads(key, out);
            collect_global_reads(value, out);
        }),
        HirExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            collect_global_reads(condition, out);
            collect_global_reads(then_branch, out);
            if let Some(branch) = else_branch {
                collect_global_reads(branch, out);
            }
        }
        _ => {}
    }
}

/// `val a = b + 1` before `val b = f()` read `b` as 0 without a message. The
/// interpreter refuses it too. Only within one module: between modules the
/// order of the imports decides.
fn refuse_early_global_reads(initialized: &[DynamicGlobal]) -> LowerResult<()> {
    let mut first: HashMap<&str, usize> = HashMap::new();
    for (index, global) in initialized.iter().enumerate() {
        first.entry(&global.name).or_insert(index);
    }
    for (index, global) in initialized.iter().enumerate() {
        for read in &global.reads {
            let Some(&set_at) = first.get(read.as_str()) else { continue };
            if set_at >= index && initialized[set_at].owner == global.owner {
                return Err(LowerError::Unsupported(format!(
                    "{LOWERING_TYPE_ERROR_TAG} the initializer of `{name}` reads `{read}`, which gets its value later; move `{name}` below it",
                    name = global.name
                )));
            }
        }
    }
    Ok(())
}

/// Static initializer bytes for a module-global `bool` literal.
///
/// Module-global slots are baked as **raw/native** values by both backends, not
/// as tag-boxed RuntimeValues: `val x = 7` lands as `07`, and a runtime
/// `GlobalStore` of a comparison result stores the icmp's 0/1. Bools must match
/// that convention or a consumer's plain `load`+`test` reads the tag bits.
///
/// This previously emitted the tag-boxed encoding
/// (`TAG_SPECIAL 0b011 | payload<<3` => `false=19`, `true=11`). Only the
/// cranelift backend untagged it, and only when the declaration carried an
/// explicit `: bool` annotation — so an un-annotated `val x = false` (TypeId::ANY)
/// kept the tag box and read back as 19, i.e. **truthy**, silently taking the
/// wrong branch. The LLVM backend never untagged at all, so it was wrong for the
/// annotated shape too. Emitting raw 0/1 here fixes every backend at once and
/// cannot be confused with an integer initializer the way a value-sniffing untag
/// in the backend would be (`val x = 11` is indistinguishable from tagged `true`).
///
/// See doc/08_tracking/bug/cranelift_unannotated_module_bool_global_tagbox_truthy_2026-07-27.md
fn bool_global_init(val: bool) -> i64 {
    i64::from(val)
}

/// The word a module-level slot of type `ty` starts with when its initializer
/// is an integer, bool or nil constant. `None` leaves the initializer to the
/// dynamic module initializer.
///
/// An `any` slot and an optional scalar hold a tagged value: the raw word 3 of
/// `var limit: i64? = 3` read as nil, and 4 as a broken heap address
/// (seed_module_optional_constant_untagged_2026-12-23).
fn const_slot_word(types: &crate::hir::types::TypeRegistry, ty: TypeId, value: &Expr) -> Option<i64> {
    let raw = match value {
        Expr::Bool(val) => bool_global_init(*val),
        _ => try_const_eval(value)?,
    };
    let inner = match types.get(ty) {
        _ if ty == TypeId::ANY => TypeId::ANY,
        // As `slot_holds_tagged_value` (mir/lower/lowering_core.rs).
        Some(HirType::Pointer { inner, .. })
            if *inner == TypeId::ANY
                || matches!(
                    types.get(*inner),
                    Some(HirType::Bool | HirType::Int { .. } | HirType::Float { .. })
                ) =>
        {
            *inner
        }
        Some(HirType::Enum { name, variants, .. }) if name == "Option" => {
            let payload = variants.iter().find_map(|(variant, payload)| match (variant.as_str(), payload) {
                ("Some", Some(payload)) if payload.len() == 1 => Some(payload[0]),
                _ => None,
            });
            match payload {
                Some(inner)
                    if inner == TypeId::ANY
                        || matches!(
                            types.get(inner),
                            Some(HirType::Bool | HirType::Int { .. } | HirType::Float { .. })
                        ) =>
                {
                    inner
                }
                _ => return Some(raw),
            }
        }
        _ => return Some(raw),
    };
    let tagged = match value {
        Expr::Nil => return Some(raw),
        Expr::Bool(val) if matches!(inner, TypeId::ANY | TypeId::BOOL) => {
            simple_runtime::RuntimeValue::from_bool(*val).to_raw() as i64
        }
        // A float is boxed, so it is made at run time.
        _ if matches!(inner, TypeId::F32 | TypeId::F64) => return None,
        // Unsigned 64-bit values with bit 63 set do not fit in 61-bit signed
        // TAG_INT; leave them to dynamic init (`box_u64_runtime_value`).
        _ if inner == TypeId::U64 && raw < 0 => return None,
        _ => raw.checked_mul(8)?,
    };
    Some(tagged)
}

/// Const-eval a float initializer. Globals are stored as i64 RuntimeValues and
/// floats travel as f64 bits in i64 (see codegen instr/body.rs f32/f64 ABI), so
/// callers store `result.to_bits()`. Int literals are accepted (`val x: f64 = 3`).
fn try_const_float_eval(expr: &Expr) -> Option<f64> {
    match expr {
        Expr::Float(val) => Some(*val),
        Expr::TypedFloat(val, _) => Some(*val),
        Expr::Integer(val) => Some(*val as f64),
        Expr::TypedInteger(val, _) => Some(*val as f64),
        Expr::Unary {
            op: ast::UnaryOp::Neg,
            operand,
        } => Some(-try_const_float_eval(operand)?),
        Expr::Binary { op, left, right } => {
            let l = try_const_float_eval(left)?;
            let r = try_const_float_eval(right)?;
            match op {
                ast::BinOp::Add => Some(l + r),
                ast::BinOp::Sub => Some(l - r),
                ast::BinOp::Mul => Some(l * r),
                ast::BinOp::Div => Some(l / r),
                _ => None,
            }
        }
        _ => None,
    }
}

fn has_driver_manifest_attr(attrs: &[ast::Attribute]) -> bool {
    attrs
        .iter()
        .any(|attr| attr.name == "driver" || attr.name == "native_lib")
}

fn method_with_impl_driver_attrs(method: &ast::FunctionDef, impl_attrs: &[ast::Attribute]) -> ast::FunctionDef {
    if !has_driver_manifest_attr(impl_attrs) || has_driver_manifest_attr(&method.attributes) {
        return method.clone();
    }
    let mut method = method.clone();
    let mut attrs = impl_attrs.to_vec();
    attrs.extend(method.attributes);
    method.attributes = attrs;
    method
}

fn try_const_array_eval(expr: &Expr) -> Option<Vec<i64>> {
    fn element(expr: &Expr) -> Option<i64> {
        match expr {
            Expr::Bool(value) => Some(i64::from(*value)),
            _ => try_const_eval(expr),
        }
    }

    match expr {
        Expr::Array(elements) => elements.iter().map(element).collect(),
        Expr::ArrayRepeat { value, count } => {
            let value = element(value)?;
            let count = try_const_eval(count)?;
            if count < 0 {
                return None;
            }
            Some(vec![value; count as usize])
        }
        _ => None,
    }
}

fn const_string_of(expr: &Expr) -> Option<String> {
    match expr {
        Expr::String(s) => Some(s.clone()),
        Expr::FString { parts, .. } => {
            if parts.is_empty() {
                return Some(String::new());
            }
            if parts.len() == 1 {
                if let ast::FStringPart::Literal(val) = &parts[0] {
                    return Some(val.clone());
                }
            }
            None
        }
        _ => None,
    }
}

fn try_const_string_array_eval(expr: &Expr) -> Option<Vec<String>> {
    match expr {
        Expr::Array(elements) if !elements.is_empty() => elements.iter().map(const_string_of).collect(),
        _ => None,
    }
}

/// Infer `[i64]` / `[text]` for an UNANNOTATED module-level array literal.
///
/// `val TABLE = [1, 2, 3, 4]` (no `: [i64]`) otherwise registers the global as
/// ANY. An ANY-typed global array forces every indexed read through the boxed
/// dispatch path (~73 ns/read vs ~4 ns/read for the identical local array), and
/// `record_const_array_init` below derives `element_type` from that same ANY,
/// so the stored elements are consumed as raw i64 WITHOUT unboxing — silently
/// WRONG values in the JIT lane, not merely slow. Both symptoms are the same
/// defect and both are fixed by giving the global a concrete array type here.
/// This is the standard codec lookup-table shape (CRC/base64/AES S-box), so the
/// inference is deliberately general rather than per-call-site.
/// See doc/08_tracking/bug/jit_module_val_array_indexing_15x_slow_2026-08-18.md.
///
/// Only literal arrays whose elements are ALL const-evaluable are inferred, so
/// a heterogeneous or dynamic literal keeps its previous ANY behaviour.
fn infer_const_array_type(types: &mut crate::hir::types::TypeRegistry, expr: &Expr) -> Option<TypeId> {
    let element = if try_const_array_eval(expr).is_some() {
        TypeId::I64
    } else if try_const_string_array_eval(expr).is_some() {
        TypeId::STRING
    } else {
        return None;
    };
    // Reuse an existing unsized array type — `register` does not dedupe.
    if let Some((id, _)) = types
        .iter()
        .find(|(_, t)| matches!(t, HirType::Array { element: e, size: None } if *e == element))
    {
        return Some(id);
    }
    Some(types.register(HirType::Array { element, size: None }))
}

fn record_const_array_init(
    map: &mut HashMap<String, HirGlobalArrayInit>,
    name: &str,
    ty: TypeId,
    types: &crate::hir::types::TypeRegistry,
    expr: Option<&Expr>,
) {
    let element_type = match types.get(ty) {
        Some(HirType::Array { element, .. }) => *element,
        _ => ty,
    };
    if let Some(values) = expr.and_then(try_const_array_eval) {
        map.insert(
            name.to_string(),
            HirGlobalArrayInit {
                element_type,
                values,
                string_values: None,
            },
        );
    } else if let Some(strings) = expr.and_then(try_const_string_array_eval) {
        // `var slot: [text] = ["..."]` — string-literal elements need runtime
        // rt_string_new allocation; module init pushes them via string_values.
        map.insert(
            name.to_string(),
            HirGlobalArrayInit {
                element_type,
                values: Vec::new(),
                string_values: Some(strings),
            },
        );
    } else if expr.is_none() {
        // `var name: [T; N]` with no initializer — lower to a zero-filled
        // global, exactly like `= [0; N]`. Without this the global stays a
        // scalar tagged slot: reads return garbage and writes are lost or
        // fault (seed segfault on uninit module array var).
        if let Some(HirType::Array { size: Some(n), .. }) = types.get(ty) {
            map.insert(
                name.to_string(),
                HirGlobalArrayInit {
                    element_type,
                    values: vec![0; *n],
                    string_values: None,
                },
            );
        }
    }
}

fn record_struct_literal_init(
    map: &mut HashMap<String, HirGlobalStructInit>,
    name: &str,
    ty: TypeId,
    types: &crate::hir::types::TypeRegistry,
    expr: &Expr,
) {
    // Module-level `var g: S = S(field: <simple>, ...)`. Without this the
    // initializer is silently dropped and the global stays 0 in BSS — any
    // field access through it segfaults in native binaries (stage4
    // sugar_registry::rule_registry crash, 2026-06-10).
    // Struct literals reach module_pass in two AST shapes:
    //   `S { field: v }`  -> Expr::StructInit
    //   `S(field: v)`     -> Expr::Call with named Arguments (paren form)
    let (lit_name, literal_fields): (&str, Vec<(&str, &Expr)>) = match expr {
        Expr::StructInit { name, fields, spread } => {
            if spread.is_some() {
                return;
            }
            (name.as_str(), fields.iter().map(|(n, e)| (n.as_str(), e)).collect())
        }
        Expr::Call { callee, args } => {
            let Expr::Identifier(callee_name) = callee.as_ref() else {
                return;
            };
            let mut pairs = Vec::with_capacity(args.len());
            for arg in args {
                let Some(arg_name) = &arg.name else {
                    return; // positional args: not a recognizable struct literal
                };
                pairs.push((arg_name.as_str(), &arg.value));
            }
            (callee_name.as_str(), pairs)
        }
        _ => return,
    };
    // Field order/offsets come from the declared struct type so named-arg
    // reordering in the literal cannot scramble the layout.
    let Some(crate::hir::types::HirType::Struct {
        name: ty_name,
        fields: ty_fields,
        ..
    }) = types.get(ty)
    else {
        return;
    };
    if ty_name != lit_name {
        return;
    }
    let mut inits = Vec::with_capacity(ty_fields.len());
    for (field_name, _) in ty_fields {
        let Some((_, fexpr)) = literal_fields.iter().find(|(n, _)| *n == field_name.as_str()) else {
            // Missing field — zero-fill, matching compile_struct_init's default.
            inits.push(HirGlobalFieldInit::Value(0));
            continue;
        };
        let init = match fexpr {
            Expr::Integer(v) => HirGlobalFieldInit::Value(*v),
            Expr::Bool(b) => HirGlobalFieldInit::Value(if *b { 1 } else { 0 }),
            Expr::Nil => HirGlobalFieldInit::Value(3), // tagged nil
            Expr::Float(f) => HirGlobalFieldInit::Value(f.to_bits() as i64),
            Expr::String(v) => HirGlobalFieldInit::Str(v.clone()),
            Expr::Array(elems) if elems.is_empty() => HirGlobalFieldInit::EmptyArray,
            // Any non-simple field value: leave the whole struct unrecorded
            // (pre-existing zero-in-BSS limitation, now scoped + documented).
            _ => return,
        };
        inits.push(init);
    }
    map.insert(
        name.to_string(),
        HirGlobalStructInit {
            struct_name: Some(ty_name.clone()),
            fields: inits,
        },
    );
}

fn record_function_init(
    map: &mut HashMap<String, String>,
    name: &str,
    ty: TypeId,
    types: &crate::hir::types::TypeRegistry,
    expr: Option<&Expr>,
) {
    if !matches!(types.get(ty), Some(HirType::Function { .. })) {
        return;
    }
    let Some(expr) = expr else {
        return;
    };
    let func_name = match expr {
        Expr::Identifier(name) => name.clone(),
        Expr::Path(parts) => parts.join("."),
        _ => return,
    };
    map.insert(name.to_string(), func_name);
}

fn is_domain_block_kind(kind: &str) -> bool {
    matches!(
        kind,
        "schema" | "style" | "ui" | "music" | "bim" | "cad" | "city" | "rtl"
    )
}

/// One E1003-class verdict collected during the second module pass, paired
/// with the entry file at the moment it was raised: afterwards the lowerer's
/// `current_function_*` fields describe whichever function was attempted
/// last, so the attribution has to be captured at raise time.
struct CollectedTypeError {
    file: String,
    error: LowerError,
}

impl Lowerer {
    /// Todo 1128 part 2: a body-less `@extern("runtime", "sym") fn alias(...)`
    /// links `sym`, not `alias`. Record (declaring owner, link symbol) for
    /// every extern declaration so a call binds the alias of the CALLER's
    /// module (`owner_scoped_extern_alias`, todo 1138), and track `sym` as an
    /// extern function symbol carrying the alias's signature. The module-wide
    /// `extern_link_names` map (MIR's rename of whatever the HIR did not bind)
    /// keeps a name only while every declaration of it agrees on the target:
    /// two modules' same-named aliases of different symbols must never be
    /// renamed last-write-wins.
    pub(crate) fn register_extern_link_alias(&mut self, e: &ast::ExternDef, imported_from: Option<&std::path::Path>) {
        let target = super::extern_attribute_link_target(&e.attributes).unwrap_or_else(|| e.name.clone());
        let owner = Self::flatten_owner_of(e.attributes.iter().map(|a| a.name.as_str())).or_else(|| {
            // The import type pass precedes the flattened declaration pass.
            // Its untagged copy belongs to the imported file, even when the
            // UseStmt importing it survived in the entry module.
            let flattened = !self.flatten_owner_import_bindings.is_empty()
                || !self.flatten_owner_glob_sources.is_empty()
                || !self.flatten_owner_module_namespaces.is_empty();
            imported_from.filter(|_| flattened).map(|path| {
                crate::interpreter::normalize_path_key(path).to_string_lossy().into_owned()
            })
        });
        let decl = super::super::lowerer::ScopedExternDecl {
            owner,
            target: target.clone(),
            aliased: target != e.name,
            public: e.visibility.is_public(),
            params: self.module.extern_param_types[&e.name].clone(),
            ret: self.method_return_types[&e.name],
        };
        let decls = self.flatten_extern_owner_links.entry(e.name.clone()).or_default();
        match decls.iter_mut().find(|previous| {
            previous.owner == decl.owner && previous.target == decl.target && previous.public == decl.public
        }) {
            Some(previous) if imported_from.is_none() => *previous = decl,
            Some(_) => {}
            None => decls.push(decl),
        }
        let agreed = decls.iter().all(|decl| decl.target == target);
        if target == e.name {
            if !agreed {
                self.module.extern_link_names.remove(&e.name);
            }
            return;
        }
        self.has_extern_aliases = true;
        self.extern_fn_names.insert(target.clone());
        if let Some(ty) = self.method_return_types.get(&e.name).copied() {
            self.method_return_types.entry(target.clone()).or_insert(ty);
        }
        if let Some(ty) = self.globals.get(&e.name).copied() {
            self.globals.entry(target.clone()).or_insert(ty);
        }
        if let Some(params) = self.module.extern_param_types.get(&e.name).cloned() {
            self.module.extern_param_types.entry(target.clone()).or_insert(params);
        }
        if agreed {
            self.module.extern_link_names.insert(e.name.clone(), target);
        } else {
            self.module.extern_link_names.remove(&e.name);
        }
    }

    /// Wrap a C symbol in a typed Simple function so the existing function-value
    /// lowering can provide the boxed closure entry and coerce the arguments.
    pub(in crate::hir::lower) fn extern_alias_value(
        &mut self,
        declaration: super::super::lowerer::ScopedExternDecl,
    ) -> HirExpr {
        let super::super::lowerer::ScopedExternDecl { target, params, ret, .. } = declaration;
        use std::fmt::Write as _;

        let mut name = format!("__simple_extern_value${target}${}", ret.0);
        for param in &params {
            let _ = write!(name, "${}", param.0);
        }
        if let Some(&ty) = self.declared_function_value_types.get(&name) {
            return HirExpr { kind: HirExprKind::Global(name), ty };
        }
        let ty = self.module.types.register(HirType::Function { params: params.clone(), ret });
        let locals: Vec<_> = params
            .into_iter()
            .enumerate()
            .map(|(index, ty)| crate::hir::LocalVar {
                name: format!("arg{index}"),
                ty,
                type_name_hint: None,
                trait_dispatch_owner: None,
                mutability: ast::Mutability::Immutable,
                borrowed_mut: false,
                inject: false,
                is_ghost: false,
            })
            .collect();
        let args = locals
            .iter()
            .enumerate()
            .map(|(index, param)| HirExpr { kind: HirExprKind::Local(index), ty: param.ty })
            .collect();
        let call = HirExpr {
            kind: HirExprKind::Call {
                func: Box::new(HirExpr { kind: HirExprKind::Global(target), ty: ret }),
                args,
            },
            ty: ret,
        };
        let body = if ret == TypeId::VOID { HirStmt::Expr(call) } else { HirStmt::Return(Some(call)) };
        let mut function = self.dynamic_init_function(name.clone(), Vec::new(), vec![body]);
        function.params = locals;
        function.return_type = ret;
        self.declared_function_value_types.insert(name.clone(), ty);
        self.module.functions.push(function);
        HirExpr { kind: HirExprKind::Global(name), ty }
    }

    /// Function type of a module-level initializer that names a free function
    /// (`val G = f`), declared in this unit or imported; `None` otherwise.
    fn function_value_init_type(&self, value: &Expr) -> Option<TypeId> {
        let Expr::Identifier(name) = value else {
            return None;
        };
        self.declared_function_value_types
            .get(name)
            .or_else(|| self.imported_function_value_types.get(name))
            .copied()
    }

    /// Helper: Register type and function declarations from an AST node
    fn register_declarations_from_node(&mut self, item: &Node) -> LowerResult<()> {
        match item {
            Node::Struct(s) => {
                self.register_unit_shape(&s.name, Some(&s.fields), &s.methods);
                self.register_generic_identity_methods(&s.name, &s.generic_params, &s.methods);
                let struct_type_id = self.register_struct(s)?;
                // Register struct constructor in globals so it can be used as a value
                self.globals.insert(s.name.clone(), struct_type_id);
                self.local_globals.insert(s.name.clone());
                for method in &s.methods {
                    let ret_ty = self.resolve_type_opt(&method.return_type).unwrap_or(TypeId::ANY);
                    let qualified = format!("{}.{}", s.name, method.name);
                    self.globals.insert(qualified.clone(), ret_ty);
                    self.local_globals.insert(qualified);
                }
            }
            Node::Function(f) => {
                if let Some(extern_sym) = super::ast_extern_runtime_target(f) {
                    self.extern_fn_names.insert(extern_sym);
                    self.extern_fn_names.insert(f.name.clone());
                }
                self.register_unit_sig(f.name.clone(), f);
                let ret_ty = self.resolve_type_opt(&f.return_type)?;
                // Same symbol `lower_function` emits the body under, so a
                // cross-module same-named function keeps its own return type.
                let owner = Self::flatten_owner_of(f.attributes.iter().map(|a| a.name.as_str()));
                let symbol = self.flatten_emitted_symbol(owner.as_deref(), &f.name);
                if super::is_erased_runtime_value_wrapper(f) {
                    self.erased_runtime_value_fns.insert(symbol.clone());
                    if owner.is_none() {
                        self.erased_runtime_value_fns.insert(f.name.clone());
                    }
                }
                self.globals.insert(symbol.clone(), ret_ty);
                self.local_globals.insert(symbol.clone());
                if owner.is_none() && f.generic_params.is_empty() {
                    let params: Vec<TypeId> = f
                        .params
                        .iter()
                        .map(|p| self.signature_param_type(p.ty.as_ref()))
                        .collect();
                    let fn_ty = self.module.types.register(HirType::Function { params, ret: ret_ty });
                    let borrowed = Self::borrowed_param_row(&f.params, &f.generic_params);
                    if borrowed.iter().any(Option::is_some) {
                        self.fn_type_borrowed_params.insert(fn_ty, borrowed);
                    }
                    if self.declared_function_value_types.insert(f.name.clone(), fn_ty).is_some() {
                        self.overloaded_function_names.insert(f.name.clone());
                    }
                    if f.return_type.is_none() {
                        self.unannotated_fn_value_owner.insert(fn_ty, f.name.clone());
                    }
                }
                self.register_generic_identity_param(&symbol, f);
                if owner.is_none() {
                    self.register_generic_identity_param(&f.name, f);
                }
                // Track pure functions for CTR-030-032
                if f.is_pure() {
                    self.pure_functions.insert(symbol.clone());
                }
                if ret_ty != TypeId::ANY
                    && !self.is_reference_type(ret_ty)
                    && f.body
                        .statements
                        .iter()
                        .all(|statement| matches!(statement, Node::Pass(_)))
                {
                    self.proven_nonescaping_functions.insert(symbol);
                }
            }
            Node::Class(c) => {
                self.register_unit_shape(&c.name, Some(&c.fields), &c.methods);
                self.register_generic_identity_methods(&c.name, &c.generic_params, &c.methods);
                let class_type_id = self.register_class(c)?;
                // Register class constructor in globals so it can be used as a value
                self.globals.insert(c.name.clone(), class_type_id);
                self.local_globals.insert(c.name.clone());
                for method in &c.methods {
                    let ret_ty = self.resolve_type_opt(&method.return_type).unwrap_or(TypeId::ANY);
                    let qualified = format!("{}.{}", c.name, method.name);
                    self.globals.insert(qualified.clone(), ret_ty);
                    self.local_globals.insert(qualified);
                }
            }
            Node::Enum(e) => {
                self.check_not_builtin_type_name("enum", &e.name, &e.attributes)?;
                self.record_enum_payload_field_names(e);
                let variants: Vec<_> = e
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

                // Get the enum type ID
                let enum_type_id = self.module.types.lookup(&e.name).unwrap_or_else(|| {
                    eprintln!("[WARNING] Enum type not found during registration: {}", e.name);
                    TypeId::VOID
                });

                // Use update_named to update the placeholder created in Pass 0
                let updated_enum_id = self.module.types.update_named(
                    e.name.clone(),
                    HirType::Enum {
                        name: e.name.clone(),
                        variants,
                        generic_params: e.generic_params.clone(),
                        is_generic_template: e.is_generic_template,
                        type_bindings: std::collections::HashMap::new(), // Will be filled during specialization
                    },
                );
                let int_values = crate::hir::compute_enum_variant_int_values(&e.variants);
                self.module.types.set_enum_variant_int_values(updated_enum_id, int_values);

                // Register enum name in globals so that Backend.Native can be resolved
                // The enum name acts as a namespace for variant constructors
                self.globals.insert(e.name.clone(), enum_type_id);
                self.local_globals.insert(e.name.clone());
                for method in &e.methods {
                    let ret_ty = self.resolve_type_opt(&method.return_type).unwrap_or(TypeId::ANY);
                    let qualified = format!("{}.{}", e.name, method.name);
                    self.globals.insert(qualified.clone(), ret_ty);
                    self.local_globals.insert(qualified);
                }
            }
            Node::Mixin(m) => {
                self.register_mixin(m)?;
            }
            Node::Impl(impl_block) => {
                if let Some(type_name) = Self::impl_target_type_name(&impl_block.target_type) {
                    self.register_unit_shape(&type_name, None, &impl_block.methods);
                    self.register_generic_identity_methods(&type_name, &[], &impl_block.methods);
                    for method in &impl_block.methods {
                        let ret_ty = self.resolve_type_opt(&method.return_type).unwrap_or(TypeId::ANY);
                        let qualified = format!("{}.{}", type_name, method.name);
                        self.globals.insert(qualified.clone(), ret_ty);
                        self.local_globals.insert(qualified);
                    }
                }
            }
            Node::Bitfield(bf) => {
                let bitfield_type_id = self.register_bitfield(bf)?;
                self.globals.insert(bf.name.clone(), bitfield_type_id);
                self.local_globals.insert(bf.name.clone());
            }
            Node::TypeAlias(ta) => {
                if self.module.types.lookup(&ta.name).is_none() {
                    self.register_type_alias(ta)?;
                }
            }
            Node::Unit(u) => {
                self.register_record_unit_scalar(u);
            }
            Node::ClassAlias(ca) => {
                self.check_not_builtin_type_name("type", &ca.name, &[])?;
                if ca.name == ca.target {
                    return Err(LowerError::Unsupported(format!("cyclic type alias `{}`", ca.name)));
                }
                // Register class/struct/enum alias mapping
                self.register_type_alias_mapping(ca.name.clone(), ca.target.clone());
                let alias_ty = ca
                    .target_type
                    .clone()
                    .unwrap_or_else(|| ast::Type::Simple(ca.target.clone()));
                if let Ok(base_type) = self.resolve_type(&alias_ty) {
                    if base_type != TypeId::ANY {
                        self.module.types.register_alias(ca.name.clone(), base_type);
                    }
                }

                // Check for @deprecated decorator
                for decorator in &ca.decorators {
                    if let ast::Expr::Identifier(name) = &decorator.name {
                        if name == "deprecated" {
                            // Extract message from decorator args if present
                            let msg = decorator.args.as_ref().and_then(|args| {
                                args.first().and_then(|arg| {
                                    if let ast::Expr::String(s) = &arg.value {
                                        Some(s.clone())
                                    } else {
                                        None
                                    }
                                })
                            });
                            self.mark_deprecated(ca.name.clone(), msg);
                        }
                    }
                }
            }
            Node::FunctionAlias(fa) => {
                if fa.name == fa.target {
                    return Err(LowerError::Unsupported(format!("cyclic function alias `{}`", fa.name)));
                }
                // Register function alias mapping
                self.register_function_alias(fa.name.clone(), fa.target.clone());

                // Check for @deprecated decorator
                for decorator in &fa.decorators {
                    if let ast::Expr::Identifier(name) = &decorator.name {
                        if name == "deprecated" {
                            // Extract message from decorator args if present
                            let msg = decorator.args.as_ref().and_then(|args| {
                                args.first().and_then(|arg| {
                                    if let ast::Expr::String(s) = &arg.value {
                                        Some(s.clone())
                                    } else {
                                        None
                                    }
                                })
                            });
                            self.mark_deprecated(fa.name.clone(), msg);
                        }
                    }
                }
            }
            Node::Trait(t) => {
                // Register trait with vtable slot information for static polymorphism
                self.register_trait(t)?;
            }
            Node::Actor(a) => {
                // Register actor as a class type (actors are classes with message-passing semantics)
                let class_def = ast::ClassDef {
                    span: a.span,
                    name: a.name.clone(),
                    generic_params: vec![],
                    where_clause: vec![],
                    fields: a.fields.clone(),
                    methods: a.methods.clone(),
                    parent: None,
                    visibility: a.visibility,
                    effects: vec![],
                    attributes: vec![],
                    doc_comment: None,
                    is_generic_template: false,
                    specialization_of: None,
                    type_bindings: std::collections::HashMap::new(),
                    is_value_type: false,
                    invariant: None,
                    macro_invocations: vec![],
                    mixins: vec![],
                };
                let actor_type_id = self.register_class(&class_def)?;
                self.globals.insert(a.name.clone(), actor_type_id);
                self.local_globals.insert(a.name.clone());
                for method in &a.methods {
                    let ret_ty = self.resolve_type_opt(&method.return_type).unwrap_or(TypeId::ANY);
                    let qualified = format!("{}.{}", a.name, method.name);
                    self.globals.insert(qualified.clone(), ret_ty);
                    self.local_globals.insert(qualified);
                }
            }
            Node::Extern(e) => {
                // Register extern function in globals so it can be called
                let ret_ty = self.resolve_type_opt(&e.return_type)?;
                self.globals.insert(e.name.clone(), ret_ty);
                let owner = Self::flatten_owner_of(e.attributes.iter().map(|a| a.name.as_str()));
                let has_owner = owner.is_some();
                self.flatten_extern_owner_returns
                    .entry(e.name.clone())
                    .or_default()
                    .push((owner.clone(), ret_ty));
                // Calls consult the callable return-type table before falling
                // back to the ABI-sized value type. Preserve the declaration's
                // semantic return type just as imported externs do.
                self.method_return_types.insert(e.name.clone(), ret_ty);
                self.local_globals.insert(e.name.clone());
                // Track as extern function for codegen (BSS slot initialization)
                self.extern_fn_names.insert(e.name.clone());
                // Record the declared parameter types so MIR call lowering can
                // coerce arguments into the extern's slots (raw scalar -> Any
                // boxing). Without this the coercion pass sees an empty
                // signature and raw literals cross the extern boundary
                // untagged. See `HirModule::extern_param_types`.
                let param_types = e
                    .params
                    .iter()
                    .map(|p| self.resolve_type_opt(&p.ty))
                    .collect::<Result<Vec<_>, _>>()?;
                self.flatten_extern_owner_params
                    .entry(e.name.clone())
                    .or_default()
                    .push((owner, param_types.clone(), ret_ty));
                // Preserve the extern's function value type (`fn(params) -> ret`)
                // so `val f = some_extern; f(x)` types `f` as a function instead
                // of falling back to `self.globals` (which stores `ret_ty`).
                let fn_params: Vec<TypeId> = e
                    .params
                    .iter()
                    .map(|p| self.signature_param_type(p.ty.as_ref()))
                    .collect();
                let fn_ty = self.module.types.register(HirType::Function {
                    params: fn_params,
                    ret: ret_ty,
                });
                if !has_owner {
                    self.declared_function_value_types.insert(e.name.clone(), fn_ty);
                } else {
                    self.declared_function_value_types
                        .entry(e.name.clone())
                        .or_insert(fn_ty);
                }
                self.module
                    .record_extern_system_abi(&e.name, &e.attributes, &param_types, ret_ty);
                self.module.extern_param_types.insert(e.name.clone(), param_types);
                self.register_extern_link_alias(e, None);
            }
            Node::ExternClass(ec) => {
                // Register extern class type
                // For now, just register the class name as a named type
                let type_id = self.module.types.register_named(
                    ec.name.clone(),
                    crate::hir::types::HirType::ExternClass { name: ec.name.clone() },
                );
                // Also register it as a global so it can be used in type expressions
                self.globals.insert(ec.name.clone(), type_id);
            }
            Node::Static(s) => {
                crate::impl_duplicate_check::check_declared_integer_literal(s.ty.as_ref(), &s.value)
                    .map_err(LowerError::Unsupported)?;
                // Design A.5: a placed data item is a raw byte image, not a
                // Simple global — it never enters the tagged-global tables.
                if let Some(item) = self.raw_data_item_from(
                    &s.name,
                    &s.attributes,
                    s.ty.as_ref(),
                    &s.value,
                    matches!(s.mutability, ast::Mutability::Immutable),
                )? {
                    self.module.raw_data_items.push(item);
                    return Ok(());
                }
                // Register global/static variable (the explicit `static`
                // keyword -- NOT `val`/`var` at module scope, which parses
                // as Node::Let and is handled separately below with the
                // identical inference fix; see that arm's comment for the
                // bug this closes).
                // Resolve the type if provided, otherwise infer a concrete
                // type from the initializer when possible (mirrors the
                // Node::Const arm below, which already does this -- see its
                // comment citing bug stage4_imported_const_compare).
                // Otherwise still ANY for dynamic typing.
                let ty = if let Some(ref t) = s.ty {
                    self.resolve_type(t).unwrap_or(TypeId::ANY)
                } else if matches!(&s.value, Expr::Bool(_)) {
                    TypeId::BOOL
                } else if try_const_eval(&s.value).is_some() {
                    TypeId::I64
                } else if matches!(&s.value, Expr::String(_) | Expr::FString { .. }) {
                    TypeId::STRING
                } else if let Expr::Call { callee, .. } = &s.value {
                    // Match `Node::Let` below and `import_loader.rs`: inherit
                    // the callee's declared return type when registered so the
                    // declaring module and importers agree on the global's
                    // representation (raw vs tagged).
                    if let Expr::Identifier(fn_name) = callee.as_ref() {
                        self.globals.get(fn_name.as_str()).copied().unwrap_or(TypeId::ANY)
                    } else {
                        TypeId::ANY
                    }
                } else if let Some(inferred) = self.infer_module_global_array_type(&s.value) {
                    inferred
                } else {
                    TypeId::ANY
                };
                self.globals.insert(s.name.clone(), ty);
                self.local_globals.insert(s.name.clone());
                self.module_value_globals.insert(s.name.clone());
                if matches!(s.mutability, ast::Mutability::Immutable) {
                    self.immutable_globals.insert(s.name.clone());
                } else {
                    self.immutable_globals.remove(&s.name);
                }
                // Extract compile-time constant value from initializer.
                // Float-typed globals first: `val x: f64 = 3` must store f64
                // bits, not raw int 3 (globals are i64 slots; float loads
                // reinterpret the bits). Untyped float globals (ty=ANY) are
                // still zero-initialized — bug cranelift_f32_trig Residual.
                if matches!(ty, TypeId::F64 | TypeId::F32) {
                    if let Some(fval) = try_const_float_eval(&s.value) {
                        // GlobalLoad reads the slot with the cranelift type of the
                        // global: f64 loads 8 bytes, f32 loads the low 4 — store
                        // matching raw bits.
                        let bits = if ty == TypeId::F32 {
                            (fval as f32).to_bits() as i64
                        } else {
                            fval.to_bits() as i64
                        };
                        self.global_init_values.insert(s.name.clone(), bits);
                    }
                } else if let Some(val) = const_slot_word(&self.module.types, ty, &s.value) {
                    self.global_init_values.insert(s.name.clone(), val);
                } else if let Expr::String(val) = &s.value {
                    self.global_init_strings.insert(s.name.clone(), val.clone());
                } else if let Expr::FString { parts, .. } = &s.value {
                    if parts.is_empty() {
                        self.global_init_strings.insert(s.name.clone(), String::new());
                    } else if parts.len() == 1 {
                        if let ast::FStringPart::Literal(val) = &parts[0] {
                            self.global_init_strings.insert(s.name.clone(), val.clone());
                        }
                    }
                }
                record_const_array_init(
                    &mut self.global_init_arrays,
                    &s.name,
                    ty,
                    &self.module.types,
                    Some(&s.value),
                );
                record_function_init(
                    &mut self.global_init_functions,
                    &s.name,
                    ty,
                    &self.module.types,
                    Some(&s.value),
                );
                record_struct_literal_init(&mut self.global_init_structs, &s.name, ty, &self.module.types, &s.value);
            }
            Node::Const(c) => {
                crate::impl_duplicate_check::check_declared_integer_literal(c.ty.as_ref(), &c.value)
                    .map_err(LowerError::Unsupported)?;
                // Design A.5 placed data item (see the Node::Static arm).
                if let Some(item) = self.raw_data_item_from(&c.name, &c.attributes, c.ty.as_ref(), &c.value, true)? {
                    self.module.raw_data_items.push(item);
                    return Ok(());
                }
                // Register constant
                let ty = if let Some(ref t) = c.ty {
                    self.resolve_type(t).unwrap_or(TypeId::ANY)
                } else if matches!(&c.value, Expr::Bool(_)) {
                    TypeId::BOOL
                } else if try_const_eval(&c.value).is_some() {
                    // Unannotated integer literal const → infer i64 so comparisons
                    // against it don't fall into the ANY boxing path (bug: stage4_imported_const_compare)
                    TypeId::I64
                } else if matches!(&c.value, Expr::String(_) | Expr::FString { .. }) {
                    TypeId::STRING
                } else if let Some(inferred) = infer_const_array_type(&mut self.module.types, &c.value) {
                    inferred
                } else {
                    TypeId::ANY
                };
                self.globals.insert(c.name.clone(), ty);
                self.local_globals.insert(c.name.clone());
                self.module_value_globals.insert(c.name.clone());
                self.immutable_globals.insert(c.name.clone());
                // Extract compile-time constant value from initializer.
                // Float-typed consts store f64 bits (see Static branch above).
                if matches!(ty, TypeId::F64 | TypeId::F32) {
                    if let Some(fval) = try_const_float_eval(&c.value) {
                        let bits = if ty == TypeId::F32 {
                            (fval as f32).to_bits() as i64
                        } else {
                            fval.to_bits() as i64
                        };
                        self.global_init_values.insert(c.name.clone(), bits);
                    }
                } else if let Some(val) = const_slot_word(&self.module.types, ty, &c.value) {
                    self.global_init_values.insert(c.name.clone(), val);
                } else if let Expr::String(val) = &c.value {
                    self.global_init_strings.insert(c.name.clone(), val.clone());
                } else if let Expr::FString { parts, .. } = &c.value {
                    if parts.is_empty() {
                        self.global_init_strings.insert(c.name.clone(), String::new());
                    } else if parts.len() == 1 {
                        if let ast::FStringPart::Literal(val) = &parts[0] {
                            self.global_init_strings.insert(c.name.clone(), val.clone());
                        }
                    }
                }
                record_const_array_init(
                    &mut self.global_init_arrays,
                    &c.name,
                    ty,
                    &self.module.types,
                    Some(&c.value),
                );
                record_function_init(
                    &mut self.global_init_functions,
                    &c.name,
                    ty,
                    &self.module.types,
                    Some(&c.value),
                );
                record_struct_literal_init(&mut self.global_init_structs, &c.name, ty, &self.module.types, &c.value);
            }
            Node::Let(l) => {
                if let Some(message) = crate::impl_duplicate_check::let_integer_literal_range_mismatch(l) {
                    return Err(LowerError::Unsupported(message));
                }
                // Register module-level variable (var at module scope = global)
                // Extract name from pattern, handling Pattern::Typed wrapper
                let name = extract_pattern_name(&l.pattern);
                if let Some(n) = name {
                    // Resolve type: check l.ty first, then Pattern::Typed wrapper,
                    // then infer a concrete type from the initializer when
                    // possible (mirrors the Node::Const arm above, which
                    // already does this -- see its comment citing bug
                    // stage4_imported_const_compare). This is `val`/`var` at
                    // MODULE scope specifically -- `val X = 100` parses as
                    // Node::Let regardless of scope, and only this module-level
                    // registration path (not the rarer explicit Node::Static
                    // `static` keyword, which already mirrors Node::Const)
                    // decides its global TypeId. An unannotated module-level
                    // val/var left typed ANY skips the boxing rt_value_to_string
                    // performs for concrete-typed arguments (needs_boxing checks
                    // arg.ty against the concrete int types, `mir/lower/
                    // lowering_expr_builtin.rs`), so the raw i64 value flows
                    // unboxed into print()/format and gets misread through the
                    // runtime's tagged-RuntimeValue dispatch -- see
                    // doc/08_tracking/bug/jit_run_file_pipeline_gaps_2026-07-30.md
                    // section 9 (the read-side half of gaps 8/9/10's unified
                    // defect; the write-side half, gap 8's function-call
                    // initializers never storing their result, is untouched
                    // here). The parser stores type annotations in
                    // Pattern::Typed (l.ty is None) when parsing
                    // `var name: Type = value`.
                    let ty = if let Some(ref t) = l.ty {
                        self.resolve_type(t).unwrap_or(TypeId::ANY)
                    } else if let Some(ref t) = extract_pattern_type(&l.pattern) {
                        self.resolve_type(t).unwrap_or(TypeId::ANY)
                    } else if matches!(&l.value, Some(Expr::Bool(_))) {
                        // Match raw 0/1 global initialization and later typed
                        // stores; ANY would box assignments but not reads.
                        TypeId::BOOL
                    } else if l.value.as_ref().and_then(try_const_eval).is_some() {
                        TypeId::I64
                    } else if matches!(&l.value, Some(Expr::String(_)) | Some(Expr::FString { .. })) {
                        TypeId::STRING
                    } else if let Some(Expr::Call { callee, .. }) = &l.value {
                        // `val TABLE = make_table()`: inherit the callee's
                        // declared return type instead of ANY. An ANY-typed
                        // module val forces every read through the boxed
                        // dispatch path, and its indexed elements were being
                        // consumed as raw i64 WITHOUT unboxing — silently
                        // wrong values in the JIT lane (measured: CRC-32 KAT
                        // failing with tagged garbage; see doc/08_tracking/bug/
                        // jit_module_val_array_indexing_15x_slow_2026-08-18.md).
                        // Declaration-order dependency: the callee must be
                        // declared before the val for its ret_ty to be
                        // registered — same bounded contract as the dynamic
                        // init ordering comment below.
                        if let Expr::Identifier(fn_name) = callee.as_ref() {
                            self.globals.get(fn_name.as_str()).copied().unwrap_or(TypeId::ANY)
                        } else {
                            TypeId::ANY
                        }
                    } else if let Some(fn_ty) = l.value.as_ref().and_then(|v| self.function_value_init_type(v)) {
                        // `val G = f`: G holds a function VALUE. Typed ANY, a
                        // call `G(x)` lowered as a direct call to a function
                        // named `G` (a data symbol) and the initializer was
                        // never recorded in `global_init_functions`.
                        fn_ty
                    } else if let Some(inferred) = l
                        .value
                        .as_ref()
                        .and_then(|v| self.infer_module_global_array_type(v))
                    {
                        inferred
                    } else {
                        TypeId::ANY
                    };
                    self.globals.insert(n.clone(), ty);
                    self.local_globals.insert(n.clone());
                    self.module_value_globals.insert(n.clone());
                    if matches!(l.mutability, ast::Mutability::Immutable) {
                        self.immutable_globals.insert(n.clone());
                    } else {
                        self.immutable_globals.remove(&n);
                    }
                    // Extract compile-time constant value from initializer.
                    // Float-typed globals first (see Static branch): store raw
                    // f64/f32 bits matching GlobalLoad's typed load.
                    if matches!(ty, TypeId::F64 | TypeId::F32) {
                        if let Some(fval) = l.value.as_ref().and_then(try_const_float_eval) {
                            let bits = if ty == TypeId::F32 {
                                (fval as f32).to_bits() as i64
                            } else {
                                fval.to_bits() as i64
                            };
                            self.global_init_values.insert(n.clone(), bits);
                        }
                    } else if let Some(val) = l
                        .value
                        .as_ref()
                        .and_then(|value| const_slot_word(&self.module.types, ty, value))
                    {
                        self.global_init_values.insert(n.clone(), val);
                    } else if let Some(Expr::String(val)) = &l.value {
                        self.global_init_strings.insert(n.clone(), val.clone());
                    } else if let Some(Expr::FString { parts, .. }) = &l.value {
                        if parts.is_empty() {
                            self.global_init_strings.insert(n.clone(), String::new());
                        } else if parts.len() == 1 {
                            if let ast::FStringPart::Literal(val) = &parts[0] {
                                self.global_init_strings.insert(n.clone(), val.clone());
                            }
                        }
                    }
                    record_const_array_init(
                        &mut self.global_init_arrays,
                        &n,
                        ty,
                        &self.module.types,
                        l.value.as_ref(),
                    );
                    record_function_init(
                        &mut self.global_init_functions,
                        &n,
                        ty,
                        &self.module.types,
                        l.value.as_ref(),
                    );
                    if let Some(value) = l.value.as_ref() {
                        record_struct_literal_init(&mut self.global_init_structs, &n, ty, &self.module.types, value);
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Lower Lean 4 blocks from AST to HIR.
    ///
    /// This collects all lean blocks (inline code and imports) for later
    /// emission during Lean code generation.
    /// Design A.5 data items. Returns `Some` when the `const`/`static`
    /// carries any of `@section`, `@align`, `@global` — it is then a raw
    /// byte image with a fixed-width integer element type and a
    /// compile-time array initializer (or `zeroed()`), never a Simple
    /// value. Anything else under those attributes is an error rather than
    /// a silent fall-through to the tagged-global path.
    fn raw_data_item_from(
        &mut self,
        name: &str,
        attributes: &[ast::Attribute],
        ty: Option<&ast::Type>,
        value: &Expr,
        is_const: bool,
    ) -> LowerResult<Option<crate::hir::HirRawDataItem>> {
        let mut section = None;
        let mut align = 0u32;
        let mut is_global = false;
        let mut placed = false;
        for attr in attributes {
            match attr.name.as_str() {
                "section" => {
                    placed = true;
                    section = attr
                        .args
                        .as_ref()
                        .and_then(|args| args.first())
                        .and_then(const_string_of);
                    if section.is_none() {
                        return Err(LowerError::Unsupported(format!(
                            "E-ASM-DIRECTIVE: @section on `{name}` needs a string section name"
                        )));
                    }
                }
                "align" => {
                    placed = true;
                    let n = match attr.args.as_ref().and_then(|args| args.first()) {
                        Some(Expr::Integer(n)) => *n,
                        _ => -1,
                    };
                    if n < 1 || n > 4096 || (n & (n - 1)) != 0 {
                        return Err(LowerError::Unsupported(format!(
                            "E-ALIGN-RANGE: @align on `{name}` must be a power of two in 1..4096, got {n}"
                        )));
                    }
                    align = n as u32;
                }
                "global" => {
                    placed = true;
                    is_global = true;
                }
                _ => {}
            }
        }
        if !placed {
            return Ok(None);
        }
        if is_global
            && !name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.' || b == b'$')
        {
            return Err(LowerError::Unsupported(format!(
                "E-GLOBAL-MANGLE: `{name}` is not a valid assembler symbol name"
            )));
        }
        let Some(ty) = ty else {
            return Err(LowerError::Unsupported(format!(
                "E-RAW-DATA-TYPE: placed data item `{name}` needs an explicit `[T; N]` type"
            )));
        };
        let ty_id = self.resolve_type(ty)?;
        let (element, size) = match self.module.types.get(ty_id) {
            Some(HirType::Array { element, size }) => (*element, *size),
            _ => {
                return Err(LowerError::Unsupported(format!(
                    "E-RAW-DATA-TYPE: placed data item `{name}` must be a fixed-width integer array `[T; N]`"
                )))
            }
        };
        let element_bits = match element {
            TypeId::U8 | TypeId::I8 => 8,
            TypeId::U16 | TypeId::I16 => 16,
            TypeId::U32 | TypeId::I32 => 32,
            TypeId::U64 | TypeId::I64 => 64,
            _ => {
                return Err(LowerError::Unsupported(format!(
                    "E-RAW-DATA-TYPE: placed data item `{name}` element type must be u8/u16/u32/u64 or i8..i64"
                )))
            }
        };
        let zeroed =
            matches!(value, Expr::Call { callee, .. } if matches!(&**callee, Expr::Identifier(f) if f == "zeroed"));
        let values = if zeroed {
            Vec::new()
        } else if let Some(values) = try_const_array_eval(value) {
            values
        } else {
            return Err(LowerError::Unsupported(format!(
                "E-RAW-DATA-INIT: placed data item `{name}` initializer must be a compile-time integer array or zeroed()"
            )));
        };
        let count = match size {
            Some(n) => n,
            None if !zeroed => values.len(),
            None => {
                return Err(LowerError::Unsupported(format!(
                    "E-RAW-DATA-TYPE: zeroed() data item `{name}` needs an explicit `[T; N]` length"
                )))
            }
        };
        if !zeroed && values.len() != count {
            return Err(LowerError::Unsupported(format!(
                "E-RAW-DATA-INIT: `{name}` declares {count} elements but the initializer has {}",
                values.len()
            )));
        }
        Ok(Some(crate::hir::HirRawDataItem {
            name: name.to_string(),
            section,
            align,
            is_global,
            is_const,
            element_bits,
            count,
            values,
            zeroed,
        }))
    }

    fn lower_lean_blocks(&mut self, ast_module: &Module) {
        let module_name = ast_module.name.clone().unwrap_or_else(|| "module".to_string());

        for item in &ast_module.items {
            if let Node::LeanBlock(lean_block) = item {
                let context = module_name.clone();

                let hir_lean_block = if let Some(ref import_path) = lean_block.import_path {
                    if lean_block.code.is_empty() {
                        HirLeanBlock::import(import_path.clone(), context)
                    } else {
                        HirLeanBlock::import_with_code(import_path.clone(), lean_block.code.clone(), context)
                    }
                } else {
                    HirLeanBlock::inline(lean_block.code.clone(), context)
                };

                self.module.lean_blocks.push(hir_lean_block);
            }
        }
    }

    /// Lower raw top-level domain blocks from AST to HIR metadata.
    ///
    /// Domain semantics are intentionally not interpreted here. This pass only
    /// records payloads that were authored at module scope so later schema,
    /// style, music, BIM, CAD, city, and RTL passes can validate them.
    fn lower_domain_blocks(&mut self, ast_module: &Module) {
        let module_name = ast_module.name.clone().unwrap_or_else(|| "module".to_string());

        for item in &ast_module.items {
            if let Node::Expression(Expr::BlockExpr { kind, payload }) = item {
                if is_domain_block_kind(kind) {
                    self.module.domain_blocks.push(HirDomainBlock::new(
                        kind.clone(),
                        payload.clone(),
                        module_name.clone(),
                    ));
                }
            }
        }
    }

    /// Lower AOP constructs (advice, DI bindings, architecture rules, mocks) from AST to HIR.
    ///
    /// This pass processes:
    /// - AOP advice (before/after/around interceptors) #1000-1050
    /// - Dependency injection bindings
    /// - Architecture rules (forbid/allow patterns)
    /// - Mock declarations for testing
    fn lower_aop_constructs(&mut self, ast_module: &Module) -> LowerResult<()> {
        for item in &ast_module.items {
            match item {
                Node::AopAdvice(advice) => {
                    self.module.aop_advices.push(HirAopAdvice {
                        predicate_text: self.predicate_to_string(&advice.pointcut),
                        advice_function: advice.interceptor.clone(),
                        form: advice.advice_type.as_str().to_string(),
                        priority: advice.priority.unwrap_or(0),
                    });
                }
                Node::DiBinding(binding) => {
                    self.module.di_bindings.push(HirDiBinding {
                        predicate_text: self.predicate_to_string(&binding.pointcut),
                        implementation: binding.implementation.clone(),
                        scope: binding.scope.map(|s| s.as_str().to_string()),
                        priority: binding.priority.unwrap_or(0),
                    });
                }
                Node::InjectGraph(graph) => {
                    self.module.inject_graphs.push(HirInjectGraph {
                        name: graph.name.clone(),
                        mode: graph.mode.map(|m| m.as_str().to_string()),
                        items: self.lower_inject_items(&graph.items)?,
                    });
                }
                Node::SecurityPolicy(policy) => {
                    self.module.security_policies.push(HirSecurityPolicy {
                        name: policy.name.clone(),
                        conventions_enabled: policy.conventions_enabled,
                        items: self.lower_security_items(&policy.items),
                    });
                }
                Node::SecurityGate(gate) => {
                    self.module.security_gates.push(Self::lower_security_gate(gate));
                }
                Node::SandboxPolicy(policy) => {
                    self.module.sandbox_policies.push(HirSandboxPolicy {
                        name: policy.name.clone(),
                        items: policy
                            .items
                            .iter()
                            .map(|item| match item {
                                ast::SandboxItem::Backend { name, .. } => {
                                    HirSandboxItem::Backend { name: name.clone() }
                                }
                                ast::SandboxItem::Rule { key, value, .. } => HirSandboxItem::Rule {
                                    key: key.clone(),
                                    value: value.clone(),
                                },
                            })
                            .collect(),
                        grants: policy.grants.clone(),
                    });
                }
                Node::CapabilityPolicy(policy) => {
                    self.module.capability_policies.push(HirCapabilityPolicy {
                        name: policy.name.clone(),
                        items: policy
                            .items
                            .iter()
                            .map(|item| match item {
                                ast::CapabilityItem::Rule { key, value, .. } => HirCapabilityItem::Rule {
                                    key: key.clone(),
                                    value: value.clone(),
                                },
                            })
                            .collect(),
                    });
                }
                Node::UiPolicy(policy) => {
                    self.module.ui_policies.push(HirUiPolicy {
                        name: policy.name.clone(),
                        items: policy
                            .items
                            .iter()
                            .map(|item| match item {
                                ast::UiPolicyItem::Show { key, condition, .. } => HirUiPolicyItem::Show {
                                    key: key.clone(),
                                    condition: condition.clone(),
                                },
                                ast::UiPolicyItem::Raw { text, .. } => HirUiPolicyItem::Raw { text: text.clone() },
                            })
                            .collect(),
                    });
                }
                Node::ArchitectureRule(rule) => {
                    self.module.arch_rules.push(HirArchRule {
                        rule_type: match rule.rule_type {
                            ast::ArchRuleType::Forbid => "forbid".to_string(),
                            ast::ArchRuleType::Allow => "allow".to_string(),
                        },
                        predicate_text: self.predicate_to_string(&rule.pointcut),
                        message: rule.message.clone(),
                        priority: 0,
                    });
                }
                Node::MockDecl(mock) => {
                    let mut expectations = Vec::new();
                    for exp in &mock.expectations {
                        expectations.push(self.lower_mock_expectation(exp)?);
                    }
                    self.module.mock_decls.push(HirMockDecl {
                        name: mock.name.clone(),
                        trait_name: mock.trait_name.clone(),
                        expectations,
                    });
                }
                _ => {}
            }
        }
        let generated_security_aop = crate::security::lower_security_to_aop(&self.module);
        self.module.aop_advices.extend(generated_security_aop.aop_advices);
        self.module.arch_rules.extend(generated_security_aop.arch_rules);
        Ok(())
    }

    fn lower_security_items(&self, items: &[ast::SecurityItem]) -> Vec<HirSecurityItem> {
        items
            .iter()
            .map(|item| match item {
                ast::SecurityItem::Root { path, .. } => HirSecurityItem::Root { path: path.clone() },
                ast::SecurityItem::Default { action, .. } => HirSecurityItem::Default { action: action.clone() },
                ast::SecurityItem::Dimension { name, rules, .. } => HirSecurityItem::Dimension {
                    name: name.clone(),
                    rules: rules.clone(),
                },
                ast::SecurityItem::Allow {
                    from,
                    to,
                    through,
                    configurable,
                    final_rule,
                    ..
                } => HirSecurityItem::Allow {
                    from: from.clone(),
                    to: to.clone(),
                    through: through.clone(),
                    configurable: *configurable,
                    final_rule: *final_rule,
                },
                ast::SecurityItem::Deny {
                    from,
                    to,
                    except,
                    direct,
                    configurable,
                    final_rule,
                    ..
                } => HirSecurityItem::Deny {
                    from: from.clone(),
                    to: to.clone(),
                    except: except.clone(),
                    direct: *direct,
                    configurable: *configurable,
                    final_rule: *final_rule,
                },
                ast::SecurityItem::Gate(gate) => HirSecurityItem::Gate(Self::lower_security_gate(gate)),
                ast::SecurityItem::Raw { text, .. } => HirSecurityItem::Raw { text: text.clone() },
            })
            .collect()
    }

    fn lower_security_gate(gate: &ast::SecurityGate) -> HirSecurityGate {
        HirSecurityGate {
            name: gate.name.clone(),
            from: gate.from.clone(),
            to: gate.to.clone(),
            policy: gate.policy.clone(),
            audit: gate.audit.clone(),
            sandbox: gate.sandbox.clone(),
            grants: gate.grants.clone(),
            body: gate.body.clone(),
        }
    }

    fn lower_inject_items(&self, items: &[ast::InjectItem]) -> LowerResult<Vec<HirInjectItem>> {
        let mut lowered = Vec::new();
        for item in items {
            lowered.push(match item {
                ast::InjectItem::Root { type_ref, .. } => HirInjectItem::Root {
                    type_ref: type_ref.clone(),
                },
                ast::InjectItem::Scan { pattern, .. } => HirInjectItem::Scan {
                    pattern: pattern.clone(),
                },
                ast::InjectItem::Load { path, .. } => {
                    crate::di::validate_local_child_config_path(path).map_err(LowerError::Unsupported)?;
                    HirInjectItem::Load { path: path.clone() }
                }
                ast::InjectItem::Bind {
                    service,
                    target,
                    lifetime,
                    configurable,
                    final_binding,
                    ..
                } => HirInjectItem::Bind {
                    service: service.clone(),
                    target: target.clone(),
                    lifetime: lifetime.map(|l| self.inject_lifetime_to_string(l)),
                    configurable: *configurable,
                    final_binding: *final_binding,
                },
                ast::InjectItem::Slot {
                    service,
                    qualifier,
                    default_target,
                    ..
                } => HirInjectItem::Slot {
                    service: service.clone(),
                    qualifier: qualifier.clone(),
                    default_target: default_target.clone(),
                },
                ast::InjectItem::Profile { name, items, .. } => HirInjectItem::Profile {
                    name: name.clone(),
                    items: self.lower_inject_items(items)?,
                },
            });
        }
        Ok(lowered)
    }

    fn inject_lifetime_to_string(&self, lifetime: ast::InjectLifetime) -> String {
        match lifetime {
            ast::InjectLifetime::Transient => "transient",
            ast::InjectLifetime::Singleton => "singleton",
            ast::InjectLifetime::Scoped => "scoped",
            ast::InjectLifetime::Arena => "arena",
            ast::InjectLifetime::Request => "request",
            ast::InjectLifetime::Thread => "thread",
            ast::InjectLifetime::Task => "task",
            ast::InjectLifetime::Static => "static",
            ast::InjectLifetime::Extern => "extern",
        }
        .to_string()
    }

    /// Pass 0.5c: Populate `method_return_types` for free functions reached via
    /// the whole-program import map (called without a `use` import). Such calls
    /// otherwise have no return-type info, so their result is ANY and field
    /// access on the result fails ("cannot infer field type, struct 'ANY'").
    /// We resolve each function's declared return type now that all
    /// imported types (and `global_struct_defs`) are available.
    /// ADDITIVE: only fills entries that are missing or ANY, and only when the
    /// return type resolves to a concrete type — never downgrades.
    fn populate_global_fn_return_types(&mut self) {
        let Some(map) = self.global_fn_return_types.clone() else {
            return;
        };
        let debug = std::env::var("SIMPLE_DEBUG_ANYRET").is_ok();
        let mut upgraded = 0usize;
        for (fn_name, ret_type) in map.iter() {
            if !fn_name.contains('.') {
                let target_has_return_type = self
                    .qualified_import_functions
                    .as_ref()
                    .and_then(|functions| functions.get(fn_name))
                    .is_some_and(|target| {
                        map.contains_key(target)
                            || self.method_return_types.contains_key(target)
                            || self.globals.contains_key(target)
                    });
                if self.function_aliases.contains_key(fn_name)
                    || self.import_alias_bindings.contains_key(fn_name)
                    || target_has_return_type
                {
                    continue;
                }
            }
            match self.method_return_types.get(fn_name) {
                Some(&existing) if existing != TypeId::ANY => continue,
                _ => {}
            }
            if let Ok(resolved) = self.resolve_type(ret_type) {
                if resolved != TypeId::ANY {
                    self.method_return_types.insert(fn_name.clone(), resolved);
                    upgraded += 1;
                }
            }
        }
        if debug {
            eprintln!("[ANYRET-GLOBAL] upgraded={}", upgraded);
        }
    }

    /// Record callable parameter defaults under the spelling used at each HIR
    /// call site.  Impl methods must be qualified: a bare method name collides
    /// across owners and would make an omitted argument select another type's
    /// default.
    /// so omitted trailing arguments can be filled at call sites (`lower_call`).
    /// Captured here (from the AST) because the HIR function *type* carries only
    /// parameter TypeIds, not the default exprs.
    /// Declared defaults of `params` as a call site may lower them. A default
    /// that is a bare name of a `const` (or immutable `val`) bound to a scalar literal -- declared
    /// by the callee's module `owner`, or imported by it (re-exports and globs
    /// followed) -- is replaced by that literal, so an omitting call fills the
    /// slot with the value the CALLEE's scope gives the name; the caller's
    /// scope is never consulted. Every other default is kept verbatim and
    /// stays subject to `is_fillable_default`.
    fn call_site_defaults(&self, owner: Option<&str>, params: &[simple_parser::ast::Parameter]) -> Vec<Option<simple_parser::ast::Expr>> {
        use simple_parser::ast::Expr;
        params
            .iter()
            .map(|param| match &param.default {
                Some(Expr::Identifier(name))
                    if name != "None"
                        // A sibling parameter or a function of that name
                        // shadows any const; not a constant default.
                        && !params.iter().any(|other| other.name == *name)
                        && !self.flatten_fn_owners.contains_key(name) =>
                {
                    match self.literal_const_in_scope(owner, name, 0) {
                        Ok(Some(literal)) => Some(literal),
                        _ => param.default.clone(),
                    }
                }
                default => default.clone(),
            })
            .collect()
    }

    /// Literal of the `const` that `name` denotes inside module `owner`:
    /// `Ok(Some)` when it resolves to exactly one scalar-literal const,
    /// `Ok(None)` when `owner` neither declares nor imports the name, and
    /// `Err(())` (fail closed) when the name is a non-literal or duplicated
    /// global, two glob sources provide it, or the import chain loops or
    /// exceeds the hop budget.
    fn literal_const_in_scope(
        &self,
        owner: Option<&str>,
        name: &str,
        hops: usize,
    ) -> Result<Option<simple_parser::ast::Expr>, ()> {
        if hops > 8 {
            return Err(());
        }
        if let Some(declared) = self.flatten_const_literals.get(&(owner.map(str::to_string), name.to_string())) {
            return declared.clone().map(Some).ok_or(());
        }
        let importer = owner.unwrap_or("<entry>");
        if let Some((source_owner, source_name)) =
            self.flatten_owner_import_bindings.get(importer).and_then(|bindings| bindings.get(name))
        {
            if Some(source_owner.as_str()) == owner {
                return Err(());
            }
            return self.literal_const_in_scope(Some(source_owner), source_name, hops + 1);
        }
        let mut found = None;
        for glob_owner in self.flatten_owner_glob_sources.get(importer).into_iter().flatten() {
            if Some(glob_owner.as_str()) == owner {
                continue;
            }
            if let Some(literal) = self.literal_const_in_scope(Some(glob_owner), name, hops + 1)? {
                if found.is_some() {
                    return Err(());
                }
                found = Some(literal);
            }
        }
        Ok(found)
    }

    /// Declared callback parameter types of every `fn(...)`-typed user
    /// parameter of the methods of `owner`; `generics` are the type-parameter
    /// names in scope on the owner (the method's own are added per method).
    fn record_method_callback_param_types(
        &mut self,
        owner: &str,
        generics: &[String],
        methods: &[simple_parser::ast::FunctionDef],
    ) {
        use simple_parser::ast::Type;
        for method in methods {
            let user_params = if method.params.first().is_some_and(|p| p.name == "self") {
                &method.params[1..]
            } else {
                &method.params[..]
            };
            if !user_params.iter().any(|p| matches!(p.ty, Some(Type::Function { .. }))) {
                continue;
            }
            let erased = |name: &String| generics.contains(name) || method.generic_params.contains(name);
            let callbacks = user_params
                .iter()
                .map(|p| match &p.ty {
                    Some(Type::Function { params, ret }) => {
                        let param_tys = params
                            .iter()
                            .map(|ty| match ty {
                                Type::Simple(name) if erased(name) => None,
                                other => Some(other.clone()),
                            })
                            .collect();
                        let ret_ty = ret.as_ref().and_then(|r| match r.as_ref() {
                            Type::Simple(name) if erased(name) => None,
                            Type::Optional(inner) if matches!(inner.as_ref(), Type::Simple(name) if erased(name)) => {
                                Some(Type::Optional(Box::new(Type::Simple("any".to_string()))))
                            }
                            other => Some(other.clone()),
                        });
                        Some((param_tys, ret_ty))
                    }
                    _ => None,
                })
                .collect();
            self.method_callback_param_types
                .insert(format!("{}.{}", owner, method.name), callbacks);
        }
    }

    /// Whether a parameter type is spelled as an optional (`T?` or `Option<T>`).
    pub(crate) fn is_optional_param_type(ty: Option<&simple_parser::ast::Type>) -> bool {
        use simple_parser::ast::Type;
        match ty {
            Some(Type::Optional(_)) => true,
            Some(Type::Generic { name, args }) if name == "Option" && args.len() == 1 => true,
            _ => false,
        }
    }

    /// `Kind` / `dyn Kind` / `Kind?` / `(dyn Kind)?` / `Option<Kind>` -> `Some("Kind")`; every other shape -> `None`.
    pub(crate) fn simple_param_type_name(ty: Option<&simple_parser::ast::Type>) -> Option<String> {
        use simple_parser::ast::Type;
        match ty? {
            Type::Simple(name) | Type::DynTrait(name) => Some(name.clone()),
            Type::Optional(inner) => match inner.as_ref() {
                Type::Simple(name) | Type::DynTrait(name) => Some(name.clone()),
                _ => None,
            },
            Type::Generic { name, args } if name == "Option" && args.len() == 1 => match &args[0] {
                Type::Simple(name) | Type::DynTrait(name) => Some(name.clone()),
                _ => None,
            },
            _ => None,
        }
    }

    /// Record `Owner.method` declared parameter type names (`self` already
    /// excluded by the caller); variadic methods get an empty row.
    /// Record `Owner.method`'s declared parameter names (`self` already
    /// excluded). Empty for a variadic method, and emptied when a second
    /// declaration under the same key disagrees: an empty row is "unknown".
    pub(crate) fn record_method_param_names(
        &mut self,
        owner: &str,
        method: &str,
        user_params: &[simple_parser::ast::Parameter],
    ) {
        let row: Vec<String> = if user_params.iter().any(|p| p.variadic) {
            Vec::new()
        } else {
            user_params.iter().map(|p| p.name.clone()).collect()
        };
        let key = format!("{owner}.{method}");
        let row = match self.method_param_names.get(&key) {
            Some(existing) if *existing != row => Vec::new(),
            _ => row,
        };
        self.method_param_names.insert(key.clone(), row);
        let borrowed = self
            .qualified_import_functions
            .as_ref()
            .and_then(|m| m.get(&key))
            .and_then(|mangled| {
                self.project_borrowed_params
                    .as_ref()
                    .and_then(|p| p.methods.get(mangled))
            })
            .cloned()
            .unwrap_or_else(|| Self::borrowed_param_row(user_params, &[]));
        let borrowed = match self.method_param_borrowed.get(&key) {
            Some(existing) if *existing != borrowed => Vec::new(),
            _ => borrowed,
        };
        self.method_param_borrowed.insert(key, borrowed);
    }

    pub(crate) fn record_method_param_type_names(
        &mut self,
        owner: &str,
        method: &str,
        user_params: &[simple_parser::ast::Parameter],
        is_static: bool,
    ) {
        self.record_method_param_type_names_with_traits(owner, method, user_params, is_static, None);
    }

    pub(crate) fn record_method_param_type_names_with_traits(
        &mut self,
        owner: &str,
        method: &str,
        user_params: &[simple_parser::ast::Parameter],
        is_static: bool,
        explicit_trait_row: Option<&[bool]>,
    ) {
        self.record_method_param_names(owner, method, user_params);
        let is_variadic = user_params.iter().any(|p| p.variadic);
        let row = if is_variadic {
            Vec::new()
        } else {
            user_params.iter().map(|p| Self::simple_param_type_name(p.ty.as_ref())).collect()
        };
        let opt_row = if is_variadic {
            Vec::new()
        } else {
            user_params
                .iter()
                .map(|p| Self::is_optional_param_type(p.ty.as_ref()))
                .collect()
        };
        let trait_row: Vec<bool> = if is_variadic {
            Vec::new()
        } else if let Some(explicit) = explicit_trait_row {
            explicit.to_vec()
        } else {
            user_params
                .iter()
                .map(|p| matches!(p.ty.as_ref(), Some(simple_parser::ast::Type::DynTrait(_))))
                .collect()
        };
        // Same-named owners from different modules can meet in a flattened
        // unit: a disagreeing second row makes the entry empty (unchecked)
        // instead of last-write-wins. Keep type_names, optional_slots, and
        // trait_slots in lockstep.
        let key = format!("{owner}.{method}");
        if is_static {
            self.static_method_names.insert(key.clone());
        }
        let array_row = self.numeric_array_param_row(user_params);
        let array_row = match self.method_param_array_elems.get(&key) {
            Some(existing) if *existing != array_row => Vec::new(),
            _ => array_row,
        };
        self.method_param_array_elems.insert(key.clone(), array_row);
        let opt_array_row: Vec<Option<simple_parser::ast::Type>> = if is_variadic {
            Vec::new()
        } else {
            user_params
                .iter()
                .map(|p| match p.ty.as_ref() {
                    Some(ty @ simple_parser::ast::Type::Array { element, .. })
                        if Self::is_optional_param_type(Some(element.as_ref())) =>
                    {
                        Some(ty.clone())
                    }
                    _ => None,
                })
                .collect()
        };
        if opt_array_row.iter().any(Option::is_some) || self.method_param_optional_array_types.contains_key(&key) {
            let merged = match self.method_param_optional_array_types.get(&key) {
                Some(existing) if *existing != opt_array_row => Vec::new(),
                _ => opt_array_row,
            };
            self.method_param_optional_array_types.insert(key.clone(), merged);
        }
        let type_seen = self.method_param_type_names.contains_key(&key);
        let opt_seen = self.method_param_optional_slots.contains_key(&key);
        let collision = matches!(self.method_param_type_names.get(&key), Some(existing) if *existing != row)
            || matches!(self.method_param_optional_slots.get(&key), Some(existing) if *existing != opt_row);
        if collision {
            self.method_param_type_names.insert(key.clone(), Vec::new());
            self.method_param_optional_slots.insert(key.clone(), Vec::new());
            self.method_param_trait_slots.insert(key, Vec::new());
        } else {
            self.method_param_type_names.insert(key.clone(), row);
            self.method_param_optional_slots.insert(key.clone(), opt_row);
            if trait_row.iter().any(|&b| b) || self.method_param_trait_slots.contains_key(&key) {
                let trait_collision = match self.method_param_trait_slots.get(&key) {
                    Some(existing) => *existing != trait_row,
                    None => type_seen || opt_seen,
                };
                let trait_row = if trait_collision { Vec::new() } else { trait_row };
                self.method_param_trait_slots.insert(key, trait_row);
            }
        }
    }

    /// Borrowed classification for a single declared parameter type (`&mut T`).
    pub(crate) fn borrowed_param_of_type(
        ty: &simple_parser::ast::Type,
        generics: &[String],
    ) -> Option<crate::hir::lower::BorrowedParam> {
        use crate::hir::lower::BorrowedParam;
        use simple_parser::ast::{PointerKind, ReferenceCapability, Type};
        match ty {
            Type::Pointer {
                kind: PointerKind::BorrowMut,
                inner,
            }
            | Type::Capability {
                capability: ReferenceCapability::Exclusive,
                inner,
            } => Some(match inner.as_ref() {
                Type::Simple(name) if generics.contains(name) => BorrowedParam::Generic,
                Type::Simple(name) | Type::Generic { name, .. } => BorrowedParam::Named(name.clone()),
                Type::Array { .. } => BorrowedParam::List,
                _ => BorrowedParam::Other,
            }),
            _ => None,
        }
    }

    /// One entry per parameter: `Some` for `&mut T` and `mut T` types.
    pub(crate) fn borrowed_param_row(
        params: &[simple_parser::ast::Parameter],
        generics: &[String],
    ) -> Vec<Option<crate::hir::lower::BorrowedParam>> {
        if params.iter().any(|p| p.variadic) {
            return Vec::new();
        }
        params
            .iter()
            .map(|p| p.ty.as_ref().and_then(|ty| Self::borrowed_param_of_type(ty, generics)))
            .collect()
    }

    pub(crate) fn merge_fn_param_signature_rows(
        &mut self,
        key: String,
        type_row: &[Option<String>],
        opt_row: &[bool],
        trait_row: &[bool],
    ) {
        let type_seen = self.fn_param_type_names.contains_key(&key);
        let opt_seen = self.fn_param_optional_slots.contains_key(&key);
        let collision = matches!(self.fn_param_type_names.get(&key), Some(existing) if existing.as_slice() != type_row)
            || matches!(self.fn_param_optional_slots.get(&key), Some(existing) if existing.as_slice() != opt_row);
        if collision {
            self.fn_param_type_names.insert(key.clone(), Vec::new());
            self.fn_param_optional_slots.insert(key.clone(), Vec::new());
            self.fn_param_trait_slots.insert(key, Vec::new());
        } else {
            self.fn_param_type_names.insert(key.clone(), type_row.to_vec());
            self.fn_param_optional_slots.insert(key.clone(), opt_row.to_vec());
            if trait_row.iter().any(|&b| b) || self.fn_param_trait_slots.contains_key(&key) {
                let trait_collision = match self.fn_param_trait_slots.get(&key) {
                    Some(existing) => existing.as_slice() != trait_row,
                    None => type_seen || opt_seen,
                };
                let merged = if trait_collision { Vec::new() } else { trait_row.to_vec() };
                self.fn_param_trait_slots.insert(key, merged);
            }
        }
    }

    fn collect_fn_param_defaults(&mut self, ast_module: &Module) {
        for item in &ast_module.items {
            if let Node::Function(f) = item {
                let owner = Self::flatten_owner_of(f.attributes.iter().map(|a| a.name.as_str()));
                let symbol = self.flatten_emitted_symbol(owner.as_deref(), &f.name);
                if super::is_erased_runtime_value_wrapper(f) {
                    self.erased_runtime_value_fns.insert(symbol.clone());
                    if owner.is_none() {
                        self.erased_runtime_value_fns.insert(f.name.clone());
                    }
                }
                // An all-None vector is authoritative too: a declaration with
                // no defaults must not borrow an imported namesake's defaults.
                self.fn_param_names
                    .insert(symbol.clone(), if f.params.iter().any(|p| p.variadic) { Vec::new() } else { f.params.iter().map(|p| p.name.clone()).collect() });
                self.fn_param_defaults
                    .insert(symbol.clone(), self.call_site_defaults(owner.as_deref(), &f.params));
                self.fn_param_default_owners
                    .insert(symbol.clone(), owner.clone());
                // Bool-admission slots: which declared parameters are exactly
                // `bool`. Parallel to `fn_param_names` (same keying rules,
                // including the empty-for-variadic rule — a variadic call
                // keeps the runtime contract on both lanes); consumed by
                // `lower_call`'s static bool-argument admission.
                let array_row = self.numeric_array_param_row(&f.params);
                self.fn_param_array_elems.insert(symbol.clone(), array_row);
                self.fn_param_borrowed
                    .insert(symbol.clone(), Self::borrowed_param_row(&f.params, &f.generic_params));
                self.fn_param_type_names.insert(
                    symbol.clone(),
                    if f.params.iter().any(|p| p.variadic) {
                        Vec::new()
                    } else {
                        f.params.iter().map(|p| Self::simple_param_type_name(p.ty.as_ref())).collect()
                    },
                );
                self.fn_param_optional_slots.insert(
                    symbol.clone(),
                    if f.params.iter().any(|p| p.variadic) {
                        Vec::new()
                    } else {
                        f.params
                            .iter()
                            .map(|p| Self::is_optional_param_type(p.ty.as_ref()))
                            .collect()
                    },
                );
                if !f.params.iter().any(|p| p.variadic)
                    && f.params
                        .iter()
                        .any(|p| matches!(p.ty.as_ref(), Some(simple_parser::ast::Type::DynTrait(_))))
                {
                    self.fn_param_trait_slots.insert(
                        symbol.clone(),
                        f.params
                            .iter()
                            .map(|p| matches!(p.ty.as_ref(), Some(simple_parser::ast::Type::DynTrait(_))))
                            .collect(),
                    );
                } else {
                    self.fn_param_trait_slots.remove(&symbol);
                }
                let fn_has_inject = f.decorators.iter().any(|dec| {
                    matches!(&dec.name, Expr::Identifier(n) if n == "inject" || n == "sys_inject")
                });
                if !f.params.iter().any(|p| p.variadic) && (fn_has_inject || f.params.iter().any(|p| p.inject)) {
                    self.fn_inject_params.insert(
                        symbol.clone(),
                        f.params.iter().map(|p| fn_has_inject || p.inject).collect(),
                    );
                } else {
                    self.fn_inject_params.remove(&symbol);
                }
                self.fn_param_bool.insert(
                    symbol,
                    if f.params.iter().any(|p| p.variadic) {
                        Vec::new()
                    } else {
                        f.params
                            .iter()
                            .map(|p| {
                                matches!(
                                    p.ty.as_ref(),
                                    Some(simple_parser::ast::Type::Simple(n)) if n == "bool"
                                )
                            })
                            .collect()
                    },
                );
            }
            if let Node::Impl(impl_block) = item {
                if let Some(owner) = Self::impl_target_type_name(&impl_block.target_type) {
                    let owner = owner.as_str();
                    self.record_method_callback_param_types(owner, &impl_block.generic_params, &impl_block.methods);
                    let module_owner = Self::flatten_owner_of(impl_block.attributes.iter().map(|a| a.name.as_str()));
                    for method in &impl_block.methods {
                        let user_params = if method.params.first().is_some_and(|p| p.name == "self") {
                            &method.params[1..]
                        } else { &method.params[..] };
                        self.record_method_param_type_names(owner, &method.name, user_params, method.is_static);
                        if user_params.iter().any(|p| p.default.is_some()) {
                            self.fn_param_defaults.insert(
                                format!("{}.{}", owner, method.name),
                                self.call_site_defaults(module_owner.as_deref(), user_params),
                            );
                        }
                    }
                }
            }
            if let Node::Class(class) = item {
                self.record_method_callback_param_types(&class.name, &class.generic_params, &class.methods);
                self.record_initializer_new(&class.name, &class.methods);
                let module_owner = Self::flatten_owner_of(class.attributes.iter().map(|a| a.name.as_str()));
                for method in &class.methods {
                    let user_params = if method.params.first().is_some_and(|p| p.name == "self") {
                        &method.params[1..]
                    } else { &method.params[..] };
                    self.record_method_param_type_names(&class.name, &method.name, user_params, method.is_static);
                    if user_params.iter().any(|p| p.default.is_some()) {
                        self.fn_param_defaults.insert(
                            format!("{}.{}", class.name, method.name),
                            self.call_site_defaults(module_owner.as_deref(), user_params),
                        );
                    }
                }
            }
            if let Node::Struct(struct_) = item {
                self.record_method_callback_param_types(&struct_.name, &struct_.generic_params, &struct_.methods);
                self.record_initializer_new(&struct_.name, &struct_.methods);
                let module_owner = Self::flatten_owner_of(struct_.attributes.iter().map(|a| a.name.as_str()));
                for method in &struct_.methods {
                    let user_params = if method.params.first().is_some_and(|p| p.name == "self") {
                        &method.params[1..]
                    } else { &method.params[..] };
                    self.record_method_param_type_names(&struct_.name, &method.name, user_params, method.is_static);
                    if user_params.iter().any(|p| p.default.is_some()) {
                        self.fn_param_defaults.insert(
                            format!("{}.{}", struct_.name, method.name),
                            self.call_site_defaults(module_owner.as_deref(), user_params),
                        );
                    }
                }
            }
            // Enum and trait methods: parameter names (and enum defaults) so
            // a named-argument method call binds by name. Trait rows let a
            // receiver typed only by its bound resolve the declared slots.
            if let Node::Enum(enum_) = item {
                let module_owner = Self::flatten_owner_of(enum_.attributes.iter().map(|a| a.name.as_str()));
                for method in &enum_.methods {
                    let user_params = if method.params.first().is_some_and(|p| p.name == "self") {
                        &method.params[1..]
                    } else { &method.params[..] };
                    self.record_method_param_type_names(&enum_.name, &method.name, user_params, method.is_static);
                    if user_params.iter().any(|p| p.default.is_some()) {
                        self.fn_param_defaults.insert(
                            format!("{}.{}", enum_.name, method.name),
                            self.call_site_defaults(module_owner.as_deref(), user_params),
                        );
                    }
                }
            }
            if let Node::Trait(trait_) = item {
                for method in &trait_.methods {
                    let user_params = if method.params.first().is_some_and(|p| p.name == "self") {
                        &method.params[1..]
                    } else { &method.params[..] };
                    self.record_method_param_type_names(&trait_.name, &method.name, user_params, method.is_static);
                }
                self.record_trait_defaulted_methods(&trait_.methods);
            }
        }
    }

    pub(in crate::hir::lower) fn record_initializer_new(&mut self, type_name: &str, methods: &[ast::FunctionDef]) {
        if methods.iter().any(|m| m.name == "new" && m.return_type.is_none()) {
            self.initializer_new_types.insert(type_name.to_string());
        }
    }

    pub(in crate::hir::lower) fn record_trait_defaulted_methods(&mut self, methods: &[ast::FunctionDef]) {
        for method in methods {
            let params = user_params(method);
            if params.iter().any(|p| p.default.is_some()) {
                let arity = self.trait_defaulted_method_arity.entry(method.name.clone()).or_default();
                *arity = params.len().max(*arity);
            }
        }
    }

    /// `T.method` rows of the trait default methods the types of this module inherit,
    /// so an omitting call is filled like a call of an own method. Without a row the
    /// slot stayed unset and read back as tagged nil. An own method of `T`, in any
    /// body or `impl` block, already has a names row and wins.
    fn collect_inherited_default_rows(&mut self, items: &[Node]) {
        for item in items {
            let (type_name, trait_names, methods) = match item {
                Node::Impl(b) => (Self::impl_target_type_name(&b.target_type), b.trait_name.iter().cloned().collect(), &b.methods),
                Node::Class(c) => (Some(c.name.clone()), c.mixins.iter().map(|m| m.name.clone()).collect(), &c.methods),
                Node::Struct(s) => (Some(s.name.clone()), struct_implements_trait(s).into_iter().collect::<Vec<_>>(), &s.methods),
                _ => continue,
            };
            let Some(type_name) = type_name else { continue };
            let own: std::collections::HashSet<&str> = methods.iter().map(|m| m.name.as_str()).collect();
            for trait_name in trait_names {
                let Some((trait_def, source)) = self.select_impl_trait_or_imported(items, &trait_name, &own, methods) else {
                    continue;
                };
                let owner = methods_owner(&trait_def.methods);
                for method in trait_def.methods.iter().filter(|m| !m.is_abstract) {
                    let key = format!("{type_name}.{}", method.name);
                    let params = user_params(method);
                    if self.method_param_names.contains_key(&key) || params.iter().all(|p| p.default.is_none()) {
                        continue;
                    }
                    self.record_method_param_type_names(&type_name, &method.name, params, method.is_static);
                    // The native project's row has the constants of the trait's file
                    // resolved. Without one, a trait read from another file keeps the
                    // names in its defaults: they are not this module's constants.
                    let project_row = self.global_method_param_defaults.as_ref().and_then(|rows| rows.get(&key)).cloned();
                    let defaults = match project_row {
                        Some(row) => row,
                        None if source.is_some() => params.iter().map(|p| p.default.clone()).collect(),
                        None => self.call_site_defaults(owner.as_deref(), params),
                    };
                    self.fn_param_defaults.insert(key, defaults);
                }
            }
        }
    }

    /// Record the free-function names THIS module's own source declares.
    ///
    /// Consumed by `lower_identifier`: a `use m.{f as g}` whose ORIGINAL name
    /// `f` is also declared here must NOT be rewritten back to the bare `f`,
    /// because the bare name is claimed by the local definition and the import
    /// would silently rebind to it (`fn f(): g()` then calls itself forever).
    /// See `doc/08_tracking/bug/aliased_import_shadowed_by_local_fn_native_codegen_2026-09-03.md`.
    /// Populated ONLY for a non-flattened unit. A flattened unit merges every
    /// imported module's functions into these same `items`, so "declared here"
    /// would be true of every import and the suppression would misfire — and it
    /// needs no suppression anyway: `collect_flattened_import_aliases` records
    /// an owner-exact binding that `lower_identifier` consults FIRST. The
    /// `__simple_flatten_import_binding__` markers the flattener emits are the
    /// discriminator (measured: present on the flattened/interpreter lane,
    /// absent on the native-project lane, which is exactly why that lane's
    /// `import_alias_bindings` is empty and the bug lived there).
    /// Record every type the module implements a trait for. Collected from
    /// the AST up front: `module.impls` is filled while bodies are lowered,
    /// so a function lowered before the `impl` would not see it.
    fn collect_trait_implementor_names(&mut self, ast_module: &Module) {
        for item in &ast_module.items {
            if let Node::Impl(impl_block) = item {
                if impl_block.trait_name.is_none() {
                    continue;
                }
                let name = match &impl_block.target_type {
                    ast::Type::Simple(name) => Some(name.clone()),
                    ast::Type::Generic { name, .. } => Some(name.clone()),
                    _ => None,
                };
                if let Some(name) = name {
                    self.trait_implementor_names.insert(name);
                }
            }
        }
    }

    fn collect_own_declared_function_names(&mut self, ast_module: &Module) {
        let flattened = ast_module.items.iter().any(|item| match item {
            Node::Const(c) => {
                crate::interpreter::decode_import_binding_marker(&c.name).is_some()
                    || crate::interpreter::decode_module_namespace_marker(&c.name).is_some()
            }
            _ => false,
        });
        if flattened {
            return;
        }
        for item in &ast_module.items {
            if let Node::Function(f) = item {
                self.own_declared_function_names.insert(f.name.clone());
            }
            if let Node::Struct(s) = item {
                self.own_declared_type_names.insert(s.name.clone());
            }
            if let Node::Class(c) = item {
                self.own_declared_type_names.insert(c.name.clone());
            }
            if let Node::UseStmt(use_stmt) = item {
                Self::collect_imported_target_names(&use_stmt.target, &mut self.own_imported_names);
            }
        }
    }

    fn collect_imported_target_names(target: &simple_parser::ast::ImportTarget, out: &mut std::collections::HashSet<String>) {
        use simple_parser::ast::ImportTarget;
        match target {
            ImportTarget::Single(name) => {
                out.insert(name.clone());
            }
            ImportTarget::Aliased { alias, .. } => {
                out.insert(alias.clone());
            }
            ImportTarget::Group(items) => items.iter().for_each(|t| Self::collect_imported_target_names(t, out)),
            ImportTarget::Glob => {
                out.insert("*".to_string());
            }
        }
    }

    /// Rename colliding flattened globals to owner-exact symbols and record
    /// the census the reference resolver consults; `None` = no collision.
    fn qualify_flattened_globals(&mut self, ast_module: &Module) -> Option<Module> {
        let (module, owners, symbol_owners, extern_collisions) =
            super::flatten_global_owner::module_with_owner_qualified_globals(ast_module)?;
        self.extern_alias_global_collisions = extern_collisions;
        self.flatten_global_owners = owners;
        self.flatten_global_symbol_owners = symbol_owners;
        Some(module)
    }

    /// Rename colliding flattened struct/class declarations to owner-exact
    /// symbols and record the census the type-scope overlay consults;
    /// `None` = no collision.
    fn qualify_flattened_structs(&mut self, ast_module: &Module) -> Option<Module> {
        self.flatten_struct_owners.clear();
        self.flatten_struct_scopes.clear();
        let (module, owners) = super::flatten_struct_owner::module_with_owner_qualified_structs(
            ast_module,
            &self.flatten_owner_import_bindings,
            &self.flatten_owner_glob_sources,
        )?;
        self.flatten_struct_owners = owners;
        Some(module)
    }

    /// Number of dynamic global initializers lowered into one init function.
    ///
    /// A large flattened program (the browser: ~10k globals) used to get ONE
    /// `__module_init_dynamic` of 151k MIR instructions in 17 blocks; Cranelift
    /// spent 674 s on that single function. Bounded chunks keep every init
    /// function small. Small modules (one chunk) are emitted exactly as before.
    pub(crate) const DYNAMIC_INIT_CHUNK: usize = 64;

    /// Synthesize the module-init dynamic pass: for every module-level
    /// val/var/const global whose initializer needs genuine runtime evaluation
    /// (a function call, or an expression referencing another global) rather
    /// than one of the five const-foldable shapes (global_init_values/
    /// strings/arrays/functions/structs), assign the global from its lowered
    /// initializer expression, in source declaration order. This reuses the
    /// ordinary expression-lowering path instead of adding a sixth hardcoded
    /// literal shape -- see doc/08_tracking/bug/jit_run_file_pipeline_gaps_2026-07-30.md.
    ///
    /// Declaration order is sufficient, not a topological sort: a
    /// const-foldable global is already resident in static .data before any
    /// code runs, and a dynamic initializer that reads ANOTHER dynamic
    /// initializer's global is correct when the source declares the producer
    /// first -- the bounded case this pass covers.
    ///
    /// Initializers are split into chunks of [`Self::DYNAMIC_INIT_CHUNK`]. With
    /// one chunk the result is the historical single `__module_init_dynamic`.
    /// With more, each chunk becomes `__dyninit_part_<i>` (its own locals) and
    /// `__module_init_dynamic` calls the parts in order, one after another, so
    /// global initialization order is exactly the source declaration order.
    /// The part names deliberately do NOT start with `__module_init_`: every
    /// init-root scan (codegen `find_dynamic_init_func_ids`, the native linker's
    /// constructor scan) must still see only the root, or a part would run twice.
    /// Give an unannotated module global whose initializer is a method-call
    /// chain (`var G = Manager.create(..).unwrap()`) the struct/class type the
    /// initializer evaluates to. Global registration runs before any signature
    /// is known and typed such a global ANY; a later `G.telemetry()` then had
    /// no receiver type and was dispatched by bare method name, which codegen
    /// refuses when two types declare it (`[CODEGEN-AMBIGUOUS-METHOD]`).
    ///
    /// Runs after declarations are registered and before any body is lowered.
    /// Only a struct/class result is adopted: its value is a heap word in an
    /// ANY slot and in a typed slot alike, so the global's representation and
    /// its initializer are unchanged. A scalar result keeps ANY (the slot
    /// stays tagged).
    /// Infer a concrete `HirType::Array` for a module-level global initializer
    /// such as `[1.5]` or `a.concat(b)` (including chained array-preserving
    /// methods on already-typed array globals/literals). Without this, an
    /// unannotated module global `var k = a.concat(b)` stayed `TypeId::ANY` and
    /// `k.sum()` missed the typed array lowering (bug:
    /// seed_jit_f64_list_sum_without_annotation_not_found_2026-12-25).
    fn infer_module_global_array_type(&mut self, expr: &Expr) -> Option<TypeId> {
        if let Some(ty) = infer_const_array_type(&mut self.module.types, expr) {
            return Some(ty);
        }
        match expr {
            Expr::Identifier(name) => {
                let ty = *self.globals.get(name.as_str())?;
                matches!(self.module.types.get(ty), Some(HirType::Array { .. })).then_some(ty)
            }
            Expr::MethodCall {
                receiver, method, args, ..
            } => {
                let recv_ty = self.infer_module_global_array_type(receiver)?;
                let (element, size) = match self.module.types.get(recv_ty) {
                    Some(HirType::Array { element, size }) => (*element, *size),
                    _ => return None,
                };
                match method.as_str() {
                    "concat" if args.len() == 1 => Some(if size.is_none() {
                        recv_ty
                    } else {
                        self.module.types.register(HirType::Array { element, size: None })
                    }),
                    "slice" | "filter" | "take" | "skip" | "drop" | "insert" | "reverse" | "rev" | "reversed" | "sort"
                    | "sorted" | "sort_desc" => {
                        Some(if size.is_none() {
                            recv_ty
                        } else {
                            self.module.types.register(HirType::Array { element, size: None })
                        })
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn refine_module_global_types(&mut self, ast_module: &Module) {
        for item in &ast_module.items {
            let Node::Let(l) = item else { continue };
            let (Some(name), Some(value)) = (extract_pattern_name(&l.pattern), l.value.as_ref()) else {
                continue;
            };
            if l.ty.is_some()
                || extract_pattern_type(&l.pattern).is_some()
                || self.globals.get(&name) != Some(&TypeId::ANY)
                || !matches!(value, Expr::MethodCall { .. })
            {
                continue;
            }
            let Some(declared) = Self::static_call_chain_result_type(ast_module, value) else {
                continue;
            };
            // A name declared by several flattened modules needs the global's
            // owner to pick the declaration; this pass has none, so leave such
            // a global ANY rather than bind another module's type.
            let mut named = Vec::new();
            Self::collect_type_names(&declared, &mut named);
            Self::collect_static_receiver_names(value, &mut named);
            if named.iter().any(|n| self.flatten_struct_owners.contains_key(n)) {
                continue;
            }
            let Ok(ty) = self.resolve_type(&declared) else { continue };
            if matches!(self.module.types.get(ty), Some(HirType::Struct { .. })) {
                self.globals.insert(name, ty);
            }
        }
    }

    /// Struct/class field `= default`s that no construction site can fill
    /// correctly, rejected where they are DECLARED so every importer sees the
    /// same verdict (a default is filled at the construction site, in another
    /// module too):
    /// - a default naming a module-level `var`: a mutable global is not a
    ///   call-site constant, exactly as for a parameter default (a cold native
    ///   build printed 1 across modules and 11 in one module for `var B = 11`);
    /// - a float default of an integer field, directly or through a `val`/
    ///   `const` of this file: float -> int is a type error for a parameter or
    ///   return (owner decision 2026-11-24), and the slot got the raw f64 bits
    ///   across modules and 0 in one module for `val B = 1.5`.
    fn reject_unsound_field_defaults(ast_module: &Module) -> LowerResult<()> {
        let mut mutable_globals: std::collections::HashSet<String> = std::collections::HashSet::new();
        let mut float_globals: std::collections::HashSet<String> = std::collections::HashSet::new();
        for item in &ast_module.items {
            let (name, mutable, ty, value) = match item {
                Node::Let(l) => match extract_pattern_name(&l.pattern) {
                    Some(name) => (
                        name,
                        matches!(l.mutability, ast::Mutability::Mutable),
                        l.ty.clone().or_else(|| extract_pattern_type(&l.pattern)),
                        l.value.as_ref(),
                    ),
                    None => continue,
                },
                Node::Static(s) => (s.name.clone(), matches!(s.mutability, ast::Mutability::Mutable), s.ty.clone(), Some(&s.value)),
                Node::Const(c) => (c.name.clone(), false, c.ty.clone(), Some(&c.value)),
                _ => continue,
            };
            if mutable {
                mutable_globals.insert(name);
            } else if ty.as_ref().map_or_else(|| value.is_some_and(is_float_literal), is_float_type_name) {
                float_globals.insert(name);
            }
        }
        for item in &ast_module.items {
            let (owner, fields) = match item {
                Node::Struct(s) => (&s.name, &s.fields),
                Node::Class(c) => (&c.name, &c.fields),
                _ => continue,
            };
            for field in fields {
                let Some(default) = &field.default else { continue };
                if let Expr::Identifier(name) = default {
                    if mutable_globals.contains(name) {
                        return Err(LowerError::Unsupported(format!(
                            "{LOWERING_TYPE_ERROR_TAG} field default `{owner}.{}` names the mutable global `{name}`; \
                             a field default must be a call-site constant, declare `{name}` with `val`/`const`",
                            field.name
                        )));
                    }
                }
                let float_default = is_float_literal(default)
                    || matches!(default, Expr::Identifier(name) if float_globals.contains(name));
                if float_default && is_int_type_name(&field.ty) {
                    return Err(LowerError::Unsupported(format!(
                        "{LOWERING_TYPE_ERROR_TAG} type mismatch: field default `{owner}.{}` is declared as `{}` but receives a float; \
                         convert explicitly with `as` or use an integer default",
                        field.name,
                        type_display(&field.ty)
                    )));
                }
            }
        }
        Ok(())
    }

    fn collect_type_names(ty: &ast::Type, out: &mut Vec<String>) {
        match ty {
            ast::Type::Simple(name) => out.push(name.clone()),
            ast::Type::Generic { name, args } => {
                out.push(name.clone());
                args.iter().for_each(|arg| Self::collect_type_names(arg, out));
            }
            ast::Type::Optional(inner) => Self::collect_type_names(inner, out),
            _ => {}
        }
    }

    fn collect_static_receiver_names(expr: &Expr, out: &mut Vec<String>) {
        if let Expr::MethodCall { receiver, .. } = expr {
            match receiver.as_ref() {
                Expr::Identifier(name) => out.push(name.clone()),
                inner => Self::collect_static_receiver_names(inner, out),
            }
        }
    }

    /// Declared result type of `Type.method(..)`, optionally followed by
    /// `.unwrap()` / `.expect(..)` (then the `T` of a declared `Result<T, E>`,
    /// `Option<T>` or `T?`), read from the declaration in this unit. `None`
    /// for any other shape or when the method is not declared here.
    fn static_call_chain_result_type(ast_module: &Module, expr: &Expr) -> Option<ast::Type> {
        use ast::Type;
        let Expr::MethodCall { receiver, method, .. } = expr else {
            return None;
        };
        if matches!(method.as_str(), "unwrap" | "expect") {
            return match Self::static_call_chain_result_type(ast_module, receiver)? {
                Type::Generic { name, args } if matches!(name.as_str(), "Result" | "Option") => args.into_iter().next(),
                Type::Optional(inner) => Some(*inner),
                _ => None,
            };
        }
        let Expr::Identifier(type_name) = receiver.as_ref() else {
            return None;
        };
        let declared = |methods: &[ast::FunctionDef]| {
            methods.iter().find(|m| &m.name == method).and_then(|m| m.return_type.clone())
        };
        ast_module.items.iter().find_map(|item| match item {
            Node::Class(c) if &c.name == type_name => declared(&c.methods),
            Node::Struct(s) if &s.name == type_name => declared(&s.methods),
            Node::Impl(i) if matches!(&i.target_type, Type::Simple(n) if n == type_name) => declared(&i.methods),
            _ => None,
        })
    }

    fn is_dynamic_init_top_level_stmt(item: &Node, is_entry_stmt: bool, has_main_fn: bool) -> bool {
        match item {
            Node::Expression(Expr::String(_)) => false,
            Node::Expression(Expr::FString { parts, .. })
                if parts.iter().all(|p| matches!(p, ast::FStringPart::Literal(_))) =>
            {
                false
            }
            Node::Expression(Expr::Call { callee, args })
                if is_entry_stmt
                    && has_main_fn
                    && args.is_empty()
                    && matches!(callee.as_ref(), Expr::Identifier(name) if name == "main") =>
            {
                false
            }
            Node::Assignment(_)
            | Node::If(_)
            | Node::Match(_)
            | Node::For(_)
            | Node::While(_)
            | Node::Loop(_)
            | Node::Assert(_)
            | Node::Context(_)
            | Node::With(_)
            | Node::Expression(_) => true,
            _ => false,
        }
    }

    /// Seed static or dynamic initializer metadata for an unflattened module
    /// global materialized under an owner-mangled symbol for a function-body
    /// `use` in `jit_single_unit` mode.
    pub(crate) fn seed_local_use_unflattened_global_init(
        &mut self,
        mangled: &str,
        ty: TypeId,
        item: &Node,
        owner_str: &str,
    ) {
        let init_expr = match item {
            Node::Static(s) => Some(&s.value),
            Node::Const(c) => Some(&c.value),
            Node::Let(l) => l.value.as_ref(),
            _ => None,
        };
        let Some(value) = init_expr else {
            return;
        };
        let mut has_static_init = false;
        if matches!(ty, TypeId::F64 | TypeId::F32) {
            if let Some(fval) = try_const_float_eval(value) {
                let bits = if ty == TypeId::F32 {
                    (fval as f32).to_bits() as i64
                } else {
                    fval.to_bits() as i64
                };
                self.global_init_values.insert(mangled.to_string(), bits);
                has_static_init = true;
            }
        } else if let Some(val) = const_slot_word(&self.module.types, ty, value) {
            self.global_init_values.insert(mangled.to_string(), val);
            has_static_init = true;
        } else if let Expr::String(val) = value {
            self.global_init_strings.insert(mangled.to_string(), val.clone());
            has_static_init = true;
        } else if let Expr::FString { parts, .. } = value {
            if parts.is_empty() {
                self.global_init_strings.insert(mangled.to_string(), String::new());
                has_static_init = true;
            } else if parts.len() == 1 {
                if let ast::FStringPart::Literal(val) = &parts[0] {
                    self.global_init_strings.insert(mangled.to_string(), val.clone());
                    has_static_init = true;
                }
            }
        }
        if !has_static_init {
            record_const_array_init(&mut self.global_init_arrays, mangled, ty, &self.module.types, Some(value));
            record_function_init(&mut self.global_init_functions, mangled, ty, &self.module.types, Some(value));
            record_struct_literal_init(&mut self.global_init_structs, mangled, ty, &self.module.types, value);
            has_static_init = self.global_init_arrays.contains_key(mangled)
                || self.global_init_functions.contains_key(mangled)
                || self.global_init_structs.contains_key(mangled);
        }
        if !has_static_init {
            self.local_use_dynamic_inits
                .push((mangled.to_string(), ty, owner_str.to_string(), value.clone()));
        }
    }

    fn lower_dynamic_module_init(&mut self, ast_module: &Module) -> LowerResult<()> {
        let mut chunks: Vec<(FunctionContext, Vec<HirStmt>)> = Vec::new();
        let mut dyn_ctx = FunctionContext::new(TypeId::VOID);
        let mut dyn_body: Vec<HirStmt> = Vec::new();
        let has_main_fn = ast_module
            .items
            .iter()
            .any(|item| matches!(item, Node::Function(f) if f.name == "main"));
        let has_bdd_examples = has_main_fn
            && simple_parser::test_analyzer::extract_file_test_meta(&ast_module.items, None).total_tests > 0;
        // Flatten owner of the global declared by the current item: the owner
        // marker const immediately preceding it (same rule as
        // `flatten_global_owner::declaration_owners`).
        let mut marked_owner: Option<String> = None;
        let mut marked_stmt_owner: Option<String> = None;
        let mut initialized: Vec<DynamicGlobal> = Vec::new();
        for item in &ast_module.items {
            let declaring_owner = marked_owner.take();
            let stmt_owner = marked_stmt_owner.take();
            if let Node::Const(c) = item {
                if let Some(owner) = c.name.strip_prefix(crate::interpreter::FLATTEN_GLOBAL_OWNER_MARKER_PREFIX) {
                    marked_owner = Some(owner.to_string());
                    continue;
                }
                if let Some(owner) = crate::interpreter::flatten_statement_owner_marker(item) {
                    marked_stmt_owner = Some(owner.to_string());
                    continue;
                }
                if c.name.starts_with(crate::interpreter::FLATTEN_IMPORT_BINDING_MARKER_PREFIX)
                    || c.name.starts_with(crate::interpreter::FLATTEN_MODULE_NAMESPACE_MARKER_PREFIX)
                {
                    continue;
                }
            }
            if (stmt_owner.is_some() || (has_main_fn && !has_bdd_examples))
                && Self::is_dynamic_init_top_level_stmt(item, stmt_owner.is_none(), has_main_fn)
            {
                let lowered = match stmt_owner {
                    Some(owner) => self.lower_node_as_owner(item, owner, &mut dyn_ctx)?,
                    None => self.lower_node(item, &mut dyn_ctx)?,
                };
                dyn_body.extend(lowered);
                if dyn_body.len() >= Self::DYNAMIC_INIT_CHUNK {
                    let full_ctx = std::mem::replace(&mut dyn_ctx, FunctionContext::new(TypeId::VOID));
                    chunks.push((full_ctx, std::mem::take(&mut dyn_body)));
                }
                continue;
            }
            let (name, value): (String, &Expr) = match item {
                Node::Let(l) => match (extract_pattern_name(&l.pattern), l.value.as_ref()) {
                    (Some(n), Some(v)) => (n, v),
                    _ => continue,
                },
                Node::Static(s) => (s.name.clone(), &s.value),
                Node::Const(c) => (c.name.clone(), &c.value),
                _ => continue,
            };
            // Design A.5 raw data items are placed byte images, never
            // runtime-initialized Simple globals.
            if self.module.raw_data_items.iter().any(|raw| raw.name == name) {
                continue;
            }
            let has_static_init = self.global_init_values.contains_key(&name)
                || self.global_init_strings.contains_key(&name)
                || self.global_init_arrays.contains_key(&name)
                || self.global_init_functions.contains_key(&name)
                || self.global_init_structs.contains_key(&name);
            if has_static_init {
                // `val G = imported_fn` is stored as a static fn slot and its
                // initializer is never lowered: judge the reference here, as
                // module-level code of the declaring module.
                if let Expr::Identifier(target) = value {
                    if self.global_init_functions.contains_key(&name) {
                        let owner = self.flatten_global_symbol_owners.get(&name).cloned().flatten().or(declaring_owner);
                        let previous = std::mem::replace(&mut self.current_function_owner, owner);
                        let previous_name = self.current_function_name.take();
                        self.gate_private_fn_ref(target);
                        self.current_function_name = previous_name;
                        self.current_function_owner = previous;
                    }
                }
                continue;
            }
            let global_ty = *self.globals.get(&name).unwrap_or(&TypeId::ANY);
            // Resolve the initializer's own references through the owner
            // of the global it initializes. `flatten_global_symbol_owners`
            // only knows COLLIDING (renamed) globals; every other imported
            // module's global is owned by its marker. Leaving that `None`
            // lowered `val c = imported_fn(0)` as if the entry file wrote it,
            // so the importer's own `use` was ignored ("<entry file> neither
            // defines nor imports it").
            let initializer_owner =
                self.flatten_global_symbol_owners.get(&name).cloned().flatten().or(declaring_owner);
            let previous_owner = std::mem::replace(&mut self.current_function_owner, initializer_owner.clone());
            let previous_type_scope = self.enter_flatten_struct_scope();
            let hir_val = self.lower_expr(value, &mut dyn_ctx);
            self.module.types.replace_scope_aliases(previous_type_scope);
            self.current_function_owner = previous_owner;
            let hir_val = hir_val?;
            let mut reads = Vec::new();
            collect_global_reads(&hir_val, &mut reads);
            initialized.push(DynamicGlobal {
                name: name.clone(),
                owner: initializer_owner,
                reads,
            });
            // Codegen decides whether a global's backing data is writable
            // by consulting `dynamic_init_globals` (mirrors the same
            // check for global_init_strings/arrays/functions/structs) --
            // a `val`-declared global with no other recognized init shape
            // otherwise gets emitted as read-only data, and the store
            // below would fault at runtime.
            self.module.dynamic_init_globals.insert(name.clone());
            dyn_body.push(HirStmt::Assign {
                target: HirExpr {
                    kind: HirExprKind::Global(name),
                    ty: global_ty,
                },
                value: hir_val,
            });
            if dyn_body.len() >= Self::DYNAMIC_INIT_CHUNK {
                let full_ctx = std::mem::replace(&mut dyn_ctx, FunctionContext::new(TypeId::VOID));
                chunks.push((full_ctx, std::mem::take(&mut dyn_body)));
            }
        }
        if !self.local_use_unflattened_functions.is_empty() || !self.local_use_dynamic_inits.is_empty() {
            for (name, ty) in &self.local_fn_emitted_globals {
                self.globals.entry(name.clone()).or_insert(*ty);
            }
            while !self.local_use_unflattened_functions.is_empty() {
                let queued = std::mem::take(&mut self.local_use_unflattened_functions);
                for (owner_str, func_def) in queued {
                    let previous_owner = std::mem::replace(&mut self.current_function_owner, Some(owner_str));
                    let previous_type_scope = self.enter_flatten_struct_scope();
                    let lowered = self.lower_function(&func_def, None);
                    self.module.types.replace_scope_aliases(previous_type_scope);
                    self.current_function_owner = previous_owner;
                    let hir_func = lowered?;
                    self.module.functions.push(hir_func);
                }
            }
        }
        let local_use_dynamic_inits = std::mem::take(&mut self.local_use_dynamic_inits);
        for (mangled, global_ty, owner_str, value) in local_use_dynamic_inits {
            let previous_owner = std::mem::replace(&mut self.current_function_owner, Some(owner_str));
            let previous_type_scope = self.enter_flatten_struct_scope();
            let hir_val = self.lower_expr(&value, &mut dyn_ctx);
            self.module.types.replace_scope_aliases(previous_type_scope);
            self.current_function_owner = previous_owner;
            let hir_val = hir_val?;
            self.module.dynamic_init_globals.insert(mangled.clone());
            dyn_body.push(HirStmt::Assign {
                target: HirExpr {
                    kind: HirExprKind::Global(mangled),
                    ty: global_ty,
                },
                value: hir_val,
            });
            if dyn_body.len() >= Self::DYNAMIC_INIT_CHUNK {
                let full_ctx = std::mem::replace(&mut dyn_ctx, FunctionContext::new(TypeId::VOID));
                chunks.push((full_ctx, std::mem::take(&mut dyn_body)));
            }
        }
        refuse_early_global_reads(&initialized)?;
        if !dyn_body.is_empty() {
            chunks.push((dyn_ctx, dyn_body));
        }
        if std::env::var("SIMPLE_WRITEFIX_DEBUG").is_ok() {
            let total: usize = chunks.iter().map(|(_, body)| body.len()).sum();
            eprintln!("[writefix] dyn_body.len()={} chunks={}", total, chunks.len());
        }
        if chunks.is_empty() {
            return Ok(());
        }
        if chunks.len() == 1 {
            let (ctx, mut body) = chunks.pop().expect("one chunk");
            body.push(HirStmt::Return(None));
            let init = self.dynamic_init_function("__module_init_dynamic".to_string(), ctx.locals, body);
            self.module.functions.push(init);
            return Ok(());
        }
        let mut root_body: Vec<HirStmt> = Vec::with_capacity(chunks.len() + 1);
        for (index, (ctx, mut body)) in chunks.into_iter().enumerate() {
            let part_name = format!("__dyninit_part_{index}");
            body.push(HirStmt::Return(None));
            let part = self.dynamic_init_function(part_name.clone(), ctx.locals, body);
            self.module.functions.push(part);
            root_body.push(HirStmt::Expr(HirExpr {
                kind: HirExprKind::Call {
                    func: Box::new(HirExpr {
                        kind: HirExprKind::Global(part_name),
                        ty: TypeId::ANY,
                    }),
                    args: Vec::new(),
                },
                ty: TypeId::VOID,
            }));
        }
        root_body.push(HirStmt::Return(None));
        let root = self.dynamic_init_function("__module_init_dynamic".to_string(), Vec::new(), root_body);
        self.module.functions.push(root);
        Ok(())
    }

    fn dynamic_init_function(&self, name: String, locals: Vec<crate::hir::LocalVar>, body: Vec<HirStmt>) -> HirFunction {
        HirFunction {
            name,
            span: None,
            params: Vec::new(),
            locals,
            return_type: TypeId::VOID,
            body,
            visibility: ast::Visibility::Internal,
            contract: None,
            is_pure: false,
            inject: false,
            concurrency_mode: ConcurrencyMode::Actor,
            module_path: self.module.name.clone().unwrap_or_default(),
            attributes: Vec::new(),
            effects: Vec::new(),
            layout_hint: None,
            verification_mode: VerificationMode::Unverified,
            is_ghost: false,
            is_sync: true,
            has_suspension: false,
            generic_params: Vec::new(),
            generic_bounds: Vec::new(),
        }
    }

    pub fn lower_module(self, ast_module: &Module) -> LowerResult<HirModule> {
        self.lower_module_with_return_types(ast_module)
            .map(|(module, _)| module)
    }

    /// E1003-class verdicts (structured callable results and tagged diagnostics)
    /// are collected across the whole second module pass instead of aborting
    /// the pass at the first hit, so independent type errors in later
    /// functions are reported before the compile fails. Every other lowering
    /// error keeps aborting the pass immediately.
    /// doc/08_tracking/bug/db/seed_lowering_reports_only_first_type_error_2026-11-26.sdn
    fn is_collected_type_error(error: &LowerError) -> bool {
        matches!(error, LowerError::CallableResultMismatch(_))
            || matches!(error, LowerError::Unsupported(message) if message.starts_with(LOWERING_TYPE_ERROR_TAG))
    }

    /// Lower one function body for the second module pass. An E1003-class
    /// type error is pushed into `type_errors` (and the function skipped)
    /// instead of aborting the pass; every other error aborts as before —
    /// after printing everything collected so far, so an E1003 is reported
    /// no matter which verdict stops the pass. The module pass then fails
    /// with the FIRST collected error after printing the rest, so the
    /// returned error and the exit status are identical to the historical
    /// first-error-only behaviour — only completeness changes.
    fn lower_function_collecting_type_errors(
        &mut self,
        f: &ast::FunctionDef,
        owner_type: Option<&str>,
        type_errors: &mut Vec<CollectedTypeError>,
    ) -> LowerResult<Option<HirFunction>> {
        match self.lower_function(f, owner_type) {
            Ok(hir_func) => Ok(Some(hir_func)),
            Err(error) if Self::is_collected_type_error(&error) => {
                let file = self
                    .current_file
                    .as_ref()
                    .map(|path| path.display().to_string())
                    .unwrap_or_default();
                type_errors.push(CollectedTypeError { file, error });
                Ok(None)
            }
            Err(error) => {
                Self::report_collected_type_errors(type_errors, false);
                Err(error)
            }
        }
    }

    /// Print collected E1003 verdicts that would otherwise be lost. The
    /// end-of-pass path skips the first (`skip_first`: the driver prints it
    /// as the primary error); the abort path prints all of them because the
    /// primary error there is the aborting non-E1003 verdict.
    fn report_collected_type_errors(type_errors: &[CollectedTypeError], skip_first: bool) {
        for extra in type_errors.iter().skip(if skip_first { 1 } else { 0 }) {
            eprintln!("error: semantic: {}: HIR lowering: {}", extra.file, extra.error);
        }
    }

    /// Terminate a module pass that collected E1003-class type errors: print
    /// every one after the first in the same shape the driver prints the
    /// first (`semantic: <file>: HIR lowering: ...`), then return the first
    /// error. `None` when nothing was collected.
    fn fail_with_collected_type_errors(type_errors: Vec<CollectedTypeError>) -> Option<LowerError> {
        Self::report_collected_type_errors(&type_errors, true);
        type_errors.into_iter().next().map(|first| first.error)
    }

    /// Preserve resolved callable result types for separately compiled modules.
    /// These TypeIds belong to the returned module's registry; re-resolving the
    /// project AST annotations in codegen would lose aliases and owner identity.
    pub(crate) fn lower_module_with_return_types(
        mut self,
        ast_module: &Module,
    ) -> LowerResult<(HirModule, HashMap<String, TypeId>)> {
        self.entry_is_script = self.is_script_file();
        // Hoist nested type definitions (e.g. `class Foo:` defined inside an
        // SPipe `it` block) to module scope so the rest of the lowering
        // pipeline registers them as if they were authored at the top level.
        // See `nested_def_hoist.rs` for the rules and rationale.
        let hoisted = super::nested_def_hoist::module_with_hoisted_defs(ast_module);
        let ast_module: &Module = hoisted.as_ref().unwrap_or(ast_module);
        super::validation::validate_trait_impl_arity(ast_module)?;
        super::validation::validate_no_duplicate_impl_methods(ast_module)?;
        // Same-named globals of different flattened modules get owner-exact
        // symbols before any registration (see `flatten_global_owner.rs`).
        self.flatten_all_global_owners = super::flatten_global_owner::all_global_owners(&ast_module.items);
        self.flatten_const_literals = super::flatten_global_owner::const_literal_census(&ast_module.items);
        let qualified = self.qualify_flattened_globals(ast_module);
        let ast_module: &Module = qualified.as_ref().unwrap_or(ast_module);

        self.module.name = ast_module.name.clone();
        // Codegen-side consumer of the flattened import-binding markers, so
        // `use m.{f as g}` resolves `g` instead of emitting an unresolved
        // external symbol. Must run before any expression is lowered.
        self.collect_flattened_import_aliases(ast_module);
        self.validate_user_type_declarations(ast_module)?;
        // Same-named structs/classes of different flattened modules get
        // owner-exact identities (needs the import bindings collected above).
        let qualified_structs = self.qualify_flattened_structs(ast_module);
        let ast_module: &Module = qualified_structs.as_ref().unwrap_or(ast_module);
        self.collect_fn_param_defaults(ast_module);
        self.collect_own_declared_function_names(ast_module);
        self.collect_trait_implementor_names(ast_module);

        // Pass 0: Pre-register all struct/class/enum names to allow self-referential types
        // This registers placeholders so types can reference each other
        for item in &ast_module.items {
            match item {
                Node::Struct(s) => {
                    // Register placeholder struct so it can be referenced by other types
                    self.module.types.register_named(
                        s.name.clone(),
                        HirType::Struct {
                            name: s.name.clone(),
                            fields: vec![],
                            has_snapshot: false,
                            generic_params: s.generic_params.clone(),
                            is_generic_template: s.is_generic_template,
                            type_bindings: std::collections::HashMap::new(),
                        },
                    );
                }
                Node::Class(c) => {
                    // Register placeholder for class (uses Struct internally)
                    self.module.types.register_named(
                        c.name.clone(),
                        HirType::Struct {
                            name: c.name.clone(),
                            fields: vec![],
                            has_snapshot: false,
                            generic_params: c.generic_params.clone(),
                            is_generic_template: c.is_generic_template,
                            type_bindings: std::collections::HashMap::new(),
                        },
                    );
                }
                Node::Enum(e) => {
                    // Register placeholder enum so it can be referenced by other types
                    self.module.types.register_named(
                        e.name.clone(),
                        HirType::Enum {
                            name: e.name.clone(),
                            variants: vec![],
                            generic_params: e.generic_params.clone(),
                            is_generic_template: e.is_generic_template,
                            type_bindings: std::collections::HashMap::new(),
                        },
                    );
                }
                Node::Actor(a) => {
                    // Register placeholder for actor (uses Struct internally, like class)
                    self.module.types.register_named(
                        a.name.clone(),
                        HirType::Struct {
                            name: a.name.clone(),
                            fields: vec![],
                            has_snapshot: false,
                            generic_params: vec![],
                            is_generic_template: false,
                            type_bindings: std::collections::HashMap::new(),
                        },
                    );
                }
                Node::Trait(t) => {
                    self.module.types.register_alias(t.name.clone(), TypeId::ANY);
                }
                _ => {}
            }
        }

        // Pass 0.5a: Pre-register type NAMES from ALL imported modules as empty placeholders.
        // This is the first half of a two-pass import loading strategy that fixes
        // cross-module type ordering bugs. For example, if dom.spl defines
        // `BeDomNode { style: StyleProps }` and StyleProps is in css.spl,
        // pre-registering ensures StyleProps exists when BeDomNode's fields
        // are resolved in Pass 0.5b.
        // `export use m.*` re-exports a module AND imports it here; it was
        // matched by neither pass, so every type reached only that way stayed
        // unregistered and `resolve_type` degraded it to ANY under
        // `lenient_types`. That erasure is what made `CompileContext.create`
        // (driver_types.spl, whose only route to `CompileOptions` is
        // `export use compiler.common.driver_core_types.*`) resolve field
        // indices through the receiver-blind "most fields wins" fallback and
        // read `mcdc_owner_bytes` at MirLowering's index 26 (0xd0) instead of
        // CompilerConfig's 10 (0x50) -- past the end of a 112-byte object.
        // Pass 0.5a + 0.5b: Pre-register imported type names, then load full
        // imported types before declaration registration.
        self.load_module_pass_imports(&ast_module.items)?;

        // Pass 0.5c: upgrade imported return types that resolved to ANY before
        // their home module was loaded (now that all imports are registered).
        self.populate_global_fn_return_types();

        // Pass 0.5d: Pre-register TypeAlias / ClassAlias chains in fixpoint order
        // so forward-declared aliases (`type Num2 = Num1; type Num1 = i64`,
        // `alias P2 = P1; alias P1 = Point`) resolve before struct/fn signatures
        // and mutual alias cycles are rejected deterministically.
        {
            let mut alias_edges: std::collections::HashMap<&str, &str> = std::collections::HashMap::new();
            let mut pending_type_aliases: Vec<&ast::TypeAliasDef> = Vec::new();
            for item in &ast_module.items {
                match item {
                    Node::TypeAlias(ta) => {
                        if let ast::Type::Simple(target) = &ta.ty {
                            if target == &ta.name {
                                return Err(LowerError::Unsupported(format!("cyclic type alias `{}`", ta.name)));
                            }
                            alias_edges.insert(ta.name.as_str(), target.as_str());
                        }
                        pending_type_aliases.push(ta);
                    }
                    Node::ClassAlias(ca) => {
                        if ca.name == ca.target {
                            return Err(LowerError::Unsupported(format!("cyclic type alias `{}`", ca.name)));
                        }
                        alias_edges.insert(ca.name.as_str(), ca.target.as_str());
                    }
                    _ => {}
                }
            }
            for (&start, &first_target) in &alias_edges {
                let mut cur = first_target;
                let mut visited = std::collections::HashSet::new();
                visited.insert(start);
                while let Some(&next) = alias_edges.get(cur) {
                    if !visited.insert(cur) {
                        return Err(LowerError::Unsupported(format!("cyclic type alias `{}`", start)));
                    }
                    cur = next;
                }
                if visited.contains(cur) {
                    return Err(LowerError::Unsupported(format!("cyclic type alias `{}`", start)));
                }
            }
            while !pending_type_aliases.is_empty() {
                let mut next_pending: Vec<&ast::TypeAliasDef> = Vec::new();
                let mut progressed = false;
                for ta in pending_type_aliases {
                    if self.resolve_type(&ta.ty).is_ok() {
                        self.register_type_alias(ta)?;
                        progressed = true;
                    } else {
                        next_pending.push(ta);
                    }
                }
                if !progressed {
                    // Let remaining unresolved aliases report their exact error in Pass 1
                    // (or if they reference a later bitfield/unit registered in Pass 1).
                    break;
                }
                pending_type_aliases = next_pending;
            }
            for item in &ast_module.items {
                if let Node::ClassAlias(ca) = item {
                    let mut cur = ca.target.as_str();
                    while let Some(&next) = alias_edges.get(cur) {
                        cur = next;
                    }
                    let alias_ty = ca
                        .target_type
                        .clone()
                        .unwrap_or_else(|| ast::Type::Simple(cur.to_string()));
                    if let Ok(base_type) = self.resolve_type(&alias_ty) {
                        if base_type != TypeId::ANY {
                            self.module.types.register_alias(ca.name.clone(), base_type);
                        }
                    }
                }
            }
        }

        // First pass: collect type and function declarations (with full field resolution)
        for item in &ast_module.items {
            self.register_declarations_from_node(item)?;
        }

        // Continue with rest of lowering...
        for item in &ast_module.items {
            match item {
                // These were already registered in first pass
                Node::Struct(_)
                | Node::Function(_)
                | Node::Class(_)
                | Node::Enum(_)
                | Node::Mixin(_)
                | Node::TypeAlias(_)
                | Node::Trait(_)
                | Node::Actor(_) => {}
                Node::Bitfield(bf) => {
                    let bitfield_type_id = self.register_bitfield(bf)?;
                    self.globals.insert(bf.name.clone(), bitfield_type_id);
                    self.local_globals.insert(bf.name.clone());
                }
                // Other node types
                Node::Impl(_)
                | Node::Extern(_)
                | Node::ExternClass(_)
                | Node::Macro(_)
                | Node::Unit(_)
                | Node::UnitFamily(_)
                | Node::InterfaceBinding(_) => {}
                Node::Let(_)
                | Node::Const(_)
                | Node::Static(_)
                | Node::Assignment(_)
                | Node::Return(_)
                | Node::If(_)
                | Node::Match(_)
                | Node::For(_)
                | Node::While(_)
                | Node::Loop(_)
                | Node::Break(_)
                | Node::Continue(_)
                | Node::Assert(_)
                | Node::Assume(_)
                | Node::Admit(_)
                | Node::ProofHint(_)
                | Node::Calc(_)
                | Node::Context(_)
                | Node::With(_)
                | Node::Expression(_) => {}
                Node::ModDecl(_)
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
                | Node::CompoundUnit(_)
                | Node::HandlePool(_)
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
                | Node::LiteralFunction(_)
                | Node::LeanBlock(_)
                | Node::ClassAlias(_)
                | Node::FunctionAlias(_)
                | Node::Pass(_)
                | Node::Skip(_)
                | Node::Guard(_)
                | Node::Defer(_)
                | Node::ErrDefer(_)
                | Node::InlineAsm(_)
                | Node::Newtype(_)
                | Node::Extend(_)
                | Node::DomainBlock(_) => {}
            }
        }

        // Resolve forward-declared ClassAlias targets and reject alias cycles now
        // that all nominal declarations and function aliases have been registered.
        for item in &ast_module.items {
            match item {
                Node::ClassAlias(ca) => {
                    let mut cur = ca.target.as_str();
                    let mut visited = std::collections::HashSet::new();
                    visited.insert(ca.name.as_str());
                    while let Some(next) = self.type_aliases.get(cur) {
                        if !visited.insert(cur) {
                            return Err(LowerError::Unsupported(format!("cyclic type alias `{}`", ca.name)));
                        }
                        cur = next.as_str();
                    }
                    let alias_ty = ca
                        .target_type
                        .clone()
                        .unwrap_or_else(|| ast::Type::Simple(cur.to_string()));
                    if let Ok(base_type) = self.resolve_type(&alias_ty) {
                        if base_type != TypeId::ANY {
                            self.module.types.register_alias(ca.name.clone(), base_type);
                        }
                    }
                }
                Node::FunctionAlias(fa) => {
                    let Some(terminal) = self.resolve_function_alias(&fa.name).map(str::to_string) else {
                        return Err(LowerError::Unsupported(format!("cyclic function alias `{}`", fa.name)));
                    };
                    let is_known_builtin = matches!(
                        terminal.as_str(),
                        "print" | "eprint" | "len" | "sqrt" | "floor" | "ceil" | "abs" | "exit" | "panic" | "str" | "int" | "float" | "bool" | "assert"
                    );
                    let target_exists = is_known_builtin
                        || self.globals.contains_key(&terminal)
                        || self.declared_function_value_types.contains_key(&terminal)
                        || self.imported_function_names.contains(&terminal)
                        || self.extern_fn_names.contains(&terminal)
                        || self.method_return_types.contains_key(&terminal)
                        || self.own_declared_function_names.contains(&terminal);
                    if !target_exists {
                        return Err(LowerError::Unsupported(format!(
                            "unresolved function alias target `{}` for `{}`",
                            terminal, fa.name
                        )));
                    }
                }
                _ => {}
            }
        }

        // Pre-register method return types (before lowering bodies)
        for item in &ast_module.items {
            match item {
                Node::Function(f) => {
                    let ret_ty = self.resolve_type_opt(&f.return_type).unwrap_or(TypeId::ANY);
                    self.method_return_types.insert(f.name.clone(), ret_ty);
                    // Local declarations override imported/global names, including
                    // unannotated returns (Any must not inherit a trait owner).
                    let dispatch = f.return_type.as_ref().and_then(|t| self.declared_trait_dispatch(t));
                    self.declared_function_returns.insert(f.name.clone(), dispatch);
                    if f.generic_params.is_empty()
                        && !f.params.is_empty()
                        && !f.params.iter().any(|p| p.variadic)
                        && ret_ty != TypeId::ANY
                    {
                        let min_arity = f.params.iter().filter(|p| p.default.is_none()).count();
                        let max_arity = f.params.len();
                        let first_param_ty = self.signature_param_type(f.params[0].ty.as_ref());
                        let sig = (min_arity, max_arity, first_param_ty, ret_ty);
                        self.local_free_fn_ufcs_sigs
                            .entry(f.name.clone())
                            .and_modify(|slot| *slot = None)
                            .or_insert(Some(sig));
                    } else {
                        self.local_free_fn_ufcs_sigs.insert(f.name.clone(), None);
                    }
                }
                Node::Class(c) => {
                    for method in &c.methods {
                        let ret_ty = self.resolve_type_opt(&method.return_type).unwrap_or(TypeId::ANY);
                        let qualified = format!("{}.{}", c.name, method.name);
                        self.method_return_types.insert(qualified, ret_ty);
                    }
                }
                Node::Struct(s) => {
                    for method in &s.methods {
                        let ret_ty = self.resolve_type_opt(&method.return_type).unwrap_or(TypeId::ANY);
                        let qualified = format!("{}.{}", s.name, method.name);
                        self.method_return_types.insert(qualified, ret_ty);
                    }
                }
                // Enum BODY methods (`enum SdnValue: ... fn get(self, k) -> SdnValue?`)
                // were the one method-carrying declaration missing from this
                // table. Their bodies are lowered (second pass below, and
                // `globals` gets `Enum.method` in pass 0.5), but with no
                // `method_return_types` entry `lookup_method_return_type` on
                // a KNOWN enum receiver answered ANY, so `case Some(x)` over
                // `v.get(k)` bound `x: ANY` and the next `x.get(k2)` became a
                // bare erased-receiver call that codegen routes to
                // `rt_index_get` (nil on a user enum) instead of the user
                // method. Same file, no imports, no parser needed.
                // doc/08_tracking/bug/jit_option_of_enum_payload_double_unwrap_2026-08-24.md
                // (## Second defect)
                Node::Enum(e) => {
                    for method in &e.methods {
                        let ret_ty = self.resolve_type_opt(&method.return_type).unwrap_or(TypeId::ANY);
                        let qualified = format!("{}.{}", e.name, method.name);
                        self.method_return_types.insert(qualified, ret_ty);
                    }
                }
                Node::Actor(a) => {
                    for method in &a.methods {
                        let ret_ty = self.resolve_type_opt(&method.return_type).unwrap_or(TypeId::ANY);
                        let qualified = format!("{}.{}", a.name, method.name);
                        self.method_return_types.insert(qualified, ret_ty);
                    }
                }
                Node::Impl(impl_block) => {
                    let type_name = Self::impl_target_type_name(&impl_block.target_type);
                    if let Some(type_name) = type_name {
                        let saved_scope = self.enter_impl_signature_scope(impl_block, &type_name);
                        let impl_method_names: std::collections::HashSet<&str> =
                            impl_block.methods.iter().map(|m| m.name.as_str()).collect();
                        for method in &impl_block.methods {
                            let ret_ty = self.resolve_type_opt(&method.return_type).unwrap_or(TypeId::ANY);
                            let qualified = format!("{}.{}", type_name, method.name);
                            self.method_return_types.insert(qualified, ret_ty);
                        }

                        // Also register return types for inherited (non-overridden)
                        // trait default methods, so calls to them resolve their real
                        // return type instead of falling back to ANY.
                        if let Some(ref trait_name) = impl_block.trait_name {
                            let imported_trait_def = self.select_impl_trait_or_imported(
                                &ast_module.items,
                                trait_name,
                                &impl_method_names,
                                &impl_block.methods,
                            );
                            if let Some((selected_trait, _)) = imported_trait_def {
                                let trait_def = super::trait_impl_conformance::resolve_conforming_trait(
                                    &ast_module.items,
                                    &selected_trait,
                                    trait_name,
                                    &type_name,
                                    &impl_method_names,
                                    &impl_block.methods,
                                )
                                .unwrap_or(&selected_trait);
                                for default_method in &trait_def.methods {
                                    if default_method.is_abstract
                                        || impl_method_names.contains(default_method.name.as_str())
                                    {
                                        continue;
                                    }
                                    let ret_ty = self
                                        .resolve_type_opt(&default_method.return_type)
                                        .unwrap_or(TypeId::ANY);
                                    let qualified = format!("{}.{}", type_name, default_method.name);
                                    self.method_return_types.insert(qualified, ret_ty);
                                }
                            }
                        }
                        self.restore_impl_signature_scope(saved_scope);
                    }
                }
                _ => {}
            }
        }

        self.collect_inherited_default_rows(&ast_module.items);
        self.refine_module_global_types(ast_module);
        Self::reject_unsound_field_defaults(ast_module)?;

        // Second pass: lower function bodies and class/struct methods.
        // E1003-class type errors are collected (not propagated) so every
        // independent one is reported before the pass fails with the first;
        // see `lower_function_collecting_type_errors`.
        let mut type_errors: Vec<CollectedTypeError> = Vec::new();
        for item in &ast_module.items {
            match item {
                Node::Function(f) => {
                    if let Some(hir_func) = self.lower_function_collecting_type_errors(f, None, &mut type_errors)? {
                        self.module.functions.push(hir_func);
                    }
                }
                Node::Class(c) => {
                    // Lower class methods with type invariant injection
                    self.lower_methods_with_generics(&c.methods, Some(&c.name), &c.generic_params, &mut type_errors)?;

                    // Lower mixin methods applied to this class
                    for mixin_ref in &c.mixins {
                        if let Some(mixin_decl) = ast_module.items.iter().find_map(|item| {
                            if let Node::Mixin(m) = item {
                                if m.name == mixin_ref.name {
                                    Some(m)
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        }) {
                            // Lower mixin methods for this class
                            for method in &mixin_decl.methods {
                                if let Some(hir_func) =
                                    self.lower_function_collecting_type_errors(method, Some(&c.name), &mut type_errors)?
                                {
                                    self.module.functions.push(hir_func);
                                }
                            }
                        }
                    }
                    self.record_class_with_trait_impls(c, &ast_module.items, &mut type_errors)?;
                }
                Node::Struct(s) => {
                    // Lower struct methods with type invariant injection
                    self.lower_methods_with_generics(&s.methods, Some(&s.name), &s.generic_params, &mut type_errors)?;
                    // `struct Name(Trait):` (parser-synthesised `implements`
                    // attribute): record the trait impl exactly as an
                    // `impl Trait for Name` block would, so the struct gets a
                    // vtable (its runtime type identity for erased-receiver
                    // dispatch in the JIT) and default methods it does not
                    // override are lowered against it.
                    if let Some(trait_name) = struct_implements_trait(s) {
                        let type_id = self
                            .resolve_type(&simple_parser::ast::Type::Simple(s.name.clone()))
                            .unwrap_or(TypeId::ANY);
                        let mut methods_map = HashMap::new();
                        let implementation_methods = implicit_struct_trait_methods(
                            s, &ast_module.items, &self.flatten_owner_import_bindings)?;
                        let own: std::collections::HashSet<&str> = implementation_methods
                            .iter().map(|(m, _)| m.name.as_str()).collect();
                        for (method, symbol) in &implementation_methods {
                            methods_map.insert(method.name.clone(), symbol.clone());
                        }
                        {
                            let struct_owner = declaration_owner(&s.attributes, &s.methods);
                            let selected_ast_trait = select_implicit_struct_trait(
                                &ast_module.items, &trait_name,
                                struct_owner.as_deref(),
                                &self.flatten_owner_import_bindings,
                            );
                            // Per-file native lowering loads imported declarations through
                            // the resolver without copying Node::Trait into this AST. Use
                            // the SAME retained declaration/alias authority as dispatch.
                            // Never let that fallback override a local/flattened ambiguity.
                            let imported_trait = if selected_ast_trait.is_none()
                                && struct_owner.is_none()
                                && !ast_module.items.iter().any(|item|
                                    matches!(item, Node::Trait(t) if t.name == trait_name))
                            {
                                self.trait_declaration_for_current_owner(&trait_name)
                            } else { None };
                            let trait_def = selected_ast_trait.cloned()
                                .or_else(|| imported_trait.as_ref().map(|t| t.declaration.clone()))
                                .ok_or_else(|| LowerError::Unsupported(format!(
                                "implicit trait implementation {} for {} has missing or ambiguous trait owner",
                                trait_name, s.name)))?;
                            // Keep the existing register_trait direct-slot contract here.
                            // Inherited-slot publication is a separate owner limitation;
                            // this repair must not reject previously accepted supertraits.
                            for required in &trait_def.methods {
                                if required.is_abstract && !own.contains(required.name.as_str()) {
                                    return Err(LowerError::Unsupported(format!(
                                        "implicit trait implementation {} for {} lacks required method {}",
                                        trait_name, s.name, required.name)));
                                }
                            }
                            for default_method in &trait_def.methods {
                                if default_method.is_abstract || own.contains(default_method.name.as_str()) {
                                    continue;
                                }
                                let previous_file = self.current_file.clone();
                                if let Some(declaration) = &imported_trait {
                                    self.current_file = Some(declaration.source_file.clone());
                                }
                                let lowered = self.lower_function_collecting_type_errors(
                                    default_method,
                                    Some(&s.name),
                                    &mut type_errors,
                                );
                                self.current_file = previous_file;
                                if let Some(hir_func) = lowered? {
                                    self.module.functions.push(hir_func);
                                }
                                methods_map.insert(
                                    default_method.name.clone(),
                                    format!("{}.{}", s.name, default_method.name),
                                );
                            }
                        }
                        self.module.impls.push(crate::hir::HirImpl {
                            type_id,
                            trait_id: None,
                            trait_name: Some(trait_name),
                            type_name: s.name.clone(),
                            methods: methods_map,
                        });
                    }
                }
                Node::Enum(e) => {
                    self.lower_methods_with_generics(&e.methods, Some(&e.name), &e.generic_params, &mut type_errors)?;
                }
                Node::Actor(a) => {
                    // Lower actor methods (actors are lowered like classes)
                    for method in &a.methods {
                        if let Some(hir_func) =
                            self.lower_function_collecting_type_errors(method, Some(&a.name), &mut type_errors)?
                        {
                            self.module.functions.push(hir_func);
                        }
                    }
                }
                Node::Impl(impl_block) => {
                    self.lower_impl_block(impl_block, &ast_module.items, true, &mut type_errors)?;
                }
                _ => {}
            }
        }
        if let Some(first_type_error) = Self::fail_with_collected_type_errors(type_errors) {
            return Err(first_type_error);
        }

        // Module-init dynamic pass (chunked; see lower_dynamic_module_init).
        // Runs before copying `self.globals` so any glob-imported private global
        // promoted during top-level dynamic init is included in `self.module.globals`.
        self.lower_dynamic_module_init(ast_module)?;

        // Copy global variables from HashMap to module's globals Vec.
        // Sort by name for deterministic output regardless of HashMap iteration order.
        let mut all_globals = self.globals.clone();
        for (name, ty) in &self.local_fn_emitted_globals {
            all_globals.entry(name.clone()).or_insert(*ty);
        }
        let mut sorted_globals: Vec<_> = all_globals.iter().collect();
        sorted_globals.sort_by_key(|(name, _)| *name);
        for (name, ty) in sorted_globals {
            self.module.globals.push((name.clone(), *ty));
        }

        // Copy compile-time constant init values to HirModule for codegen
        self.module.global_init_values = self.global_init_values.clone();
        self.module.global_init_strings = self.global_init_strings.clone();
        self.module.global_init_arrays = self.global_init_arrays.clone();
        self.module.global_init_functions = self.global_init_functions.clone();
        self.module.global_init_structs = self.global_init_structs.clone();

        // Copy local globals set to HirModule for codegen linkage decisions
        self.module.local_globals = self.local_globals.clone();
        self.module.immutable_globals = self.immutable_globals.clone();

        // Copy extern function names to HirModule for codegen
        self.module.extern_fn_names = self.extern_fn_names.clone();
        self.module.imported_function_names = self.imported_function_names.clone();
        self.module.imported_readonly_params = self
            .imported_readonly_params
            .iter()
            .filter(|(_, row)| row.iter().any(|&b| b))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();

        // Third pass: lower AOP constructs (#1000-1050)
        self.lower_aop_constructs(ast_module)?;

        // New pass: collect Lean 4 blocks for verification
        self.lower_lean_blocks(ast_module);

        // New pass: collect raw top-level domain blocks for future semantic passes
        self.lower_domain_blocks(ast_module);

        // Fourth pass: lower import statements for dependency tracking AND load types
        for item in &ast_module.items {
            if let Node::UseStmt(use_stmt) = item {
                let import = self.lower_import(
                    &use_stmt.path,
                    &use_stmt.target,
                    use_stmt.is_type_only,
                    use_stmt.is_lazy,
                );
                self.module.imports.push(import);
            }
        }

        // Fifth pass: validate sync→async calls (async validation design decision #3)
        self.validate_sync_async_calls()?;

        // Sixth pass: apply Promise auto-wrapping for async functions (design decision #2)
        let mut type_checker = crate::type_check::TypeChecker::new();
        type_checker.apply_promise_wrapping(&mut self.module)?;

        // Seventh pass: check for lifetime violations (E2001-E2006)
        if self.lifetime_context.has_violations() {
            let violations = self.lifetime_context.violations().to_vec();
            if violations.len() == 1 {
                return Err(LowerError::LifetimeViolation(violations.into_iter().next().unwrap()));
            } else {
                return Err(LowerError::LifetimeViolations(violations));
            }
        }

        // Eighth pass: in strict mode (Rust-level safety), memory warnings become errors
        if self.memory_warnings.is_strict() && self.memory_warnings.has_warnings() {
            let first_warning = self.memory_warnings.warnings().first().unwrap();
            return Err(LowerError::MemorySafetyViolation {
                code: first_warning.code,
                message: format!(
                    "{}{}{} at {}:{}",
                    first_warning.code.description(),
                    first_warning
                        .name
                        .as_ref()
                        .map(|n| format!(" ({})", n))
                        .unwrap_or_default(),
                    first_warning
                        .context
                        .as_ref()
                        .map(|c| format!(": {}", c))
                        .unwrap_or_default(),
                    first_warning.span.line,
                    first_warning.span.column
                ),
                span: first_warning.span,
                all_warnings: std::mem::take(&mut self.memory_warnings),
            });
        }

        // Absence keeps codegen's existing builtin inference available; ANY
        // placeholders are not authoritative result-type declarations.
        self.method_return_types.retain(|_, ty| *ty != TypeId::ANY);
        self.backfill_unimported_value_struct_metadata();
        self.judge_pending_uninferred_uses()?;
        self.judge_pending_fn_result_checks()?;
        super::super::lenient_global_diag::record_batch_for_link_diagnostics(&self.lenient_globals);
        ensure_struct_array_types(&mut self.module);
        Ok((self.module, self.method_return_types))
    }

    /// Lower an AST module to HIR and return warnings along with the module
    pub fn lower_module_with_warnings(mut self, ast_module: &Module) -> LowerResult<super::super::LoweringOutput> {
        self.entry_is_script = self.is_script_file();
        // Hoist nested type definitions to module scope (see `lower_module`).
        let hoisted = super::nested_def_hoist::module_with_hoisted_defs(ast_module);
        let ast_module: &Module = hoisted.as_ref().unwrap_or(ast_module);
        super::validation::validate_trait_impl_arity(ast_module)?;
        super::validation::validate_no_duplicate_impl_methods(ast_module)?;
        // Same-named globals of different flattened modules get owner-exact
        // symbols before any registration (see `flatten_global_owner.rs`).
        self.flatten_all_global_owners = super::flatten_global_owner::all_global_owners(&ast_module.items);
        self.flatten_const_literals = super::flatten_global_owner::const_literal_census(&ast_module.items);
        let qualified = self.qualify_flattened_globals(ast_module);
        let ast_module: &Module = qualified.as_ref().unwrap_or(ast_module);

        // Perform all lowering passes
        self.module.name = ast_module.name.clone();
        // Codegen-side consumer of the flattened import-binding markers, so
        // `use m.{f as g}` resolves `g` instead of emitting an unresolved
        // external symbol. Must run before any expression is lowered.
        self.collect_flattened_import_aliases(ast_module);
        self.validate_user_type_declarations(ast_module)?;
        // Same-named structs/classes of different flattened modules get
        // owner-exact identities (needs the import bindings collected above).
        let qualified_structs = self.qualify_flattened_structs(ast_module);
        let ast_module: &Module = qualified_structs.as_ref().unwrap_or(ast_module);
        self.collect_fn_param_defaults(ast_module);
        self.collect_own_declared_function_names(ast_module);
        self.collect_trait_implementor_names(ast_module);

        // Pass 0: Pre-register all struct/class/enum names to allow self-referential types
        for item in &ast_module.items {
            match item {
                Node::Struct(s) => {
                    self.module.types.register_named(
                        s.name.clone(),
                        HirType::Struct {
                            name: s.name.clone(),
                            fields: vec![],
                            has_snapshot: false,
                            generic_params: s.generic_params.clone(),
                            is_generic_template: s.is_generic_template,
                            type_bindings: std::collections::HashMap::new(),
                        },
                    );
                }
                Node::Class(c) => {
                    self.module.types.register_named(
                        c.name.clone(),
                        HirType::Struct {
                            name: c.name.clone(),
                            fields: vec![],
                            has_snapshot: false,
                            generic_params: c.generic_params.clone(),
                            is_generic_template: c.is_generic_template,
                            type_bindings: std::collections::HashMap::new(),
                        },
                    );
                }
                Node::Enum(e) => {
                    self.module.types.register_named(
                        e.name.clone(),
                        HirType::Enum {
                            name: e.name.clone(),
                            variants: vec![],
                            generic_params: e.generic_params.clone(),
                            is_generic_template: e.is_generic_template,
                            type_bindings: std::collections::HashMap::new(),
                        },
                    );
                }
                Node::Actor(a) => {
                    self.module.types.register_named(
                        a.name.clone(),
                        HirType::Struct {
                            name: a.name.clone(),
                            fields: vec![],
                            has_snapshot: false,
                            generic_params: vec![],
                            is_generic_template: false,
                            type_bindings: std::collections::HashMap::new(),
                        },
                    );
                }
                Node::Trait(t) => {
                    self.module.types.register_alias(t.name.clone(), TypeId::ANY);
                }
                _ => {}
            }
        }

        // Pass 0.5a + 0.5b: Pre-register imported type names, then load full
        // imported types before declaration registration.
        self.load_module_pass_imports(&ast_module.items)?;

        // Pass 0.5c: upgrade imported return types that resolved to ANY before
        // their home module was loaded (now that all imports are registered).
        self.populate_global_fn_return_types();

        // First pass: collect type and function declarations
        for item in &ast_module.items {
            self.register_declarations_from_node(item)?;
        }

        self.collect_inherited_default_rows(&ast_module.items);
        self.refine_module_global_types(ast_module);
        Self::reject_unsound_field_defaults(ast_module)?;

        // Second pass: lower function bodies. Same E1003 collection as
        // `lower_module_with_return_types` — see
        // `lower_function_collecting_type_errors`.
        let mut type_errors: Vec<CollectedTypeError> = Vec::new();
        for item in &ast_module.items {
            match item {
                Node::Function(f) => {
                    if let Some(hir_func) = self.lower_function_collecting_type_errors(f, None, &mut type_errors)? {
                        self.module.functions.push(hir_func);
                    }
                }
                Node::Class(c) => {
                    self.lower_methods_with_generics(&c.methods, Some(&c.name), &c.generic_params, &mut type_errors)?;
                    for mixin_ref in &c.mixins {
                        if let Some(mixin_decl) = ast_module.items.iter().find_map(|item| {
                            if let Node::Mixin(m) = item {
                                if m.name == mixin_ref.name {
                                    Some(m)
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        }) {
                            for method in &mixin_decl.methods {
                                if let Some(hir_func) =
                                    self.lower_function_collecting_type_errors(method, Some(&c.name), &mut type_errors)?
                                {
                                    self.module.functions.push(hir_func);
                                }
                            }
                        }
                    }
                }
                Node::Struct(s) => {
                    self.lower_methods_with_generics(&s.methods, Some(&s.name), &s.generic_params, &mut type_errors)?;
                }
                Node::Enum(e) => {
                    self.lower_methods_with_generics(&e.methods, Some(&e.name), &e.generic_params, &mut type_errors)?;
                }
                Node::Actor(a) => {
                    // Lower actor methods (actors are lowered like classes)
                    for method in &a.methods {
                        if let Some(hir_func) =
                            self.lower_function_collecting_type_errors(method, Some(&a.name), &mut type_errors)?
                        {
                            self.module.functions.push(hir_func);
                        }
                    }
                }
                Node::Impl(impl_block) => {
                    self.lower_impl_block(impl_block, &ast_module.items, false, &mut type_errors)?;
                }
                _ => {}
            }
        }
        if let Some(first_type_error) = Self::fail_with_collected_type_errors(type_errors) {
            return Err(first_type_error);
        }

        // Module-init dynamic pass (chunked; see lower_dynamic_module_init).
        self.lower_dynamic_module_init(ast_module)?;

        // Third pass: lower AOP constructs
        self.lower_aop_constructs(ast_module)?;

        // Lean pass: collect Lean 4 blocks for verification
        self.lower_lean_blocks(ast_module);

        // Domain pass: collect raw top-level domain blocks for future semantic passes
        self.lower_domain_blocks(ast_module);

        // Fourth pass: lower imports
        for item in &ast_module.items {
            if let Node::UseStmt(use_stmt) = item {
                let import = self.lower_import(
                    &use_stmt.path,
                    &use_stmt.target,
                    use_stmt.is_type_only,
                    use_stmt.is_lazy,
                );
                self.module.imports.push(import);
            }
        }

        // Fifth pass: validate sync→async calls
        self.validate_sync_async_calls()?;

        // Sixth pass: apply Promise auto-wrapping
        let mut type_checker = crate::type_check::TypeChecker::new();
        type_checker.apply_promise_wrapping(&mut self.module)?;

        // Seventh pass: capture lifetime information for Lean 4 verification
        let lifetime_lean4 = self.lifetime_context.generate_lean4();
        let lifetime_violations = self.lifetime_context.violations().to_vec();

        // Check for lifetime violations (E2001-E2006)
        if !lifetime_violations.is_empty() {
            // Return error with lifetime violations
            if lifetime_violations.len() == 1 {
                return Err(LowerError::LifetimeViolation(
                    lifetime_violations.into_iter().next().unwrap(),
                ));
            } else {
                return Err(LowerError::LifetimeViolations(lifetime_violations));
            }
        }

        // Copy globals and init values to HirModule
        let mut all_globals = self.globals.clone();
        for (name, ty) in &self.local_fn_emitted_globals {
            all_globals.entry(name.clone()).or_insert(*ty);
        }
        let mut sorted_globals: Vec<_> = all_globals.iter().collect();
        sorted_globals.sort_by_key(|(name, _)| *name);
        for (name, ty) in sorted_globals {
            self.module.globals.push((name.clone(), *ty));
        }
        self.module.global_init_values = self.global_init_values.clone();
        self.module.global_init_strings = self.global_init_strings.clone();
        self.module.global_init_arrays = self.global_init_arrays.clone();
        self.module.global_init_functions = self.global_init_functions.clone();
        self.module.global_init_structs = self.global_init_structs.clone();

        // Copy local globals set to HirModule for codegen linkage decisions
        self.module.local_globals = self.local_globals.clone();
        self.module.immutable_globals = self.immutable_globals.clone();

        // Copy extern function names to HirModule for codegen
        self.module.extern_fn_names = self.extern_fn_names.clone();
        self.module.imported_function_names = self.imported_function_names.clone();
        self.module.imported_readonly_params = self
            .imported_readonly_params
            .iter()
            .filter(|(_, row)| row.iter().any(|&b| b))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();

        self.backfill_unimported_value_struct_metadata();
        self.judge_pending_uninferred_uses()?;
        self.judge_pending_fn_result_checks()?;

        // Take warnings before consuming self
        let warnings = std::mem::take(&mut self.memory_warnings);
        let module = self.module;

        // CRITICAL: In strict mode (Rust-level safety), memory warnings become errors
        if warnings.is_strict() && warnings.has_warnings() {
            // Convert most severe warning to error
            let first_warning = warnings.warnings().first().unwrap();
            return Err(LowerError::MemorySafetyViolation {
                code: first_warning.code,
                message: format!(
                    "{}{}{} at {}:{}",
                    first_warning.code.description(),
                    first_warning
                        .name
                        .as_ref()
                        .map(|n| format!(" ({})", n))
                        .unwrap_or_default(),
                    first_warning
                        .context
                        .as_ref()
                        .map(|c| format!(": {}", c))
                        .unwrap_or_default(),
                    first_warning.span.line,
                    first_warning.span.column
                ),
                span: first_warning.span,
                all_warnings: warnings,
            });
        }

        let mut module = module;
        ensure_struct_array_types(&mut module);
        let mut output =
            super::super::LoweringOutput::with_lifetime(module, warnings, lifetime_lean4, lifetime_violations);
        // Carry out the attribution index for names that `lenient_types`
        // lowered to globals, so a link-time undefined symbol is traceable.
        super::super::lenient_global_diag::record_batch_for_link_diagnostics(&self.lenient_globals);
        output.lenient_globals = self.lenient_globals.clone();
        // Carry out the import cycles the loader walked. These are reported,
        // not rejected: the loader has always tolerated cycles and failing here
        // would break every build that contains one.
        output.import_cycles = self
            .import_cycles
            .iter()
            .map(|cycle| {
                cycle
                    .iter()
                    .map(|path| path.display().to_string())
                    .collect::<Vec<_>>()
                    .join(" -> ")
            })
            .collect();
        Ok(output)
    }
}

/// Extract the variable name from a pattern, handling Pattern::Typed wrapper.
fn extract_pattern_name(pattern: &simple_parser::Pattern) -> Option<String> {
    use simple_parser::Pattern;
    match pattern {
        Pattern::Identifier(n) => Some(n.clone()),
        Pattern::MutIdentifier(n) => Some(n.clone()),
        Pattern::Typed { pattern: inner, .. } => extract_pattern_name(inner),
        _ => None,
    }
}

/// Extract the type annotation from a Pattern::Typed wrapper, if present.
/// The parser stores `var name: Type = value` as Pattern::Typed { ty, .. }
/// with LetStmt.ty = None, so this function retrieves the type from the pattern.
fn extract_pattern_type(pattern: &simple_parser::Pattern) -> Option<simple_parser::ast::Type> {
    use simple_parser::Pattern;
    match pattern {
        Pattern::Typed { ty, .. } => Some(ty.clone()),
        _ => None,
    }
}

/// A float literal, possibly negated (`1.5`, `-1.5`, `2.0f32`).
fn is_float_literal(expr: &Expr) -> bool {
    match expr {
        Expr::Float(_) | Expr::TypedFloat(..) => true,
        Expr::Unary { operand, .. } => is_float_literal(operand),
        _ => false,
    }
}

fn is_float_type_name(ty: &ast::Type) -> bool {
    matches!(ty, ast::Type::Simple(name) if matches!(name.as_str(), "f32" | "f64" | "float"))
}

fn is_int_type_name(ty: &ast::Type) -> bool {
    matches!(
        ty,
        ast::Type::Simple(name) if matches!(
            name.as_str(),
            "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "int" | "uint" | "isize" | "usize"
        )
    )
}

fn type_display(ty: &ast::Type) -> &str {
    match ty {
        ast::Type::Simple(name) => name.as_str(),
        _ => "integer",
    }
}

#[cfg(test)]
mod scalar_const_eval_tests {
    use super::*;

    #[test]
    fn nil_global_scalar_uses_tagged_nil_sentinel() {
        assert_eq!(try_const_eval(&Expr::Nil), Some(3));
    }
}

/// The trait definition an impl (or `struct Name(Trait):`) refers to.
///
/// The JIT flattens every import into one bare-name namespace, so several
/// unrelated traits can share a name (`RenderBackend` is declared in three
/// stdlib modules). Taking the first match bound `impl RenderBackend for
/// VulkanBackend` to a trait that lacks `read_pixels_damaged` /
/// `invalidate_damage_mirror`, so those defaults were never materialised for
/// the impl and the call `VulkanBackend.invalidate_damage_mirror` panicked in
/// codegen (whole module dropped to the interpreter) or crashed with SIGBUS.
/// Resolution follows the module system first, using the owner tags the
/// flattener puts on every method (`FLATTEN_MODULE_OWNER_ATTR_PREFIX`) and its
/// import-binding markers:
///   1. a single candidate is the trait;
///   2. a trait declared in the impl's own module;
///   3. the trait the impl's module imports under that name
///      (`flatten_owner_import_bindings[owner][name]` -> source owner).
/// Only when none of these resolves (no owner tags, a re-export facade, an
/// aliased import) does the overlap heuristic below decide: the candidate
/// declaring the most of the impl's own method names, and on a tie one whose
/// method set strictly contains the current pick's (the two engine2d
/// `RenderBackend`s differ only by three added defaults); any other tie keeps
/// the first, i.e. the pre-2026-10-04 behaviour.
fn select_impl_trait<'a>(
    items: &'a [Node],
    trait_name: &str,
    impl_method_names: &std::collections::HashSet<&str>,
    impl_owner: Option<&str>,
    import_bindings: &HashMap<String, HashMap<String, (String, String)>>,
) -> Option<&'a simple_parser::ast::TraitDef> {
    let candidates: Vec<&'a simple_parser::ast::TraitDef> = items
        .iter()
        .filter_map(|item| match item {
            Node::Trait(t) if t.name == trait_name => Some(t),
            _ => None,
        })
        .collect();
    if candidates.len() <= 1 {
        return candidates.first().copied();
    }
    let trait_owner = |t: &simple_parser::ast::TraitDef| -> Option<String> {
        Lowerer::flatten_owner_of(
            t.methods
                .iter()
                .flat_map(|m| m.attributes.iter().map(|a| a.name.as_str())),
        )
    };
    let unique_owned_by = |owner: &str| -> Option<&'a simple_parser::ast::TraitDef> {
        let mut found = candidates.iter().copied().filter(|t| trait_owner(t).as_deref() == Some(owner));
        let first = found.next()?;
        if found.next().is_some() {
            return None;
        }
        Some(first)
    };
    if let Some(owner) = impl_owner {
        if let Some(own) = unique_owned_by(owner) {
            return Some(own);
        }
        if let Some((source_owner, _source_name)) = import_bindings.get(owner).and_then(|b| b.get(trait_name)) {
            if let Some(imported) = unique_owned_by(source_owner) {
                return Some(imported);
            }
        }
    }
    select_impl_trait_by_overlap(&candidates, impl_method_names)
}

impl Lowerer {
    fn collect_type_generic_names(&self, ty: &simple_parser::ast::Type, out: &mut Vec<String>) {
        use simple_parser::ast::Type;
        match ty {
            Type::Simple(name) => {
                let is_concrete_type = matches!(
                    name.as_str(),
                    "i8" | "i16"
                        | "i32"
                        | "i64"
                        | "u8"
                        | "u16"
                        | "u32"
                        | "u64"
                        | "f32"
                        | "f64"
                        | "bool"
                        | "text"
                        | "str"
                        | "char"
                        | "void"
                        | "unit"
                        | "nil"
                        | "Any"
                        | "Self"
                ) || self.module.types.lookup(name).is_some();
                if !is_concrete_type
                    && !name.chars().all(|ch| ch.is_ascii_digit())
                    && !out.contains(name)
                {
                    out.push(name.clone());
                }
            }
            Type::Generic { args, .. } => {
                for arg in args {
                    self.collect_type_generic_names(arg, out);
                }
            }
            Type::Array { element, .. } | Type::Simd { element, .. } | Type::Optional(element) => {
                self.collect_type_generic_names(element, out);
            }
            Type::Tuple(elems) | Type::Union(elems) => {
                for elem in elems {
                    self.collect_type_generic_names(elem, out);
                }
            }
            _ => {}
        }
    }

    pub(in crate::hir::lower) fn collect_impl_generic_params(
        &self,
        impl_block: &simple_parser::ast::ImplBlock,
        type_name: &str,
    ) -> Vec<String> {
        let mut params = impl_block.generic_params.clone();
        if let Some(crate::hir::HirType::Struct { generic_params, .. }) =
            self.module.types.lookup(type_name).and_then(|id| self.module.types.get(id))
        {
            for gp in generic_params {
                if !params.contains(gp) {
                    params.push(gp.clone());
                }
            }
        }
        match &impl_block.target_type {
            simple_parser::ast::Type::Generic { args, .. } => {
                for arg in args {
                    self.collect_type_generic_names(arg, &mut params);
                }
            }
            simple_parser::ast::Type::Array { element, .. } => {
                self.collect_type_generic_names(element, &mut params);
            }
            _ => {}
        }
        for ttp in &impl_block.trait_type_params {
            self.collect_type_generic_names(ttp, &mut params);
        }
        params
    }

    fn select_impl_trait_or_imported<'a>(
        &self,
        items: &'a [simple_parser::ast::Node],
        trait_name: &str,
        impl_method_names: &std::collections::HashSet<&str>,
        methods: &[simple_parser::ast::FunctionDef],
    ) -> Option<(simple_parser::ast::TraitDef, Option<std::path::PathBuf>)> {
        if let Some(local_trait) = select_impl_trait(
            items,
            trait_name,
            impl_method_names,
            methods_owner(methods).as_deref(),
            &self.flatten_owner_import_bindings,
        ) {
            return Some((local_trait.clone(), None));
        }
        if methods_owner(methods).is_none()
            && !items
                .iter()
                .any(|item| matches!(item, simple_parser::ast::Node::Trait(t) if t.name == trait_name))
        {
            if let Some(decl) = self.trait_declaration_for_current_owner(trait_name) {
                return Some((decl.declaration.clone(), Some(decl.source_file.clone())));
            }
        }
        None
    }

    fn lower_methods_with_generics(
        &mut self,
        methods: &[simple_parser::ast::FunctionDef],
        owner_name: Option<&str>,
        generics: &[String],
        type_errors: &mut Vec<CollectedTypeError>,
    ) -> LowerResult<()> {
        let prev = std::mem::replace(&mut self.active_impl_generic_params, generics.to_vec());
        let res = (|| -> LowerResult<()> {
            for method in methods {
                if let Some(hir_func) =
                    self.lower_function_collecting_type_errors(method, owner_name, type_errors)?
                {
                    self.module.functions.push(hir_func);
                }
            }
            Ok(())
        })();
        self.active_impl_generic_params = prev;
        res
    }

    fn lower_impl_block(
        &mut self,
        impl_block: &simple_parser::ast::ImplBlock,
        items: &[simple_parser::ast::Node],
        record_hir_impl: bool,
        type_errors: &mut Vec<CollectedTypeError>,
    ) -> LowerResult<()> {
        let Some(ref type_name) = Self::impl_target_type_name(&impl_block.target_type) else {
            return Ok(());
        };
        let saved_scope = self.enter_impl_signature_scope(impl_block, type_name);
        let res = (|| -> LowerResult<()> {
            for method in &impl_block.methods {
                let method = method_with_impl_driver_attrs(method, &impl_block.attributes);
                if let Some(hir_func) =
                    self.lower_function_collecting_type_errors(&method, Some(type_name), type_errors)?
                {
                    self.module.functions.push(hir_func);
                }
            }

            if let Some(ref trait_name) = impl_block.trait_name {
                let type_id = self
                    .resolve_type(&simple_parser::ast::Type::Simple(type_name.clone()))
                    .unwrap_or(TypeId::ANY);
                let mut methods_map = HashMap::new();
                let impl_method_names: std::collections::HashSet<&str> =
                    impl_block.methods.iter().map(|m| m.name.as_str()).collect();
                for method in &impl_block.methods {
                    let fn_name = format!("{}.{}", type_name, method.name);
                    methods_map.insert(method.name.clone(), fn_name);
                }

                if let Some((selected_trait, imported_source)) =
                    self.select_impl_trait_or_imported(items, trait_name, &impl_method_names, &impl_block.methods)
                {
                    let conforming_trait = super::trait_impl_conformance::resolve_conforming_trait(
                        items,
                        &selected_trait,
                        trait_name,
                        type_name,
                        &impl_method_names,
                        &impl_block.methods,
                    )?;
                    let switched_to_local = !std::ptr::eq(conforming_trait, &selected_trait);
                    let trait_def = conforming_trait.clone();
                    let imported_source = if switched_to_local { None } else { imported_source };
                    for default_method in &trait_def.methods {
                        if default_method.is_abstract || impl_method_names.contains(default_method.name.as_str()) {
                            continue;
                        }
                        let default_method =
                            method_with_impl_driver_attrs(default_method, &impl_block.attributes);
                        let previous_file = self.current_file.clone();
                        if let Some(ref source_file) = imported_source {
                            self.current_file = Some(source_file.clone());
                        }
                        let lowered = self.lower_function_collecting_type_errors(
                            &default_method,
                            Some(type_name),
                            type_errors,
                        );
                        self.current_file = previous_file;
                        if let Some(hir_func) = lowered? {
                            self.module.functions.push(hir_func);
                        }

                        let fn_name = format!("{}.{}", type_name, default_method.name);
                        methods_map.insert(default_method.name.clone(), fn_name);
                    }
                }

                if record_hir_impl {
                    self.module.impls.push(crate::hir::HirImpl {
                        type_id,
                        trait_id: None,
                        trait_name: impl_block.trait_name.clone(),
                        type_name: type_name.clone(),
                        methods: methods_map,
                    });
                }
            }
            Ok(())
        })();
        self.restore_impl_signature_scope(saved_scope);
        res
    }
}

/// Parameters a caller passes: all but `self`.
fn user_params(method: &ast::FunctionDef) -> &[ast::Parameter] {
    match method.params.first() {
        Some(first) if first.name == "self" => &method.params[1..],
        _ => &method.params,
    }
}

/// Owning module of a flattened impl/struct/trait, read from the owner tag the
/// flattener puts on each of its methods. None outside the flattened lane.
fn methods_owner(methods: &[simple_parser::ast::FunctionDef]) -> Option<String> {
    Lowerer::flatten_owner_of(methods.iter().flat_map(|m| m.attributes.iter().map(|a| a.name.as_str())))
}

pub(super) fn select_impl_trait_by_overlap<'a>(
    candidates: &[&'a simple_parser::ast::TraitDef],
    impl_method_names: &std::collections::HashSet<&str>,
) -> Option<&'a simple_parser::ast::TraitDef> {
    let mut best: Option<(&'a simple_parser::ast::TraitDef, usize)> = None;
    for t in candidates.iter().copied() {
        let overlap = t
            .methods
            .iter()
            .filter(|m| impl_method_names.contains(m.name.as_str()))
            .count();
        let replace = match best {
            None => true,
            Some((_, best_overlap)) if overlap > best_overlap => true,
            Some((current, best_overlap)) if overlap == best_overlap => {
                current.methods.len() < t.methods.len()
                    && current
                        .methods
                        .iter()
                        .all(|m| t.methods.iter().any(|n| n.name == m.name))
            }
            _ => false,
        };
        if replace {
            best = Some((t, overlap));
        }
    }
    best.map(|(t, _)| t)
}

/// The trait named by `struct Name(Trait):`, carried by the parser as a
/// synthetic `implements(Trait)` attribute (parser/src/types_def/mod.rs).
impl Lowerer {
    /// `class Name with Trait:` names a TRAIT in its `with` clause (the parser
    /// stores every `with` entry in `mixins`). Before this, only a real `mixin`
    /// declaration was honoured, so a trait listed there was dropped: no
    /// HirImpl, no vtable, the trait looked impl-less, and every call through a
    /// trait-typed receiver became a bare-name call that native codegen bound
    /// to the FIRST same-named method in the link (or a nil stub). Record the
    /// implementation exactly as `impl Trait for Name` would.
    /// doc/08_tracking/bug/trait_receiver_cross_unit_bare_call_stubbed_2026-10-20.md
    ///
    /// A class that does not define every abstract trait method keeps the old
    /// (duck-typed) behaviour instead of becoming a new lowering error.
    fn record_class_with_trait_impls(
        &mut self,
        c: &ast::ClassDef,
        items: &[Node],
        type_errors: &mut Vec<CollectedTypeError>,
    ) -> LowerResult<()> {
        // An object carries ONE vtable header and `MethodCallVirtual` carries
        // only a slot number, so a class conforming to two traits would index
        // the first trait's vtable with the second trait's slots. Publish an
        // impl only for a class whose `with` clause names exactly one
        // non-mixin entry and that has no explicit `impl Trait for` block;
        // imports.rs applies the same rule.
        let candidates: Vec<_> = c.mixins.iter()
            .filter(|mixin_ref| !items.iter().any(|item| matches!(item, Node::Mixin(m) if m.name == mixin_ref.name)))
            .collect();
        let has_explicit_trait_impl = items.iter().any(|item| matches!(item, Node::Impl(imp)
            if imp.trait_name.is_some()
                && matches!(&imp.target_type, ast::Type::Simple(n) | ast::Type::Generic { name: n, .. } if *n == c.name)));
        if candidates.len() != 1 || has_explicit_trait_impl {
            return Ok(());
        }
        for mixin_ref in candidates {
            let trait_name = &mixin_ref.name;
            let owner = declaration_owner(&c.attributes, &c.methods);
            let local_trait = select_implicit_struct_trait(
                items, trait_name, owner.as_deref(), &self.flatten_owner_import_bindings,
            );
            let imported_trait = if local_trait.is_none()
                && owner.is_none()
                && !items.iter().any(|item| matches!(item, Node::Trait(t) if &t.name == trait_name))
            {
                self.trait_declaration_for_current_owner(trait_name)
            } else {
                None
            };
            let Some(trait_def) = local_trait.cloned().or_else(|| imported_trait.as_ref().map(|t| t.declaration.clone()))
            else {
                continue;
            };
            // An aliased import (`use m.{Ident as Id}`) is invisible to the
            // project-wide imports.rs scan, which keys traits by declared
            // name; recording it here would leave the object header-less.
            if trait_def.name != *trait_name {
                continue;
            }
            let own: std::collections::HashSet<&str> = c.methods.iter().map(|m| m.name.as_str()).collect();
            if trait_def.methods.iter().any(|m| m.is_abstract && !own.contains(m.name.as_str())) {
                continue;
            }
            let mut methods_map: HashMap<String, String> = c.methods.iter()
                .map(|m| (m.name.clone(), format!("{}.{}", c.name, m.name)))
                .collect();
            for default_method in &trait_def.methods {
                if default_method.is_abstract || own.contains(default_method.name.as_str()) {
                    continue;
                }
                let previous_file = self.current_file.clone();
                if let Some(declaration) = &imported_trait {
                    self.current_file = Some(declaration.source_file.clone());
                }
                let lowered = self.lower_function_collecting_type_errors(default_method, Some(&c.name), type_errors);
                self.current_file = previous_file;
                if let Some(hir_func) = lowered? {
                    self.module.functions.push(hir_func);
                }
                methods_map.insert(default_method.name.clone(), format!("{}.{}", c.name, default_method.name));
            }
            let type_id = self
                .resolve_type(&simple_parser::ast::Type::Simple(c.name.clone()))
                .unwrap_or(TypeId::ANY);
            self.module.impls.push(crate::hir::HirImpl {
                type_id,
                trait_id: None,
                trait_name: Some(trait_name.clone()),
                type_name: c.name.clone(),
                methods: methods_map,
            });
        }
        Ok(())
    }
}

fn struct_implements_trait(s: &simple_parser::ast::StructDef) -> Option<String> {
    s.attributes.iter().find(|a| a.name == "implements").and_then(|a| {
        a.args.as_ref()?.first().and_then(|e| match e {
            simple_parser::ast::Expr::Identifier(name) => Some(name.clone()),
            _ => None,
        })
    })
}

// Use the same flattener identity as methods; do not infer an empty struct's
// owner from a same-spelled implementation in an unrelated imported module.
fn declaration_owner(attributes: &[ast::Attribute], methods: &[ast::FunctionDef]) -> Option<String> {
    Lowerer::flatten_owner_of(attributes.iter().map(|a| a.name.as_str()))
        .or_else(|| methods_owner(methods))
}

fn implicit_struct_trait_methods<'a>(
    structure: &'a ast::StructDef,
    items: &'a [Node],
    bindings: &HashMap<String, HashMap<String, (String, String)>>,
) -> LowerResult<Vec<(&'a ast::FunctionDef, String)>> {
    let owner = declaration_owner(&structure.attributes, &structure.methods);
    let mut methods: Vec<_> = structure.methods.iter()
        .map(|m| (m, format!("{}.{}", structure.name, m.name))).collect();
    let mut names: std::collections::HashSet<_> = methods.iter().map(|(m, _)| m.name.as_str()).collect();
    for item in items {
        let Node::Impl(implementation) = item else { continue };
        if implementation.trait_name.is_some() { continue; }
        let Some(target) = Lowerer::impl_target_type_name(&implementation.target_type) else { continue };
        let impl_owner = declaration_owner(&implementation.attributes, &implementation.methods);
        let imported = impl_owner.as_ref().and_then(|o| bindings.get(o)).and_then(|b| b.get(&target));
        let matches = if let Some((source_owner, source_name)) = imported {
            owner.as_ref() == Some(source_owner) && structure.name == *source_name
        } else {
            owner == impl_owner && structure.name == *target
        };
        if !matches { continue; }
        for method in &implementation.methods {
            if !names.insert(method.name.as_str()) {
                return Err(LowerError::Unsupported(format!(
                    "duplicate implicit trait implementation method {}.{}", structure.name, method.name)));
            }
            // Match Node::Impl's lower_function(method, Some(target)) exactly.
            methods.push((method, format!("{}.{}", target, method.name)));
        }
    }
    Ok(methods)
}


// Implicit implementation publication must not use method-overlap heuristics
// to pick among unrelated flattened trait declarations.
fn select_implicit_struct_trait<'a>(
    items: &'a [Node], name: &str, owner: Option<&str>,
    bindings: &HashMap<String, HashMap<String, (String, String)>>,
) -> Option<&'a ast::TraitDef> {
    let imported = owner.and_then(|o| bindings.get(o)).and_then(|b| b.get(name));
    let wanted_name = imported.map(|(_, n)| n.as_str()).unwrap_or(name);
    let wanted_owner = imported.map(|(o, _)| o.as_str()).or(owner);
    let candidates: Vec<_> = items.iter().filter_map(|item| match item {
        Node::Trait(t) if t.name == wanted_name => Some(t),
        _ => None,
    }).collect();
    let mut exact = candidates.iter().copied().filter(|t|
        methods_owner(&t.methods).as_deref() == wanted_owner);
    let first = exact.next();
    if exact.next().is_some() { return None; }
    if first.is_some() { return first; }
    // An unflattened native-project owner can materialize one imported trait
    // without tags. Accept only a unique declaration, never an ambiguous name.
    if owner.is_none() && imported.is_none() && candidates.len() == 1 {
        return candidates.first().copied();
    }
    None
}

impl super::super::Lowerer {
    /// Backfill `type_value_kinds` and empty placeholder struct field layouts
    /// for value structs reached transitively without an explicit `use` of the
    /// struct type itself (`seed_native_struct_copy_lost_when_type_not_imported_2026-12-25`).
    fn backfill_unimported_value_struct_metadata(&mut self) {
        // This table has one kind for each bare name. When a loaded module has a
        // struct and another one a class of that name, a copy can take a class for
        // a small struct. Unknown means no copy. `value_kinds` below leaves such
        // names out as well.
        for name in &self.mixed_kind_type_names {
            if !self.own_declared_type_names.contains(name) {
                self.module.type_value_kinds.remove(name);
            }
        }
        if let Some(project) = self.project_borrowed_params.as_ref() {
            for (name, &is_value) in &project.value_kinds {
                self.module
                    .type_value_kinds
                    .entry(name.clone())
                    .or_insert(is_value);
            }
        }
        let empty_value_structs: Vec<String> = self
            .module
            .types
            .iter()
            .filter_map(|(_, hir_ty)| match hir_ty {
                HirType::Struct {
                    name,
                    fields,
                    is_generic_template: false,
                    ..
                } if fields.is_empty() && self.module.type_value_kinds.get(name) == Some(&true) => {
                    Some(name.clone())
                }
                _ => None,
            })
            .collect();
        for struct_name in empty_value_structs {
            let Some(ast_fields) = self.global_struct_fields_for_name(&struct_name).cloned() else {
                continue;
            };
            if ast_fields.is_empty() {
                continue;
            }
            let resolved_fields: Vec<(String, TypeId)> = ast_fields
                .iter()
                .map(|(fname, fty)| (fname.clone(), self.resolve_type(fty).unwrap_or(TypeId::ANY)))
                .collect();
            self.module.types.update_named(
                struct_name.clone(),
                HirType::Struct {
                    name: struct_name,
                    fields: resolved_fields,
                    has_snapshot: false,
                    generic_params: Vec::new(),
                    is_generic_template: false,
                    type_bindings: HashMap::new(),
                },
            );
        }
    }
}

#[cfg(test)]
mod implicit_trait_owner_tests {
    use super::*;
    #[test]
    fn empty_struct_does_not_take_same_named_foreign_impl() {
        let mut parsed = simple_parser::Parser::new(
            "trait Probe:\n    fn read() -> i64\n\nstruct Device(Probe):\n    pass\n\nimpl Device:\n    fn read() -> i64:\n        37\n").parse().unwrap();
        let mut structure = match parsed.items.remove(1) { Node::Struct(s) => s, _ => panic!("struct") };
        let mut local = match parsed.items.pop().unwrap() { Node::Impl(i) => i, _ => panic!("impl") };
        let tag = |span, owner: &str| ast::Attribute { span,
            name: format!("{}{}", crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX, owner),
            value: None, args: None, named_args: None };
        structure.attributes.push(tag(structure.span, "/a.spl"));
        local.attributes.push(tag(local.span, "/a.spl"));
        let mut foreign = local.clone();
        foreign.attributes = vec![tag(foreign.span, "/b.spl")];
        foreign.methods[0].name = "foreign_only".into();
        let items = vec![Node::Impl(foreign), Node::Impl(local)];
        let selected = implicit_struct_trait_methods(&structure, &items, &HashMap::new()).unwrap();
        assert_eq!(selected.len(), 1);
        assert_eq!(selected[0].0.name, "read");
        let wrong_only = &items[..1];
        assert!(implicit_struct_trait_methods(&structure, wrong_only, &HashMap::new()).unwrap().is_empty());
    }
}
