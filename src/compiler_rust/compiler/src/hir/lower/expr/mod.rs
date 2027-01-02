mod access;
mod calls;
mod collections;
mod contracts;
pub(crate) mod control;
mod helpers;
mod inference;
mod literals;
mod memory;
mod numeric_array;
mod operators;
mod simd;
mod tensor;

use simple_parser::{self as ast, ast::ReferenceCapability, Expr};

use crate::hir::lower::context::FunctionContext;
use crate::hir::lower::error::{LowerError, LowerResult};
use crate::hir::lower::lenient_global_diag::LenientGlobalKind;
use crate::hir::lower::lowerer::{Lowerer, WordArraySlot};
use crate::hir::types::*;
use crate::value::BUILTIN_SPAWN;

pub(super) struct TraitMethodParamRow {
    pub name: String,
    pub type_name: Option<String>,
    pub is_optional: bool,
    pub is_dyn_trait: bool,
}

fn trait_param_slot_index(
    params: &[TraitMethodParamRow],
    source: Option<&[ast::Argument]>,
    arg_index: usize,
    next: &mut usize,
) -> Option<usize> {
    match source.and_then(|s| s.get(arg_index)).and_then(|a| a.name.as_deref()) {
        Some(name) => params.iter().position(|p| p.name == name),
        None => {
            while params
                .get(*next)
                .is_some_and(|p| source.is_some_and(|s| s.iter().any(|a| a.name.as_ref() == Some(&p.name))))
            {
                *next += 1;
            }
            let idx = *next;
            *next += 1;
            Some(idx)
        }
    }
}

impl Lowerer {
    fn explicit_type_args_on_value(&self, name: &str, ctx: &FunctionContext) -> bool {
        match ctx.lookup(name) {
            Some(slot) => !ctx.generic_function_slots.contains(&slot),
            // `ExternDef` keeps no type parameters, so `extern fn f<T>` cannot be
            // told from `extern fn f` here: never refuse an extern.
            None => {
                self.declared_function_value_types.contains_key(name)
                    && !self.module.extern_param_types.contains_key(name)
            }
        }
    }

    fn builtin_numeric_method_result_type(&self, receiver_ty: TypeId, method: &str) -> Option<TypeId> {
        let is_numeric = matches!(
            receiver_ty,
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
        );
        if !is_numeric {
            return None;
        }

        match method {
            "to_string" | "to_text" => Some(TypeId::STRING),
            "to_int" | "to_i64" => Some(TypeId::I64),
            "to_i8" => Some(TypeId::I8),
            "to_i16" => Some(TypeId::I16),
            "to_i32" => Some(TypeId::I32),
            "to_u8" => Some(TypeId::U8),
            "to_u16" => Some(TypeId::U16),
            "to_u32" => Some(TypeId::U32),
            "to_u64" => Some(TypeId::U64),
            "to_f32" => Some(TypeId::F32),
            "to_float" | "to_f64" => Some(TypeId::F64),
            "max" | "min" | "clamp" | "abs" => Some(receiver_ty),
            _ => None,
        }
    }

    fn enum_payload_type_for_builtin_method(&self, ty: TypeId) -> Option<TypeId> {
        match self.module.types.get(ty) {
            Some(HirType::Enum { variants, .. }) => variants
                .iter()
                .find_map(|(_, payload)| payload.as_ref().and_then(|fields| fields.first()).copied()),
            Some(HirType::Pointer { inner, .. }) => self.enum_payload_type_for_builtin_method(*inner),
            _ => None,
        }
    }

    fn enum_variant_payload_type_for_builtin_method(&self, ty: TypeId, variant_name: &str) -> Option<TypeId> {
        match self.module.types.get(ty) {
            Some(HirType::Enum { variants, .. }) => variants.iter().find_map(|(name, payload)| {
                if name == variant_name {
                    payload.as_ref().and_then(|fields| fields.first()).copied()
                } else {
                    None
                }
            }),
            Some(HirType::Pointer { inner, .. }) => {
                self.enum_variant_payload_type_for_builtin_method(*inner, variant_name)
            }
            _ => None,
        }
    }

    fn enum_has_variant_for_builtin_method(&self, ty: TypeId, variant_name: &str) -> bool {
        match self.module.types.get(ty) {
            Some(HirType::Enum { variants, .. }) => variants.iter().any(|(name, _)| name == variant_name),
            Some(HirType::Pointer { inner, .. }) => self.enum_has_variant_for_builtin_method(*inner, variant_name),
            _ => false,
        }
    }

    pub(super) fn is_slot_yielding_array_accessor(&self, expr: &HirExpr) -> bool {
        if let HirExprKind::MethodCall {
            receiver: collection,
            method: accessor,
            args: accessor_args,
            ..
        } = &expr.kind
        {
            let collection_shape = matches!(self.module.types.get(collection.ty), Some(HirType::Array { .. }));
            return collection_shape
                && expr.ty != TypeId::ANY
                && ((accessor_args.is_empty() && matches!(accessor.as_str(), "pop" | "first" | "last"))
                    || (accessor_args.len() == 1 && accessor == "remove"));
        }
        false
    }

    fn is_optional_typed_array_accessor(&self, expr: &HirExpr) -> bool {
        if self.is_slot_yielding_array_accessor(expr) {
            return true;
        }
        if let HirExprKind::MethodCall {
            receiver: collection,
            method: accessor,
            args: accessor_args,
            ..
        } = &expr.kind
        {
            let collection_shape = matches!(self.module.types.get(collection.ty), Some(HirType::Array { .. }));
            return collection_shape
                && expr.ty != TypeId::ANY
                && accessor_args.is_empty()
                && matches!(accessor.as_str(), "min" | "max");
        }
        false
    }

    /// `a.pop()`, `a.first()` or `a.last()` whose element is a plain number or
    /// bool. Such a word has no absent value, so an optional reader must take
    /// the call as `T?` (decision 21).
    fn is_scalar_array_accessor(&self, expr: &HirExpr) -> bool {
        self.is_slot_yielding_array_accessor(expr)
            && matches!(&expr.kind, HirExprKind::MethodCall { args, .. } if args.is_empty())
            && matches!(
                expr.ty,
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
                    | TypeId::BOOL
                    | TypeId::CHAR
            )
    }

    /// Bind named arguments, fill omitted default arguments, and check
    /// positional arity for a call resolved through a module namespace
    /// (`ns.f(...)` / `alias.f(...)`), matching `lower_call` for direct calls.
    /// Returns the lowered argument list and whether it is known to be in
    /// declared parameter slot order.
    fn bind_module_call_args(
        &mut self,
        callee: &str,
        args: &[ast::Argument],
        mut args_hir: Vec<HirExpr>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<(Vec<HirExpr>, bool)> {
        let has_named = args.iter().any(|a| a.name.is_some());
        let has_spread = args.iter().any(|a| matches!(a.value, Expr::Spread(_)));
        let Some(params) = self.fn_param_defaults.get(callee).cloned() else {
            return Ok((args_hir, !has_named));
        };
        if !has_named {
            let names = self.fn_param_names.get(callee).cloned();
            let is_variadic = names.as_ref().is_some_and(Vec::is_empty) && !params.is_empty();
            if !has_spread && !is_variadic {
                self.fill_omitted_default_args(callee, &params, &mut args_hir, ctx)?;
            }
            if let Some(names) = names.as_deref() {
                Self::check_positional_call_arity(callee, names, Some(&params), args_hir.len(), has_spread)?;
            }
            return Ok((args_hir, !is_variadic));
        }
        let Some(names) = self.fn_param_names.get(callee).cloned() else {
            return Err(LowerError::Unsupported(format!(
                "call to `{callee}` uses named arguments but its parameter names are unknown here; \
                 pass the arguments positionally"
            )));
        };
        if names.is_empty() {
            return Ok((args_hir, false));
        }
        args_hir = self.bind_named_call_args(callee, &names, &params, args, args_hir, ctx)?;
        Ok((args_hir, true))
    }

    /// Resolve a declared type name to a `TypeId`, following any recorded
    /// `type Alias = Target` mapping transitively.
    pub(super) fn lookup_type_resolving_alias(&self, name: &str) -> Option<TypeId> {
        self.module.types.lookup(name).or_else(|| {
            self.resolve_type_alias(name)
                .and_then(|target| self.module.types.lookup(target))
        })
    }

    /// True when `param` is a plain non-optional parameter type (number, bool,
    /// char, text, declared struct/class/unit/bitfield, or non-`Option` enum)
    /// that cannot accept an un-unwrapped optional accessor result.
    fn is_plain_non_optional_accessor_slot(&self, param: TypeId) -> bool {
        if param == TypeId::ANY || self.is_optional_source_type(param) {
            return false;
        }
        match self.module.types.get(param) {
            Some(
                HirType::Int { .. }
                | HirType::Float { .. }
                | HirType::Bool
                | HirType::Char
                | HirType::String
                | HirType::Struct { .. }
                | HirType::UnitType { .. }
                | HirType::Bitfield { .. },
            ) => true,
            Some(HirType::Enum { name, .. }) => name != "Option",
            _ => false,
        }
    }

    /// `f(a.pop())` into a parameter of a plain non-optional type `T`: refused,
    /// also for a full array and across numeric widths (e.g. `[u8].pop()` into
    /// `i64` or an alias of a plain type; decision 21, amendment 1). The text
    /// is the one of the self-hosted MIR (`call_arg_optional_into_non_optional_message`).
    /// A join with a nil arm is refused here too: a plain `bool` read it as "present".
    pub(super) fn reject_accessor_argument(&self, param: TypeId, arg: &HirExpr, index: usize, callee: &str) -> LowerResult<()> {
        self.reject_nil_join_for_scalar_slot(param, arg, &format!("argument {} of `{callee}`", index + 1))?;
        let HirExprKind::MethodCall { method, args, .. } = &arg.kind else { return Ok(()) };
        let element = self.option_payload(arg.ty).unwrap_or(arg.ty);
        if !args.is_empty()
            || param == TypeId::ANY
            || self.is_optional_source_type(param)
            || !self.is_slot_yielding_array_accessor(arg)
            || (param != element && !self.is_plain_non_optional_accessor_slot(param))
        {
            return Ok(());
        }
        let name = self.type_display_name(param);
        self.locate_in_function(Err(LowerError::Unsupported(format!(
            "{} call '{callee}': argument type mismatch at {index}: optional '{name}?' value from `.{method}()` into non-optional \
             parameter (declared '{name}'); unwrap it first (`if val`, or `.unwrap()` under a length guard)",
            crate::hir::LOWERING_TYPE_ERROR_TAG,
        ))))
    }

    /// [`Self::is_scalar_array_accessor`] typed `T?`; any other value as it is.
    /// MIR builds the Option for a call with that type.
    pub(in crate::hir::lower) fn scalar_accessor_as_optional(&mut self, mut expr: HirExpr) -> HirExpr {
        if self.is_scalar_array_accessor(&expr) {
            expr.ty = self.module.types.register_optional(expr.ty);
        }
        expr
    }

    /// `a.pop()`, `a.first()` or `a.last()` of any element type, typed `T?`:
    /// a presence test needs the Option. MIR hands the slot of a text, struct or
    /// array element through as it is, so the absent word stays nil.
    pub(in crate::hir::lower) fn array_accessor_as_optional(&mut self, mut expr: HirExpr) -> HirExpr {
        let nullary = matches!(&expr.kind, HirExprKind::MethodCall { args, .. } if args.is_empty());
        if nullary && self.is_slot_yielding_array_accessor(&expr) && !self.is_optional_source_type(expr.ty) {
            expr.ty = self.module.types.register_optional(expr.ty);
        }
        expr
    }

    /// Lift a direct scalar array accessor (`bytes.pop()`, `xs.first()`,
    /// `xs.last()`) into an optional slot `slot` with payload `payload`.
    /// When the element type matches `payload`, retyping the accessor suffices;
    /// when a cross-width/numeric conversion is required (e.g. `[u8].pop()`
    /// into `f64?`, `[f64].pop()` into `f32?`, or `[u8].pop()` into `i64?`),
    /// preserve absence (`nil`) and cast only a present payload so an empty
    /// array never casts the tagged-NIL sentinel `3` into `3.0`.
    fn lift_scalar_accessor_to_optional_slot(
        &mut self,
        mut expr: HirExpr,
        slot: TypeId,
        payload: TypeId,
        ctx: &mut FunctionContext,
    ) -> HirExpr {
        let is_int = |ty: TypeId| {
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
            )
        };
        let is_float = |ty: TypeId| matches!(ty, TypeId::F32 | TypeId::F64);
        let elem_ty = self.option_payload(expr.ty).unwrap_or(expr.ty);
        let cross_numeric = self.is_scalar_array_accessor(&expr)
            && elem_ty != payload
            && ((is_float(payload) && (is_int(elem_ty) || is_float(elem_ty)))
                || (is_int(payload) && is_int(elem_ty)));
        if cross_numeric {
            let opt_elem = self.module.types.register_optional(elem_ty);
            expr.ty = opt_elem;
            let local_idx = ctx.add_local(
                format!("__acc_opt_cast_{}", ctx.locals.len()),
                opt_elem,
                ast::Mutability::Immutable,
            );
            let local_ref = HirExpr {
                kind: HirExprKind::Local(local_idx),
                ty: opt_elem,
            };
            let is_some = HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_is_some".to_string(),
                    args: vec![local_ref.clone()],
                },
                ty: TypeId::BOOL,
            };
            let unwrapped = HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_unwrap_or_self".to_string(),
                    args: vec![local_ref],
                },
                ty: elem_ty,
            };
            let casted = HirExpr {
                kind: HirExprKind::Cast {
                    expr: Box::new(unwrapped),
                    target: payload,
                },
                ty: payload,
            };
            let some_expr = HirExpr {
                kind: HirExprKind::Call {
                    func: Box::new(HirExpr {
                        kind: HirExprKind::Global("Some".to_string()),
                        ty: TypeId::ANY,
                    }),
                    args: vec![casted],
                },
                ty: slot,
            };
            let body = HirExpr {
                kind: HirExprKind::If {
                    condition: Box::new(is_some),
                    then_branch: Box::new(some_expr),
                    else_branch: Some(Box::new(HirExpr {
                        kind: HirExprKind::Nil,
                        ty: slot,
                    })),
                },
                ty: slot,
            };
            return HirExpr {
                kind: HirExprKind::LetIn {
                    local_idx,
                    value: Box::new(expr),
                    body: Box::new(body),
                },
                ty: slot,
            };
        }
        self.retype_accessor_values(&mut expr, slot, payload, ctx);
        expr
    }

    /// `expr` as the value of a `T?` place known only by its row (no `TypeId`):
    /// a narrowed name gives its Option back, `a.pop()` stays absent. A type
    /// parameter's `A?` (no known `inner` type) reads a tagged word, not the raw
    /// bits of an `f64?`.
    pub(super) fn optional_slot_value(&mut self, expr: HirExpr, inner: Option<TypeId>, ctx: &mut FunctionContext) -> HirExpr {
        let mut expr = Self::narrowed_view_retarget(expr, true, ctx);
        if let Some(f @ (TypeId::F32 | TypeId::F64)) = inner {
            let opt_ty = self.module.types.register_optional(f);
            expr = self.coerce_numeric_for_float_slot(expr, opt_ty);
        }
        if self.yields_array_accessor(&expr) {
            let payload = self.option_payload(expr.ty).unwrap_or(expr.ty);
            let erased = inner.is_none_or(|ty| ty == TypeId::ANY);
            if !erased {
                if let Some(target_payload) = inner {
                    let slot = self.module.types.register_optional(target_payload);
                    return self.lift_scalar_accessor_to_optional_slot(expr, slot, target_payload, ctx);
                }
            }
            let slot = self.module.types.register_optional(if erased { TypeId::ANY } else { payload });
            self.retype_accessor_values(&mut expr, slot, payload, ctx);
        }
        expr
    }

    fn accessor_element_matches_payload(&self, elem: TypeId, payload: TypeId) -> bool {
        if elem == payload || self.module.types.same_declared_type(elem, payload) || self.array_types_agree(elem, payload) {
            return true;
        }
        let mut visited = std::collections::HashSet::new();
        self.hir_types_structurally_equal(elem, payload, &mut visited, 0)
    }

    /// `expr` is a direct array accessor or has one as the value of an arm.
    pub(super) fn yields_array_accessor(&self, expr: &HirExpr) -> bool {
        match &expr.kind {
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => self.tail_yields_array_accessor(stmts),
            HirExprKind::LetIn { body, .. } => self.yields_array_accessor(body),
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => self.yields_array_accessor(then_branch) || self.yields_array_accessor(else_branch),
            _ => self.is_optional_typed_array_accessor(expr) && !self.is_optional_source_type(expr.ty),
        }
    }

    fn tail_yields_array_accessor(&self, stmts: &[HirStmt]) -> bool {
        match stmts.last() {
            Some(HirStmt::Expr(tail)) => self.yields_array_accessor(tail),
            Some(HirStmt::If {
                then_block,
                else_block: Some(else_block),
                ..
            }) => self.tail_yields_array_accessor(then_block) || self.tail_yields_array_accessor(else_block),
            _ => false,
        }
    }

    /// Gives every direct accessor that is the value of `expr`, also through the
    /// arms of an `if` or `match` and the end of a block, the optional type
    /// `slot`: `val i: i64? = if c: a.last() else: 1`. The join then takes that
    /// type and MIR boxes its plain arms. True when an accessor was found.
    fn retype_accessor_values(
        &mut self,
        expr: &mut HirExpr,
        slot: TypeId,
        payload: TypeId,
        ctx: &mut FunctionContext,
    ) -> bool {
        let found = match &mut expr.kind {
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                self.retype_accessor_tail(stmts, slot, payload, ctx)
            }
            HirExprKind::LetIn { body, .. } => self.retype_accessor_values(body, slot, payload, ctx),
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => {
                let found = self.retype_accessor_values(then_branch, slot, payload, ctx);
                self.retype_accessor_values(else_branch, slot, payload, ctx) || found
            }
            _ => {
                if !self.is_optional_source_type(expr.ty)
                    && self.is_optional_typed_array_accessor(expr)
                    && self.accessor_element_matches_payload(expr.ty, payload)
                {
                    let is_nullary_slot_accessor = matches!(
                        &expr.kind,
                        HirExprKind::MethodCall { method, args, .. }
                            if args.is_empty() && matches!(method.as_str(), "first" | "last" | "pop")
                    );
                    if !is_nullary_slot_accessor {
                        let lowered = self.optionalize_array_accessor(expr.clone(), ctx);
                        if self.is_optional_source_type(lowered.ty) {
                            *expr = lowered;
                        } else {
                            return false;
                        }
                    }
                    true
                } else {
                    false
                }
            }
        };
        if found {
            expr.ty = slot;
        }
        found
    }

    fn retype_accessor_tail(
        &mut self,
        stmts: &mut [HirStmt],
        slot: TypeId,
        payload: TypeId,
        ctx: &mut FunctionContext,
    ) -> bool {
        match stmts.last_mut() {
            Some(HirStmt::Expr(tail)) => self.retype_accessor_values(tail, slot, payload, ctx),
            Some(HirStmt::If {
                then_block,
                else_block: Some(else_block),
                ..
            }) => {
                let found = self.retype_accessor_tail(then_block, slot, payload, ctx);
                self.retype_accessor_tail(else_block, slot, payload, ctx) || found
            }
            _ => false,
        }
    }

    /// `h.c.value()` with `c: Counter?`: the word is the object or a boxed
    /// `Some` of it, and a method reads its `self` as the object. The same
    /// unwrap as a field read (`access.rs`).
    fn optional_receiver_payload(&self, receiver: HirExpr, method: &str) -> HirExpr {
        let Some(inner) = self.module.types.optional_inner(receiver.ty) else { return receiver };
        let object = match self.module.types.get(inner) {
            Some(HirType::Struct { .. }) => true,
            Some(HirType::Enum { name, .. }) => name != "Option",
            _ => false,
        };
        if !object || !self.has_declared_user_method(inner, method) {
            return receiver;
        }
        HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_unwrap_or_self".to_string(),
                args: vec![receiver],
            },
            ty: inner,
        }
    }

    /// A binding of an accessor that is tested somewhere, read outside a test:
    /// the value is a `T`, checked here. A `T?` place takes the Option back
    /// (`narrowed_view_retarget`).
    fn tested_accessor_payload(&self, expr: HirExpr, ctx: &FunctionContext) -> HirExpr {
        let HirExprKind::Local(index) = expr.kind else { return expr };
        if !ctx.tested_accessor_locals.contains(&index) {
            return expr;
        }
        let Some(inner) = self.module.types.optional_inner(expr.ty) else { return expr };
        let checked = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_unwrap_or_trap".to_string(),
                args: vec![expr.clone()],
            },
            ty: inner,
        };
        // The checked helper also opens a `Result`, so a present `Result`
        // element is read as the word it is (`f.is_ok()` was false for
        // `Ok(3)`); only the absent one goes to the helper, which stops.
        if !matches!(self.module.types.get(inner), Some(HirType::Enum { name, .. }) if name == "Result") {
            return checked;
        }
        HirExpr {
            kind: HirExprKind::If {
                condition: Box::new(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_is_some".to_string(),
                        args: vec![expr.clone()],
                    },
                    ty: TypeId::BOOL,
                }),
                then_branch: Box::new(HirExpr { kind: expr.kind, ty: inner }),
                else_branch: Some(Box::new(checked)),
            },
            ty: inner,
        }
    }

    /// The element type behind `ty` (`T` or `T?`) answers `method` itself:
    /// it declares the method, or it is a `Result` and the method is one of
    /// `Result` (every Option reader but the two presence tests and
    /// `unwrap_or`, which stays the default for an absent element).
    fn element_answers(&self, ty: TypeId, method: &str) -> bool {
        let element = self.module.types.optional_inner(ty).unwrap_or(ty);
        let result_method = matches!(
            method,
            "unwrap" | "expect" | "unwrap_or_else" | "unwrap_or_default" | "and_then" | "or_else"
        );
        self.has_declared_user_method(element, method)
            || (result_method && matches!(self.module.types.get(element), Some(HirType::Enum { name, .. }) if name == "Result"))
    }

    pub(in crate::hir::lower) fn has_declared_user_method(&self, ty: TypeId, method: &str) -> bool {
        let owner_name = match self.module.types.get(ty) {
            Some(HirType::Struct { name, .. }) | Some(HirType::Enum { name, .. }) => Some(name.as_str()),
            Some(HirType::Pointer { inner, .. }) => return self.has_declared_user_method(*inner, method),
            _ => None,
        };
        let Some(owner) = owner_name else {
            return false;
        };
        let key = format!("{owner}.{method}");
        self.method_param_type_names.contains_key(&key)
            || self.method_return_types.contains_key(&key)
            || self.globals.contains_key(&key)
    }

    fn has_any_declared_is_nil_method(&self) -> bool {
        self.method_param_type_names.keys().any(|k| k.ends_with(".is_nil"))
            || self.method_return_types.keys().any(|k| k.ends_with(".is_nil"))
            || self.globals.keys().any(|k| k.ends_with(".is_nil"))
    }

    fn validate_is_nil_method_receiver(&self, receiver: &HirExpr) -> LowerResult<()> {
        if self.has_declared_user_method(receiver.ty, "is_nil") {
            return Ok(());
        }
        if receiver.ty == TypeId::NIL {
            return Err(LowerError::Unsupported(
                crate::hir::lower::error::is_nil_method_error_message(Some("nil")),
            ));
        }
        if self.module.types.optional_inner(receiver.ty).is_some() {
            let name = self.signature_type_name(receiver.ty);
            return Err(LowerError::Unsupported(
                crate::hir::lower::error::is_nil_method_error_message(Some(&name)),
            ));
        }
        let Some(ty) = self.module.types.get(receiver.ty) else {
            if !self.has_any_declared_is_nil_method() {
                return Err(LowerError::Unsupported(
                    crate::hir::lower::error::is_nil_method_error_message(None),
                ));
            }
            return Ok(());
        };
        match ty {
            HirType::Any | HirType::Unknown => {
                if !self.has_any_declared_is_nil_method() {
                    return Err(LowerError::Unsupported(
                        crate::hir::lower::error::is_nil_method_error_message(None),
                    ));
                }
                Ok(())
            }
            HirType::Nil => Err(LowerError::Unsupported(
                crate::hir::lower::error::is_nil_method_error_message(Some("nil")),
            )),
            HirType::Pointer { inner, .. } => {
                if self.has_declared_user_method(*inner, "is_nil") {
                    return Ok(());
                }
                let inner_expr = HirExpr {
                    kind: HirExprKind::Nil,
                    ty: *inner,
                };
                self.validate_is_nil_method_receiver(&inner_expr)
            }
            HirType::String => Err(LowerError::Unsupported(
                crate::hir::lower::error::is_nil_method_error_message(Some("text")),
            )),
            _ => {
                let name = self.signature_type_name(receiver.ty);
                Err(LowerError::Unsupported(
                    crate::hir::lower::error::is_nil_method_error_message(Some(&name)),
                ))
            }
        }
    }

    fn option_unwrap_or_expected_inner(&self, receiver: &HirExpr) -> Option<TypeId> {
        if let Some(inner) = self.module.types.optional_inner(receiver.ty) {
            return Some(inner);
        }
        if let Some(HirType::Enum { name, .. }) = self.module.types.get(receiver.ty) {
            if name == "Option" {
                return self.enum_variant_payload_type_for_builtin_method(receiver.ty, "Some");
            }
            if name == "Result" {
                return self.enum_variant_payload_type_for_builtin_method(receiver.ty, "Ok");
            }
        }
        if self.is_optional_typed_array_accessor(receiver) {
            return Some(receiver.ty);
        }
        None
    }

    fn is_int_type_id(&self, ty: TypeId) -> bool {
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
        ) || matches!(self.module.types.get(ty), Some(HirType::Int { .. }))
    }

    fn is_float_type_id(&self, ty: TypeId) -> bool {
        matches!(ty, TypeId::F32 | TypeId::F64)
            || matches!(self.module.types.get(ty), Some(HirType::Float { .. }))
    }

    fn unwrap_or_default_compatible(&self, expected: TypeId, found: TypeId) -> bool {
        if expected == found || expected == TypeId::ANY || found == TypeId::ANY {
            return true;
        }
        if found == TypeId::NIL {
            return self.module.types.optional_inner(expected).is_some()
                || matches!(self.module.types.get(expected), Some(HirType::Enum { name, .. }) if name == "Option");
        }
        if expected == TypeId::VOID || found == TypeId::VOID {
            return expected == found;
        }
        if expected == TypeId::BOOL || found == TypeId::BOOL {
            return expected == TypeId::BOOL && found == TypeId::BOOL;
        }
        if self.is_int_type_id(expected) && self.is_int_type_id(found) {
            return true;
        }
        if self.is_float_type_id(expected) && self.is_float_type_id(found) {
            return true;
        }
        if self.is_int_type_id(expected) || self.is_float_type_id(expected) || self.is_int_type_id(found) || self.is_float_type_id(found) {
            return false;
        }
        self.hir_types_compatible(expected, found)
    }

    fn validate_option_method_receiver(&self, receiver: &HirExpr, method: &str) -> LowerResult<()> {
        if matches!(receiver.ty, TypeId::ANY | TypeId::NIL) {
            return Ok(());
        }
        if self.module.types.optional_inner(receiver.ty).is_some() {
            return Ok(());
        }
        if self.is_optional_typed_array_accessor(receiver) {
            return Ok(());
        }
        let Some(ty) = self.module.types.get(receiver.ty) else {
            return Ok(());
        };
        self.locate_in_function(self.validate_option_method_hir_type(ty, method))
    }

    fn validate_option_method_hir_type(&self, ty: &HirType, method: &str) -> LowerResult<()> {
        use crate::hir::lower::option_pattern_shape_diag::{never_option_type_name, SHAPE_ERROR_TAG};
        match ty {
            HirType::Any | HirType::Unknown | HirType::Nil => Ok(()),
            HirType::Pointer { inner, .. } => {
                if self.module.types.optional_inner(*inner).is_some()
                    || self.has_declared_user_method(*inner, method)
                {
                    return Ok(());
                }
                if let Some(inner_ty) = self.module.types.get(*inner) {
                    if matches!(inner_ty, HirType::Enum { .. } | HirType::Pointer { .. } | HirType::Any | HirType::Unknown) {
                        return self.validate_option_method_hir_type(inner_ty, method);
                    }
                    if let Some(kind) = never_option_type_name(inner_ty) {
                        return Err(LowerError::Unsupported(format!(
                            "{SHAPE_ERROR_TAG}: Option method `{method}` requires an optional receiver; found `{kind}`"
                        )));
                    }
                }
                Ok(())
            }
            HirType::Enum { name, variants, .. } => {
                if name == "Option" {
                    return Ok(());
                }
                if name == "Result" {
                    if matches!(method, "is_some" | "is_none") {
                        return Err(LowerError::Unsupported(format!(
                            "{SHAPE_ERROR_TAG}: Option method `{method}` requires an optional receiver; found `Result`"
                        )));
                    }
                    return Ok(());
                }
                let has_user_method = self.method_param_type_names.contains_key(&format!("{name}.{method}"))
                    || self.method_return_types.contains_key(&format!("{name}.{method}"))
                    || self.globals.contains_key(&format!("{name}.{method}"));
                let has_option_variants = matches!(method, "is_some" | "is_none")
                    && variants.iter().any(|(v, _)| v == "Some" || v == "None");
                if has_user_method || has_option_variants || variants.is_empty() {
                    Ok(())
                } else {
                    Err(LowerError::Unsupported(format!(
                        "{SHAPE_ERROR_TAG}: Option method `{method}` requires an optional receiver; found `enum {name}`"
                    )))
                }
            }
            HirType::Struct { name, .. } => {
                let has_user_method = name == "Option"
                    || self.method_param_type_names.contains_key(&format!("{name}.{method}"))
                    || self.method_return_types.contains_key(&format!("{name}.{method}"))
                    || self.globals.contains_key(&format!("{name}.{method}"));
                if has_user_method {
                    Ok(())
                } else {
                    Err(LowerError::Unsupported(format!(
                        "{SHAPE_ERROR_TAG}: Option method `{method}` requires an optional receiver; found `struct {name}`"
                    )))
                }
            }
            other => {
                if let Some(kind) = never_option_type_name(other) {
                    Err(LowerError::Unsupported(format!(
                        "{SHAPE_ERROR_TAG}: Option method `{method}` requires an optional receiver; found `{kind}`"
                    )))
                } else {
                    Ok(())
                }
            }
        }
    }

    /// `Class.m` and its return type for a bare `Class__m` that spells a
    /// declared static method.
    fn static_method_by_bare_name(&self, name: &str) -> Option<(String, TypeId)> {
        name.match_indices("__").find_map(|(at, _)| {
            let dotted = format!("{}.{}", &name[..at], &name[at + 2..]);
            if !self.static_method_names.contains(&dotted) {
                return None;
            }
            let ty = *self.globals.get(&dotted)?;
            Some((dotted, ty))
        })
    }

    fn validate_option_unwrap_or_args(&self, receiver: &HirExpr, hir_args: &[HirExpr]) -> LowerResult<()> {
        use crate::hir::lower::option_pattern_shape_diag::SHAPE_ERROR_TAG;
        if hir_args.len() != 1 || self.has_declared_user_method(receiver.ty, "unwrap_or") {
            return Ok(());
        }
        let Some(expected) = self.option_unwrap_or_expected_inner(receiver) else {
            return Ok(());
        };
        let found = hir_args[0].ty;
        if !self.unwrap_or_default_compatible(expected, found) {
            let expected_ty = self.module.types.get(expected);
            let found_ty = self.module.types.get(found);
            return Err(LowerError::Unsupported(format!(
                "{SHAPE_ERROR_TAG}: `unwrap_or` default argument type mismatch: expected {:?}, found {:?}",
                expected_ty, found_ty
            )));
        }
        Ok(())
    }

    /// #6953: `variant`'s index in the enum that owns it for a receiver of
    /// type `owner_ty` (or the enum named `enum_name`). A user enum declaring
    /// `Ok`/`None` answers its own index; the builtin Result/Option answers its
    /// fixed ABI value.
    fn enum_variant_discriminant_for_builtin_method(&self, owner_ty: TypeId, enum_name: Option<&str>, variant_name: &str) -> i64 {
        self.owner_variant_discriminant(owner_ty, enum_name, variant_name, "hir builtin enum method")
    }

    fn build_result_method_projection(
        &self,
        subject: HirExpr,
        local_idx: usize,
        variant: &str,
        payload_ty: TypeId,
        option_ty: TypeId,
        unwrap: bool,
    ) -> HirExpr {
        let subject_ref = HirExpr {
            kind: HirExprKind::Local(local_idx),
            ty: subject.ty,
        };
        let variant_check = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_enum_check_variant".to_string(),
                args: vec![
                    subject_ref.clone(),
                    // Result is id 2 in the native runtime. The legacy
                    // direct ResultOk/Err lane uses id 0, which the runtime
                    // checker accepts for an explicitly requested id 2.
                    HirExpr {
                        kind: HirExprKind::Integer(2),
                        ty: TypeId::I64,
                    },
                    HirExpr {
                        kind: HirExprKind::Integer(self.enum_variant_discriminant_for_builtin_method(subject.ty, Some("Result"), variant)),
                        ty: TypeId::I64,
                    },
                ],
            },
            ty: TypeId::BOOL,
        };
        let condition = variant_check;
        let payload = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_enum_payload".to_string(),
                args: vec![subject_ref],
            },
            ty: payload_ty,
        };
        let none = HirExpr {
            kind: HirExprKind::Call {
                func: Box::new(HirExpr {
                    kind: HirExprKind::Global("Option::None".to_string()),
                    ty: TypeId::ANY,
                }),
                args: vec![],
            },
            ty: option_ty,
        };
        let (then_branch, else_branch, result_ty) = if unwrap {
            (
                payload,
                HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_unwrap_or_trap".to_string(),
                        args: vec![none],
                    },
                    ty: payload_ty,
                },
                payload_ty,
            )
        } else {
            (
                HirExpr {
                    kind: HirExprKind::Call {
                        func: Box::new(HirExpr {
                            kind: HirExprKind::Global("Option::Some".to_string()),
                            ty: TypeId::ANY,
                        }),
                        args: vec![payload],
                    },
                    ty: option_ty,
                },
                none,
                option_ty,
            )
        };
        HirExpr {
            kind: HirExprKind::LetIn {
                local_idx,
                value: Box::new(subject),
                body: Box::new(HirExpr {
                    kind: HirExprKind::If {
                        condition: Box::new(condition),
                        then_branch: Box::new(then_branch),
                        else_branch: Some(Box::new(else_branch)),
                    },
                    ty: result_ty,
                }),
            },
            ty: result_ty,
        }
    }

    /// Flat nullable values may be nil, canonical Option, or a raw present T.
    /// Test absence before unwrapping one Option envelope; never project a
    /// present user enum (including variants named Ok, Err, or None).
    fn build_nullable_unwrap(&self, subject: HirExpr, local_idx: usize, inner: TypeId) -> HirExpr {
        let subject_ref = HirExpr { kind: HirExprKind::Local(local_idx), ty: subject.ty };
        let none = HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_enum_new".to_string(),
                args: vec![
                    HirExpr { kind: HirExprKind::Integer(1), ty: TypeId::I64 },
                    HirExpr {
                        kind: HirExprKind::Integer(self.enum_variant_discriminant_for_builtin_method(TypeId::ANY, Some("Option"), "None")),
                        ty: TypeId::I64,
                    },
                    HirExpr { kind: HirExprKind::Nil, ty: TypeId::NIL },
                ],
            },
            ty: TypeId::ANY,
        };
        HirExpr {
            kind: HirExprKind::LetIn {
                local_idx,
                value: Box::new(subject),
                body: Box::new(HirExpr {
                    kind: HirExprKind::If {
                        condition: Box::new(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_is_none".to_string(),
                                args: vec![subject_ref.clone()],
                            },
                            ty: TypeId::BOOL,
                        }),
                        then_branch: Box::new(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_unwrap_or_trap".to_string(),
                                args: vec![none],
                            },
                            ty: inner,
                        }),
                        else_branch: Some(Box::new(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_unwrap_or_self".to_string(),
                                args: vec![subject_ref],
                            },
                            ty: inner,
                        })),
                    },
                    ty: inner,
                }),
            },
            ty: inner,
        }
    }

    /// Main expression lowering dispatcher
    ///
    /// This method delegates to specialized helper methods for each expression type,
    /// keeping the dispatch logic clean and maintainable.
    pub(in crate::hir::lower) fn lower_expr(&mut self, expr: &Expr, ctx: &mut FunctionContext) -> LowerResult<HirExpr> {
        match expr {
            Expr::Integer(_) | Expr::Float(_) | Expr::String(_) | Expr::Bool(_) | Expr::Nil => self.lower_literal(expr),
            Expr::TypedInteger(_, _) | Expr::TypedFloat(_, _) | Expr::TypedString(_, _) => {
                self.lower_typed_literal(expr, ctx)
            }
            Expr::FString { parts, type_meta } => self.lower_fstring(parts, type_meta, ctx),
            Expr::I18nString { name, default_text } => self.lower_i18n_string(name, default_text),
            Expr::I18nTemplate { name, parts, args } => self.lower_i18n_template(name, parts, args),
            Expr::I18nRef(name) => self.lower_i18n_ref(name),
            Expr::Identifier(name) => {
                if !std::mem::take(&mut ctx.lowering_direct_callee)
                    && !ctx.default_lambda_slots.is_empty()
                    && ctx.lookup(name).is_some_and(|slot| ctx.default_lambda_slots.contains(&slot))
                {
                    return Err(LowerError::Unsupported(control::DEFAULT_LAMBDA_AS_VALUE.to_string()));
                }
                let lowered = self.lower_identifier(name, ctx)?;
                let lowered = Self::narrowed_value_use(lowered, ctx);
                if ctx.tested_accessor_locals.is_empty()
                    || ctx.tested_accessor_reads.contains(&(expr as *const Expr as usize))
                {
                    return Ok(lowered);
                }
                Ok(self.tested_accessor_payload(lowered, ctx))
            }
            Expr::GenericInst { expr, .. } => {
                // `a<b>` on a local is never a generic instantiation: the
                // comparison chain `a < b > (c)` (Fable ruling 2026-12-11 item 1).
                if let Expr::Identifier(name) = expr.as_ref() {
                    if self.explicit_type_args_on_value(name, ctx) {
                        return Err(LowerError::Unsupported(
                            crate::hir::lower::explicit_type_args_on_value_message(name),
                        ));
                    }
                }
                self.lower_expr(expr, ctx)
            }
            Expr::Symbol(name) => {
                if ctx.lookup(name).is_some()
                    || self.globals.contains_key(name)
                    || self.named_callable_return_type(name).is_some()
                {
                    self.lower_identifier(name, ctx)
                } else {
                    Ok(HirExpr {
                        kind: HirExprKind::String(name.clone()),
                        ty: TypeId::STRING,
                    })
                }
            }
            Expr::Binary { op, left, right } => self.lower_binary(op, left, right, ctx),
            Expr::Unary { op, operand } => self.lower_unary(op, operand, ctx),
            Expr::Call { callee, args } => {
                let call = self.lower_call(callee, args, ctx)?;
                Ok(self.write_back_borrowed_args(call, ctx))
            }
            Expr::FieldAccess { receiver, field } => self.lower_field_access(receiver, field, ctx),
            Expr::TupleIndex { receiver, index } => self.lower_tuple_index(receiver, *index, ctx),
            Expr::Index { receiver, index } => self.lower_index(receiver, index, ctx),
            Expr::Slice {
                receiver,
                start,
                end,
                step,
            } => self.lower_slice(receiver, start.as_deref(), end.as_deref(), step.as_deref(), ctx),
            Expr::Tuple(exprs) => self.lower_tuple(exprs, ctx),
            Expr::LabeledTuple(fields) => self.lower_labeled_tuple(fields, ctx),
            Expr::Array(exprs) => self.lower_array(exprs, ctx),
            Expr::Dict(pairs) => self.lower_dict(pairs, ctx),
            Expr::ArrayRepeat { value, count } => self.lower_array_repeat(value, count, ctx),
            Expr::VecLiteral(exprs) => self.lower_vec_literal(exprs, ctx),
            Expr::If {
                let_pattern,
                condition,
                then_branch,
                else_branch,
            } => self.lower_if(
                let_pattern.as_ref(),
                condition,
                then_branch,
                else_branch.as_deref(),
                ctx,
            ),
            Expr::Lambda {
                params,
                body,
                capture_all,
                return_type,
                ..
            } => self.lower_lambda(params, body, *capture_all, return_type.as_deref(), ctx),
            Expr::Yield(value) => self.lower_yield(value.as_deref(), ctx),
            Expr::ContractResult => self.lower_contract_result(ctx),
            Expr::ContractOld(inner) => self.lower_contract_old(inner, ctx),
            Expr::New { kind, expr, .. } => self.lower_new(kind, expr, ctx),
            Expr::MethodCall {
                receiver,
                method,
                args,
                generic_args,
            } => {
                self.check_unit_method_call_args(receiver, method, args, ctx)?;
                if let Some(lowered) = self.lower_trait_field_method_call(receiver, method, args, ctx)? {
                    return Ok(lowered);
                }
                let call = self.lower_method_call_with_generics(receiver, method, args, generic_args, ctx)?;
                Ok(self.write_back_borrowed_args(call, ctx))
            }
            Expr::StructInit { name, fields, spread } => self.lower_struct_init(name, fields, spread.as_deref(), ctx),
            // Simple Math: Grid and Tensor literals (#1920-#1929)
            Expr::GridLiteral { rows, device } => self.lower_grid_literal(rows, device, ctx),
            Expr::TensorLiteral {
                dtype,
                dims,
                mode,
                device,
            } => self.lower_tensor_literal(dtype, dims, mode, device, ctx),
            // Type cast expression: expr as Type
            Expr::Cast { expr, target_type } => self.lower_cast(expr, target_type, ctx),
            // Spawn expression: spawn expr
            Expr::Spawn(expr) => self.lower_spawn(expr, ctx),
            // Go expression: go(...) \params: or go \*:
            Expr::Go { args, params, body } => self.lower_go(args, params, body, ctx),
            // Path expression: Type.method - provide helpful error for .new()
            Expr::Path(segments) => self.lower_path(segments, ctx),
            // Match expression: match subject: case pattern: body
            Expr::Match { subject, arms } => self.lower_match(subject, arms, ctx),
            // Do block: do: statements... (block as expression)
            Expr::DoBlock(statements) => self.lower_do_block(statements, ctx),
            // List comprehension: desugared to array-building loop
            Expr::ListComprehension {
                expr,
                pattern,
                iterable,
                condition,
            } => self.lower_list_comprehension(expr, pattern, iterable, condition.as_deref(), ctx),
            // Dict comprehension: desugared to dict-building loop
            Expr::DictComprehension {
                key,
                value,
                pattern,
                iterable,
                condition,
            } => self.lower_dict_comprehension(key, value, pattern, iterable, condition.as_deref(), ctx),
            Expr::UnsafeBlock(statements, capabilities) => self.lower_unsafe_block(statements, capabilities, ctx),
            // Null coalescing: expr ?? default
            Expr::Coalesce { expr, default } => self.lower_coalesce(expr, default, ctx),
            // Existence check: expr.? (is present/non-empty)
            Expr::ExistsCheck(inner) => self.lower_exists_check(inner, ctx),
            Expr::OptionalChain { expr, field } => self.lower_optional_chain(expr, field, None, ctx),
            Expr::OptionalMethodCall { receiver, method, args } => {
                self.lower_optional_chain(receiver, method, Some(args), ctx)
            }
            // Await expression: await expr
            // Simple async is EAGER: await on a non-Future is the identity, so the
            // result type equals the operand type. No Future<T> representation exists
            // in the type system yet; when it does, extract T here.
            Expr::Await(inner) => {
                let future_hir = Box::new(self.lower_expr(inner, ctx)?);
                let operand_ty = future_hir.ty;
                Ok(HirExpr {
                    kind: HirExprKind::Await(future_hir),
                    ty: operand_ty,
                })
            }
            // Try expression: expr? - unwrap Result or propagate error
            Expr::Try(inner) => self.lower_try(inner, ctx, true),
            // Force unwrap: normalize the payload without `?` propagation.
            Expr::ForceUnwrap(inner) => self.lower_try(inner, ctx, false),
            // Diverging coalesce fallback: expr ?? return default
            Expr::UnwrapOrReturn { expr, default } => self.lower_unwrap_or_return(expr, default, ctx),
            // Range expression: start..end or start..=end
            Expr::Range { start, end, bound } => self.lower_range(start.as_deref(), end.as_deref(), *bound, ctx),
            // CUDA kernel launch: kernel<<<grid: g, block: b[, stream: s][, shared: n]>>>(args)
            Expr::KernelLaunch {
                kernel,
                grid,
                block,
                stream,
                shared,
                args,
            } => self.lower_kernel_launch(
                kernel,
                grid,
                block,
                stream.as_deref(),
                shared.as_deref(),
                args,
                ctx,
            ),
            // Functional update expression: target->method(args)
            Expr::FunctionalUpdate { target, method, args } => {
                let (mut stmts, target_hir) = self.lower_functional_update_parts(target, method, args, ctx)?;
                let result_ty = target_hir.ty;
                stmts.push(HirStmt::Expr(target_hir));
                Ok(HirExpr {
                    kind: HirExprKind::Block(stmts),
                    ty: result_ty,
                })
            }
            _ => {
                if self.lenient_types {
                    match expr {
                        Expr::ListComprehension { .. } => {
                            crate::hir::lower::record_dropped_unsupported_expr("ListComprehension")
                        }
                        Expr::DictComprehension { .. } => {
                            crate::hir::lower::record_dropped_unsupported_expr("DictComprehension")
                        }
                        _ => {}
                    }
                    Ok(HirExpr {
                        kind: HirExprKind::Nil,
                        ty: TypeId::ANY,
                    })
                } else {
                    Err(LowerError::Unsupported(format!("{:?}", expr)))
                }
            }
        }
    }

    // ============================================================================
    // Identifier expressions
    // ============================================================================

    /// A presence guard (`if x.?:`) rebinds `x` to a payload shadow local so
    /// reads THROUGH it (`x.field`, `x.method()`, `slot = x`) see the object.
    /// A bare `x` used as a value is different: it flows into a slot whose
    /// type is inferred from it (`[x]`, `(x, 1)`, `Some(x)`, a block value, an
    /// argument), and typing that slot with the payload disagrees with every
    /// sibling that still holds `T?` -- a later reader then takes a boxed
    /// `Some` for the payload. So a value use resolves to the `T?` view of the
    /// narrowed name (the unwrapped payload, typed as the Option); the sites
    /// that read through the name or know their slot type pick the payload or
    /// the original Option back with `narrowed_payload_read` /
    /// `narrowed_value_for_slot`.
    /// doc/08_tracking/bug/seed_presence_guard_narrows_block_tail_value_2026-12-11.md
    fn narrowed_value_use(expr: HirExpr, ctx: &mut FunctionContext) -> HirExpr {
        let HirExprKind::Local(narrowed) = expr.kind else { return expr };
        let Some(&(view, _)) = ctx.narrowed_option_views.get(&narrowed) else { return expr };
        *ctx.narrowed_view_uses.entry(view).or_insert(0) += 1;
        HirExpr {
            kind: HirExprKind::Local(view),
            ty: ctx.locals[view].ty,
        }
    }

    /// The tested accessor binding behind the checked read `expr`.
    fn tested_accessor_subject(expr: &HirExpr, ctx: &FunctionContext) -> Option<usize> {
        match &expr.kind {
            // The `Result` form of `tested_accessor_payload`.
            HirExprKind::If { else_branch: Some(checked), .. } => Self::tested_accessor_subject(checked, ctx),
            HirExprKind::BuiltinCall { name, args } if name == "rt_unwrap_or_trap" => match args.as_slice() {
                [HirExpr { kind: HirExprKind::Local(index), .. }] if ctx.tested_accessor_locals.contains(index) => Some(*index),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn narrowed_view_retarget(expr: HirExpr, to_subject: bool, ctx: &mut FunctionContext) -> HirExpr {
        if to_subject {
            if let Some(subject) = Self::tested_accessor_subject(&expr, ctx) {
                return HirExpr {
                    kind: HirExprKind::Local(subject),
                    ty: ctx.locals[subject].ty,
                };
            }
        }
        let HirExprKind::Local(view) = expr.kind else { return expr };
        let Some(&narrowed) = ctx.narrowed_view_payloads.get(&view) else { return expr };
        let Some(&(_, subject)) = ctx.narrowed_option_views.get(&narrowed) else { return expr };
        if let Some(uses) = ctx.narrowed_view_uses.get_mut(&view) {
            *uses = uses.saturating_sub(1);
        }
        let target = if to_subject { subject } else { narrowed };
        HirExpr {
            kind: HirExprKind::Local(target),
            ty: ctx.locals[target].ty,
        }
    }

    /// The narrowed name read as its payload: a receiver, or a value written
    /// into a non-optional slot.
    pub(in crate::hir::lower) fn narrowed_payload_read(expr: HirExpr, ctx: &mut FunctionContext) -> HirExpr {
        Self::narrowed_view_retarget(expr, false, ctx)
    }

    /// Dotted place key for a lowered field-access chain rooted at a local
    /// (`self.v`, `q.v`, `a.b.c`), matching the AST keys in
    /// `ctx.presence_guarded_places`.
    fn hir_field_place_key(&self, expr: &HirExpr, ctx: &FunctionContext) -> Option<String> {
        let HirExprKind::FieldAccess { receiver, field_index } = &expr.kind else {
            return None;
        };
        let mut recv_ty = receiver.ty;
        if let Some(HirType::Pointer { inner, .. }) = self.module.types.get(recv_ty) {
            recv_ty = *inner;
        }
        let Some(HirType::Struct { fields, .. }) = self.module.types.get(recv_ty) else {
            return None;
        };
        let (field_name, _) = fields.get(*field_index)?;
        let prefix = match &receiver.kind {
            HirExprKind::Local(idx) => ctx.locals.get(*idx)?.name.clone(),
            HirExprKind::FieldAccess { .. } => self.hir_field_place_key(receiver, ctx)?,
            _ => return None,
        };
        Some(format!("{prefix}.{field_name}"))
    }

    fn is_presence_guarded_expr(&self, expr: &HirExpr, ctx: &FunctionContext) -> bool {
        match &expr.kind {
            HirExprKind::Local(index) => ctx.presence_guarded.contains(index),
            HirExprKind::FieldAccess { .. } => {
                !ctx.presence_guarded_places.is_empty()
                    && self
                        .hir_field_place_key(expr, ctx)
                        .is_some_and(|key| ctx.presence_guarded_places.contains(&key))
            }
            _ => false,
        }
    }

    fn is_guarded_payload_compatible_with_slot(&self, inner: TypeId, slot: TypeId) -> bool {
        if inner == slot || self.module.types.same_declared_type(inner, slot) {
            return true;
        }
        match (self.module.types.get(inner), self.module.types.get(slot)) {
            (
                Some(HirType::Int { bits: b1, signedness: s1 }),
                Some(HirType::Int { bits: b2, signedness: s2 }),
            ) => (s1 == s2 && b1 <= b2) || (matches!(s1, Signedness::Unsigned) && matches!(s2, Signedness::Signed) && b1 < b2),
            (Some(HirType::Float { bits: b1 }), Some(HirType::Float { bits: b2 })) => b1 <= b2,
            _ => false,
        }
    }

    // A guarded sequence can arrive as either Some(payload) or a bare lift.
    // Unwrap at the read site so a later Option operation still sees the box,
    // and an assignment that killed the presence proof cannot reuse a shadow.
    fn guarded_sequence_inner(&self, expr: &HirExpr, ctx: &FunctionContext) -> Option<TypeId> {
        if !self.is_presence_guarded_expr(expr, ctx) {
            return None;
        }
        let inner = self.module.types.optional_inner(expr.ty).or_else(|| self.optional_enum_payload_inner(expr.ty))?;
        matches!(self.module.types.get(inner), Some(HirType::String | HirType::Array { .. })).then_some(inner)
    }

    pub(super) fn guarded_sequence_read(&self, expr: HirExpr, ctx: &FunctionContext) -> HirExpr {
        let Some(ty) = self.guarded_sequence_inner(&expr, ctx) else { return expr };
        HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_unwrap_or_self".to_string(),
                args: vec![expr],
            },
            ty,
        }
    }

    pub(in crate::hir::lower) fn guarded_payload_inner(&self, expr: &HirExpr, ctx: &FunctionContext) -> Option<TypeId> {
        if !self.is_presence_guarded_expr(expr, ctx) {
            return None;
        }
        let inner = self
            .module
            .types
            .optional_inner(expr.ty)
            .or_else(|| self.optional_enum_payload_inner(expr.ty))?;
        match self.module.types.get(inner) {
            Some(HirType::Struct { .. } | HirType::Tuple(_)) => Some(inner),
            // Not bool: a plain bool place takes the presence of a `bool?`
            // (`present_value_as_bool_arg`).
            Some(HirType::Char | HirType::Int { .. } | HirType::Float { .. }) => Some(inner),
            Some(HirType::Enum { name, .. }) if name != "Option" => Some(inner),
            _ => None,
        }
    }

    /// The narrowed name written into a slot of declared type `slot`: the
    /// original Option for a `T?` slot, the payload for any other typed slot,
    /// the `T?` view when the slot has no type of its own.
    pub(in crate::hir::lower) fn narrowed_value_for_slot(&mut self, expr: HirExpr, slot: TypeId, ctx: &mut FunctionContext) -> HirExpr {
        if self.is_optional_source_type(slot) {
            let mut expr = Self::narrowed_view_retarget(expr, true, ctx);
            // `a.pop()` into a `T?` place: absent stays absent.
            // A type parameter's `A?` is erased, the value keeps its own type.
            match self
                .option_payload(slot)
                .or_else(|| self.optional_enum_payload_inner(slot))
                .or_else(|| self.option_enum_payload(slot))
            {
                Some(TypeId::ANY) => self.optional_slot_value(expr, None, ctx),
                Some(payload) => self.lift_scalar_accessor_to_optional_slot(expr, slot, payload, ctx),
                None => expr,
            }
        } else if matches!(
            self.module.types.get(slot),
            None | Some(HirType::Any) | Some(HirType::Nil) | Some(HirType::Void)
        ) {
            expr
        } else if matches!(self.module.types.get(slot), Some(HirType::String | HirType::Array { .. })) {
            self.guarded_sequence_read(expr, ctx)
        } else {
            let expr = Self::narrowed_view_retarget(expr, false, ctx);
            if let Some(inner) = self
                .guarded_payload_inner(&expr, ctx)
                .filter(|inner| self.is_guarded_payload_compatible_with_slot(*inner, slot))
            {
                let unwrapped = HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_unwrap_or_self".to_string(),
                        args: vec![expr],
                    },
                    ty: inner,
                };
                if inner == slot || self.module.types.same_declared_type(inner, slot) {
                    HirExpr { ty: slot, ..unwrapped }
                } else {
                    HirExpr {
                        kind: HirExprKind::Cast {
                            expr: Box::new(unwrapped),
                            target: slot,
                        },
                        ty: slot,
                    }
                }
            } else {
                expr
            }
        }
    }

    /// A presence-narrowed or presence-guarded local passed into a non-optional
    /// trait parameter (whose HIR slot type is erased to `TypeId::ANY`).
    /// Retarget or unwrap to the concrete payload so MIR's erased-ANY Option
    /// coercion (`rt_box_tagged_option_for_any`) does not re-box the payload
    /// into `Option::Some` (which lacks a trait vtable).
    pub(in crate::hir::lower) fn narrowed_value_for_trait_slot(
        &self,
        expr: HirExpr,
        ctx: &mut FunctionContext,
    ) -> HirExpr {
        let expr = Self::narrowed_view_retarget(expr, false, ctx);
        if let Some(inner) = self
            .guarded_payload_inner(&expr, ctx)
            .or_else(|| self.guarded_sequence_inner(&expr, ctx))
        {
            HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_unwrap_or_self".to_string(),
                    args: vec![expr],
                },
                ty: inner,
            }
        } else {
            expr
        }
    }

    fn lower_identifier(&mut self, name: &str, ctx: &mut FunctionContext) -> LowerResult<HirExpr> {
        // Handle "None" as alias for nil (Python compatibility)
        if name == "None" {
            return Ok(HirExpr {
                kind: HirExprKind::Nil,
                ty: TypeId::NIL,
            });
        }

        // Check if this is a contract binding (ret, err, result in postconditions)
        if ctx.is_postcondition_binding(name) {
            return Ok(HirExpr {
                kind: HirExprKind::ContractResult,
                ty: ctx.return_type,
            });
        }
        if ctx.is_error_binding(name) {
            // Error binding also refers to the return value (the error part)
            return Ok(HirExpr {
                kind: HirExprKind::ContractResult,
                ty: ctx.return_type,
            });
        }

        // Handle SFFI calls: @rt_function_name
        // The parser creates identifiers with @ prefix for SFFI calls
        // Look up the extern function without the @ prefix
        if let Some(stripped_name) = name.strip_prefix('@') {
            if let Some(ty) = self.globals.get(stripped_name).copied() {
                // Found extern function - return as global reference
                // The @ prefix is preserved in the name for debugging/tooling
                return Ok(HirExpr {
                    kind: HirExprKind::Global(name.to_string()),
                    ty,
                });
            } else if self.lenient_types {
                // Attributed: an unregistered `@extern` links against a weak
                // `return 0` stub instead of failing, so without this record
                // there is no signal of any kind.
                self.record_lenient_global(name, LenientGlobalKind::UnresolvedSffiExtern);
                return Ok(HirExpr {
                    kind: HirExprKind::Global(name.to_string()),
                    ty: TypeId::ANY,
                });
            } else {
                return Err(LowerError::UnknownVariable(format!(
                    "{} (SFFI call to undefined extern function '{}')",
                    name, stripped_name
                )));
            }
        }

        if let Some(idx) = ctx.lookup(name) {
            let ty = ctx.locals[idx].ty;
            return Ok(HirExpr {
                kind: HirExprKind::Local(idx),
                ty,
            });
        }
        self.check_ambiguous_private_global(name, ctx)?;
        self.check_unlisted_selective_global(name, ctx)?;
        self.ensure_local_use_unflattened_global_materialized(name);
        self.ensure_local_use_unflattened_callable_materialized(name);
        if let Some((symbol, ty)) = self.resolve_flatten_owned_global(name).and_then(|symbol| {
            // Flattened unit, same-named module global of another module: the
            // bare name is last-write-wins across modules, so resolve it
            // through the owner of the function being lowered (PR #1936 is the
            // interpreter twin). See `module_lowering/flatten_global_owner.rs`.
            let ty = self
                .globals
                .get(&symbol)
                .or_else(|| self.local_fn_emitted_globals.get(&symbol))
                .copied()?;
            Some((symbol, ty))
        }) {
            Ok(HirExpr {
                kind: HirExprKind::Global(symbol),
                ty,
            })
        } else if let Some(declaration) = self.owner_scoped_extern_alias(name)?.cloned() {
            Ok(self.extern_alias_value(declaration))
        } else if let Some((symbol, ty)) = self.resolve_flatten_owned_callable(name).and_then(|symbol| {
            // Flattened unit, cross-module same-named free function: the bare
            // name is ambiguous once flattening merges every module's
            // functions into one namespace, so it must be resolved through
            // the flatten-owner of the function CURRENTLY being lowered,
            // never through whichever definition happened to keep the bare
            // name. `resolve_flatten_owned_callable` already encodes the
            // priority (own colliding definition, then a selective import's
            // exact binding, then a colliding alias target) -- this is the
            // one call site that must consult it, since it decides the
            // symbol every call/reference to `name` actually resolves to.
            // See doc/08_tracking/bug/selective_use_leaks_same_named_fn_2026-09-13.md
            let ty = self
                .named_callable_value_type(&symbol)
                .or_else(|| self.globals.get(&symbol).copied())?;
            Some((symbol, ty))
        }) {
            self.gate_private_fn_ref(name);
            Ok(HirExpr {
                kind: HirExprKind::Global(symbol),
                ty,
            })
        } else if let Some(message) = self.flatten_ambiguous_callable(name) {
            // Cross-module collision that no rule above selects a definition
            // for. Owner decision 2026-11-09: a compile error requiring
            // qualification, never a fall-through to the bare name (= whichever
            // definition happened to keep it). See
            // doc/08_tracking/bug/jit_co_compiled_definition_ambiguity_debt_2026-09-15.md
            Err(LowerError::AmbiguousCallable(message))
        } else if let Some((source, ty)) = self.resolve_import_alias(name).map(str::to_string).and_then(|source| {
            // Selective-import alias (`use m.{f as g}`): module flattening merged
            // the imported symbol in under its ORIGINAL name, so `g` names
            // nothing in the flattened unit and used to fall through to the
            // lenient-global path below -- an unresolved external symbol, which
            // is a silent whole-module JIT fallback (100-1000x) or a hard E1002
            // under AOT, where baremetal units (`cstart.spl`'s
            // `main as baremetal_main`) have no interpreter to fall back to.
            //
            // Ordered AFTER locals but BEFORE the callable/global lookups.
            //
            // It used to be the last attempt, on the reasoning that a same-named
            // callable or global should win. That is exactly what broke an alias
            // declared by the ENTRY module: unlike an imported module's, the
            // entry module's own `use` statement survives flattening, and
            // lowering registers a PHANTOM callable + global under the ALIAS
            // name from it. Those two branches then matched `g` and emitted
            // `Global("g")` -- a symbol nothing defines -- so every entry-module
            // `use m.{f as g}` reached codegen unresolved (measured: hard
            // `codegen: undefined symbol: g` under `compile --native`, silent
            // whole-module interpreter fallback under the JIT). Aliases used
            // from an IMPORTED module were unaffected, which is why the existing
            // check, whose alias lives in a mid module, stayed green.
            //
            // Shadowing a REAL declaration is prevented at the source instead:
            // `collect_flattened_import_aliases` refuses to record an alias
            // whose local name is declared anywhere in the flattened unit
            // (function, const, static or module-level let), so any entry that
            // reaches here provably names no real symbol of its own.
            let ty = self
                .named_callable_value_type(&source)
                .or_else(|| self.globals.get(&source).copied())?;
            Some((source, ty))
        }) {
            self.gate_private_fn_ref(name);
            Ok(HirExpr {
                kind: HirExprKind::Global(source),
                ty,
            })
        } else if let Some(ty) = self.named_callable_value_type(name) {
            // `named_callable_value_type` resolves the alias FIRST
            // (`resolve_function_alias`), so a `use m.{f as g}` reaching here
            // was typed from `f` but still emitted `Global("g")` -- a symbol
            // nothing defines, because flattening merges the import under its
            // ORIGINAL name. Emit the symbol whose type we just took.
            self.gate_private_fn_ref(name);
            let symbol = self.import_alias_symbol(name);
            Ok(HirExpr {
                kind: HirExprKind::Global(symbol),
                ty,
            })
        } else if let Some(ty) = self.globals.get(name).copied() {
            // Same alias correction as the callable branch above:
            // `materialize_import_aliases` records BOTH a function alias and a
            // global typed under the ALIAS name, so `use m.{f as g}` whose
            // target is not inlined into `module.functions` landed here and
            // emitted `Global("g")` -- unresolved at link time.
            self.gate_private_fn_ref(name);
            let symbol = self.import_alias_symbol(name);
            Ok(HirExpr {
                kind: HirExprKind::Global(symbol),
                ty,
            })
        } else if let Some(ty) = self.promote_glob_private_global(name)? {
            self.gate_private_fn_ref(name);
            Ok(HirExpr {
                kind: HirExprKind::Global(name.to_string()),
                ty,
            })
        } else if let Some((dotted, ty)) = self.static_method_by_bare_name(name) {
            // `Class__m` is the name the interpreter registers a static method
            // under; it is the same function as `Class.m`, so the call takes
            // that symbol and its return type.
            Ok(HirExpr {
                kind: HirExprKind::Global(dotted),
                ty,
            })
        } else {
            // E1032 - Self in Static: Special case for 'self' not found
            if name == "self" && self.current_class_type.is_some() {
                if self.lenient_types {
                    // In lenient mode, treat self as a global with the class type
                    return Ok(HirExpr {
                        kind: HirExprKind::Global("self".to_string()),
                        ty: self.current_class_type.unwrap_or(TypeId::ANY),
                    });
                }
                // We're in a class method but self is not in scope = static method
                if let Some(func_name) = &self.current_function_name {
                    return Err(LowerError::Unsupported(format!(
                        "cannot use `self` in static method while lowering {func_name}"
                    )));
                }
                return Err(LowerError::SelfInStatic);
            }
            if self.active_fn_generic_params.iter().any(|p| p == name) {
                return Ok(HirExpr {
                    kind: HirExprKind::ConstGeneric(name.to_string()),
                    ty: TypeId::I64,
                });
            }
            if self.hidden_private_extern_aliases.contains(name) {
                return Err(LowerError::UnknownVariable(format!("extern alias '{name}' is outside this module's scope")));
            }
            if self.lenient_types {
                // In lenient mode, treat unknown variables as globals with type ANY.
                //
                // This is the site that turns a typo or an HIR scope bug into a
                // link-time undefined symbol with no source location. The
                // fallback has to stay (cross-module names are legitimately
                // unresolvable while lowering one file at a time), so instead of
                // erroring we attribute it -- see `lenient_global_diag`.
                self.record_lenient_global(name, LenientGlobalKind::UnresolvedIdentifier);
                Ok(HirExpr {
                    kind: HirExprKind::Global(name.to_string()),
                    ty: TypeId::ANY,
                })
            } else {
                let detail = if let Some(func_name) = &self.current_function_name {
                    format!("{name} while lowering {func_name}")
                } else {
                    name.to_string()
                };
                Err(LowerError::UnknownVariable(detail))
            }
        }
    }

    // ============================================================================
    // Method calls (largest section - GPU/SIMD intrinsics)
    // ============================================================================

    fn looks_like_wrapper_static_member_sugar(member: &str) -> bool {
        member.chars().next().map(|ch| ch.is_ascii_uppercase()).unwrap_or(false)
    }

    fn wrapper_static_member_candidates(member: &str) -> Vec<String> {
        let mut candidates = Vec::new();
        let mut chars = member.chars();
        if let Some(first) = chars.next() {
            if first.is_ascii_uppercase() {
                let mut lower_first = String::with_capacity(member.len());
                lower_first.push(first.to_ascii_lowercase());
                lower_first.push_str(chars.as_str());
                if lower_first != member {
                    candidates.push(lower_first);
                }
            }
        }

        let lower_all = member.to_ascii_lowercase();
        if lower_all != member && !candidates.iter().any(|candidate| candidate == &lower_all) {
            candidates.push(lower_all);
        }

        candidates
    }

    /// The struct or class of the imported module that `recv.member(...)`
    /// constructs (`target` is its use-map symbol), or `None` when the module
    /// declares no such type and the call is a function call.
    ///
    /// A module import registers none of the module's types. The type is taken
    /// by its owner key, else by its bare name when that name's declaration is
    /// the module's own file. While the bare name is still free it is loaded
    /// from the module; a name bound to another declaration is left alone and
    /// the construction is refused, so loading never changes what a bare name
    /// means. A type the module only re-exports is not found here.
    fn qualified_import_constructor_type(&mut self, recv: &str, target: &str, member: &str) -> LowerResult<Option<TypeId>> {
        let Some(file) = self.module_import_type_file(recv, member) else {
            return Ok(None);
        };
        let is_struct = |this: &Self, ty: TypeId| matches!(this.module.types.get(ty), Some(HirType::Struct { .. }));
        if let Some(ty) = self.module.types.lookup(target).filter(|ty| is_struct(self, *ty)) {
            return Ok(Some(ty));
        }
        let file_key = crate::interpreter::normalize_path_key(&file);
        let declared_here = |this: &Self| {
            let decl = this.struct_decl_files.get(member)?.as_ref()?;
            (crate::interpreter::normalize_path_key(decl) == file_key)
                .then(|| this.module.types.lookup(member))
                .flatten()
                .filter(|ty| is_struct(this, *ty))
        };
        if let Some(ty) = declared_here(self) {
            return Ok(Some(ty));
        }
        let free = !self.struct_decl_files.contains_key(member)
            && self.module.types.lookup(member).is_none_or(|ty| {
                matches!(self.module.types.get(ty), Some(HirType::Struct { fields, .. }) if fields.is_empty())
            });
        if free {
            if let Some(module) = self.module_import_paths.get(recv).cloned() {
                self.load_imported_types(&module, &ast::ast::ImportTarget::Single(member.to_string()))?;
            }
            if let Some(ty) = declared_here(self) {
                return Ok(Some(ty));
            }
        }
        Err(LowerError::Unsupported(format!(
            "cannot construct `{recv}.{member}` through the module import `{recv}`: the bare name `{member}` already names another type here (declared in this module, imported, or brought in by a dependency)"
        )))
    }

    fn static_member_return_type(&self, type_name: &str, member: &str) -> Option<TypeId> {
        let qualified = format!("{}.{}", type_name, member);
        self.method_return_types
            .get(&qualified)
            .copied()
            .or_else(|| {
                self.module
                    .functions
                    .iter()
                    .find(|function| function.name == qualified)
                    .map(|function| function.return_type)
            })
            .or_else(|| self.globals.get(&qualified).copied())
    }

    fn named_callable_return_type(&self, name: &str) -> Option<TypeId> {
        // Explicit selective/aliased imports (`use m.{orig as alias}`) must
        // take precedence over any colliding global function recorded under
        // the bare alias name in `method_return_types`/`globals`.
        if !self.own_declared_function_names.contains(name) {
            if let Some(ret) = self
                .qualified_import_functions
                .as_ref()
                .and_then(|functions| {
                    functions.get(name).and_then(|target| {
                        self.method_return_types
                            .get(target)
                            .copied()
                            .or_else(|| self.globals.get(target).copied())
                    })
                })
                .or_else(|| {
                    self.resolve_function_alias(name).and_then(|target| {
                        self.method_return_types
                            .get(target)
                            .copied()
                            .or_else(|| self.globals.get(target).copied())
                    })
                })
            {
                return Some(ret);
            }
        }
        self.method_return_types
            .get(name)
            .copied()
            .or_else(|| self.globals.get(name).copied())
    }

    /// Symbol to emit for an identifier that may be a selective-import alias.
    ///
    /// A `use m.{f as g}` is normally rewritten to its ORIGINAL name `f`,
    /// because module flattening merges the import in under that name and
    /// nothing defines `g`. That rewrite is WRONG when this module also
    /// declares its own `fn f`: the bare name is then claimed by the local
    /// definition, and on the non-flattened (native/AOT) lane
    /// `native_project::mangle` binds it to the LOCAL mangled symbol before it
    /// ever consults `use_map` -- which does hold the correct
    /// alias -> `other__f` row, keyed by the ALIAS. Keeping the alias name here
    /// is what lets that row be reached, and it is exactly the case the
    /// interpreter already got right via `import_alias_bindings`.
    ///
    /// `fn f(): g()` under the old behaviour lowered to a call to itself and
    /// died with a stack overflow. See
    /// `doc/08_tracking/bug/aliased_import_shadowed_by_local_fn_native_codegen_2026-09-03.md`.
    fn import_alias_symbol(&self, name: &str) -> String {
        match self.resolve_function_alias(name) {
            Some(original)
                if original != name
                    && ((self.import_alias_bindings.contains_key(name)
                        && self.own_declared_function_names.contains(original))
                        || self.qualified_import_functions.as_ref().is_some_and(|imports| imports.contains_key(name))) =>
            {
                // Native per-module imports are keyed by the authored alias.
                // Erasing it loses the exact module owner and lets a same-named
                // free function or unrelated method capture the call in mangle.
                name.to_string()
            }
            Some(original) => original.to_string(),
            None => name.to_string(),
        }
    }

    pub(super) fn named_callable_value_type(&mut self, name: &str) -> Option<TypeId> {
        let target = self
            .resolve_function_alias(name)
            .map(str::to_string)
            .unwrap_or_else(|| name.to_string());
        if let Some(ty) = self.lowered_fn_value_type(&target) {
            return Some(ty);
        }
        // Not lowered yet: the signature recorded at registration, so
        // `val f = later_fn` (a function declared after the use) is the
        // function, not its `globals` RESULT type (todo 1123 review). The
        // lowered function above wins once it exists: an unannotated result
        // is VOID at registration but inferred by lowering.
        if let Some(ty) = self.declared_function_value_types.get(&target).copied() {
            return Some(ty);
        }

        match self.globals.get(&target).copied() {
            // A declared function's `globals` entry is its RETURN type; a
            // function declared in this unit was answered above from its
            // registered signature (todo 1126: a forward `fn mk() -> fn(i64)
            // -> i64` is not its result). What remains is a function-typed
            // global value.
            Some(ty) if matches!(self.module.types.get(ty), Some(HirType::Function { .. })) => Some(ty),
            _ => self.imported_function_value_types.get(&target).copied(),
        }
    }

    /// `ret` for a call, refined for an erased generic identity-shaped callee
    /// (`fn f<T>(x: T) -> T`): when the erased return is Any and the matching
    /// argument is a class/struct, the call yields that class. Without this a
    /// local bound from the call loses its owner, and native layout then
    /// places fields without the vtable header word
    /// (stage3_selfhost_vtable_field_offset_relro_segv_2026-08-06).
    fn lookup_generic_identity_param_spec(
        &self,
        callee: &Expr,
        resolved_symbol: Option<&str>,
    ) -> Option<crate::hir::lower::lowerer::GenericIdentityParamSpec> {
        // A resolved symbol names the exact function called; the bare callee
        // name may belong to a same-named function of another module.
        if let Some(sym) = resolved_symbol {
            return (self.generic_identity_param.get(sym))
                .or_else(|| self.resolve_function_alias(sym).and_then(|orig| self.generic_identity_param.get(orig)))
                .cloned();
        }
        match callee {
            Expr::Identifier(name) => {
                if let Some(spec) = self.generic_identity_param.get(name) {
                    return Some(spec.clone());
                }
                if let Some(orig) = self.resolve_function_alias(name) {
                    return self.generic_identity_param.get(orig).cloned();
                }
                None
            }
            Expr::Path(segments) => self.generic_identity_param.get(&segments.join(".")).cloned(),
            Expr::FieldAccess { receiver, field, .. } => {
                if let Expr::Identifier(mod_name) = receiver.as_ref() {
                    return self
                        .generic_identity_param
                        .get(&format!("{mod_name}.{field}"))
                        .cloned();
                }
                None
            }
            _ => None,
        }
    }

    fn refine_generic_identity_return(
        &mut self,
        callee: &Expr,
        resolved_symbol: Option<&str>,
        args: &[ast::Argument],
        ret: TypeId,
        ctx: &FunctionContext,
    ) -> TypeId {
        // A concrete erased result is refined only for the wrapper shape below.
        let erased_concrete = !matches!(ret, TypeId::ANY | TypeId::VOID);
        let (base_callee, explicit_type_args) = match callee {
            Expr::GenericInst { expr, type_args } => (expr.as_ref(), Some(type_args.as_slice())),
            other => (other, None),
        };
        // A local of that name shadows the function.
        if matches!(base_callee, Expr::Identifier(name) if ctx.local_map.contains_key(name)) {
            return ret;
        }
        let Some(spec) = self.lookup_generic_identity_param_spec(base_callee, resolved_symbol) else {
            return ret;
        };
        if spec.ambiguous || erased_concrete != spec.wrapper {
            return ret;
        }
        // `()` is what a call to an unannotated function declared further down
        // is typed before its body is lowered; only that implicit shape counts.
        if ret == TypeId::VOID && spec.generic_param_pos.is_some() {
            return ret;
        }
        let arg_of = |index: usize, name: &str| {
            args.iter()
                .find(|a| a.name.as_deref() == Some(name))
                .or_else(|| args.iter().filter(|a| a.name.is_none() && a.label.is_none()).nth(index))
        };
        if let Some(arg) = arg_of(spec.index, &spec.name) {
            if let Ok(ty) = self.infer_type(&arg.value, ctx) {
                // One type variable, one type: `max(0, x)` with `x: f64` does
                // not instantiate `T` to the first argument's `i64`.
                let agree = spec.same_type_params.iter().all(|(index, name)| {
                    arg_of(*index, name)
                        .and_then(|other| self.infer_type(&other.value, ctx).ok())
                        .is_some_and(|other| other == ty || self.module.types.get(other) == self.module.types.get(ty))
                });
                // Wrapper: `W<any>` becomes the argument's `W<..>`, never a
                // different type family.
                let same_family = !spec.wrapper || self.wrapper_arg_fits_erased(ret, ty);
                if agree && same_family && self.is_instantiable_type(ty) {
                    return ty;
                }
            }
        }
        if let (Some(type_args), Some(pos)) = (explicit_type_args, spec.generic_param_pos) {
            if let Some(ast_ty) = type_args.get(pos) {
                if let Ok(ty) = self.resolve_type(ast_ty) {
                    if matches!(self.module.types.get(ty), Some(HirType::Struct { .. })) {
                        return ty;
                    }
                }
            }
        }
        // Not instantiated: the erased identity still returns its argument as
        // a tagged word, never `()`.
        if ret == TypeId::VOID {
            return TypeId::ANY;
        }
        ret
    }

    /// Whether argument type `arg` is the erased wrapper result `ret`
    /// (`W<any, E>`) with its erased positions filled: same family, and every
    /// binding `ret` fixes (`E = text`) agrees (`Result<i64, i64>` does not
    /// fit `Result<any, text>`).
    fn wrapper_arg_fits_erased(&self, ret: TypeId, arg: TypeId) -> bool {
        let (ra, rb, aa, ab) = match (self.module.types.get(ret), self.module.types.get(arg)) {
            (
                Some(HirType::Enum { name: ra, type_bindings: rb, .. }),
                Some(HirType::Enum { name: aa, type_bindings: ab, .. }),
            )
            | (
                Some(HirType::Struct { name: ra, type_bindings: rb, .. }),
                Some(HirType::Struct { name: aa, type_bindings: ab, .. }),
            ) => (ra, rb, aa, ab),
            _ => return false,
        };
        ra == aa
            && rb.len() == ab.len()
            && rb.iter().all(|(k, &rt)| {
                ab.get(k).is_some_and(|&at| {
                    let mut visited = std::collections::HashSet::new();
                    rt == TypeId::ANY || self.hir_types_structurally_equal(rt, at, &mut visited, 0)
                })
            })
    }

    fn call_return_type(&self, callee: &Expr, fallback: TypeId) -> TypeId {
        // An imported callee typed from `imported_function_value_types` keeps
        // the bare-name return resolution it had before that map existed
        // (`named_callable_return_type` follows the selected owner when two
        // imports of the name disagree).
        if let Expr::Identifier(name) = callee {
            if self.imported_function_value_types.get(name) == Some(&fallback) {
                if let Some(ret) = self.named_callable_return_type(name) {
                    return ret;
                }
            }
        }
        if let Some(HirType::Function { ret, .. }) = self.module.types.get(fallback) {
            return *ret;
        }
        // A callee still typed `(fn(..) -> R)?` or `Option<fn(..) -> R>`: `if val f = self.cb` does not
        // narrow a class-field `Option<fn>`, so `f` keeps the optional type.
        // Calling it can only call the function, so the result is `R`, not
        // the callee's own optional type.
        let optional_callee_payload = match self.module.types.get(fallback) {
            Some(HirType::Pointer { inner, .. }) => Some(*inner),
            Some(HirType::Enum { name, type_bindings, .. }) if name == "Option" => type_bindings.get("T").copied(),
            _ => None,
        };
        if let Some(HirType::Function { ret, .. }) = optional_callee_payload.and_then(|p| self.module.types.get(p)) {
            return *ret;
        }
        match callee {
            Expr::Identifier(name) => self.named_callable_return_type(name).unwrap_or(fallback),
            Expr::Path(segments) if segments.len() == 2 => self
                .static_member_return_type(&segments[0], &segments[1])
                .unwrap_or(fallback),
            _ => fallback,
        }
    }

    fn resolve_static_member_name(&self, type_name: &str, member: &str) -> Option<String> {
        if self.static_member_return_type(type_name, member).is_some() {
            return Some(member.to_string());
        }
        if !Self::looks_like_wrapper_static_member_sugar(member) {
            return None;
        }

        Self::wrapper_static_member_candidates(member)
            .into_iter()
            .find(|candidate| self.static_member_return_type(type_name, candidate).is_some())
    }

    fn static_enum_variant_type(&self, type_name: &str, member: &str) -> Option<TypeId> {
        let type_id = self
            .module
            .types
            .lookup(type_name)
            .or_else(|| self.globals.get(type_name).copied())?;
        match self.module.types.get(type_id) {
            Some(HirType::Enum { variants, .. }) if variants.iter().any(|(name, _)| name == member) => Some(type_id),
            _ => None,
        }
    }

    fn lower_static_enum_variant_call(
        &mut self,
        type_name: &str,
        member: &str,
        type_id: TypeId,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let expected = match self.module.types.get(type_id) {
            Some(HirType::Enum { variants, .. }) => variants
                .iter()
                .find(|(name, _)| name == member)
                .map(|(_, fields)| fields.as_ref().map_or(0, Vec::len)),
            _ => None,
        };
        if let Some(expected) = expected {
            if expected != args.len() {
                return Err(LowerError::Unsupported(format!(
                    "enum construction `{type_name}.{member}`: payload arity mismatch: expected {expected}, got {}",
                    args.len()
                )));
            }
        }
        let mut args_hir = self.lower_call_args(args, ctx)?;
        // Named arguments go to the fields of those names. An enum known only
        // from the project-wide summary has no names here: written order stays.
        if args.len() > 1 && args.iter().any(|arg| arg.name.is_some()) {
            let names = match self.module.types.get(type_id) {
                Some(HirType::Enum { name, .. }) => self.enum_payload_names_for(name, member, args),
                _ => None,
            };
            if let Some(names) = names {
                let callee = format!("{type_name}.{member}");
                args_hir = self.bind_named_call_args(&callee, &names, &[], args, args_hir, ctx)?;
            }
        }
        // `Shape.Dot(a.last())` is refused like an argument.
        let slots = match self.module.types.get(type_id) {
            Some(HirType::Enum { variants, .. }) => variants
                .iter()
                .find(|(name, _)| name == member)
                .and_then(|(_, fields)| fields.clone())
                .unwrap_or_default(),
            _ => Vec::new(),
        };
        for (i, (arg, slot)) in args_hir.iter_mut().zip(slots).enumerate() {
            self.reject_accessor_argument(slot, arg, i, &format!("{type_name}.{member}"))?;
            if self.is_optional_source_type(slot) {
                *arg = self.narrowed_value_for_slot(arg.clone(), slot, ctx);
            }
        }
        Ok(HirExpr {
            kind: HirExprKind::Call {
                func: Box::new(HirExpr {
                    kind: HirExprKind::Global(format!("{}::{}", type_name, member)),
                    ty: type_id,
                }),
                args: args_hir,
            },
            ty: type_id,
        })
    }

    fn unknown_wrapper_static_member_error(&self, type_name: &str, member: &str) -> LowerError {
        let tried = Self::wrapper_static_member_candidates(member)
            .into_iter()
            .map(|candidate| format!("{}.{}", type_name, candidate))
            .collect::<Vec<_>>();

        let mut message = format!(
            "unknown static member '{}.{}'; wrapper-type static-member sugar only resolves to existing static methods",
            type_name, member
        );
        if !tried.is_empty() {
            message.push_str(&format!(" (tried: {})", tried.join(", ")));
        }

        LowerError::Unsupported(message)
    }

    pub(super) fn lower_static_member_call_with_sugar(
        &mut self,
        type_name: &str,
        member: &str,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        // Same-named flattened struct/class: bind `Type.member` to the
        // declaration the current owner sees (flatten_struct_owner.rs).
        let scoped_type_name = self.module.types.scoped_name(type_name).to_string();
        let type_name = scoped_type_name.as_str();
        if let Some(type_id) = self.static_enum_variant_type(type_name, member) {
            return self.lower_static_enum_variant_call(type_name, member, type_id, args, ctx);
        }
        if let Some(canonical_member) = self.resolve_static_member_name(type_name, member) {
            return self.lower_static_method_call(type_name, &canonical_member, args, ctx);
        }
        if member.chars().next().is_some_and(|ch| ch.is_ascii_uppercase()) {
            let args_hir = self.lower_call_args(args, ctx)?;
            return Ok(HirExpr {
                kind: HirExprKind::Call {
                    func: Box::new(HirExpr {
                        kind: HirExprKind::Global(format!("{}::{}", type_name, member)),
                        ty: TypeId::ANY,
                    }),
                    args: args_hir,
                },
                ty: TypeId::ANY,
            });
        }
        if Self::looks_like_wrapper_static_member_sugar(member) && !self.lenient_types {
            return Err(self.unknown_wrapper_static_member_error(type_name, member));
        }
        self.lower_static_method_call(type_name, member, args, ctx)
    }

    pub(super) fn try_lower_static_member_value_with_sugar(
        &mut self,
        type_name: &str,
        member: &str,
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<HirExpr>> {
        if !Self::looks_like_wrapper_static_member_sugar(member) {
            return Ok(None);
        }

        if let Some(canonical_member) = self.resolve_static_member_name(type_name, member) {
            return self
                .lower_static_method_call(type_name, &canonical_member, &[], ctx)
                .map(Some);
        }
        if member.chars().next().is_some_and(|ch| ch.is_ascii_uppercase()) {
            return Ok(Some(HirExpr {
                kind: HirExprKind::Global(format!("{}::{}", type_name, member)),
                ty: TypeId::ANY,
            }));
        }
        if self.lenient_types {
            return Ok(None);
        }

        Err(self.unknown_wrapper_static_member_error(type_name, member))
    }

    /// Classify a receiver TypeId for the text-index census.
    fn text_index_census_class(&self, ty: TypeId) -> &'static str {
        if ty == TypeId::STRING {
            return "TEXT";
        }
        if ty == TypeId::ANY {
            return "ANY";
        }
        match self.module.types.get(ty) {
            Some(HirType::String) => "TEXT",
            Some(HirType::Array { .. }) => "ARRAY",
            Some(HirType::Dict { .. }) => "DICT",
            Some(HirType::Tuple(_)) | Some(HirType::LabeledTuple(_)) => "TUPLE",
            Some(HirType::Simd { .. }) => "SIMD",
            Some(HirType::Any) => "ANY",
            Some(HirType::Void) => "VOID",
            Some(HirType::Pointer { inner, .. }) => {
                // One pointer-strip: `T?` / `&T` text receivers are common.
                let inner = *inner;
                if inner == TypeId::STRING || matches!(self.module.types.get(inner), Some(HirType::String)) {
                    "TEXT"
                } else {
                    "OTHER"
                }
            }
            Some(_) => "OTHER",
            None => "UNRESOLVED",
        }
    }

    /// Text-index CHARACTER-alignment census (Stage 1 tooling).
    ///
    /// Enabled by SIMPLE_TEXT_INDEX_CENSUS=1; silent and free otherwise.
    /// Emits one record per call site of an index-unit-sensitive primitive,
    /// CLASSIFIED BY RECEIVER TYPE, so the migration can be sized by
    /// text-typed sites instead of by grep -- `.len()` alone has ~122k
    /// syntactic hits that are overwhelmingly arrays/collections, and a
    /// measured corpus put ARRAY receivers ahead of TEXT 2.3 to 1.
    ///
    /// stdout, not eprint: native seed builds drop eprint, and this is a
    /// report stream rather than a diagnostic.
    /// See doc/03_plan/language/text_index_census_stage1_2026-07-30.md
    fn emit_text_index_census(&self, method: &str, recv_ty: TypeId) {
        const WATCHED: &[&str] = &[
            "len",
            "length",
            "index_of",
            "last_index_of",
            "slice",
            "substring",
            "char_at",
            "char_code_at",
            "byte_at",
            "bytes",
        ];
        if !WATCHED.contains(&method) {
            return;
        }
        if std::env::var("SIMPLE_TEXT_INDEX_CENSUS").is_err() {
            return;
        }
        let file = self
            .current_file
            .as_ref()
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| "<unknown>".to_string());
        println!(
            "TEXTCENSUS\t{}\t{}\t{}",
            self.text_index_census_class(recv_ty),
            method,
            file
        );
    }

    /// `base.field.method(..)` where `field` is declared with a TRAIT type.
    /// Trait names alias to ANY in HIR, so the field read carries no owner and
    /// MIR used to emit a bare `method` that the native linker matched against
    /// every same-named impl (AMBIGUOUS-METHOD). Bind the field to a synthetic
    /// local that carries the declared trait dispatch owner -- exactly what an
    /// explicitly typed local (`val s: Trait = base.field`) gets -- so MIR
    /// lowers the call through the trait vtable path.
    /// doc/08_tracking/bug/native_codegen_trait_field_receiver_erased_ambiguous_2026_10_26.md
    fn lower_trait_field_method_call(
        &mut self,
        receiver: &Expr,
        method: &str,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<HirExpr>> {
        let Expr::FieldAccess { receiver: base, field } = receiver else { return Ok(None) };
        if !matches!(base.as_ref(), Expr::Identifier(_)) {
            return Ok(None);
        }
        let Some(dispatch) = self.trait_field_dispatch(base, field, ctx) else { return Ok(None) };
        let value = self.lower_expr(receiver, ctx)?;
        let tmp_name = format!("__trait_field_recv_{}", ctx.locals.len());
        let local_idx = ctx.add_local(tmp_name.clone(), value.ty, simple_parser::ast::Mutability::Immutable);
        ctx.locals[local_idx].trait_dispatch_owner = Some(dispatch);
        let body = self.lower_method_call(&Expr::Identifier(tmp_name), method, args, ctx)?;
        let body = self.write_back_borrowed_args(body, ctx);
        let ty = body.ty;
        Ok(Some(HirExpr {
            kind: HirExprKind::LetIn { local_idx, value: Box::new(value), body: Box::new(body) },
            ty,
        }))
    }

    /// Recover the authored field type only through the receiver's declared
    /// struct/class owner. No method-name or same-field-name search is allowed.
    pub(super) fn receiver_field_declared_type(&self, base: &Expr, field: &str, ctx: &FunctionContext) -> Option<(&str, &ast::Type)> {
        let Expr::Identifier(name) = base else { return None };
        let idx = ctx.lookup(name)?;
        let mut ty = ctx.locals.get(idx)?.ty;
        if let Some(HirType::Pointer { inner, .. }) = self.module.types.get(ty) {
            ty = *inner;
        }
        if !matches!(self.module.types.get(ty)?, HirType::Struct { .. }) { return None; }
        let (owner, fields) = self.struct_field_declared_types.get(&ty)?.as_ref()?;
        Some((owner.as_str(), fields.get(field)?))
    }

    /// Direct trait fields may dispatch through their declaration. Optional
    /// fields deliberately return None: their carrier has Option semantics.
    pub(super) fn trait_field_dispatch(&self, base: &Expr, field: &str, ctx: &FunctionContext) -> Option<crate::hir::HirTraitDispatch> {
        let (owner, declared) = self.receiver_field_declared_type(base, field, ctx)?;
        self.declared_trait_dispatch_in_owner(declared, owner)
    }

    /// Resolved callback parameter types for the lambda arguments of a
    /// positional call to a user method, or `None` to lower the arguments the
    /// ordinary way (no lambda argument, named arguments, unknown receiver
    /// type or method, or a declared type that does not resolve here).
    pub(super) fn method_callback_types_for_owner_key(
        &mut self,
        owner: &str,
        method: &str,
        args: &[ast::Argument],
    ) -> Option<Vec<Option<(TypeId, Vec<TypeId>)>>> {
        if !args.iter().any(|a| matches!(a.value, Expr::Lambda { .. }))
            || args.iter().any(|a| matches!(a.value, Expr::Spread(_)))
        {
            return None;
        }
        let key = format!("{owner}.{method}");
        let bare_owner = owner.split('<').next().unwrap_or(owner);
        let bare_owner = bare_owner.rsplit('.').next().unwrap_or(bare_owner);
        let bare_key = format!("{bare_owner}.{method}");
        let matched_key = if self.method_callback_param_types.contains_key(&key) {
            key
        } else if self.method_callback_param_types.contains_key(&bare_key) {
            bare_key
        } else {
            return None;
        };
        let declared = self.method_callback_param_types.get(&matched_key)?.clone();
        let mut resolved_slots = Vec::with_capacity(declared.len());
        for callback in declared {
            resolved_slots.push(match callback {
                None => None,
                Some((param_types, ret_type)) => {
                    let mut out = Vec::with_capacity(param_types.len());
                    for ty in param_types {
                        out.push(match ty {
                            // Erased generic parameter: a tagged word.
                            None => TypeId::ANY,
                            Some(ty) => self.resolve_type(&ty).ok()?,
                        });
                    }
                    let ret_ty = match ret_type {
                        None => TypeId::ANY,
                        Some(ty) => self.resolve_type(&ty).unwrap_or(TypeId::ANY),
                    };
                    let fn_ty = self.module.types.register(HirType::Function {
                        params: out.clone(),
                        ret: ret_ty,
                    });
                    Some((fn_ty, out))
                }
            });
        }
        if args.iter().all(|a| a.name.is_none()) {
            return Some(resolved_slots);
        }
        let param_names = self.method_param_names.get(&matched_key)?.clone();
        let Ok(slots) = Self::named_call_slots(&matched_key, &param_names, args, std::iter::repeat(())) else {
            return None;
        };
        let mut by_source = vec![None; args.len()];
        let mut any = false;
        for (slot_idx, slot) in slots.into_iter().enumerate() {
            if let Some((source, ())) = slot {
                if let Some(Some(cb)) = resolved_slots.get(slot_idx) {
                    by_source[source] = Some(cb.clone());
                    any = true;
                }
            }
        }
        any.then_some(by_source)
    }

    fn method_callback_types_for_call(
        &mut self,
        receiver: &HirExpr,
        method: &str,
        args: &[ast::Argument],
    ) -> Option<Vec<Option<(TypeId, Vec<TypeId>)>>> {
        let owner = self.module.types.get_type_name(receiver.ty)?.to_string();
        self.method_callback_types_for_owner_key(&owner, method, args)
    }

    pub(super) fn primitive_default_hir_expr(type_name: &str) -> Option<HirExpr> {
        let (kind, ty) = match type_name {
            "i8" => (HirExprKind::Integer(0), TypeId::I8),
            "i16" => (HirExprKind::Integer(0), TypeId::I16),
            "i32" => (HirExprKind::Integer(0), TypeId::I32),
            "i64" => (HirExprKind::Integer(0), TypeId::I64),
            "u8" => (HirExprKind::Integer(0), TypeId::U8),
            "u16" => (HirExprKind::Integer(0), TypeId::U16),
            "u32" => (HirExprKind::Integer(0), TypeId::U32),
            "u64" => (HirExprKind::Integer(0), TypeId::U64),
            "f32" => (HirExprKind::Float(0.0), TypeId::F32),
            "f64" => (HirExprKind::Float(0.0), TypeId::F64),
            "bool" => (HirExprKind::Bool(false), TypeId::BOOL),
            "text" | "str" => (HirExprKind::String(String::new()), TypeId::STRING),
            _ => return None,
        };
        Some(HirExpr { kind, ty })
    }

    fn method_has_generic_params(&self, method: &str) -> bool {
        if method == "collect" {
            return true;
        }
        if self
            .module
            .trait_infos
            .values()
            .any(|ti| ti.methods.get(method).is_some_and(|sig| !sig.generic_params.is_empty()))
        {
            return true;
        }
        let suffix = format!(".{method}");
        self.module
            .functions
            .iter()
            .any(|f| !f.generic_params.is_empty() && (f.name == method || f.name.ends_with(&suffix)))
    }

    fn method_returns_generic_param(&self, method: &str) -> bool {
        if method == "collect" {
            return true;
        }
        if self
            .module
            .trait_infos
            .values()
            .any(|ti| ti.methods.get(method).is_some_and(|sig| sig.generic_params.len() == 1))
        {
            return true;
        }
        let suffix = format!(".{method}");
        self.module
            .functions
            .iter()
            .any(|f| f.generic_params.len() == 1 && (f.name == method || f.name.ends_with(&suffix)))
    }

    fn lower_method_call(
        &mut self,
        receiver: &Expr,
        method: &str,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        self.lower_method_call_with_generics(receiver, method, args, &[], ctx)
    }

    fn lower_method_call_with_generics(
        &mut self,
        receiver: &Expr,
        method: &str,
        args: &[ast::Argument],
        generic_args: &[ast::Type],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let call = self.lower_method_call_erased(receiver, method, args, generic_args, ctx)?;
        // `Q.st(P(k: 3), P(k: 9)).k` with `static fn st<T>(a: T, b: T) -> T`:
        // the erased result is the record that the arguments are.
        if call.ty != TypeId::ANY || !generic_args.is_empty() {
            return Ok(call);
        }
        let owner = match (&call.kind, receiver) {
            (_, Expr::Identifier(name)) if ctx.lookup(name).is_none() => Some(name.clone()),
            (HirExprKind::MethodCall { receiver, .. }, _) => match self.module.types.get(receiver.ty) {
                Some(HirType::Struct { name, .. } | HirType::Enum { name, .. }) => Some(name.clone()),
                _ => None,
            },
            _ => None,
        };
        let Some(symbol) = owner.map(|owner| format!("{owner}.{method}")) else {
            return Ok(call);
        };
        // `b.get().k` with `b: Bx<P>` and `fn get() -> T`.
        if let (HirExprKind::MethodCall { receiver, .. }, Some(param)) =
            (&call.kind, self.owner_param_returns.get(&symbol))
        {
            if let Some(HirType::Struct { type_bindings, .. }) = self.module.types.get(receiver.ty) {
                if let Some(ty) = type_bindings.get(param).copied() {
                    if matches!(self.module.types.get(ty), Some(HirType::Struct { .. })) {
                        return Ok(self.instantiate_generic_call(call, ty));
                    }
                }
            }
        }
        let callee = Expr::Identifier(symbol.clone());
        let ty = self.refine_generic_identity_return(&callee, Some(&symbol), args, call.ty, ctx);
        if matches!(self.module.types.get(ty), Some(HirType::Struct { .. })) {
            return Ok(self.instantiate_generic_call(call, ty));
        }
        Ok(call)
    }

    fn lower_method_call_erased(
        &mut self,
        receiver: &Expr,
        method: &str,
        args: &[ast::Argument],
        generic_args: &[ast::Type],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let inherited_target_type = self.expected_target_type.take();
        let receiver_base = match receiver {
            Expr::GenericInst { expr, .. } => expr.as_ref(),
            other => other,
        };
        if method == "default" && args.is_empty() {
            if let Expr::ArrayRepeat { value, count } = receiver_base {
                let is_type_or_param = match value.as_ref() {
                    Expr::Identifier(name) if ctx.lookup(name).is_none() => {
                        self.active_fn_generic_params.iter().any(|p| p == name)
                            || Self::primitive_default_hir_expr(name).is_some()
                            || self.module.types.lookup(name).is_some()
                    }
                    _ => false,
                };
                if is_type_or_param {
                    let elem_default = Expr::MethodCall {
                        receiver: value.clone(),
                        method: "default".to_string(),
                        args: Vec::new(),
                        generic_args: Vec::new(),
                    };
                    return self.lower_array_repeat(&elem_default, count, ctx);
                }
            }
        }
        if generic_args.is_empty() {
            if let Some(callee) = self.ufcs_local_free_fn_callee(receiver_base, method, args, ctx) {
                // `recv.f(args)` -> `f(recv, args)`: the ordinary call path
                // checks the arguments and, for a free `me` / `mut` first
                // parameter, writes the receiver back through its alias.
                // Bug: doc/08_tracking/bug/seed_ufcs_free_me_receiver_write_dropped_2026-12-15.md
                let mut call_args = Vec::with_capacity(args.len() + 1);
                call_args.push(ast::Argument::new(None, receiver_base.clone()));
                call_args.extend(args.iter().cloned());
                // UFCS names the module function even when a local of the same
                // name is in scope (the interpreter resolves it from the
                // function table): hide that binding for the callee only.
                // `ufcs_local_free_fn_callee` refused the rewrite if any
                // argument mentions the name.
                let shadow = ctx.lookup(&callee);
                let call = Expr::Call {
                    callee: Box::new(Expr::Identifier(callee.clone())),
                    args: call_args,
                };
                self.expected_target_type = inherited_target_type;
                if shadow.is_some() {
                    ctx.restore_name_binding(&callee, None);
                }
                let lowered = self.lower_expr(&call, ctx);
                if shadow.is_some() {
                    ctx.restore_name_binding(&callee, shadow);
                }
                return lowered;
            }
        }
        // Check for intrinsic calls on special identifiers
        if let Expr::Identifier(recv_name) = receiver_base {
            // Module imports are compile-time namespaces. Resolve the exact
            // qualified free-function owner before lowering the receiver;
            // lenient receiver lowering would otherwise create
            // Global("variables") and MIR GlobalLoad("variables").
            if ctx.lookup(recv_name).is_none() {
                let qualified = format!("{recv_name}.{method}");
                let resolved = self
                    .qualified_import_functions
                    .as_ref()
                    .and_then(|functions| functions.get(&qualified))
                    .cloned();
                if let Some(target) = resolved {
                    // `alias.Type(...)`: the use map binds a class or struct of
                    // the aliased module like a free function. Build it as
                    // `use module.{Type}` would; a call of the type's symbol
                    // has nothing to call.
                    // seed_native_module_alias_constructor_2026-12-22
                    if let Some(struct_ty) = self.qualified_import_constructor_type(recv_name, &target, method)? {
                        return self.lower_resolved_constructor(method, struct_ty, args, ctx);
                    }
                    // The call binds the owner's mangled symbol, but the
                    // imported parameter row is keyed `Owner.method`. Carry it
                    // over to the symbol so MIR's argument coercion sees the
                    // declared slots: `Pt.mk(3)` into `static fn mk(k: f64)`
                    // passed the raw int word (read back as 0.0) across modules
                    // while the same call in one module passed 3.0.
                    if let Some(params) = self.module.imported_method_param_types.get(&qualified).cloned() {
                        self.module.imported_method_param_types.entry(target.clone()).or_insert(params);
                    }
                    if let Some(row) = self.method_param_borrowed.get(&qualified).cloned() {
                        self.method_param_borrowed.entry(target.clone()).or_insert(row);
                    }
                    let qual_bool_targets = self.qualified_bool_arg_targets(&qualified, &target, method, args);
                    let lowered_args = if let Some(bool_targets) = qual_bool_targets {
                        let mut out = Vec::with_capacity(args.len());
                        for (i, arg) in args.iter().enumerate() {
                            if bool_targets[i] {
                                let saved = std::mem::replace(&mut self.expected_target_type, Some(TypeId::BOOL));
                                let res = self.lower_expr(&arg.value, ctx);
                                self.expected_target_type = saved;
                                out.push(res?);
                            } else {
                                out.push(self.lower_expr(&arg.value, ctx)?);
                            }
                        }
                        out
                    } else {
                        self.lower_call_args(args, ctx)?
                    };
                    let (mut args_hir, args_in_slot_order) =
                        self.bind_module_call_args(&target, args, lowered_args, ctx)?;
                    if args_in_slot_order
                        && !args.iter().any(|a| matches!(a.value, Expr::Spread(_)))
                        && args_hir.iter().any(|a| self.arg_needs_presence_narrowing(a, ctx))
                    {
                        if self.method_param_type_names.contains_key(&qualified) {
                            self.narrow_method_args_for_key(&qualified, &mut args_hir, ctx)?;
                        } else if self.fn_param_type_names.contains_key(&target)
                            || self.fn_param_type_names.contains_key(&qualified)
                        {
                            self.narrow_fn_args_for_symbol(&target, Some(&qualified), &mut args_hir, ctx)?;
                        } else if !self.own_declared_function_names.contains(method)
                            && self.imported_function_names.contains(method)
                        {
                            self.narrow_fn_args_for_symbol(method, None, &mut args_hir, ctx)?;
                        }
                    }
                    // Look the return type up under the QUALIFIED name first.
                    // `method_return_types` is keyed `Owner.method` for every
                    // imported `impl` method (import_loader's `Node::Impl`
                    // arm), so a bare `method` lookup misses it and answers
                    // ANY. That ANY is the whole defect chain behind the
                    // sibling-type method collapse: `U16le.of(0xBEEF)` typed
                    // ANY, so the `.store(...)` it feeds could not be
                    // qualified by MIR and lowered to a BARE `store`, which
                    // every name-keyed resolver downstream binds to an
                    // arbitrary same-named method in the link closure. All six
                    // `ints.spl` types then ran ONE `store`/`to_span` body.
                    // The bare lookup stays as the fallback -- a plain
                    // qualified FREE function (`mod.func()`) has no
                    // `mod.func` row and must keep resolving as before.
                    // doc/08_tracking/bug/native_cross_module_same_name_methods_collapse_to_one_impl_2026-09-13.md
                    let ret_ty = self
                        .named_callable_return_type(&qualified)
                        .filter(|ty| *ty != TypeId::ANY)
                        .or_else(|| self.named_callable_return_type(method))
                        .unwrap_or(TypeId::ANY);
                    return Ok(HirExpr {
                        kind: HirExprKind::Call {
                            func: Box::new(HirExpr {
                                kind: HirExprKind::Global(target),
                                ty: TypeId::ANY,
                            }),
                            args: args_hir,
                        },
                        ty: ret_ty,
                    });
                }
                // Flattened (JIT) unit: `ns.f(...)` through a whole-module
                // import. Without this the receiver lowered to Global("ns"),
                // which codegen rejects and the program left the JIT.
                // doc/08_tracking/bug/jit_module_namespace_member_access_unresolved_2026-11-13.md
                if let Some(target) = self.resolve_flatten_namespace_callable(recv_name, method) {
                    self.gate_private_namespace_ref(recv_name, method);
                    let qual_bool_targets = self.qualified_bool_arg_targets(&qualified, &target, method, args);
                    let lowered_args = if let Some(bool_targets) = qual_bool_targets {
                        let mut out = Vec::with_capacity(args.len());
                        for (i, arg) in args.iter().enumerate() {
                            if bool_targets[i] {
                                let saved = std::mem::replace(&mut self.expected_target_type, Some(TypeId::BOOL));
                                let res = self.lower_expr(&arg.value, ctx);
                                self.expected_target_type = saved;
                                out.push(res?);
                            } else {
                                out.push(self.lower_expr(&arg.value, ctx)?);
                            }
                        }
                        out
                    } else {
                        self.lower_call_args(args, ctx)?
                    };
                    let (mut args_hir, args_in_slot_order) =
                        self.bind_module_call_args(&target, args, lowered_args, ctx)?;
                    if args_in_slot_order
                        && !args.iter().any(|a| matches!(a.value, Expr::Spread(_)))
                        && args_hir.iter().any(|a| self.arg_needs_presence_narrowing(a, ctx))
                    {
                        let bare_fallback = (!self.own_declared_function_names.contains(method)
                            && self.imported_function_names.contains(method))
                        .then_some(method);
                        self.narrow_fn_args_for_symbol(&target, bare_fallback, &mut args_hir, ctx)?;
                    }
                    let ret_ty = self.named_callable_return_type(&target).unwrap_or(TypeId::ANY);
                    return Ok(HirExpr {
                        kind: HirExprKind::Call {
                            func: Box::new(HirExpr {
                                kind: HirExprKind::Global(target),
                                ty: TypeId::ANY,
                            }),
                            args: args_hir,
                        },
                        ty: ret_ty,
                    });
                }
                if let Some((type_name, struct_ty)) = self.resolve_flatten_namespace_type(recv_name, method) {
                    self.gate_private_namespace_ref(recv_name, method);
                    return self.lower_resolved_constructor(&type_name, struct_ty, args, ctx);
                }
                // `recv_name` is a whole-module namespace (`use shapes3 as Counter`,
                // `use named.Foo as F`) with no module function or type named
                // `method`. Only a self-named class (matching the module's file
                // stem, or its parent directory when the file is `__init__.spl`)
                // may answer static calls through the module binding; never fall
                // through to `self.module.types.lookup(recv_name)` when `recv_name`
                // is an alias that happens to match a class declared inside the
                // module (`use shapes3 as Counter; Counter.only()`).
                if let Some(source_owner) = self.flatten_namespace_owner(recv_name).map(str::to_string) {
                    let importer = self.current_function_owner.as_deref().unwrap_or("<entry>");
                    let explicitly_imported = self.local_fn_import_bindings.contains_key(recv_name)
                        || self
                            .flatten_owner_import_bindings
                            .get(importer)
                            .is_some_and(|b| b.contains_key(recv_name));
                    let own_type = self.own_declared_type_names.contains(recv_name);
                    if !explicitly_imported && !own_type {
                        let module_stem = {
                            let p = std::path::Path::new(&source_owner);
                            p.file_stem().and_then(|s| s.to_str()).and_then(|stem| {
                                if stem == "__init__" {
                                    p.parent()
                                        .and_then(|dir| dir.file_name())
                                        .and_then(|s| s.to_str())
                                } else {
                                    Some(stem)
                                }
                            })
                        };
                        if let Some(stem) = module_stem {
                            if let Some((type_name, _)) = self.resolve_flatten_namespace_type(recv_name, stem) {
                                let has_static = self.resolve_static_member_name(&type_name, method).is_some()
                                    || self.static_enum_variant_type(&type_name, method).is_some();
                                if has_static {
                                    self.gate_private_namespace_ref(recv_name, stem);
                                    return self.lower_static_member_call_with_sugar(&type_name, method, args, ctx);
                                }
                            }
                        }
                        return Err(LowerError::Unsupported(format!(
                            "module `{recv_name}` has no function `{method}`"
                        )));
                    }
                }
            }
            // this.* intrinsics
            if recv_name == "this" {
                if let Some(result) = self.lower_this_method(method, args)? {
                    return Ok(result);
                }
            }
            // thread_group.* intrinsics
            else if recv_name == "thread_group" {
                if let Some(result) = self.lower_thread_group_method(method, args)? {
                    return Ok(result);
                }
            }
            // gpu.* intrinsics
            else if recv_name == "gpu" {
                if let Some(result) = self.lower_gpu_method(method, args, ctx)? {
                    return Ok(result);
                }
            }
            // SIMD type static methods: f32x4.load(), f32x8.gather(), etc.
            else if self.is_simd_static_type_name(recv_name) {
                if let Some(result) = self.lower_simd_static_method(recv_name, method, args, ctx)? {
                    return Ok(result);
                }
            }
            else if ctx.lookup(recv_name).is_none()
                && self.active_fn_generic_params.iter().any(|p| p == recv_name)
            {
                let args_hir = self.lower_call_args(args, ctx)?;
                let trait_name = self
                    .active_fn_generic_bounds
                    .iter()
                    .find(|b| b.type_param == *recv_name)
                    .and_then(|b| b.bounds.first().map(|tb| tb.trait_name.clone()));
                return Ok(HirExpr {
                    kind: HirExprKind::TypeParamStaticCall {
                        type_param: recv_name.to_string(),
                        trait_name,
                        method: method.to_string(),
                        args: args_hir,
                    },
                    ty: TypeId::ANY,
                });
            }
            else if ctx.lookup(recv_name).is_none() && method == "default" && args.is_empty() {
                if let Some(prim_default) = Self::primitive_default_hir_expr(recv_name) {
                    return Ok(prim_default);
                }
            }
            // Static method calls on classes/structs
            // Only treat as static method if the name is NOT a local variable
            // (e.g., `text` is both a type alias and could be a variable name)
            // `Result`/`Option` are builtin generic enums: their instantiations are
            // registered unnamed (type_resolver `register()`), so `types.lookup`
            // misses them in modules that never lower the enum declaration itself
            // (e.g. freestanding/entry-closure kernel modules without the std
            // prelude). Without this, `Result.Ok(x)` degrades to a dynamic method
            // call on an unresolved global `Result` → rt_function_not_found → NIL.
            // Routing them through static-member lowering emits Global("Result::Ok")
            // which MIR canonicalizes to ResultOk/ResultErr/OptionSome/OptionNone.
            else if ctx.lookup(recv_name).is_none()
                && (self.module.types.lookup(recv_name).is_some() || recv_name == "Result" || recv_name == "Option")
            {
                if let Some(result) = self.lower_simd_static_method(recv_name, method, args, ctx)? {
                    return Ok(result);
                }
                let mut res = self.lower_static_member_call_with_sugar(recv_name, method, args, ctx)?;
                if let Expr::GenericInst { type_args, .. } = receiver {
                    if !type_args.is_empty() {
                        // Only instantiate `recv_name<type_args>` into `res.ty` when the
                        // static method actually returns `recv_name` (or is a builtin
                        // `Option`/`Result` variant constructor or unannotated `new`
                        // initializer). A fallible factory like `Ring<A, B>.create(..) ->
                        // Result<Ring<A, B>, E>` must keep its `Result` outer type (refining
                        // its `Ok` payload when that payload is `recv_name`), and an unknown
                        // static method (`TypeId::ANY`) must stay `ANY` rather than guessing
                        // `struct Ring`.
                        let returns_recv_directly = matches!(
                            self.module.types.get(res.ty),
                            Some(HirType::Struct { name, .. } | HirType::Enum { name, .. })
                                if name == recv_name || name.ends_with(&format!(".{recv_name}"))
                        ) || (matches!(recv_name.as_str(), "Result" | "Option")
                            && matches!(method, "Ok" | "Err" | "Some" | "None"))
                            || (method == "new"
                                && res.ty == TypeId::ANY
                                && self.initializer_new_types.contains(recv_name));
                        if returns_recv_directly {
                            if let Ok(concrete_ty) = self.resolve_type(&ast::Type::Generic {
                                name: recv_name.to_string(),
                                args: type_args.clone(),
                            }) {
                                if concrete_ty != TypeId::ANY {
                                    res.ty = concrete_ty;
                                }
                            }
                        } else if let Some(HirType::Enum {
                            name: enum_name,
                            variants,
                            generic_params,
                            is_generic_template,
                            type_bindings,
                        }) = self.module.types.get(res.ty).cloned()
                        {
                            if enum_name == "Result" {
                                let ok_matches_recv = variants.iter().find_map(|(v, payload)| {
                                    (v == "Ok")
                                        .then(|| payload.as_ref().and_then(|p| p.first()).copied())
                                        .flatten()
                                }).is_some_and(|ok_ty| {
                                    matches!(
                                        self.module.types.get(ok_ty),
                                        Some(HirType::Struct { name, .. } | HirType::Enum { name, .. })
                                            if name == recv_name || name.ends_with(&format!(".{recv_name}"))
                                    )
                                });
                                if ok_matches_recv {
                                    if let Ok(concrete_ty) = self.resolve_type(&ast::Type::Generic {
                                        name: recv_name.to_string(),
                                        args: type_args.clone(),
                                    }) {
                                        if concrete_ty != TypeId::ANY {
                                            let refined_variants = variants
                                                .into_iter()
                                                .map(|(v, payload)| {
                                                    if v == "Ok" {
                                                        (v, Some(vec![concrete_ty]))
                                                    } else {
                                                        (v, payload)
                                                    }
                                                })
                                                .collect();
                                            let mut refined_bindings = type_bindings;
                                            refined_bindings.insert("T".to_string(), concrete_ty);
                                            res.ty = self.module.types.register(HirType::Enum {
                                                name: enum_name,
                                                variants: refined_variants,
                                                generic_params,
                                                is_generic_template,
                                                type_bindings: refined_bindings,
                                            });
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else if let Some(target_ty) = inherited_target_type {
                    if matches!(
                        self.module.types.get(target_ty),
                        Some(HirType::Struct { name, .. }) if name == recv_name || name.ends_with(&format!(".{recv_name}"))
                    ) {
                        res.ty = target_ty;
                    }
                }
                return Ok(res);
            }
        } else if let Expr::FieldAccess {
            receiver: inner_recv,
            field: inner_field,
        } = receiver_base
        {
            if let Expr::Identifier(ns) = inner_recv.as_ref() {
                if ctx.lookup(ns).is_none() {
                    if let Some((type_name, _)) = self.resolve_flatten_namespace_type(ns, inner_field) {
                        self.gate_private_namespace_ref(ns, inner_field);
                        if let Some(result) = self.lower_simd_static_method(&type_name, method, args, ctx)? {
                            return Ok(result);
                        }
                        return self.lower_static_member_call_with_sugar(&type_name, method, args, ctx);
                    }
                    // `alias.Type.static_fn(...)` through a module import
                    // (`use a.b as alias`). Lowering `alias.Type` as a value
                    // made it the receiver of a `MethodCallStatic`, so a
                    // static function received it as its first argument
                    // (LLVM: `make(n)` read the receiver word as `n`).
                    // Resolve the type as `alias.Type(...)` does and call the
                    // static member as `use a.b.{Type}` would.
                    // seed_llvm_module_alias_static_call_wrong_value_2026-12-23
                    let qualified = format!("{ns}.{inner_field}");
                    let target = self
                        .qualified_import_functions
                        .as_ref()
                        .and_then(|functions| functions.get(&qualified))
                        .cloned();
                    if let Some(target) = target {
                        // Refuse a shadowed `alias.Type.static_fn(...)` exactly
                        // like `alias.Type(...)`: falling through to the old
                        // `MethodCallStatic` path hands the receiver word as
                        // the first parameter on LLVM.
                        // seed_llvm_module_alias_static_call_wrong_value_2026-12-23
                        if let Some(struct_ty) = self.qualified_import_constructor_type(ns, &target, inner_field)? {
                            let type_name = if self.module.types.lookup(inner_field) == Some(struct_ty) {
                                Some(inner_field.clone())
                            } else {
                                match self.module.types.get(struct_ty) {
                                    Some(HirType::Struct { name, .. }) => Some(name.clone()),
                                    _ => None,
                                }
                            };
                            if let Some(type_name) = type_name {
                                if self.static_member_return_type(&type_name, method).is_some() {
                                    return self.lower_static_member_call_with_sugar(&type_name, method, args, ctx);
                                }
                            }
                        }
                    }
                }
            }
        }

        // Check for SIMD vector instance methods
        let receiver_hir = self.lower_expr(receiver, ctx)?;
        let receiver_hir = Self::narrowed_payload_read(receiver_hir, ctx);
        // `p.unwrap()` with `p` a tested accessor binding (or a direct
        // `a.last().unwrap()` / `b.pop().unwrap()` call) whose element answers
        // `method` itself (a `Result`, or a type that declares the method):
        // the call is the element's, on the checked payload.
        let own_method = self.element_answers(receiver_hir.ty, method);
        let receiver_hir = if own_method {
            let receiver_hir = self.tested_accessor_payload(receiver_hir, ctx);
            if self.is_slot_yielding_array_accessor(&receiver_hir)
                && !self.is_optional_source_type(receiver_hir.ty)
                && self.has_declared_user_method(receiver_hir.ty, method)
            {
                HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_unwrap_or_trap".to_string(),
                        args: vec![receiver_hir.clone()],
                    },
                    ty: receiver_hir.ty,
                }
            } else {
                receiver_hir
            }
        } else {
            receiver_hir
        };
        let receiver_hir = if super::stmt_lowering::keeps_option_receiver(method) {
            receiver_hir
        } else {
            let receiver_hir = self.guarded_sequence_read(receiver_hir, ctx);
            self.optional_receiver_payload(receiver_hir, method)
        };
        // `a.last().is_some()`: the reader needs the Option, not the plain word
        // (`[3].last().unwrap_or(9)` gave 9). Retyped here, so a reader that no
        // builtin arm takes still sees it.
        let receiver_hir = match method {
            "is_some" | "is_none" if !own_method => self.array_accessor_as_optional(receiver_hir),
            "expect" | "unwrap_or" | "unwrap_or_else" => self.scalar_accessor_as_optional(receiver_hir),
            "unwrap" if matches!(receiver_hir.ty, TypeId::F32 | TypeId::F64) => {
                self.scalar_accessor_as_optional(receiver_hir)
            }
            _ => receiver_hir,
        };

        // Collapse an immediate Result.ok()/err().unwrap() before dispatching
        // `unwrap` on the payload. The Result projection has already bound its
        // subject to one synthetic local, so this retains single evaluation
        // and checks the OUTER Result tag before extracting any payload.
        if args.is_empty() && method == "unwrap" {
            if let (HirExprKind::LetIn { local_idx, value, .. }, Expr::MethodCall { method: projected, .. }) =
                (&receiver_hir.kind, receiver)
            {
                if (projected == "ok" || projected == "err")
                    && matches!(self.module.types.get(value.ty), Some(HirType::Enum { name, .. }) if name == "Result")
                {
                    let variant = if projected == "ok" { "Ok" } else { "Err" };
                    if let Some(payload_ty) = self.enum_variant_payload_type_for_builtin_method(value.ty, variant) {
                        return Ok(self.build_result_method_projection(
                            (**value).clone(),
                            *local_idx,
                            variant,
                            payload_ty,
                            receiver_hir.ty,
                            true,
                        ));
                    }
                }
            }
        }

        self.lower_method_call_on_hir_receiver(receiver_hir, method, args, generic_args, inherited_target_type, ctx)
    }

    pub(in crate::hir::lower) fn lower_functional_update_parts(
        &mut self,
        target: &Expr,
        method: &str,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<(Vec<HirStmt>, HirExpr)> {
        let target_hir = self.lower_expr(target, ctx)?;
        let mut stmts = Vec::new();
        let frozen_target = if crate::hir::lower::stmt_lowering::hir_place_index_has_effects(&target_hir) {
            crate::hir::lower::stmt_lowering::freeze_hir_place_indices(target_hir, ctx, &mut stmts)
        } else {
            target_hir
        };
        let call_hir = self.lower_method_call_on_hir_receiver(
            frozen_target.clone(),
            method,
            args,
            &[],
            None,
            ctx,
        )?;
        let is_array = matches!(self.module.types.get(frozen_target.ty), Some(HirType::Array { .. }));
        let is_unit_mutator = call_hir.ty == TypeId::VOID
            || call_hir.ty == TypeId::NIL
            || (is_array && matches!(method, "push" | "append"));
        if is_unit_mutator {
            stmts.push(HirStmt::Expr(call_hir));
        } else {
            self.check_self_mutation_in_fn_method(&frozen_target, ctx)?;
            self.reject_float_join_for_int_slot(frozen_target.ty, &call_hir, "the assignment target", ctx)?;
            stmts.push(HirStmt::Assign {
                target: frozen_target.clone(),
                value: call_hir,
            });
        }
        Ok((stmts, frozen_target))
    }

    fn lower_method_call_on_hir_receiver(
        &mut self,
        receiver_hir: HirExpr,
        method: &str,
        args: &[ast::Argument],
        generic_args: &[ast::Type],
        inherited_target_type: Option<TypeId>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        // Stage 1 census hook: placed immediately after the receiver is
        // lowered, BEFORE the builtin/string-method dispatch below
        // early-returns, so no watched primitive escapes the count.
        self.emit_text_index_census(method, receiver_hir.ty);
        if let Some(HirType::Simd { .. }) = self.module.types.get(receiver_hir.ty) {
            if let Some(result) = self.lower_simd_instance_method(&receiver_hir, method, args, ctx)? {
                return Ok(result);
            }
        }

        // Check for builtin collection/string methods
        let saved_builtin_target = if method == "map" {
            inherited_target_type.map(|t| std::mem::replace(&mut self.expected_target_type, Some(t)))
        } else {
            None
        };
        let builtin_res = self.lower_builtin_method_call(&receiver_hir, method, args, ctx);
        if let Some(prev) = saved_builtin_target {
            self.expected_target_type = prev;
        }
        if let Some(result) = builtin_res? {
            return Ok(result);
        }

        // todo 1130: `t.f(args)` where `f` labels an element of a labeled
        // tuple. A tuple has no user methods, so once no builtin tuple method
        // took the name this is a load of that element plus a call through
        // it (an ordinary call: MIR refuses a non-callable element, and the
        // fn-value argument check applies). It used to be a runtime method
        // dispatch on `Tuple.f`, which exists on neither engine.
        let is_builtin_tuple_method = matches!(
            method,
            "len"
                | "length"
                | "is_empty"
                | "get"
                | "first"
                | "last"
                | "to_array"
                | "has"
                | "contains"
                | "index_of"
                | "rev"
                | "reverse"
                | "map"
                | "zip"
                | "enumerate"
        );
        let labeled_field = if is_builtin_tuple_method {
            None
        } else {
            match self.module.types.get(receiver_hir.ty) {
                Some(HirType::LabeledTuple(fields)) => fields
                    .iter()
                    .enumerate()
                    .find(|(_, (label, _))| label == method)
                    .map(|(i, (_, ty))| (i, *ty)),
                _ => None,
            }
        };
        if let Some((index, field_ty)) = labeled_field {
            if let Some(named) = args.iter().find_map(|a| a.name.as_deref()) {
                return Err(LowerError::Unsupported(
                    crate::hir::lower::named_arg_function_value_message(&format!("the field `{method}`"), named),
                ));
            }
            let ret_ty = match self.module.types.get(field_ty) {
                Some(HirType::Function { ret, .. }) => *ret,
                _ => TypeId::ANY,
            };
            let func = HirExpr {
                kind: HirExprKind::Index {
                    receiver: Box::new(receiver_hir),
                    index: Box::new(HirExpr {
                        kind: HirExprKind::Integer(index as i64),
                        ty: TypeId::I64,
                    }),
                },
                ty: field_ty,
            };
            let args_hir = self.lower_call_args(args, ctx)?;
            self.check_fn_value_call_args(field_ty, args, &args_hir, method, ctx)?;
            return Ok(HirExpr {
                kind: HirExprKind::Call {
                    func: Box::new(func),
                    args: args_hir,
                },
                ty: ret_ty,
            });
        }

        self.reject_unknown_result_method(receiver_hir.ty, method)?;
        self.reject_optional_len_method(receiver_hir.ty, method)?;
        self.reject_default_of_unknown_receiver(receiver_hir.ty, method, args)?;

        // Lower arguments for generic method call
        // A lambda passed positionally to a `fn(...)`-typed METHOD parameter
        // takes that parameter's declared callback parameter types, exactly
        // as for a free function (`expr/calls.rs`). Without this an
        // unannotated `\x` defaulted to I64 whatever the method declares, so
        // `cell.with(\x: x * 2.0, 1.25)` on `fn with<T>(f: fn(T) -> T, ..)`
        // decoded a boxed float as an integer.
        let callback_param_types = self.method_callback_types_for_call(&receiver_hir, method, args);
        let method_bool_targets = self.method_bool_targets_for_call(&receiver_hir, method, args, ctx);
        let method_opt_array_targets = self.method_optional_array_targets_for_call(&receiver_hir, method, args);
        let mut hir_args = if callback_param_types.is_some()
            || method_bool_targets.is_some()
            || method_opt_array_targets.is_some()
        {
            let mut out = Vec::with_capacity(args.len());
            for (i, arg) in args.iter().enumerate() {
                match (&arg.value, callback_param_types.as_ref().and_then(|c| c.get(i))) {
                    (
                        Expr::Lambda {
                            params,
                            body,
                            capture_all,
                            return_type,
                            ..
                        },
                        Some(Some((fn_ty, param_tys))),
                    ) => {
                        let saved = std::mem::replace(&mut self.expected_target_type, Some(*fn_ty));
                        let res = self.lower_lambda_with_param_types(
                            params,
                            body,
                            *capture_all,
                            return_type.as_deref(),
                            ctx,
                            param_tys,
                        );
                        self.expected_target_type = saved;
                        out.push(res?);
                    }
                    _ if method_bool_targets.as_ref().and_then(|t| t.get(i)).copied().unwrap_or(false) => {
                        let saved = std::mem::replace(&mut self.expected_target_type, Some(TypeId::BOOL));
                        let res = self.lower_expr(&arg.value, ctx);
                        self.expected_target_type = saved;
                        out.push(res?);
                    }
                    _ if method_opt_array_targets.as_ref().and_then(|t| t.get(i).copied().flatten()).is_some() => {
                        let target_ty = method_opt_array_targets.as_ref().and_then(|t| t.get(i).copied().flatten());
                        let saved = std::mem::replace(&mut self.expected_target_type, target_ty);
                        let res = self.lower_expr(&arg.value, ctx);
                        self.expected_target_type = saved;
                        out.push(res?);
                    }
                    _ => out.push(self.lower_expr(&arg.value, ctx)?),
                }
            }
            out
        } else {
            self.lower_call_args(args, ctx)?
        };
        // Source arguments for the name-keyed per-slot checks; `None` once
        // named arguments have been bound into declared slot order.
        let mut row_args: Option<&[ast::Argument]> = Some(args);
        // Use the concrete receiver owner in the default lookup.  A bare
        // method-name table would let same-named methods on unrelated classes
        // supply each other's defaults.  MethodCall args exclude the receiver,
        // matching the method declaration's user-visible parameter list here.
        if args.iter().all(|arg| arg.name.is_none()) {
            if let Some(owner) = self.module.types.get_type_name(receiver_hir.ty).map(|s| s.to_string()) {
                let key = format!("{}.{}", owner, method);
                let bare_owner = owner.split('<').next().unwrap_or(&owner);
                let bare_owner = bare_owner.rsplit('.').next().unwrap_or(bare_owner);
                let bare_key = format!("{bare_owner}.{method}");
                let params = self.fn_param_defaults.get(&key)
                    .or_else(|| self.global_method_param_defaults.as_ref().and_then(|defs| defs.get(&key)))
                    .or_else(|| self.fn_param_defaults.get(&bare_key))
                    .or_else(|| self.global_method_param_defaults.as_ref().and_then(|defs| defs.get(&bare_key)))
                    .cloned();
                if let Some(ref params) = params {
                    self.fill_omitted_default_args(&key, params, &mut hir_args, ctx)?;
                }
                let names = self.method_param_names.get(&key)
                    .or_else(|| self.method_param_names.get(&bare_key));
                if let Some(names) = names.filter(|n| !n.is_empty()) {
                    let has_spread = args.iter().any(|a| matches!(a.value, Expr::Spread(_)));
                    Self::check_positional_call_arity(
                        &key,
                        names,
                        params.as_deref(),
                        hir_args.len(),
                        has_spread,
                    )?;
                }
            }
        } else if !args.iter().any(|arg| matches!(arg.value, Expr::Spread(_))) {
            let owner = self.module.types.get_type_name(receiver_hir.ty).map(|s| s.to_string());
            if let Some(named) = args.iter().find_map(|a| a.name.as_deref()) {
                let is_callable_field = self.callable_struct_field_fn_type(&receiver_hir, method).is_some() || {
                    let mut owner_ty = receiver_hir.ty;
                    while let Some(HirType::Pointer { inner, .. }) = self.module.types.get(owner_ty) {
                        owner_ty = *inner;
                    }
                    let has_any_or_opt_fn_field = match self.module.types.get(owner_ty) {
                        Some(HirType::Struct { fields, .. }) => fields.iter().find(|(n, _)| n == method).is_some_and(
                            |(_, fty)| {
                                *fty == TypeId::ANY
                                    || matches!(
                                        self.module.types.get(*fty),
                                        Some(HirType::Pointer { inner, .. })
                                            if matches!(self.module.types.get(*inner), Some(HirType::Function { .. }))
                                    )
                                    || matches!(
                                        self.module.types.get(*fty),
                                        Some(HirType::Enum { name, type_bindings, .. })
                                            if name == "Option"
                                                && type_bindings
                                                    .get("T")
                                                    .and_then(|p| self.module.types.get(*p))
                                                    .is_some_and(|t| matches!(t, HirType::Function { .. }))
                                    )
                            },
                        ),
                        _ => false,
                    };
                    if has_any_or_opt_fn_field {
                        let has_declared_method = owner.as_deref().is_some_and(|o| {
                            let key = format!("{o}.{method}");
                            let bare = o.split('<').next().unwrap_or(o);
                            let bare = bare.rsplit('.').next().unwrap_or(bare);
                            let bare_key = format!("{bare}.{method}");
                            self.method_param_names.contains_key(&key)
                                || self.method_param_names.contains_key(&bare_key)
                        });
                        !has_declared_method
                    } else {
                        false
                    }
                };
                if is_callable_field {
                    return Err(LowerError::Unsupported(
                        crate::hir::lower::named_arg_function_value_message(&format!("the field `{method}`"), named),
                    ));
                }
            }
            let (bound, reordered) = self.bind_named_method_args(owner.as_deref(), method, args, hir_args, ctx)?;
            hir_args = bound;
            if reordered {
                // `hir_args` is now in declared slot order: the per-slot
                // checks below must not re-map it through the source names.
                row_args = None;
            }
        }

        if !args.iter().any(|a| matches!(a.value, Expr::Spread(_)))
            && hir_args.iter().any(|a| self.arg_needs_presence_narrowing(a, ctx))
        {
            let positional = args.iter().all(|a| a.name.is_none());
            let mut concrete_ty = receiver_hir.ty;
            if let Some(HirType::Pointer { inner, .. }) = self.module.types.get(concrete_ty) {
                concrete_ty = *inner;
            }
            if let Some(HirType::Struct { name: owner, .. }) = self.module.types.get(concrete_ty) {
                if positional || row_args.is_none() {
                    let bare_owner = owner.rsplit('.').next().unwrap_or(owner);
                    let key = format!("{bare_owner}.{method}");
                    self.narrow_method_args_for_key(&key, &mut hir_args, ctx)?;
                }
            } else if let Some((trait_name, params, _)) = self.trait_method_param_rows(&receiver_hir, method, ctx) {
                let source = row_args.filter(|s| s.iter().any(|a| a.name.is_some()));
                let trait_key = format!("{trait_name}.{method}");
                let mut next = 0;
                for (i, arg) in hir_args.iter_mut().enumerate() {
                    let slot_idx = trait_param_slot_index(&params, source, i, &mut next);
                    if !self.arg_needs_presence_narrowing(arg, ctx) {
                        continue;
                    }
                    let Some(slot) = slot_idx else {
                        continue;
                    };
                    let Some(param) = params.get(slot) else {
                        continue;
                    };
                    let resolved_ty = param
                        .type_name
                        .as_deref()
                        .and_then(|n| self.lookup_type_resolving_alias(n));
                    if param.is_optional || resolved_ty.is_some_and(|ty| self.is_optional_source_type(ty)) {
                        let inner = resolved_ty
                            .and_then(|ty| self.option_payload(ty))
                            .or(resolved_ty);
                        *arg = self.optional_slot_value(arg.clone(), inner, ctx);
                    } else if param.is_dyn_trait
                        || self.is_non_optional_trait_method_param(&trait_key, slot)
                        || param
                            .type_name
                            .as_deref()
                            .is_some_and(|n| self.module.trait_infos.contains_key(n))
                    {
                        *arg = self.narrowed_value_for_trait_slot(arg.clone(), ctx);
                    } else if let Some(slot_ty) = resolved_ty {
                        self.reject_accessor_argument(slot_ty, arg, slot, &trait_key)?;
                        *arg = self.narrowed_value_for_slot(arg.clone(), slot_ty, ctx);
                    }
                }
            }
        }

        // A statically typed tuple `.get(constant_index)` has a precise
        // per-position result type. Leaving it as the generic ANY return type
        // makes MIR either retain a tagged RuntimeValue for an integer sink or
        // unbox it while an ANY consumer (notably print) still expects the
        // tagged representation. Keep this gate identical to MIR lowering:
        // only one non-negative, in-range integer literal on a direct
        // Tuple/LabeledTuple receiver is refined. Every dynamic/error shape
        // retains generic method typing and dispatch.
        let tuple_get_return_ty = if method == "get" && hir_args.len() == 1 {
            match &hir_args[0].kind {
                HirExprKind::Integer(index) => {
                    usize::try_from(*index)
                        .ok()
                        .and_then(|index| match self.module.types.get(receiver_hir.ty) {
                            Some(HirType::Tuple(elements)) => elements.get(index).copied(),
                            Some(HirType::LabeledTuple(fields)) => fields.get(index).map(|(_, ty)| *ty),
                            _ => None,
                        })
                }
                _ => None,
            }
        } else {
            None
        };

        if (method == "append" || method == "push") && hir_args.len() == 1 {
            if let HirExprKind::Local(local_idx) = receiver_hir.kind {
                if let Some(HirType::Array { element, size }) = self.module.types.get(receiver_hir.ty).cloned() {
                    if element == self.type_inference_config.empty_array_default && size == Some(0) {
                        let refined_ty = self.module.types.register(HirType::Array {
                            element: hir_args[0].ty,
                            size,
                        });
                        if let Some(local) = ctx.locals.get_mut(local_idx) {
                            local.ty = refined_ty;
                        }
                    }
                }
            }
        }

        // Enum-slot admission for a user method (see
        // `reject_callable_for_enum_slot`): only positional calls on a
        // receiver whose class/struct is declared in this file, so the
        // recorded `Owner.method` row is the one the author wrote. The
        // `[u8]`-into-word-array check also follows named arguments.
        if !args.iter().any(|a| matches!(a.value, Expr::Spread(_))) {
            let positional = args.iter().all(|a| a.name.is_none());
            self.census_option_method_args(receiver_hir.ty, method, &hir_args, positional, ctx)?;
            // The float-into-int check can only reject a float argument.
            let has_float_arg = positional && hir_args.iter().any(|a| matches!(a.ty, TypeId::F32 | TypeId::F64));
            let has_any_scalar_arg = hir_args.iter().any(|a| self.is_primitive_scalar_type(a.ty));
            // For instance methods, named args were already reordered into slot
            // order by `bind_named_method_args` when `row_args.is_none()`.
            let has_scalar_arg = (positional || row_args.is_none()) && has_any_scalar_arg;
            // The `[u8]`-into-word-array check can only reject a `[u8]` argument.
            let has_range_arg = hir_args.iter().any(|arg| Self::value_int_literals(arg).is_some());
            let has_array_arg = hir_args.iter().any(|a| self.array_argument_needs_slot_check(a));
            if let Some(HirType::Struct { name: owner, .. }) = self.module.types.get(receiver_hir.ty) {
                let bare_owner = owner.rsplit('.').next().unwrap_or(owner).to_string();
                let declared_here = positional
                    && self
                        .struct_decl_files
                        .get(&bare_owner)
                        .is_some_and(|decl_file| *decl_file == self.current_file);
                if has_array_arg {
                    if let Some(row) = self.method_param_array_elems.get(&format!("{bare_owner}.{method}")) {
                        self.reject_u8_arrays_in_row(row, row_args, &hir_args, &format!("{bare_owner}.{method}"))?;
                    }
                }
                if declared_here || has_float_arg || has_scalar_arg || (has_range_arg && (positional || row_args.is_none())) {
                    let slot_types: Vec<Option<TypeId>> = self
                        .method_param_type_names
                        .get(&format!("{bare_owner}.{method}"))
                        .map(|names| names.iter().map(|n| n.as_deref().and_then(|n| self.module.types.lookup(n))).collect())
                        .unwrap_or_default();
                    let optional_row = self.method_param_optional_slots.get(&format!("{bare_owner}.{method}"));
                    for (i, (arg, pty)) in hir_args.iter().zip(slot_types.iter()).enumerate() {
                        if let Some(pty) = pty {
                            let slot = format!("argument {} of `{bare_owner}.{method}`", i + 1);
                            if declared_here {
                                self.reject_callable_for_enum_slot(*pty, arg, &slot)?;
                            }
                            if positional || row_args.is_none() {
                                self.reject_out_of_range_literal(*pty, arg, &slot)?;
                            }
                            // Preserve the existing positional float rule when a
                            // named integer literal triggers this admission pass.
                            if declared_here || has_float_arg {
                                let optional = optional_row.and_then(|row| row.get(i)).copied().unwrap_or(false);
                                self.reject_float_for_method_slot(*pty, optional, arg, &slot)?;
                            }
                            if declared_here || has_scalar_arg {
                                self.reject_scalar_for_struct_slot(*pty, arg, &slot, Some(ctx))?;
                            }
                        }
                    }
                }
            }
            if has_float_arg || has_any_scalar_arg || has_array_arg || has_range_arg {
                if let Some((trait_name, names, array_row)) = self.trait_method_param_rows(&receiver_hir, method, ctx) {
                    self.reject_u8_arrays_in_row(&array_row, row_args, &hir_args, &format!("{trait_name}.{method}"))?;
                    self.reject_trait_literal_ranges(&names, row_args, &hir_args, &format!("{trait_name}.{method}"))?;
                    if positional && has_float_arg {
                        for (i, (arg, param)) in hir_args.iter().zip(&names).enumerate() {
                            if let Some(pty) = param.type_name.as_deref().and_then(|n| self.module.types.lookup(n)) {
                                let slot = format!("argument {} of `{trait_name}.{method}`", i + 1);
                                self.reject_float_for_method_slot(pty, param.is_optional, arg, &slot)?;
                            }
                        }
                    }
                    if has_any_scalar_arg {
                        let source = row_args.filter(|s| s.iter().any(|a| a.name.is_some()));
                        let mut next = 0;
                        for (i, arg) in hir_args.iter().enumerate() {
                            let Some(index) = trait_param_slot_index(&names, source, i, &mut next) else {
                                continue;
                            };
                            if let Some(pty) = names
                                .get(index)
                                .and_then(|p| p.type_name.as_deref())
                                .and_then(|n| self.module.types.lookup(n))
                            {
                                let slot = format!("argument {} of `{trait_name}.{method}`", index + 1);
                                self.reject_scalar_for_struct_slot(pty, arg, &slot, Some(ctx))?;
                            }
                        }
                    }
                }
            }
        }

        let mut resolved_generic_args = Vec::with_capacity(generic_args.len());
        for ga in generic_args {
            resolved_generic_args.push(self.resolve_type(ga)?);
        }
        if resolved_generic_args.is_empty() && self.method_has_generic_params(method) {
            if let Some(target_ty) = inherited_target_type.filter(|ty| *ty != TypeId::ANY && *ty != TypeId::VOID) {
                resolved_generic_args.push(target_ty);
            }
        }

        // Look up return type from module functions
        let recv_ty = receiver_hir.ty;
        let unannotated_erased = self.is_unannotated_erased_receiver(&receiver_hir, ctx);
        let mut return_ty = match tuple_get_return_ty {
            Some(ty) => ty,
            None => self.method_return_type_marking_guess_with_erased(recv_ty, method, unannotated_erased),
        };
        if let Some(&first_generic) = resolved_generic_args.first() {
            // The result word of an erased body is tagged. Typed as the plain
            // scalar it was read undecoded (`true` for false, 24 for 3); typed
            // `any`, the place that takes it decodes it.
            let tagged_scalar = method != "collect"
                && matches!(
                    self.module.types.get(first_generic),
                    Some(HirType::Bool | HirType::Int { .. } | HirType::Float { .. })
                );
            if first_generic != TypeId::ANY
                && !tagged_scalar
                && (method == "collect" || (return_ty == TypeId::ANY && self.method_returns_generic_param(method)))
            {
                return_ty = first_generic;
            }
        }
        if return_ty == TypeId::ANY {
            if let Some(ufcs_ret) = self.ufcs_free_fn_return_type(recv_ty, method, hir_args.len()) {
                return_ty = ufcs_ret;
            }
        }

        // A user enum declaring its own Option/Result-named method (e.g.
        // `enum MyBox: fn unwrap() -> i64`) must call `MyBox.unwrap(self)`
        // directly: MIR's `MethodCall` lowering intercepts `"unwrap"` on any
        // payload-bearing enum via `rt_unwrap_or_trap`.
        if matches!(
            method,
            "unwrap" | "unwrap_err" | "is_some" | "is_none" | "is_ok" | "is_err"
        ) && self.has_declared_user_method(recv_ty, method)
        {
            if let Some(HirType::Enum { name: enum_name, .. }) = self.module.types.get(recv_ty).cloned() {
                if enum_name != "Option" && enum_name != "Result" {
                    let qualified = format!("{enum_name}.{method}");
                    let func_ty = self.globals.get(&qualified).copied().unwrap_or(TypeId::ANY);
                    let mut call_args = Vec::with_capacity(1 + hir_args.len());
                    call_args.push(receiver_hir);
                    call_args.extend(hir_args);
                    return Ok(HirExpr {
                        kind: HirExprKind::Call {
                            func: Box::new(HirExpr {
                                kind: HirExprKind::Global(qualified),
                                ty: func_ty,
                            }),
                            args: call_args,
                        },
                        ty: return_ty,
                    });
                }
            }
        }

        // Generate generic method call for user-defined methods
        // Uses dynamic dispatch since we don't know the concrete type at compile time
        Ok(HirExpr {
            kind: HirExprKind::MethodCall {
                receiver: Box::new(receiver_hir),
                method: method.to_string(),
                args: hir_args,
                dispatch: DispatchMode::Dynamic,
                generic_args: resolved_generic_args,
            },
            ty: return_ty,
        })
    }

    /// A method call on a statically typed `Result<T, E>` must name a member
    /// of `Result` (or a user `impl`/trait method of that name). Anything else
    /// used to compile and return the `<value:0xffffffffffffffff>` sentinel.
    fn reject_unknown_result_method(&self, recv_ty: TypeId, method: &str) -> LowerResult<()> {
        const RESULT_MEMBERS: &[&str] = &[
            "is_ok", "is_err", "unwrap", "expect", "unwrap_or", "unwrap_or_else", "unwrap_err",
            "expect_err", "ok", "err", "or", "map", "map_err", "and_then", "or_else", "flatten",
            "to_string", "to_text", "clone", "eq", "ne", "hash", "cmp", "partial_cmp", "lt", "le",
            "gt", "ge", "fmt", "type_name", "class_name",
        ];
        if !matches!(self.module.types.get(recv_ty), Some(HirType::Enum { name, .. }) if name == "Result") {
            return Ok(());
        }
        if RESULT_MEMBERS.contains(&method) || self.suffix_guessed_return_types.contains(&recv_ty) {
            return Ok(());
        }
        let suffix = format!(".{method}");
        // Free functions are registered under their BARE name and reach a
        // receiver through UFCS (`fn describe(r: Result<..>)` as `r.describe()`).
        let declared = self.method_return_types.keys().any(|k| k == method || k.ends_with(&suffix))
            || self.module.functions.iter().any(|f| f.name == method || f.name.ends_with(&suffix))
            || self.imported_fn_owners.contains_key(method)
            || self.fn_param_defaults.contains_key(method)
            || self.module.trait_infos.values().any(|ti| ti.methods.contains_key(method));
        if declared {
            return Ok(());
        }
        Err(LowerError::ResultMethodNotFound { method: method.to_string() })
    }

    /// Reject `len(o)` / `o.len()` / `o.length()` directly on an optional `T?`
    /// or `Option<T>` receiver unless `Option` itself declares that method.
    pub(super) fn reject_optional_len_method(&self, recv_ty: TypeId, method: &str) -> LowerResult<()> {
        if !matches!(method, "len" | "length") || self.suffix_guessed_return_types.contains(&recv_ty) {
            return Ok(());
        }
        let is_option = self.module.types.optional_inner(recv_ty).is_some()
            || matches!(self.module.types.get(recv_ty), Some(HirType::Enum { name, .. }) if name == "Option");
        if !is_option {
            return Ok(());
        }
        let option_method = format!("Option.{method}");
        let qualified_option_method = format!(".{option_method}");
        let declared_on_option = self
            .method_return_types
            .keys()
            .any(|k| k == &option_method || k.ends_with(&qualified_option_method))
            || self
                .module
                .functions
                .iter()
                .any(|f| f.name == option_method || f.name.ends_with(&qualified_option_method));
        if declared_on_option {
            return Ok(());
        }
        Err(LowerError::OptionMethodNotFound {
            method: method.to_string(),
        })
    }

    /// `lookup_method_return_type`, except that a suffix-search guess which
    /// is an Option (`T?` or `Option<T>`) gets its own type id, recorded in
    /// `suffix_guessed_return_types`. The Option->scalar return rule skips
    /// exactly that guess without also skipping a real `A.join() -> text?`
    /// that shares the declared id.
    /// UFCS to a free function of this module or an imported one
    /// (`recv.f(args)` with no method or field `f` on `recv`'s type; a
    /// same-module declaration wins over an import): the callee name, when the receiver is a local
    /// or module-variable place (`x`, `x.f`, `x[i]`) of a user struct/class type that has no
    /// method or trait method of that name, and `f`'s first parameter and
    /// arity accept the call (`ufcs_free_fn_return_type`). The seed JIT had no
    /// UFCS dispatch: the call fell through to a runtime `T.f` lookup that
    /// does not exist ("Function 'T.f' not found"), while the interpreter
    /// resolves it to the free function.
    /// Builtin methods on primitive / collection types that UFCS must never
    /// steal (instance / builtin methods always take priority over free
    /// functions).
    fn is_builtin_method_for_ufcs_guard(&self, recv_ty: TypeId, method: &str) -> bool {
        if self.builtin_numeric_method_result_type(recv_ty, method).is_some() {
            return true;
        }
        match self.module.types.get(recv_ty) {
            Some(HirType::Int { .. }) => {
                crate::codegen::scalar_float_methods::is_int_predicate(method)
                    || matches!(
                        method,
                        "sign"
                            | "signum"
                            | "pow"
                            | "to_hex"
                            | "to_char"
                            | "times"
                            | "clone"
                            | "equals"
                            | "hash"
                            | "cmp"
                            | "eq"
                            | "ne"
                            | "lt"
                            | "le"
                            | "gt"
                            | "ge"
                            | "is_some"
                            | "is_none"
                            | "unwrap"
                            | "unwrap_or"
                            | "unwrap_or_else"
                            | "expect"
                    )
            }
            Some(HirType::Float { .. }) => matches!(
                method,
                "sqrt"
                    | "abs"
                    | "floor"
                    | "ceil"
                    | "round"
                    | "trunc"
                    | "sin"
                    | "cos"
                    | "tan"
                    | "asin"
                    | "acos"
                    | "atan"
                    | "sinh"
                    | "cosh"
                    | "tanh"
                    | "exp"
                    | "ln"
                    | "log2"
                    | "log10"
                    | "cbrt"
                    | "pow"
                    | "powf"
                    | "max"
                    | "min"
                    | "clamp"
                    | "is_nan"
                    | "is_finite"
                    | "is_infinite"
                    | "is_normal"
                    | "is_sign_positive"
                    | "is_sign_negative"
                    | "clone"
                    | "equals"
                    | "hash"
                    | "cmp"
                    | "eq"
                    | "ne"
                    | "lt"
                    | "le"
                    | "gt"
                    | "ge"
                    | "is_some"
                    | "is_none"
                    | "unwrap"
                    | "unwrap_or"
                    | "unwrap_or_else"
                    | "expect"
            ),
            Some(HirType::Bool) => matches!(
                method,
                "to_string"
                    | "to_text"
                    | "to_int"
                    | "to_i64"
                    | "not"
                    | "clone"
                    | "equals"
                    | "hash"
                    | "cmp"
                    | "eq"
                    | "ne"
                    | "is_some"
                    | "is_none"
                    | "unwrap"
                    | "unwrap_or"
                    | "unwrap_or_else"
                    | "expect"
            ),
            Some(HirType::Char) => matches!(
                method,
                "to_string"
                    | "to_text"
                    | "to_int"
                    | "to_i64"
                    | "code"
                    | "ord"
                    | "is_ascii"
                    | "is_digit"
                    | "is_alphabetic"
                    | "is_alphanumeric"
                    | "is_whitespace"
                    | "is_uppercase"
                    | "is_lowercase"
                    | "to_uppercase"
                    | "to_lowercase"
                    | "clone"
                    | "equals"
                    | "hash"
                    | "is_some"
                    | "is_none"
                    | "unwrap"
                    | "unwrap_or"
                    | "unwrap_or_else"
                    | "expect"
            ),
            Some(HirType::String) => matches!(
                method,
                "len"
                    | "length"
                    | "byte_len"
                    | "is_empty"
                    | "trim"
                    | "trim_start"
                    | "trim_end"
                    | "split"
                    | "split_lines"
                    | "lines"
                    | "starts_with"
                    | "ends_with"
                    | "contains"
                    | "replace"
                    | "slice"
                    | "substring"
                    | "chars"
                    | "bytes"
                    | "to_uppercase"
                    | "to_lowercase"
                    | "to_upper"
                    | "to_lower"
                    | "to_int"
                    | "to_i64"
                    | "to_f64"
                    | "to_float"
                    | "parse_int"
                    | "parse_i64"
                    | "parse_f64"
                    | "to_string"
                    | "to_text"
                    | "push"
                    | "push_str"
                    | "concat"
                    | "repeat"
                    | "index_of"
                    | "find"
                    | "rfind"
                    | "char_at"
                    | "char_code_at"
                    | "byte_at"
                    | "join"
                    | "reverse"
                    | "reversed"
                    | "clone"
                    | "equals"
                    | "hash"
                    | "strip_prefix"
                    | "strip_suffix"
                    | "pad_left"
                    | "pad_right"
                    | "is_some"
                    | "is_none"
                    | "unwrap"
                    | "unwrap_or"
                    | "unwrap_or_else"
                    | "expect"
            ),
            Some(HirType::Array { .. }) => matches!(
                method,
                "len"
                    | "length"
                    | "is_empty"
                    | "push"
                    | "push_back"
                    | "push_front"
                    | "pop"
                    | "pop_back"
                    | "pop_front"
                    | "append"
                    | "prepend"
                    | "insert"
                    | "remove"
                    | "remove_at"
                    | "clear"
                    | "extend"
                    | "merge"
                    | "concat"
                    | "slice"
                    | "first"
                    | "last"
                    | "get"
                    | "set"
                    | "at"
                    | "contains"
                    | "index_of"
                    | "find"
                    | "map"
                    | "filter"
                    | "fold"
                    | "reduce"
                    | "any"
                    | "all"
                    | "each"
                    | "for_each"
                    | "flat_map"
                    | "flatten"
                    | "zip"
                    | "enumerate"
                    | "take"
                    | "skip"
                    | "drop"
                    | "sort"
                    | "sorted"
                    | "sort_by"
                    | "sort_by_key"
                    | "sort_desc"
                    | "reverse"
                    | "reversed"
                    | "join"
                    | "sum"
                    | "min"
                    | "max"
                    | "count"
                    | "unique"
                    | "dedup"
                    | "retain"
                    | "resize"
                    | "fill"
                    | "fill_span"
                    | "write_span"
                    | "swap"
                    | "truncate"
                    | "drain"
                    | "copy"
                    | "clone"
                    | "to_string"
                    | "to_text"
                    | "equals"
                    | "hash"
                    | "data_ptr"
                    | "ptr"
                    | "is_some"
                    | "is_none"
                    | "unwrap"
                    | "unwrap_or"
                    | "unwrap_or_else"
                    | "expect"
            ),
            Some(HirType::Dict { .. }) => matches!(
                method,
                "len"
                    | "length"
                    | "is_empty"
                    | "get"
                    | "get_or"
                    | "set"
                    | "insert"
                    | "put"
                    | "remove"
                    | "delete"
                    | "clear"
                    | "contains"
                    | "contains_key"
                    | "has"
                    | "keys"
                    | "values"
                    | "items"
                    | "entries"
                    | "merge"
                    | "extend"
                    | "update"
                    | "clone"
                    | "copy"
                    | "to_string"
                    | "to_text"
                    | "equals"
                    | "hash"
                    | "is_some"
                    | "is_none"
                    | "unwrap"
                    | "unwrap_or"
                    | "unwrap_or_else"
                    | "expect"
            ),
            _ => false,
        }
    }

    fn ufcs_local_free_fn_callee(
        &mut self,
        receiver: &Expr,
        method: &str,
        args: &[ast::Argument],
        ctx: &FunctionContext,
    ) -> Option<String> {
        let arg_count = args.len();
        fn rooted_at_local(e: &Expr, ctx: &FunctionContext, module_vars: &std::collections::HashSet<String>) -> bool {
            match e {
                Expr::Identifier(name) => ctx.lookup(name).is_some() || module_vars.contains(name),
                Expr::FieldAccess { receiver, .. } | Expr::Index { receiver, .. } => {
                    rooted_at_local(receiver, ctx, module_vars)
                }
                _ => false,
            }
        }
        let has_sig = match self.local_free_fn_ufcs_sigs.get(method) {
            Some(sig) => sig.is_some(),
            None => matches!(self.imported_free_fn_ufcs_sigs.get(method), Some(Some(_))),
        };
        if !has_sig || !rooted_at_local(receiver, ctx, &self.local_globals) {
            return None;
        }
        let recv_ty = self.infer_type(receiver, ctx).ok()?;
        let is_struct = match self.module.types.get(recv_ty) {
            // A field of that name is a callable field (`s.cb(v)`), not UFCS.
            Some(HirType::Struct { fields, .. }) if !fields.iter().any(|(name, _)| name == method) => true,
            Some(HirType::Enum { name, .. }) if name != "Option" && name != "Result" => false,
            Some(
                HirType::Int { .. }
                | HirType::Float { .. }
                | HirType::Bool
                | HirType::Char
                | HirType::String
                | HirType::Array { .. }
                | HirType::Dict { .. },
            ) => false,
            _ => return None,
        };
        if !is_struct && self.is_builtin_method_for_ufcs_guard(recv_ty, method) {
            return None;
        }
        if let Some(type_name) = self.module.types.get_type_name(recv_ty) {
            if self.method_return_types.contains_key(&format!("{type_name}.{method}")) {
                return None;
            }
        }
        if !is_struct && self.lookup_method_return_type_inner(recv_ty, method) != TypeId::ANY {
            return None;
        }
        if self.module.trait_infos.values().any(|ti| ti.methods.contains_key(method)) {
            return None;
        }
        self.ufcs_free_fn_return_type(recv_ty, method, arg_count)?;
        // A local of the method's name is hidden while the callee is lowered;
        // refuse when an argument or the receiver itself reads that local.
        if ctx.lookup(method).is_some() {
            let needle = format!("Identifier({method:?})");
            if format!("{receiver:?}").contains(&needle) || format!("{args:?}").contains(&needle) {
                return None;
            }
        }
        Some(method.to_string())
    }

    pub(in crate::hir::lower) fn ufcs_free_fn_return_type(
        &self,
        recv_ty: TypeId,
        method: &str,
        arg_count: usize,
    ) -> Option<TypeId> {
        if matches!(method, "has" | "len" | "length" | "join") {
            return None;
        }
        if let Some(current) = self.current_function_name.as_deref() {
            if current == method || current.ends_with(&format!("__{method}")) {
                return None;
            }
        }
        let is_struct = matches!(self.module.types.get(recv_ty), Some(HirType::Struct { .. }));
        if !is_struct && self.is_builtin_method_for_ufcs_guard(recv_ty, method) {
            return None;
        }
        let is_non_builtin_ufcs_recv = is_struct
            || matches!(
                self.module.types.get(recv_ty),
                Some(HirType::Enum { name, .. }) if name != "Option" && name != "Result"
            )
            || matches!(
                self.module.types.get(recv_ty),
                Some(
                    HirType::Int { .. }
                        | HirType::Float { .. }
                        | HirType::Bool
                        | HirType::Char
                        | HirType::String
                        | HirType::Array { .. }
                        | HirType::Dict { .. }
                )
            );
        let sig = match self.local_free_fn_ufcs_sigs.get(method) {
            Some(sig) => *sig,
            None if is_non_builtin_ufcs_recv => self.imported_free_fn_ufcs_sigs.get(method).copied().flatten(),
            None => None,
        };
        let Some((min_arity, max_arity, first_param_ty, ret_ty)) = sig else {
            return None;
        };
        // Non-struct receivers require a concrete, matching first parameter
        // type so an untyped `fn foo(x)` never hijacks methods on primitives
        // or collections.
        if !is_struct && first_param_ty == TypeId::ANY {
            return None;
        }
        let total_args = 1 + arg_count;
        if total_args < min_arity || total_args > max_arity {
            return None;
        }
        if !self.hir_types_compatible(first_param_ty, recv_ty) {
            return None;
        }
        Some(ret_ty)
    }

    pub(in crate::hir::lower) fn method_return_type_marking_guess(&mut self, recv_ty: TypeId, method: &str) -> TypeId {
        self.method_return_type_marking_guess_with_erased(recv_ty, method, false)
    }

    fn method_return_type_marking_guess_with_erased(
        &mut self,
        recv_ty: TypeId,
        method: &str,
        unannotated_erased: bool,
    ) -> TypeId {
        let ty = self.lookup_method_return_type_with_erased(recv_ty, method, unannotated_erased);
        // A suffix-GUESSED `Result` return is tagged too, so the unknown-method
        // check never rejects code typed only by a guess.
        if self.last_method_return_guessed.get()
            && matches!(self.module.types.get(ty), Some(HirType::Enum { name, .. }) if name == "Result")
        {
            if let Some(result_enum) = self.module.types.get(ty).cloned() {
                let fresh = self.module.types.register(result_enum);
                self.suffix_guessed_return_types.insert(fresh);
                return fresh;
            }
        }
        if !self.last_method_return_guessed.get() {
            return ty;
        }
        if !self.is_option_type(ty) {
            return self.guessed_tuple_shape(ty).unwrap_or(ty);
        }
        let fresh = match self.module.types.optional_inner(ty) {
            Some(inner) => {
                let inner = self.guessed_tuple_shape(inner).unwrap_or(inner);
                self.module.types.register_optional(inner)
            }
            None => match self.module.types.get(ty).cloned() {
                Some(option_enum) => self.module.types.register(option_enum),
                None => return ty,
            },
        };
        self.suffix_guessed_return_types.insert(fresh);
        fresh
    }

    /// A private copy of every tuple shape in a suffix-GUESSED return type
    /// (the tuple itself, nested tuple elements, the element of an array of
    /// tuples), each recorded in `suffix_guessed_return_types`. The guess
    /// borrows some same-named method's declaration, so its arity is not
    /// evidence: `o.pair()` on an untyped `o` may be typed by `A.pair() ->
    /// (i64, i64)` while the value is `Bb.pair()`'s 3-tuple, and the
    /// destructuring arity check (`bind_sequence_destructure`) must not reject
    /// that program. `None` when `ty` holds no tuple shape.
    fn guessed_tuple_shape(&mut self, ty: TypeId) -> Option<TypeId> {
        let fresh = match self.module.types.get(ty).cloned()? {
            HirType::Tuple(elems) => {
                let elems = elems
                    .into_iter()
                    .map(|e| self.guessed_tuple_shape(e).unwrap_or(e))
                    .collect();
                self.module.types.register(HirType::Tuple(elems))
            }
            HirType::LabeledTuple(fields) => {
                let fields = fields
                    .into_iter()
                    .map(|(name, e)| (name, self.guessed_tuple_shape(e).unwrap_or(e)))
                    .collect();
                self.module.types.register(HirType::LabeledTuple(fields))
            }
            HirType::Array { element, size } => {
                let element = self.guessed_tuple_shape(element)?;
                self.module.types.register(HirType::Array { element, size })
            }
            _ => return None,
        };
        self.suffix_guessed_return_types.insert(fresh);
        Some(fresh)
    }

    /// Look up the return type of a method from pre-registered signatures.
    fn lookup_method_return_type(&self, recv_ty: TypeId, method: &str) -> TypeId {
        self.lookup_method_return_type_with_erased(recv_ty, method, false)
    }

    fn lookup_method_return_type_with_erased(
        &self,
        recv_ty: TypeId,
        method: &str,
        unannotated_erased: bool,
    ) -> TypeId {
        self.last_method_return_guessed.set(false);
        let ret = self.lookup_method_return_type_inner_with_erased(recv_ty, method, unannotated_erased);
        if std::env::var("SIMPLE_DEBUG_METHOD_DISPATCH").is_ok() {
            eprintln!(
                "[HIR-METHOD-RET] .{} recv_ty={:?} recv_hir={:?} -> {:?} ({:?})",
                method,
                recv_ty,
                self.module.types.get(recv_ty),
                ret,
                self.module.types.get(ret)
            );
        }
        ret
    }

    /// True when `receiver` is an unannotated parameter (`fn g(b, i)`) or an
    /// explicitly `Any`-annotated local (`b: Any`), rather than a declared
    /// trait-typed receiver (`x: Trait`, `val h = make_host()`, `Trait?`,
    /// `self.backend`). Such a receiver can hold a builtin collection, a trait
    /// implementer, or an unrelated class whose method returns another type.
    fn is_unannotated_erased_receiver(&self, receiver: &HirExpr, ctx: &FunctionContext) -> bool {
        if receiver.ty != TypeId::ANY {
            return false;
        }
        let HirExprKind::Local(idx) = receiver.kind else {
            return false;
        };
        let Some(local) = ctx.locals.get(idx) else {
            return false;
        };
        if local.trait_dispatch_owner.is_some() {
            return false;
        }
        ctx.uninferred_locals.contains_key(&idx)
            || matches!(local.type_name_hint.as_deref(), Some("Any" | "any"))
            || matches!(
                ctx.local_type_names.get(&local.name).map(String::as_str),
                Some("Any" | "any")
            )
    }

    /// True when `method_return_types` records any owner for `.method` whose
    /// declared return type differs from `expected_ty`.
    fn has_disagreeing_method_owner(&self, method: &str, expected_ty: TypeId) -> bool {
        let suffix = format!(".{method}");
        self.method_return_types
            .iter()
            .any(|(name, &rt)| name.ends_with(&suffix) && rt != expected_ty)
    }

    /// The declared return type of `method` when every trait that declares it
    /// (with a non-ANY, non-VOID return) agrees on that type. Trait-typed
    /// receivers are ANY in HIR, so this is the only authoritative source for
    /// their result type.
    /// True when `arg` is a lambda or has a function/closure type.
    fn is_callable_arg(&self, arg: &HirExpr) -> bool {
        matches!(arg.kind, HirExprKind::Lambda { .. })
            || matches!(self.module.types.get(arg.ty), Some(HirType::Function { .. }))
    }

    fn agreed_trait_method_return_type(&self, method: &str) -> Option<TypeId> {
        let mut trait_return: Option<TypeId> = None;
        for (lookup_name, trait_info) in &self.module.trait_infos {
            // Alias keys remain available for direct MIR dispatch, but a
            // stale alias snapshot is not another trait declaration.
            if lookup_name != &trait_info.name {
                continue;
            }
            let Some(sig) = trait_info.methods.get(method) else {
                continue;
            };
            if sig.return_type == TypeId::ANY || sig.return_type == TypeId::VOID {
                continue;
            }
            match trait_return {
                None => trait_return = Some(sig.return_type),
                Some(previous) if previous != sig.return_type => return None,
                _ => {}
            }
        }
        trait_return
    }

    /// Return one metadata record per declared trait, ordered by its canonical
    /// name. Selective-import aliases are additional lookup keys for MIR
    /// dispatch, but must not alter whole-module inference ordering.
    fn canonical_trait_infos(&self) -> Vec<&crate::hir::HirTraitInfo> {
        let mut infos: Vec<_> = self
            .module
            .trait_infos
            .iter()
            .filter_map(|(lookup_name, info)| (lookup_name == &info.name).then_some(info))
            .collect();
        infos.sort_by(|left, right| left.name.cmp(&right.name));
        infos
    }

    fn lookup_method_return_type_inner(&self, recv_ty: TypeId, method: &str) -> TypeId {
        self.lookup_method_return_type_inner_with_erased(recv_ty, method, false)
    }

    fn lookup_method_return_type_inner_with_erased(
        &self,
        recv_ty: TypeId,
        method: &str,
        unannotated_erased: bool,
    ) -> TypeId {
        // Optional unwrap: `T?` is represented as `Pointer { inner: T }`
        // (type_resolver.rs). `.unwrap()`/`.expect(...)` on such a value yields
        // the inner `T`. Genuine `Option<T>`/`Result<T,E>` enum cases are already
        // consumed by `lower_builtin_method_call` before this fall-through, so the
        // only remaining unwrap target whose type is otherwise ANY is the nullable
        // pointer. Type-only upgrade (the call stays a dynamic MethodCall); a
        // struct inner lets `parsed.field` lower to a FieldGet instead of crashing
        // with "struct 'ANY' field 'X'".
        if matches!(method, "unwrap" | "expect") {
            if let Some(HirType::Pointer { inner, .. }) = self.module.types.get(recv_ty) {
                return *inner;
            }
            // `expect` of an `Option<f64>`: the bits of the float.
            if let Some(ty @ (TypeId::F64 | TypeId::F32)) =
                self.enum_variant_payload_type_for_builtin_method(recv_ty, "Some")
            {
                return ty;
            }
        }
        // Presence predicates on a flat-nullable `T?` are BOOL, not ANY.
        //
        // Same receiver shape and same rationale as the `unwrap`/`expect` rule
        // directly above: `T?` is `HirType::Pointer { inner: T }`, genuine
        // `Option`/`Result` ENUM receivers are consumed earlier by
        // `lower_builtin_method_call`, so the only shape reaching here with an
        // otherwise-ANY result is the nullable pointer. Typing it ANY made the
        // JIT print `nil` for `true` and `0` for `false`: with an ANY result the
        // MIR carries no boxing, and the Cranelift arm for `.is_some()` hands
        // `rt_is_some`'s RAW C bool straight to `rt_println_value`, where a raw
        // `1` is `0b001` = TAG_HEAP (renders `nil`) and a raw `0` collides with
        // boxed integer zero (renders `0`). `.contains()` never showed this
        // because HIR already types it BOOL, so MIR boxes it.
        // doc/08_tracking/bug/jit_is_some_is_none_method_dispatch_gap_2026-08-17.md
        //
        // Type-only upgrade: the call stays a dynamic `MethodCall` and the
        // emitted value is untouched, so `if x.is_some():` keeps consuming the
        // same raw 0/1 the branch wants.
        // Scoped to `is_some`/`is_none` ONLY, and measured that way: `is_ok`/
        // `is_err` are called on genuine `Result<T, E>` receivers, which are
        // `HirType::Enum` and never reach this Pointer gate — they are handled
        // earlier by `lower_builtin_method_call` and were verified correct on
        // both engines before and after this change. Listing them here would be
        // dead code.
        if matches!(method, "is_some" | "is_none") {
            if matches!(self.module.types.get(recv_ty), Some(HirType::Pointer { .. })) {
                return TypeId::BOOL;
            }
        }
        if recv_ty != TypeId::ANY && recv_ty != TypeId::VOID {
            if let Some(HirType::Struct { fields, .. }) = self.module.types.get(recv_ty) {
                if let Some((_, field_ty)) = fields.iter().find(|(field_name, _)| field_name == method) {
                    if let Some(HirType::Function { ret, .. }) = self.module.types.get(*field_ty) {
                        return *ret;
                    }
                }
            }
        }
        // If receiver type is known, look up "TypeName.method".
        // A flat-nullable `T?` receiver (`Pointer { inner: T }`, e.g. `var v =
        // opt_field.?`) names its owner through `inner`: without peeling it,
        // the lookup fell to the suffix search below, whose shortest-owner
        // tiebreak typed `vulkan.end_frame()` (VulkanFontAdapter3D, returns
        // evidence) as `Engine3D.end_frame() -> void`, and the next `.ready`
        // dropped the module to the interpreter.
        // doc/08_tracking/bug/seed_jit_nullable_receiver_method_typed_by_shorter_owner_2026-11-04.md
        let owner_ty = match self.module.types.get(recv_ty) {
            Some(HirType::Pointer { inner, .. })
                if matches!(
                    self.module.types.get(*inner),
                    Some(HirType::Struct { .. }) | Some(HirType::Enum { .. })
                ) =>
            {
                *inner
            }
            _ => recv_ty,
        };
        if owner_ty != TypeId::ANY && owner_ty != TypeId::VOID {
            if let Some(hir_ty) = self.module.types.get(owner_ty) {
                let type_name = match hir_ty {
                    HirType::Struct { name, .. } => Some(name.as_str()),
                    HirType::Enum { name, .. } => Some(name.as_str()),
                    _ => None,
                };
                if let Some(name) = type_name {
                    let qualified = format!("{}.{}", name, method);
                    if let Some(&ret_ty) = self.method_return_types.get(&qualified) {
                        return ret_ty;
                    }
                }
            }
        }
        // Search pre-registered methods for ".method" suffix
        // Sort matches by name length (shortest = most specific) for deterministic resolution
        let suffix = format!(".{}", method);
        // A receiver of known BUILTIN type may only borrow a registered return
        // type from a method on that same builtin (e.g. `impl text` registers
        // `text.foo`). Otherwise an unrelated user method with the same name won:
        // `"/".join(xs)` was typed as `Thread.join() -> i64?`, so `"/" + ...`
        // failed lowering and the whole module dropped to the interpreter.
        // doc/08_tracking/bug/seed_receiver_text_join_resolves_to_thread_join_optional_2026-09-13.md
        let builtin_owners: Option<&[&str]> = match self.module.types.get(recv_ty) {
            Some(HirType::String) => Some(&["text", "String", "str", "string"]),
            Some(HirType::Array { .. }) => Some(&["Array", "List", "array"]),
            Some(HirType::Dict { .. }) => Some(&["Dict", "dict", "Map"]),
            Some(HirType::Tuple(_)) | Some(HirType::LabeledTuple(_)) => Some(&["Tuple"]),
            Some(HirType::Bool) => Some(&["bool", "Bool"]),
            Some(HirType::Char) => Some(&["char", "Char"]),
            Some(HirType::Int { .. }) => Some(&["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "int", "Int"]),
            Some(HirType::Float { .. }) => Some(&["f32", "f64", "float", "Float"]),
            // Builtin `Result` and `Option` receivers must never borrow a
            // same-named user method's return type (e.g. `W.unwrap_or -> i64`
            // typing `Result<i64, text>.unwrap_or(9)` as raw `i64` while
            // runtime `rt_unwrap_or_value` returns a tagged RuntimeValue).
            // Bug: seed_jit_result_unwrap_or_wrong_when_a_type_declares_unwrap_or_2026-12-24
            Some(HirType::Enum { name, .. }) if name == "Result" => Some(&["Result"]),
            Some(HirType::Enum { name, .. }) if name == "Option" => Some(&["Option"]),
            Some(HirType::Pointer { kind: PointerKind::Shared, .. })
                if matches!(
                    method,
                    "unwrap"
                        | "unwrap_or"
                        | "unwrap_or_else"
                        | "unwrap_err"
                        | "expect"
                        | "is_some"
                        | "is_none"
                        | "is_ok"
                        | "is_err"
                        | "map"
                        | "and_then"
                        | "or_else"
                        | "or"
                        | "ok_or"
                ) =>
            {
                Some(&["Option"])
            }
            _ => None,
        };
        let owner_applies = |name: &str| match builtin_owners {
            None => true,
            Some(owners) => name.rsplit_once('.').is_some_and(|(owner, _)| owners.contains(&owner)),
        };
        // Trait names intentionally alias to ANY in HIR because calls use a
        // runtime vtable.  A module that imports only the trait therefore has
        // no `ConcreteType.method` entry in `method_return_types`; the trait
        // signature is the only authoritative result type.  Consult it before
        // the implementation-name fallback whenever all matching trait
        // signatures agree.  This is especially important for `T?` returns:
        // losing `MouseEvent?` here makes `if val event = backend.poll_mouse()`
        // bind `event` as ANY and rejects every subsequent field access.
        // A nullable trait receiver (`Provider?`, i.e. `Pointer { inner: ANY }`,
        // as bound by `if val p = optional_provider:`) is the same erased
        // trait value: without this, a trait with no implementor in the unit
        // left exactly one unrelated `Other.resolve` in the suffix search
        // below, and its return type (`WidgetNode`) won.
        // doc/08_tracking/bug/jit_nullable_trait_receiver_method_typed_by_unrelated_struct_2026-10-05.md
        let trait_like_receiver = recv_ty == TypeId::ANY
            || matches!(self.module.types.get(recv_ty), Some(HirType::Pointer { inner, .. }) if *inner == TypeId::ANY);
        if trait_like_receiver {
            if let Some(return_type) = self.agreed_trait_method_return_type(method) {
                if unannotated_erased && self.has_disagreeing_method_owner(method, return_type) {
                    return TypeId::ANY;
                }
                return return_type;
            }
        }
        // When the impl matches DISAGREE on the return type, the shortest-name
        // tiebreak below is unreliable: e.g. for `core.read_pixels()` on a
        // trait-typed (ANY-aliased) `RenderBackend` receiver, an FFI wrapper's
        // `RocmFfi.read_pixels -> Bool` outranked 16 backends returning `[u32]`
        // purely by name length, so `fb` was typed `Bool` and indexing it
        // failed → whole-module JIT fallback. For a trait-typed receiver the
        // trait interface is authoritative, so prefer the trait method's
        // declared return type when the impls conflict.
        let mut seen_ret: Option<TypeId> = None;
        let mut impls_disagree = false;
        for (_, &rt) in self
            .method_return_types
            .iter()
            .filter(|(name, _)| name.ends_with(&suffix) && owner_applies(name))
        {
            match seen_ret {
                None => seen_ret = Some(rt),
                Some(prev) if prev != rt => {
                    impls_disagree = true;
                    break;
                }
                _ => {}
            }
        }
        if impls_disagree {
            if unannotated_erased {
                return TypeId::ANY;
            }
            for trait_info in self.canonical_trait_infos() {
                if let Some(sig) = trait_info.methods.get(method) {
                    if sig.return_type != TypeId::ANY && sig.return_type != TypeId::VOID {
                        return sig.return_type;
                    }
                }
            }
        }
        if let Some((_, &ret_ty)) = self
            .method_return_types
            .iter()
            .filter(|(name, _)| name.ends_with(&suffix) && owner_applies(name))
            // Shortest name, ties by name: `method_return_types` is a HashMap, and
            // a length-only key picked `A.pos` or `B.pos` by hash order per run.
            .min_by(|(a, _), (b, _)| a.len().cmp(&b.len()).then_with(|| a.cmp(b)))
        {
            // A guess borrowed from some same-named method (`xs.join(",")` on an
            // untyped `xs` typed as an imported `A.join() -> text?`): flag it so
            // the caller can give it a private type id the Option->scalar
            // return rule skips.
            self.last_method_return_guessed.set(true);
            if matches!(ret_ty, TypeId::F32 | TypeId::F64) {
                self.guessed_float_in_function.set(true);
            }
            if self.is_primitive_scalar_type(ret_ty) {
                self.guessed_scalar_in_function.set(true);
            }
            return ret_ty;
        }
        // Builtin string methods that return a RAW native i64 (a code point /
        // hash), not a tagged RuntimeValue. Without this they fall through to
        // ANY, and `s.char_code_at(i) as u8` then lowers to an ANY->int Cast
        // that calls rt_value_as_int (a tag-aware unbox): a raw code point whose
        // low 3 bits are 0 (any codepoint ≡ 0 mod 8, e.g. 'X'=88, 'H'=72) gets
        // shifted `>>3` and silently corrupts (88->11). Typing them I64 makes
        // the cast a plain narrow. See
        // doc/08_tracking/bug/native_char_code_at_tag_shift_2026-07-19.md.
        // Only applies as a last-resort fallback (a genuine user method of the
        // same name matched above), and only on a string/erased receiver.
        if matches!(
            method,
            "char_code_at" | "byte_at" | "ord" | "codepoint" | "code_point" | "hash"
        ) && (recv_ty == TypeId::STRING || recv_ty == TypeId::ANY)
        {
            return TypeId::I64;
        }
        // Builtin string->float parse methods (`to_float`/`to_f64`) are compiler
        // intrinsics with no registered `method_return_types` entry (they are not
        // real user-defined methods), so without this they fall through to ANY
        // just like `char_code_at` above — except the raw native RETURN VALUE is
        // an f64 bit pattern, not a tagged RuntimeValue. Downstream code (e.g.
        // MIR lowering's `needs_float_boxing` in lowering_expr_method.rs) already
        // boxes an F64-typed receiver correctly via BoxFloat/rt_value_float
        // before passing it to a chained call like `.to_string()`; it just never
        // fires because the receiver was mistyped ANY. Typing them F64 here
        // makes that existing boxing logic take effect. See float print bug
        // (lane FLOATBOX, 2026-07-29): `s.to_float().to_string()` printed the
        // raw f64 bit pattern as an int under JIT.
        if matches!(method, "to_float" | "to_f64") && (recv_ty == TypeId::STRING || recv_ty == TypeId::ANY) {
            return TypeId::F64;
        }
        if method == "to_f32" && (recv_ty == TypeId::STRING || recv_ty == TypeId::ANY) {
            return TypeId::F32;
        }
        // Builtin float MATH methods on a float receiver. Exactly the same
        // mechanism as the `to_float`/`to_f64` case directly above, one layer
        // over: these are compiler intrinsics lowered inline by
        // `codegen/instr/methods.rs` (`matches!(method, "sqrt" | "abs" |
        // "floor" | "ceil" | "round")` -> `builder.ins().sqrt/fabs/floor/
        // ceil/nearest`), so they have no `method_return_types` entry and fell
        // through to ANY here. The instruction produces a RAW unboxed f64, and
        // an ANY-typed expression is assumed to be an already-tagged
        // RuntimeValue, so MIR's print lowering
        // (`needs_float_boxing = matches!(arg.ty, F32 | F64)` in
        // mir/lower/lowering_expr_builtin.rs) emitted no BoxFloat and
        // `rt_print_value` applied `as_int()` (`raw >> 3`) to the IEEE bit
        // pattern:
        //     val b: f64 = 16.0
        //     print b.sqrt()          -> 577023702256844800 == bits(4.0) / 8
        //     val c: f64 = b.sqrt()
        //     print c                 -> 4.0
        // The typed-local form was correct because the DECLARED local type
        // supplied the F64 the expression type lacked -- which is exactly what
        // isolated this to the type stamp rather than the computation. Typing
        // the call as the receiver's float type makes the existing boxing fire.
        // The list is deliberately the codegen inline set and nothing more:
        // `trunc`/`sin`/`pow`/`min`/`max` on an f64 receiver are not
        // implemented at all today ("Function 'f64.sin' not found"), and
        // stamping F64 on a method that actually returns a tagged value would
        // double-box it. Restricted to float receivers so integer `abs` keeps
        // returning an integer.
        // doc/08_tracking/bug/float_returning_method_in_argument_position_prints_tagged_bits_2026-08-10.md
        //
        // Extended 2026-08-11 to the remaining float math methods now given a
        // real lowering in `codegen/instr/methods.rs`
        // (`sin`/`cos`/`tan`/`asin`/`acos`/`atan`/`sinh`/`cosh`/`tanh`/`exp`/
        // `ln`/`log2`/`log10`/`cbrt`/`trunc` via the `rt_math_*` runtime ABI,
        // `pow`/`max`/`min` likewise). Without a real return-type stamp here
        // these stayed `ANY`, which routes the call through fully dynamic
        // by-name dispatch instead of the static codegen path — the dynamic
        // resolver has no entry named e.g. `f64.sin`, so it failed with
        // `Function 'f64.sin' not found` even though the codegen lowering now
        // exists. See
        // doc/08_tracking/bug/float_and_int_math_methods_missing_on_numeric_receivers_2026-08-10.md.
        if matches!(
            method,
            "sqrt"
                | "abs"
                | "floor"
                | "ceil"
                | "round"
                | "trunc"
                | "sin"
                | "cos"
                | "tan"
                | "asin"
                | "acos"
                | "atan"
                | "sinh"
                | "cosh"
                | "tanh"
                | "exp"
                | "ln"
                | "log2"
                | "log10"
                | "cbrt"
                | "pow"
                | "powf"
                | "max"
                | "min"
        ) && matches!(recv_ty, TypeId::F32 | TypeId::F64)
        {
            return recv_ty;
        }
        // Integer `.abs()` now has a real codegen lowering too (native
        // Cranelift `iabs`); stamp it I64/I32/etc so it takes the static path
        // instead of dynamic by-name dispatch (`Function 'i64.abs' not found`).
        if method == "abs"
            && matches!(
                recv_ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
            )
        {
            return recv_ty;
        }
        // Integer/float predicates, `sign` and integer `pow` have real
        // lowerings in `codegen/instr/methods.rs` (JIT/interpreter parity);
        // stamp them so they take the static path instead of by-name dispatch
        // (`Function 'i64.is_even' not found`).
        // doc/08_tracking/bug/jit_primitive_method_parity_gaps_2026-11-13.md
        let is_int_recv = matches!(
            recv_ty,
            TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
        );
        if is_int_recv && crate::codegen::scalar_float_methods::is_int_predicate(method) {
            return TypeId::BOOL;
        }
        if is_int_recv && matches!(method, "sign" | "signum" | "pow") {
            return recv_ty;
        }
        if is_int_recv && method == "to_hex" {
            return TypeId::STRING;
        }
        if matches!(recv_ty, TypeId::F32 | TypeId::F64) && matches!(method, "is_nan" | "is_finite" | "is_infinite") {
            return TypeId::BOOL;
        }
        TypeId::ANY
    }

    /// Handle this.index(), this.thread_index(), this.group_index()
    fn lower_this_method(&self, method: &str, args: &[ast::Argument]) -> LowerResult<Option<HirExpr>> {
        if !args.is_empty() {
            return Err(LowerError::Unsupported(format!("this.{}() takes no arguments", method)));
        }

        let intrinsic = match method {
            "index" => GpuIntrinsicKind::SimdIndex,
            "thread_index" => GpuIntrinsicKind::SimdThreadIndex,
            "group_index" => GpuIntrinsicKind::SimdGroupIndex,
            _ => return Ok(None),
        };

        Ok(Some(HirExpr {
            kind: HirExprKind::GpuIntrinsic {
                intrinsic,
                args: vec![],
            },
            ty: TypeId::I64,
        }))
    }

    /// Handle thread_group.barrier()
    fn lower_thread_group_method(&self, method: &str, args: &[ast::Argument]) -> LowerResult<Option<HirExpr>> {
        if method != "barrier" {
            return Err(LowerError::Unsupported(format!(
                "unknown thread_group method: {}",
                method
            )));
        }

        if !args.is_empty() {
            return Err(LowerError::Unsupported(
                "thread_group.barrier() takes no arguments".to_string(),
            ));
        }

        Ok(Some(HirExpr {
            kind: HirExprKind::GpuIntrinsic {
                intrinsic: GpuIntrinsicKind::Barrier,
                args: vec![],
            },
            ty: TypeId::VOID,
        }))
    }

    /// The declared parameter rows of `method` on a trait-typed receiver:
    /// trait name, simple type name per parameter, word-array shape per
    /// parameter. A trait-typed receiver is erased to ANY. A `val x: Trait`
    /// local carries the exact declaring TraitDef; a parameter keeps only its
    /// declared type name, resolved the same way. A field receiver that is
    /// not a bare local (`self.inner.store.put(b)`; one-level `self.store` is
    /// rewritten to a local before this runs) resolves the field's AUTHORED
    /// declared type through the receiver struct's owner, exactly like
    /// `trait_field_dispatch` does at the AST level. No method-name or
    /// same-field-name search is allowed.
    /// Compute per-argument `bool` target flags from a callee's parameter rows,
    /// properly skipping slots claimed by named arguments when aligning
    /// positional arguments.
    pub(super) fn bool_arg_targets_from_rows(
        args: &[ast::Argument],
        type_names: &[Option<String>],
        opt_slots: Option<&[bool]>,
        param_names: Option<&[String]>,
    ) -> Option<Vec<bool>> {
        if args.iter().any(|a| matches!(a.value, Expr::Spread(_))) {
            return None;
        }
        let mut claimed_by_name = std::collections::HashSet::new();
        if let Some(names) = param_names {
            for arg in args {
                if let Some(an) = &arg.name {
                    if let Some(slot) = names.iter().position(|n| n == an) {
                        claimed_by_name.insert(slot);
                    }
                }
            }
        }
        let is_bool_slot = |slot: usize| {
            type_names.get(slot).and_then(|n| n.as_deref()) == Some("bool")
                && !opt_slots.and_then(|r| r.get(slot)).copied().unwrap_or(false)
        };
        let mut targets = vec![false; args.len()];
        let mut pos = 0usize;
        for (i, arg) in args.iter().enumerate() {
            let slot = match &arg.name {
                Some(an) => param_names.and_then(|ns| ns.iter().position(|n| n == an)),
                None => {
                    while claimed_by_name.contains(&pos) {
                        pos += 1;
                    }
                    let s = pos;
                    pos += 1;
                    Some(s)
                }
            };
            if let Some(s) = slot {
                targets[i] = is_bool_slot(s);
            }
        }
        targets.iter().any(|&b| b).then_some(targets)
    }

    /// Compute per-argument `bool` target flags for a qualified module call,
    /// pairing `type_names`, `opt_slots`, and `param_names` from the exact
    /// matching key so imported `bool?` parameters are never misclassified as
    /// non-optional `bool`.
    fn qualified_bool_arg_targets(
        &self,
        qualified: &str,
        target: &str,
        method: &str,
        args: &[ast::Argument],
    ) -> Option<Vec<bool>> {
        if let Some(type_names) = self.method_param_type_names.get(qualified) {
            return Self::bool_arg_targets_from_rows(
                args,
                type_names,
                self.method_param_optional_slots.get(qualified).map(|v| v.as_slice()),
                self.method_param_names.get(qualified).map(|v| v.as_slice()),
            );
        }
        let fn_key = if self.fn_param_type_names.contains_key(target) {
            Some(target)
        } else if self.fn_param_type_names.contains_key(qualified) {
            Some(qualified)
        } else if !self.own_declared_function_names.contains(method)
            && self.imported_function_names.contains(method)
            && self.fn_param_type_names.contains_key(method)
        {
            Some(method)
        } else {
            None
        }?;
        let type_names = self.fn_param_type_names.get(fn_key)?;
        let opt_slots = self
            .fn_param_optional_slots
            .get(fn_key)
            .or_else(|| self.fn_param_optional_slots.get(target))
            .or_else(|| self.fn_param_optional_slots.get(qualified))
            .or_else(|| {
                (!self.own_declared_function_names.contains(method) && self.imported_function_names.contains(method))
                    .then(|| self.fn_param_optional_slots.get(method))
                    .flatten()
            })
            .map(|v| v.as_slice());
        let param_names = self
            .fn_param_names
            .get(fn_key)
            .or_else(|| self.fn_param_names.get(target))
            .or_else(|| self.fn_param_names.get(qualified))
            .or_else(|| {
                (!self.own_declared_function_names.contains(method) && self.imported_function_names.contains(method))
                    .then(|| self.fn_param_names.get(method))
                    .flatten()
            })
            .map(|v| v.as_slice());
        Self::bool_arg_targets_from_rows(args, type_names, opt_slots, param_names)
    }

    /// Compute per-argument `bool` target flags for an instance or trait
    /// method call. Concrete class receivers consult only that class's own
    /// signature (never falling back to traits in scope); erased trait
    /// receivers consult only the receiver's exact declaring trait (via
    /// `trait_dispatch_owner` / `type_name_hint` / struct field declared type),
    /// leaving plain `any` receivers untouched.
    pub(super) fn method_optional_array_targets_for_owner_key(
        &mut self,
        owner: &str,
        method: &str,
        args: &[ast::Argument],
    ) -> Option<Vec<Option<TypeId>>> {
        if args.is_empty() || args.iter().any(|a| matches!(a.value, Expr::Spread(_))) {
            return None;
        }
        let key = format!("{owner}.{method}");
        let bare_owner = owner.split('<').next().unwrap_or(owner);
        let bare_owner = bare_owner.rsplit('.').next().unwrap_or(bare_owner);
        let bare_key = format!("{bare_owner}.{method}");
        let matched_key = if self.method_param_optional_array_types.contains_key(&key) {
            key
        } else if self.method_param_optional_array_types.contains_key(&bare_key) {
            bare_key
        } else {
            return None;
        };
        let declared = self.method_param_optional_array_types.get(&matched_key)?.clone();
        if declared.is_empty() {
            return None;
        }
        let mut out = vec![None; args.len()];
        let mut any = false;
        if args.iter().all(|a| a.name.is_none()) {
            for (i, ast_ty) in declared.iter().enumerate().take(args.len()) {
                if let Some(ast_ty) = ast_ty {
                    if let Ok(ty) = self.resolve_type(ast_ty) {
                        out[i] = Some(ty);
                        any = true;
                    }
                }
            }
            return any.then_some(out);
        }
        let param_names = self.method_param_names.get(&matched_key)?.clone();
        let Ok(slots) = Self::named_call_slots(&matched_key, &param_names, args, std::iter::repeat(())) else {
            return None;
        };
        for (slot_idx, slot) in slots.into_iter().enumerate() {
            if let Some((source, ())) = slot {
                if let Some(ast_ty) = declared.get(slot_idx).and_then(|opt| opt.as_ref()) {
                    if let Ok(ty) = self.resolve_type(ast_ty) {
                        out[source] = Some(ty);
                        any = true;
                    }
                }
            }
        }
        any.then_some(out)
    }

    fn method_optional_array_targets_for_call(
        &mut self,
        receiver_hir: &HirExpr,
        method: &str,
        args: &[ast::Argument],
    ) -> Option<Vec<Option<TypeId>>> {
        if receiver_hir.ty == TypeId::ANY {
            return None;
        }
        let owner = self.module.types.get_type_name(receiver_hir.ty)?.to_string();
        self.method_optional_array_targets_for_owner_key(&owner, method, args)
    }

    fn method_bool_targets_for_call(
        &self,
        receiver_hir: &HirExpr,
        method: &str,
        args: &[ast::Argument],
        ctx: &FunctionContext,
    ) -> Option<Vec<bool>> {
        if args.iter().any(|a| matches!(a.value, Expr::Spread(_))) {
            return None;
        }
        // Concrete receiver: consult only this receiver's own method rows.
        if receiver_hir.ty != TypeId::ANY {
            if let Some(owner) = self.module.types.get_type_name(receiver_hir.ty) {
                let key = format!("{owner}.{method}");
                let bare_owner = owner.split('<').next().unwrap_or(owner);
                let bare_owner = bare_owner.rsplit('.').next().unwrap_or(bare_owner);
                let bare_key = format!("{bare_owner}.{method}");
                let matched_key = if self.method_param_type_names.contains_key(&key) {
                    Some(key.as_str())
                } else if self.method_param_type_names.contains_key(&bare_key) {
                    Some(bare_key.as_str())
                } else {
                    None
                };
                return matched_key.and_then(|k| {
                    let type_names = self.method_param_type_names.get(k)?;
                    let opt_slots = self.method_param_optional_slots.get(k).map(|v| v.as_slice());
                    let param_names = self.method_param_names.get(k).map(|v| v.as_slice());
                    Self::bool_arg_targets_from_rows(args, type_names, opt_slots, param_names)
                });
            }
            return None;
        }
        // Erased trait receiver: consult only the exact declaring trait, never
        // an unrelated trait in scope or an untyped `any` receiver.
        let trait_dispatch = match &receiver_hir.kind {
            HirExprKind::Local(idx) => {
                let local = ctx.locals.get(*idx)?;
                local.trait_dispatch_owner.clone().or_else(|| {
                    local
                        .type_name_hint
                        .as_deref()
                        .and_then(|n| self.trait_declaration_for_current_owner(n))
                })
            }
            HirExprKind::FieldAccess { receiver: base, field_index } => {
                let mut ty = base.ty;
                if let Some(HirType::Pointer { inner, .. }) = self.module.types.get(ty) {
                    ty = *inner;
                }
                let Some(HirType::Struct { fields, .. }) = self.module.types.get(ty) else {
                    return None;
                };
                let (field_name, _) = fields.get(*field_index)?;
                let (owner, declared) = self.struct_field_declared_types.get(&ty)?.as_ref()?;
                let declared_ty = declared.get(field_name)?;
                self.declared_trait_dispatch_in_owner(declared_ty, owner)
            }
            _ => None,
        }?;
        let trait_method = trait_dispatch.declaration.methods.iter().find(|m| m.name == method)?;
        let non_self_params: Vec<&ast::Parameter> = trait_method
            .params
            .iter()
            .filter(|p| p.name != "self")
            .collect();
        let type_names: Vec<Option<String>> = non_self_params
            .iter()
            .map(|p| {
                p.ty.as_ref().and_then(|t| match t {
                    ast::Type::Simple(n) => Some(self.resolve_type_alias(n).unwrap_or(n).to_string()),
                    _ => None,
                })
            })
            .collect();
        let opt_slots: Vec<bool> = non_self_params
            .iter()
            .map(|p| p.ty.as_ref().is_some_and(crate::hir::lower::is_optional_ast_type))
            .collect();
        let param_names: Vec<String> = non_self_params.iter().map(|p| p.name.clone()).collect();
        Self::bool_arg_targets_from_rows(args, &type_names, Some(&opt_slots), Some(&param_names))
    }

    fn trait_method_param_rows(
        &self,
        receiver: &HirExpr,
        method: &str,
        ctx: &FunctionContext,
    ) -> Option<(String, Vec<TraitMethodParamRow>, Vec<Option<WordArraySlot>>)> {
        if let HirExprKind::Local(idx) = receiver.kind {
            let local = ctx.locals.get(idx)?;
            let d = local.trait_dispatch_owner.clone().or_else(|| {
                local.type_name_hint.as_deref().and_then(|n| self.trait_declaration_for_current_owner(n))
            })?;
            return self.trait_method_rows_from_dispatch(&d, method);
        }
        let HirExprKind::FieldAccess { receiver: base, field_index } = &receiver.kind else {
            return None;
        };
        let mut ty = base.ty;
        if let Some(HirType::Pointer { inner, .. }) = self.module.types.get(ty) {
            ty = *inner;
        }
        let Some(HirType::Struct { fields, .. }) = self.module.types.get(ty) else {
            return None;
        };
        let (field_name, _) = fields.get(*field_index)?;
        let (owner, declared) = self.struct_field_declared_types.get(&ty)?.as_ref()?;
        let declared_ty = declared.get(field_name)?;
        let d = self.declared_trait_dispatch_in_owner(declared_ty, owner)?;
        self.trait_method_rows_from_dispatch(&d, method)
    }

    /// Parameter rows of `method` declared on the trait `d` (`self`
    /// excluded), or `None` when the method is unknown or the declaration
    /// is variadic.
    fn trait_method_rows_from_dispatch(
        &self,
        d: &crate::hir::HirTraitDispatch,
        method: &str,
    ) -> Option<(String, Vec<TraitMethodParamRow>, Vec<Option<WordArraySlot>>)> {
        let m = d.declaration.methods.iter().find(|m| m.name == method)?;
        let user = if m.params.first().is_some_and(|p| p.name == "self") { &m.params[1..] } else { &m.params[..] };
        (!user.iter().any(|p| p.variadic)).then(|| {
            (
                d.declaration.name.clone(),
                user.iter()
                    .map(|p| TraitMethodParamRow {
                        name: p.name.clone(),
                        type_name: Self::simple_param_type_name(p.ty.as_ref()),
                        is_optional: Self::is_optional_param_type(p.ty.as_ref()),
                        is_dyn_trait: matches!(p.ty.as_ref(), Some(ast::Type::DynTrait(_))),
                    })
                    .collect(),
                self.numeric_array_param_row(user),
            )
        })
    }

    /// Match named arguments to the declaration that supplied the trait slot.
    /// Positional arguments occupy the remaining slots in declaration order.
    fn reject_trait_literal_ranges(
        &self,
        params: &[TraitMethodParamRow],
        source: Option<&[ast::Argument]>,
        values: &[HirExpr],
        callee: &str,
    ) -> LowerResult<()> {
        let source = source.filter(|args| args.iter().any(|a| a.name.is_some()));
        let mut next = 0;
        for (i, value) in values.iter().enumerate() {
            let Some(index) = trait_param_slot_index(params, source, i, &mut next) else {
                continue;
            };
            if let Some(ty) = params.get(index).and_then(|p| p.type_name.as_deref()).and_then(|n| self.module.types.lookup(n)) {
                self.reject_out_of_range_literal(ty, value, &format!("argument {} of `{callee}`", index + 1))?;
            }
        }
        Ok(())
    }

    /// Handle builtin method calls on strings, arrays
    fn lower_builtin_method_call(
        &mut self,
        receiver: &HirExpr,
        method: &str,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<HirExpr>> {
        let mut receiver = receiver.clone();
        let element_ty = match self.module.types.get(receiver.ty) {
            Some(HirType::Array { element, .. }) => Some(*element),
            _ => None,
        };
        // Array membership aliases share contextual numeric conversion,
        // boolean result typing and backend dispatch. Leave dictionaries,
        // user methods and other arities to their own resolution paths.
        let method = if element_ty.is_some() && method == "has" && args.len() == 1 {
            "contains"
        } else {
            method
        };
        let callback_param_ty = element_ty.or_else(|| {
            if method != "map" {
                return None;
            }
            // Also propagate Ok / Some payload type into placeholder lambdas such
            // as `inspect_ambient_storage_roots(...).map(_.roots)` so field access
            // resolves against the payload struct rather than `TypeId::ANY`.
            match self.module.types.get(receiver.ty) {
                Some(HirType::Pointer { inner, .. }) if self.module.types.optional_inner(receiver.ty).is_some() => {
                    Some(*inner)
                }
                Some(HirType::Enum { name, .. }) if name == "Option" => self
                    .enum_variant_payload_type_for_builtin_method(receiver.ty, "Some")
                    .or_else(|| self.enum_payload_type_for_builtin_method(receiver.ty)),
                Some(HirType::Enum { name, .. }) if name == "Result" => {
                    self.enum_variant_payload_type_for_builtin_method(receiver.ty, "Ok")
                }
                _ => None,
            }
        });
        let mut hir_args = match (method, element_ty.or(callback_param_ty), args) {
            ("map" | "filter" | "any" | "all", Some(element_ty), [arg]) => {
                let map_out_elem = if method == "map"
                    && matches!(self.module.types.get(receiver.ty), Some(HirType::Array { .. }))
                {
                    self.expected_target_type.and_then(|ty| match self.module.types.get(ty) {
                        Some(HirType::Array { element: out_elem, .. })
                            if *out_elem != TypeId::ANY && *out_elem != TypeId::VOID =>
                        {
                            Some(*out_elem)
                        }
                        _ => None,
                    })
                } else {
                    None
                };
                let lowered = if let Expr::Lambda {
                    params,
                    body,
                    capture_all,
                    return_type,
                    ..
                } = &arg.value
                {
                    if params.len() == 1 && element_ty != TypeId::ANY {
                        let map_fn_target = map_out_elem.map(|out_elem| {
                            self.module.types.register(HirType::Function {
                                params: vec![element_ty],
                                ret: out_elem,
                            })
                        });
                        if params[0].ty.is_none() || map_fn_target.is_some() {
                            let saved = map_fn_target.map(|t| std::mem::replace(&mut self.expected_target_type, Some(t)));
                            let res = self.lower_lambda_with_param_types(
                                params,
                                body,
                                *capture_all,
                                return_type.as_deref(),
                                ctx,
                                &[element_ty],
                            );
                            if let Some(prev) = saved {
                                self.expected_target_type = prev;
                            }
                            vec![res?]
                        } else {
                            self.lower_call_args(args, ctx)?
                        }
                    } else {
                        self.lower_call_args(args, ctx)?
                    }
                } else {
                    self.lower_call_args(args, ctx)?
                };
                if let (Some(out_elem), Some(cb)) = (map_out_elem, lowered.first()) {
                    if self.is_optional_source_type(out_elem) {
                        let cb_fn_ty = self.global_fn_value_type(cb).unwrap_or(cb.ty);
                        if let Some(HirType::Function { ret: cb_ret, .. }) = self.module.types.get(cb_fn_ty) {
                            let cb_ret = *cb_ret;
                            if cb_ret != TypeId::NIL
                                && !self.fn_position_is_open(cb_ret)
                                && !self.fn_positions_unify(out_elem, cb_ret)
                            {
                                return Err(LowerError::Unsupported(format!(
                                    "{} type mismatch: `map` into `[{}]` expects a callback returning `{}` but callback returns `{}` (result differs); \
                                     a function value keeps one signature",
                                    crate::hir::LOWERING_TYPE_ERROR_TAG,
                                    self.signature_type_name(out_elem),
                                    self.signature_type_name(out_elem),
                                    self.signature_type_name(cb_ret),
                                )));
                            }
                        }
                    }
                }
                lowered
            }
            ("unwrap_or_else", _, [arg]) => {
                let err_ty = match self.module.types.get(receiver.ty) {
                    Some(HirType::Enum { name, .. }) if name == "Result" => {
                        self.enum_variant_payload_type_for_builtin_method(receiver.ty, "Err")
                    }
                    _ => None,
                };
                if let (
                    Some(err_ty),
                    Expr::Lambda {
                        params,
                        body,
                        capture_all,
                        return_type,
                        ..
                    },
                ) = (err_ty.filter(|t| *t != TypeId::ANY), &arg.value)
                {
                    if params.len() == 1 && params[0].ty.is_none() {
                        vec![self.lower_lambda_with_param_types(
                            params,
                            body,
                            *capture_all,
                            return_type.as_deref(),
                            ctx,
                            &[err_ty],
                        )?]
                    } else {
                        self.lower_call_args(args, ctx)?
                    }
                } else {
                    self.lower_call_args(args, ctx)?
                }
            }
            ("push" | "append", Some(target @ (TypeId::F64 | TypeId::F32)), [arg]) if element_ty.is_some() => {
                let value = self.lower_expr(&arg.value, ctx)?;
                let value = self.narrowed_value_for_slot(value, target, ctx);
                vec![self.float_array_input(value, target, ctx)?]
            }
            ("set" | "insert", Some(target @ (TypeId::F64 | TypeId::F32)), [index, item]) if element_ty.is_some() => {
                let index = self.lower_expr(&index.value, ctx)?;
                let item = self.lower_expr(&item.value, ctx)?;
                let item = self.narrowed_value_for_slot(item, target, ctx);
                vec![index, self.float_array_input(item, target, ctx)?]
            }
            ("extend", Some(TypeId::F64 | TypeId::F32), [other])
                if element_ty.is_some() && matches!(&other.value, Expr::Array(_) | Expr::ArrayRepeat { .. }) =>
            {
                let previous = self.expected_target_type.replace(receiver.ty);
                let value = self.lower_expr(&other.value, ctx);
                self.expected_target_type = previous;
                vec![value?]
            }
            ("has" | "contains" | "index_of" | "last_index_of", Some(target @ (TypeId::F64 | TypeId::F32)), [arg]) if element_ty.is_some() => {
                let needle = self.lower_expr(&arg.value, ctx)?;
                vec![numeric_array::float_lookup_needle(needle, target, ctx)]
            }
            ("push" | "append", Some(slot), [arg])
                if element_ty.is_some() && self.flat_optional_array_inner(slot).is_some() =>
            {
                let inner = self.flat_optional_array_inner(slot).unwrap();
                let value = self.lower_expr(&arg.value, ctx)?;
                let value = self.narrowed_value_for_slot(value, slot, ctx);
                vec![self.flatten_optional_array_element(value, inner)]
            }
            ("set" | "insert", Some(slot), [index, item])
                if element_ty.is_some() && self.flat_optional_array_inner(slot).is_some() =>
            {
                let inner = self.flat_optional_array_inner(slot).unwrap();
                let index = self.lower_expr(&index.value, ctx)?;
                let item = self.lower_expr(&item.value, ctx)?;
                let item = self.narrowed_value_for_slot(item, slot, ctx);
                vec![index, self.flatten_optional_array_element(item, inner)]
            }
            ("has" | "contains" | "index_of" | "last_index_of", Some(slot), [arg])
                if element_ty.is_some() && self.flat_optional_array_inner(slot).is_some() =>
            {
                let inner = self.flat_optional_array_inner(slot).unwrap();
                let needle = self.lower_expr(&arg.value, ctx)?;
                vec![self.flatten_optional_array_element(needle, inner)]
            }
            _ => self.lower_call_args(args, ctx)?,
        };

        // A trait method named like a builtin (`put`, `push`) is lowered
        // here, so its declared word-array parameters are checked here too.
        if !args.iter().any(|a| matches!(a.value, Expr::Spread(_)))
            && hir_args.iter().any(|a| self.array_argument_needs_slot_check(a) || Self::value_int_literals(a).is_some())
        {
            if let Some((trait_name, names, array_row)) = self.trait_method_param_rows(&receiver, method, ctx) {
                let callee = format!("{trait_name}.{method}");
                self.reject_u8_arrays_in_row(&array_row, Some(args), &hir_args, &callee)?;
                self.reject_trait_literal_ranges(&names, Some(args), &hir_args, &callee)?;
            }
        }

        if matches!(method, "push" | "append") && hir_args.len() == 1 {
            if let HirExprKind::Local(local_index) = receiver.kind {
                if self.untyped_empty_array_locals.remove(&local_index) {
                    // Keep the literal's declared size. Hardcoding `None` here
                    // dropped the `[]` literal's `Some(0)`, so this path -- which
                    // runs BEFORE the sibling refinement in `lower_method_call`
                    // and consumes the `untyped_empty_array_locals` entry it
                    // needs -- silently disagreed with it about the refined type.
                    let size = match self.module.types.get(receiver.ty) {
                        Some(HirType::Array { size, .. }) => *size,
                        _ => None,
                    };
                    let specialized_array_ty = self.module.types.register(HirType::Array {
                        element: hir_args[0].ty,
                        size,
                    });
                    if let Some(local) = ctx.locals.get_mut(local_index) {
                        local.ty = specialized_array_ty;
                    }
                    receiver.ty = specialized_array_ty;
                }
            }
        }

        // An undeclared local that began as `[1]` defaulted to `[i64]`. If a
        // `u64` value or `[u64]` list is pushed/inserted/extended into it, the
        // list now holds unsigned values >= 2^63 that cannot survive signed
        // `i64` unboxing; widen the local to `[Any]` so reads keep `HeapUInt`.
        if let HirExprKind::Local(local_index) = receiver.kind {
            let adds_u64 = match (method, hir_args.as_slice()) {
                ("push" | "append", [arg]) => arg.ty == TypeId::U64,
                ("insert", [_, arg]) => arg.ty == TypeId::U64,
                ("extend" | "merge", [arg]) => matches!(
                    self.module.types.get(arg.ty),
                    Some(HirType::Array { element, .. }) if *element == TypeId::U64
                ),
                _ => false,
            };
            if adds_u64 && self.undeclared_i64_array_locals.remove(&local_index) {
                let any_array_ty = self.module.types.register(HirType::Array {
                    element: TypeId::ANY,
                    size: None,
                });
                if let Some(local) = ctx.locals.get_mut(local_index) {
                    local.ty = any_array_ty;
                }
                receiver.ty = any_array_ty;
            }
        }

        // A `[u8]` pushed into a word-array element (`[[i64]].push(b)`):
        // the builtin element slot is checked exactly like a declared slot.
        // Runs after the untyped-empty refinement above, which retypes an
        // untyped `var rows = []` receiver to the pushed element's own type
        // (a receiver whose type was actually declared keeps that word
        // element here, so the pushed value is compared against it).
        if matches!(method, "push" | "append")
            && hir_args.len() == 1
            && !args.iter().any(|a| matches!(a.value, Expr::Spread(_)))
        {
            if let Some(element) = element_ty {
                self.reject_u8_array_push_element(element, &hir_args[0], method)?;
            }
        }

        // `[1, 2].concat("ab")` / `xs.extend("ab")`: an argument whose type is
        // known to be a scalar or text joins nothing. An unknown one is checked
        // when it runs.
        if element_ty.is_some() && matches!(method, "concat" | "extend" | "merge") && hir_args.len() == 1 {
            let scalar = matches!(
                self.module.types.get(hir_args[0].ty),
                Some(HirType::Bool | HirType::Char | HirType::Int { .. } | HirType::Float { .. } | HirType::String)
            );
            if scalar && !self.suffix_guessed_return_types.contains(&hir_args[0].ty) {
                self.locate_in_function(Err(LowerError::Unsupported(format!(
                    "{}: {method} expects an array argument, got {}",
                    crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG,
                    self.get_type_name(hir_args[0].ty)
                ))))?;
            }
        }

        if matches!(
            (method, hir_args.len()),
            ("push" | "append", 1) | ("insert" | "set", 2) | ("fill_span", 3)
        ) {
            if let Some(HirType::Array { element, .. }) = self.module.types.get(receiver.ty).cloned() {
                let item = hir_args.remove(hir_args.len() - 1);
                let item = self.narrowed_value_for_slot(item, element, ctx);
                let item = if matches!(
                    element,
                    TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::U8 | TypeId::U16 | TypeId::U32
                ) && item.ty != element
                    && Self::is_numeric_type_id(item.ty)
                {
                    HirExpr {
                        kind: HirExprKind::Cast {
                            expr: Box::new(item),
                            target: element,
                        },
                        ty: element,
                    }
                } else {
                    item
                };
                if matches!(method, "push" | "append" | "insert") {
                    self.census_option_slot(element, &item, &format!("element of `{method}`"), ctx)?;
                }
                hir_args.push(item);
            }
        }

        if method == "is_nil" {
            self.locate_in_function(self.validate_is_nil_method_receiver(&receiver))?;
        }

        if matches!(
            method,
            "unwrap" | "unwrap_or" | "unwrap_or_else" | "expect" | "is_some" | "is_none"
        ) {
            self.validate_option_method_receiver(&receiver, method)?;
            if method == "unwrap_or" {
                self.validate_option_unwrap_or_args(&receiver, &hir_args)?;
            }
        }

        // `f64?.unwrap_or(d)` (and `f32?`, `Option<f64>`, `Option<f32>`) lowers
        // to the typed coalesce `if rt_is_some(c): <exact payload> else: d`
        // (binding a non-local receiver once via `LetIn`). The dynamic method
        // decodes an explicit `Some(0.1)` through the legacy inline-float path
        // and drops the low 3 mantissa bits (`0.09999999999999998`); the typed
        // form reads the exact 64-bit IEEE-754 payload via
        // `rt_option_float_bits` (or directly from the inline `(tag, bits)`
        // pair for a local with zero allocation) and evaluates `d` lazily only
        // on the `None` branch, matching the interpreter.
        // seed_jit_f64_option_unwrap_or_expect_try_readers_lossy_2026-11-27
        if method == "unwrap_or"
            && !crate::mir::float_option_inline::disabled()
            && args.len() == 1
            && !matches!(args[0].value, Expr::Spread(_))
            && hir_args.len() == 1
            && !self.has_declared_user_method(receiver.ty, "unwrap_or")
        {
            let float_inner = match self.module.types.optional_inner(receiver.ty) {
                Some(inner @ (TypeId::F64 | TypeId::F32)) => Some(inner),
                _ => match self.module.types.get(receiver.ty) {
                    Some(HirType::Enum { name, variants, .. }) if name == "Option" => {
                        variants.iter().find_map(|(variant, payload)| {
                            if variant == "Some" {
                                match payload.as_deref() {
                                    Some([inner @ (TypeId::F64 | TypeId::F32)]) => Some(*inner),
                                    _ => None,
                                }
                            } else {
                                None
                            }
                        })
                    }
                    _ => None,
                },
            };
            if let Some(inner_ty) = float_inner {
                let default = &hir_args[0];
                let default_ok = if inner_ty == TypeId::F64 {
                    matches!(default.ty, TypeId::F64 | TypeId::F32)
                } else {
                    default.ty == TypeId::F32
                        || (default.ty == TypeId::F64 && matches!(default.kind, HirExprKind::Float(_)))
                };
                if default_ok {
                    let default = default.clone();
                    let else_expr = if default.ty != inner_ty {
                        HirExpr {
                            kind: HirExprKind::Cast {
                                expr: Box::new(default),
                                target: inner_ty,
                            },
                            ty: inner_ty,
                        }
                    } else {
                        default
                    };
                    if matches!(receiver.kind, HirExprKind::Local(_)) {
                        return Ok(Some(HirExpr {
                            kind: HirExprKind::If {
                                condition: Box::new(HirExpr {
                                    kind: HirExprKind::BuiltinCall {
                                        name: "rt_is_some".to_string(),
                                        args: vec![receiver.clone()],
                                    },
                                    ty: TypeId::BOOL,
                                }),
                                then_branch: Box::new(HirExpr {
                                    kind: HirExprKind::BuiltinCall {
                                        name: "rt_unwrap_or_self".to_string(),
                                        args: vec![receiver.clone()],
                                    },
                                    ty: inner_ty,
                                }),
                                else_branch: Some(Box::new(else_expr)),
                            },
                            ty: inner_ty,
                        }));
                    }
                    let local_idx = ctx.locals.len();
                    ctx.add_local(
                        "$float_opt_unwrap_or_subject".to_string(),
                        receiver.ty,
                        simple_parser::ast::Mutability::Immutable,
                    );
                    let subject_ref = HirExpr {
                        kind: HirExprKind::Local(local_idx),
                        ty: receiver.ty,
                    };
                    return Ok(Some(HirExpr {
                        kind: HirExprKind::LetIn {
                            local_idx,
                            value: Box::new(receiver.clone()),
                            body: Box::new(HirExpr {
                                kind: HirExprKind::If {
                                    condition: Box::new(HirExpr {
                                        kind: HirExprKind::BuiltinCall {
                                            name: "rt_is_some".to_string(),
                                            args: vec![subject_ref.clone()],
                                        },
                                        ty: TypeId::BOOL,
                                    }),
                                    then_branch: Box::new(HirExpr {
                                        kind: HirExprKind::BuiltinCall {
                                            name: "rt_unwrap_or_self".to_string(),
                                            args: vec![subject_ref],
                                        },
                                        ty: inner_ty,
                                    }),
                                    else_branch: Some(Box::new(else_expr)),
                                },
                                ty: inner_ty,
                            }),
                        },
                        ty: inner_ty,
                    }));
                }
            }
        }

        // General lazy `.unwrap_or(default)` lowering: evaluate `receiver` once
        // and evaluate `default` ONLY on the absent (`None` / `nil` / `Err`)
        // branch, matching the interpreter and pure-Simple MIR
        // (`method_calls_literals.spl`). Previously only `f64?`/`f32?` above
        // branched lazily while every other optional/Result/accessor fell
        // through to a `MethodCall` (`rt_unwrap_or_value`) that evaluated
        // `default` eagerly.
        // Bug: seed_jit_unwrap_or_evaluates_default_eagerly_2026-12-25.
        if method == "unwrap_or"
            && args.len() == 1
            && !matches!(args[0].value, Expr::Spread(_))
            && hir_args.len() == 1
            && !self.has_declared_user_method(receiver.ty, "unwrap_or")
        {
            if receiver.ty == TypeId::NIL {
                return Ok(Some(hir_args[0].clone()));
            }
            let default_expr = hir_args[0].clone();
            let coerce_default = |this: &Self, default: HirExpr, target_ty: TypeId| -> HirExpr {
                if default.ty == target_ty {
                    return default;
                }
                if target_ty == TypeId::ANY {
                    return this.box_scalar_into_tagged_result(TypeId::ANY, default);
                }
                if (this.is_int_type_id(target_ty) && this.is_int_type_id(default.ty))
                    || (this.is_float_type_id(target_ty) && this.is_float_type_id(default.ty))
                {
                    return HirExpr {
                        kind: HirExprKind::Cast {
                            expr: Box::new(default),
                            target: target_ty,
                        },
                        ty: target_ty,
                    };
                }
                this.box_scalar_into_tagged_result(target_ty, default)
            };
            let wrap_subject = |receiver: &HirExpr,
                                ctx: &mut FunctionContext,
                                build: &dyn Fn(&HirExpr) -> HirExpr|
             -> HirExpr {
                if matches!(receiver.kind, HirExprKind::Local(_)) {
                    build(receiver)
                } else {
                    let local_idx = ctx.add_local(
                        "$unwrap_or_subject".to_string(),
                        receiver.ty,
                        simple_parser::ast::Mutability::Immutable,
                    );
                    let subject_ref = HirExpr {
                        kind: HirExprKind::Local(local_idx),
                        ty: receiver.ty,
                    };
                    let body = build(&subject_ref);
                    let ty = body.ty;
                    HirExpr {
                        kind: HirExprKind::LetIn {
                            local_idx,
                            value: Box::new(receiver.clone()),
                            body: Box::new(body),
                        },
                        ty,
                    }
                }
            };

            let is_result_enum = matches!(
                self.module.types.get(receiver.ty),
                Some(HirType::Enum { name, .. }) if name == "Result"
            );
            if is_result_enum {
                let ok_ty = self
                    .enum_variant_payload_type_for_builtin_method(receiver.ty, "Ok")
                    .unwrap_or(TypeId::ANY);
                let enum_id = self.enum_runtime_id_for_type(receiver.ty);
                let ok_disc = self.enum_variant_discriminant_for_builtin_method(receiver.ty, Some("Result"), "Ok");
                let else_expr = coerce_default(self, default_expr, ok_ty);
                let lowered = wrap_subject(&receiver, ctx, &|subject| HirExpr {
                    kind: HirExprKind::If {
                        condition: Box::new(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_enum_check_variant".to_string(),
                                args: vec![
                                    subject.clone(),
                                    HirExpr {
                                        kind: HirExprKind::Integer(enum_id),
                                        ty: TypeId::I64,
                                    },
                                    HirExpr {
                                        kind: HirExprKind::Integer(ok_disc),
                                        ty: TypeId::I64,
                                    },
                                ],
                            },
                            ty: TypeId::BOOL,
                        }),
                        then_branch: Box::new(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_enum_payload".to_string(),
                                args: vec![subject.clone()],
                            },
                            ty: ok_ty,
                        }),
                        else_branch: Some(Box::new(else_expr.clone())),
                    },
                    ty: ok_ty,
                });
                return Ok(Some(lowered));
            }

            let option_inner_ty = self.module.types.optional_inner(receiver.ty).or_else(|| {
                match self.module.types.get(receiver.ty) {
                    Some(HirType::Enum { name, .. }) if name == "Option" => Some(
                        self.enum_variant_payload_type_for_builtin_method(receiver.ty, "Some")
                            .unwrap_or(TypeId::ANY),
                    ),
                    _ => None,
                }
            });
            let non_scalar_accessor_ty = if option_inner_ty.is_none()
                && self.is_slot_yielding_array_accessor(&receiver)
                && !self.is_scalar_array_accessor(&receiver)
            {
                Some(receiver.ty)
            } else {
                None
            };
            if let Some(target_ty) = option_inner_ty.or(non_scalar_accessor_ty).filter(|inner| {
                !matches!(
                    self.module.types.get(*inner),
                    Some(HirType::Enum { name, .. }) if name == "Result"
                )
            }) {
                let else_expr = coerce_default(self, default_expr, target_ty);
                let lowered = wrap_subject(&receiver, ctx, &|subject| HirExpr {
                    kind: HirExprKind::If {
                        condition: Box::new(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_is_some".to_string(),
                                args: vec![subject.clone()],
                            },
                            ty: TypeId::BOOL,
                        }),
                        then_branch: Box::new(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_unwrap_or_self".to_string(),
                                args: vec![subject.clone()],
                            },
                            ty: target_ty,
                        }),
                        else_branch: Some(Box::new(else_expr.clone())),
                    },
                    ty: target_ty,
                });
                return Ok(Some(lowered));
            }

            let any_user_unwrap_or = self
                .method_return_types
                .keys()
                .any(|k| k.rsplit_once('.').is_some_and(|(_, leaf)| leaf == "unwrap_or"));
            if receiver.ty == TypeId::ANY && !any_user_unwrap_or {
                let err_disc = self.enum_variant_discriminant_for_builtin_method(TypeId::ANY, Some("Result"), "Err");
                let else_expr = coerce_default(self, default_expr, TypeId::ANY);
                let lowered = wrap_subject(&receiver, ctx, &|subject| {
                    let is_some = HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_is_some".to_string(),
                            args: vec![subject.clone()],
                        },
                        ty: TypeId::BOOL,
                    };
                    let not_err = HirExpr {
                        kind: HirExprKind::Unary {
                            op: UnaryOp::Not,
                            operand: Box::new(HirExpr {
                                kind: HirExprKind::BuiltinCall {
                                    name: "rt_enum_check_variant".to_string(),
                                    args: vec![
                                        subject.clone(),
                                        HirExpr {
                                            kind: HirExprKind::Integer(2),
                                            ty: TypeId::I64,
                                        },
                                        HirExpr {
                                            kind: HirExprKind::Integer(err_disc),
                                            ty: TypeId::I64,
                                        },
                                    ],
                                },
                                ty: TypeId::BOOL,
                            }),
                        },
                        ty: TypeId::BOOL,
                    };
                    HirExpr {
                        kind: HirExprKind::If {
                            condition: Box::new(HirExpr {
                                kind: HirExprKind::Binary {
                                    op: BinOp::And,
                                    left: Box::new(is_some),
                                    right: Box::new(not_err),
                                },
                                ty: TypeId::BOOL,
                            }),
                            then_branch: Box::new(HirExpr {
                                kind: HirExprKind::BuiltinCall {
                                    name: "rt_unwrap_or_trap".to_string(),
                                    args: vec![subject.clone()],
                                },
                                ty: TypeId::ANY,
                            }),
                            else_branch: Some(Box::new(else_expr.clone())),
                        },
                        ty: TypeId::ANY,
                    }
                });
                return Ok(Some(lowered));
            }
        }

        // `.unwrap_or_else(f)` on Option<T>, T?, Result<T, E>, nil, or
        // slot-yielding array accessor: route through the lazy `rt_unwrap_or_else`
        // runtime helper (via `MethodCall`), preserving the unwrapped payload
        // type `T` and decoding tagged scalar/float return values via
        // `rt_unwrap_or_self` (matching `.expect(msg)` below).
        // Bug: seed_jit_unwrap_or_else_not_found_2026-12-24.
        if method == "unwrap_or_else"
            && args.len() == 1
            && !matches!(args[0].value, Expr::Spread(_))
            && hir_args.len() == 1
            && !self.has_declared_user_method(receiver.ty, "unwrap_or_else")
        {
            let is_result_enum = matches!(
                self.module.types.get(receiver.ty),
                Some(HirType::Enum { name, .. }) if name == "Result"
            );
            let inner_ty = if is_result_enum {
                self.enum_variant_payload_type_for_builtin_method(receiver.ty, "Ok")
            } else if receiver.ty == TypeId::NIL {
                match self.module.types.get(hir_args[0].ty) {
                    Some(HirType::Function { ret, .. }) if *ret != TypeId::ANY && *ret != TypeId::VOID => Some(*ret),
                    _ => None,
                }
            } else {
                self.module
                    .types
                    .optional_inner(receiver.ty)
                    .or_else(|| match self.module.types.get(receiver.ty) {
                        Some(HirType::Enum { name, .. }) if name == "Option" => {
                            self.enum_variant_payload_type_for_builtin_method(receiver.ty, "Some")
                        }
                        _ => None,
                    })
                    .or_else(|| {
                        (self.is_slot_yielding_array_accessor(&receiver)
                            && !self.is_scalar_array_accessor(&receiver))
                        .then_some(receiver.ty)
                    })
            };
            if let Some(inner_ty) = inner_ty.filter(|ty| *ty != TypeId::ANY && *ty != TypeId::VOID) {
                let is_raw_scalar = matches!(
                    inner_ty,
                    TypeId::I8
                        | TypeId::I16
                        | TypeId::I32
                        | TypeId::I64
                        | TypeId::U8
                        | TypeId::U16
                        | TypeId::U32
                        | TypeId::U64
                        | TypeId::BOOL
                );
                let is_float = matches!(inner_ty, TypeId::F32 | TypeId::F64);
                if is_float && !is_result_enum && receiver.ty != TypeId::NIL {
                    let subject = ctx.locals.len();
                    ctx.add_local(
                        "$unwrap_or_else_subject".to_string(),
                        receiver.ty,
                        simple_parser::ast::Mutability::Immutable,
                    );
                    let subject_read = HirExpr {
                        kind: HirExprKind::Local(subject),
                        ty: receiver.ty,
                    };
                    let tagged_opt_ty = self.module.types.register_optional(inner_ty);
                    let present = self
                        .lower_builtin_method_call(&subject_read, "unwrap", &[], ctx)?
                        .unwrap_or_else(|| HirExpr {
                            kind: HirExprKind::MethodCall {
                                receiver: Box::new(subject_read.clone()),
                                method: "unwrap".to_string(),
                                args: vec![],
                                dispatch: DispatchMode::Dynamic,
                                generic_args: vec![],
                            },
                            ty: inner_ty,
                        });
                    let absent_call = HirExpr {
                        kind: HirExprKind::MethodCall {
                            receiver: Box::new(HirExpr {
                                kind: HirExprKind::Nil,
                                ty: TypeId::NIL,
                            }),
                            method: "unwrap_or_else".to_string(),
                            args: hir_args.clone(),
                            dispatch: DispatchMode::Dynamic,
                            generic_args: vec![],
                        },
                        ty: tagged_opt_ty,
                    };
                    let absent = HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_unwrap_or_self".to_string(),
                            args: vec![absent_call],
                        },
                        ty: inner_ty,
                    };
                    return Ok(Some(HirExpr {
                        kind: HirExprKind::LetIn {
                            local_idx: subject,
                            value: Box::new(receiver.clone()),
                            body: Box::new(HirExpr {
                                kind: HirExprKind::If {
                                    condition: Box::new(HirExpr {
                                        kind: HirExprKind::BuiltinCall {
                                            name: "rt_is_some".to_string(),
                                            args: vec![subject_read],
                                        },
                                        ty: TypeId::BOOL,
                                    }),
                                    then_branch: Box::new(present),
                                    else_branch: Some(Box::new(absent)),
                                },
                                ty: inner_ty,
                            }),
                        },
                        ty: inner_ty,
                    }));
                }
                if is_raw_scalar || is_float {
                    let tagged_opt_ty = self.module.types.register_optional(inner_ty);
                    let tagged = HirExpr {
                        kind: HirExprKind::MethodCall {
                            receiver: Box::new(receiver.clone()),
                            method: method.to_string(),
                            args: hir_args.clone(),
                            dispatch: DispatchMode::Dynamic,
                            generic_args: vec![],
                        },
                        ty: tagged_opt_ty,
                    };
                    return Ok(Some(HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_unwrap_or_self".to_string(),
                            args: vec![tagged],
                        },
                        ty: inner_ty,
                    }));
                }
                return Ok(Some(HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(receiver.clone()),
                        method: method.to_string(),
                        args: hir_args.clone(),
                        dispatch: DispatchMode::Dynamic,
                        generic_args: vec![],
                    },
                    ty: inner_ty,
                }));
            }
        }

        // `.expect(msg)` on an optional integer: the dynamic call (it carries
        // the message) returns the TAGGED payload. Typed as the bare integer it
        // was read undecoded (`i64?` 41 -> 328, `u64?` -> an address). Keep the
        // call typed as the optional, whose slot MIR knows to be tagged, and
        // decode it through `rt_unwrap_or_self`, which leaves a payload that is
        // not an enum alone.
        if method == "expect" && hir_args.len() == 1 && !matches!(args[0].value, Expr::Spread(_)) {
            let inner = self
                .optional_boxint_scalar_inner(receiver.ty)
                .or_else(|| {
                    let inner = self.module.types.optional_inner(receiver.ty);
                    inner.filter(|ty| matches!(*ty, TypeId::U64 | TypeId::BOOL))
                });
            if let Some(inner) = inner {
                let tagged = HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(receiver.clone()),
                        method: method.to_string(),
                        args: hir_args.clone(),
                        dispatch: DispatchMode::Dynamic,
                        generic_args: vec![],
                    },
                    ty: receiver.ty,
                };
                return Ok(Some(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_unwrap_or_self".to_string(),
                        args: vec![tagged],
                    },
                    ty: inner,
                }));
            }
            // An optional float holds raw bits or a boxed float, and only
            // `unwrap` tells them apart. `expect` of nil stops with the message.
            let float = self
                .module
                .types
                .optional_inner(receiver.ty)
                .or_else(|| match self.module.types.get(receiver.ty) {
                    Some(HirType::Enum { name, .. }) if name == "Option" => {
                        self.enum_variant_payload_type_for_builtin_method(receiver.ty, "Some")
                    }
                    _ => None,
                })
                .filter(|ty| matches!(*ty, TypeId::F64 | TypeId::F32));
            if let Some(float) = float {
                let subject = ctx.locals.len();
                ctx.add_local("$expect_subject".to_string(), receiver.ty, simple_parser::ast::Mutability::Immutable);
                let subject_read = HirExpr {
                    kind: HirExprKind::Local(subject),
                    ty: receiver.ty,
                };
                let call = |on: HirExprKind, method: &str, args: Vec<HirExpr>, ty: TypeId| HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(HirExpr { kind: on, ty: receiver.ty }),
                        method: method.to_string(),
                        args,
                        dispatch: DispatchMode::Dynamic,
                        generic_args: vec![],
                    },
                    ty,
                };
                let present = self
                    .lower_builtin_method_call(&subject_read, "unwrap", &[], ctx)?
                    .unwrap_or_else(|| call(HirExprKind::Local(subject), "unwrap", vec![], float));
                return Ok(Some(HirExpr {
                    kind: HirExprKind::LetIn {
                        local_idx: subject,
                        value: Box::new(receiver.clone()),
                        body: Box::new(HirExpr {
                            kind: HirExprKind::If {
                                condition: Box::new(call(HirExprKind::Local(subject), "is_some", vec![], TypeId::BOOL)),
                                then_branch: Box::new(present),
                                else_branch: Some(Box::new(call(HirExprKind::Nil, "expect", hir_args.clone(), float))),
                            },
                            ty: float,
                        }),
                    },
                    ty: float,
                }));
            }
            if !self.has_declared_user_method(receiver.ty, "expect") {
                // Slot-yielding array accessor (`parts.last().expect(msg)`,
                // `r.last().expect(msg)`, `b.pop().expect(msg)`, `os.pop().expect(msg)`):
                // the runtime slot already holds the bare element (or nil when
                // empty), and HIR types the accessor as the element `T`. Keep
                // the `.expect(msg)` expression typed as `receiver.ty` so
                // chained field/method reads (`parts.last().expect("none").n`)
                // resolve statically instead of falling through to `ANY`, and
                // user enums declaring `Ok`/`Err` (`Reply.Err(5)`) are returned
                // unchanged rather than misrouted as `Result`.
                // Bug: seed_unwrap_of_array_accessor_reads_user_enum_payload_2026-12-25.
                let is_non_result_array_accessor = self.is_slot_yielding_array_accessor(&receiver)
                    && !matches!(
                        self.module.types.get(receiver.ty),
                        Some(HirType::Enum { name, .. }) if name == "Result"
                    )
                    && !matches!(
                        receiver.ty,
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
                            | TypeId::BOOL
                    );
                if is_non_result_array_accessor {
                    let subject_idx = ctx.add_local(
                        "$expect_accessor_subject".to_string(),
                        receiver.ty,
                        simple_parser::ast::Mutability::Immutable,
                    );
                    let subject_ref = HirExpr {
                        kind: HirExprKind::Local(subject_idx),
                        ty: receiver.ty,
                    };
                    return Ok(Some(HirExpr {
                        kind: HirExprKind::LetIn {
                            local_idx: subject_idx,
                            value: Box::new(receiver.clone()),
                            body: Box::new(HirExpr {
                                kind: HirExprKind::If {
                                    condition: Box::new(HirExpr {
                                        kind: HirExprKind::BuiltinCall {
                                            name: "rt_is_some".to_string(),
                                            args: vec![subject_ref.clone()],
                                        },
                                        ty: TypeId::BOOL,
                                    }),
                                    then_branch: Box::new(subject_ref),
                                    else_branch: Some(Box::new(HirExpr {
                                        kind: HirExprKind::BuiltinCall {
                                            name: "rt_panic".to_string(),
                                            args: hir_args.clone(),
                                        },
                                        ty: receiver.ty,
                                    })),
                                },
                                ty: receiver.ty,
                            }),
                        },
                        ty: receiver.ty,
                    }));
                }

                // Non-scalar source optional `T?` (`maybe_part().expect(msg).n`,
                // `maybe_reply().expect(msg)`): preserve payload type `T` in HIR
                // instead of erasing to `ANY`.
                if let Some(inner) = self.module.types.optional_inner(receiver.ty).filter(|ty| {
                    !matches!(
                        *ty,
                        TypeId::ANY
                            | TypeId::I8
                            | TypeId::I16
                            | TypeId::I32
                            | TypeId::I64
                            | TypeId::U8
                            | TypeId::U16
                            | TypeId::U32
                            | TypeId::U64
                            | TypeId::F32
                            | TypeId::F64
                            | TypeId::BOOL
                    )
                }) {
                    let subject_idx = ctx.add_local(
                        "$expect_opt_subject".to_string(),
                        receiver.ty,
                        simple_parser::ast::Mutability::Immutable,
                    );
                    let subject_ref = HirExpr {
                        kind: HirExprKind::Local(subject_idx),
                        ty: receiver.ty,
                    };
                    return Ok(Some(HirExpr {
                        kind: HirExprKind::LetIn {
                            local_idx: subject_idx,
                            value: Box::new(receiver.clone()),
                            body: Box::new(HirExpr {
                                kind: HirExprKind::If {
                                    condition: Box::new(HirExpr {
                                        kind: HirExprKind::BuiltinCall {
                                            name: "rt_is_some".to_string(),
                                            args: vec![subject_ref.clone()],
                                        },
                                        ty: TypeId::BOOL,
                                    }),
                                    then_branch: Box::new(HirExpr {
                                        kind: HirExprKind::BuiltinCall {
                                            name: "rt_unwrap_or_self".to_string(),
                                            args: vec![subject_ref],
                                        },
                                        ty: inner,
                                    }),
                                    else_branch: Some(Box::new(HirExpr {
                                        kind: HirExprKind::BuiltinCall {
                                            name: "rt_panic".to_string(),
                                            args: hir_args.clone(),
                                        },
                                        ty: inner,
                                    })),
                                },
                                ty: inner,
                            }),
                        },
                        ty: inner,
                    }));
                }
            }
        }

        if args.is_empty() {
            match method {
                "ok" | "err" if matches!(self.module.types.get(receiver.ty), Some(HirType::Enum { name, .. }) if name == "Result") =>
                {
                    let variant = if method == "ok" { "Ok" } else { "Err" };
                    if let Some(payload_ty) = self.enum_variant_payload_type_for_builtin_method(receiver.ty, variant) {
                        let option_ty = self.module.types.register(HirType::Enum {
                            name: "Option".to_string(),
                            variants: vec![("Some".to_string(), Some(vec![payload_ty])), ("None".to_string(), None)],
                            generic_params: vec!["T".to_string()],
                            is_generic_template: false,
                            type_bindings: std::collections::HashMap::from([("T".to_string(), payload_ty)]),
                        });
                        let local_idx = ctx.locals.len();
                        ctx.add_local(
                            "$result_projection_subject".to_string(),
                            receiver.ty,
                            simple_parser::ast::Mutability::Immutable,
                        );
                        return Ok(Some(self.build_result_method_projection(
                            receiver.clone(),
                            local_idx,
                            variant,
                            payload_ty,
                            option_ty,
                            false,
                        )));
                    }
                }
                "unwrap" => {
                    // `[T?].pop().unwrap()` (and `first`/`last`/`remove`) on a
                    // list whose elements are themselves optional (`Node?`,
                    // `Point?`, `Option<Node>`, `i64?`, `text?`, ...): the
                    // accessor is typed as the bare element `T?`, so `.unwrap()`
                    // must return the element type `T?` (not peel a second
                    // optional layer down to `T`). Otherwise `val o =
                    // os.pop().unwrap(); o.is_some()` on `[Node?]` typed `o` as
                    // `Node` and was refused with SPL-PAT-001.
                    // Bug: seed_jit_is_some_on_unwrapped_optional_enum_element_2026-12-25.
                    let is_optional_array_accessor = self.is_slot_yielding_array_accessor(&receiver)
                        && match &receiver.kind {
                            HirExprKind::MethodCall { receiver: arr, .. } => match self.module.types.get(arr.ty) {
                                Some(HirType::Array { element, .. }) => {
                                    self.module.types.optional_inner(*element).is_some()
                                        || matches!(
                                            self.module.types.get(*element),
                                            Some(HirType::Enum { name, .. }) if name == "Option"
                                        )
                                }
                                _ => false,
                            },
                            _ => false,
                        };
                    if is_optional_array_accessor {
                        let local_idx = ctx.add_local(
                            "$opt_accessor_unwrap_subject".to_string(),
                            receiver.ty,
                            simple_parser::ast::Mutability::Immutable,
                        );
                        let subject_ref = HirExpr {
                            kind: HirExprKind::Local(local_idx),
                            ty: receiver.ty,
                        };
                        return Ok(Some(HirExpr {
                            kind: HirExprKind::LetIn {
                                local_idx,
                                value: Box::new(receiver.clone()),
                                body: Box::new(HirExpr {
                                    kind: HirExprKind::If {
                                        condition: Box::new(HirExpr {
                                            kind: HirExprKind::BuiltinCall {
                                                name: "rt_is_none".to_string(),
                                                args: vec![subject_ref.clone()],
                                            },
                                            ty: TypeId::BOOL,
                                        }),
                                        then_branch: Box::new(HirExpr {
                                            kind: HirExprKind::BuiltinCall {
                                                name: "rt_unwrap_or_trap".to_string(),
                                                args: vec![subject_ref.clone()],
                                            },
                                            ty: receiver.ty,
                                        }),
                                        else_branch: Some(Box::new(subject_ref)),
                                    },
                                    ty: receiver.ty,
                                }),
                            },
                            ty: receiver.ty,
                        }));
                    }
                    // Only a source Optional<Char> owns this builtin dispatch.
                    // A genuine shared pointer with the same representation
                    // must retain its existing method-resolution behavior.
                    if self.module.types.optional_inner(receiver.ty) == Some(TypeId::CHAR) {
                        return Ok(Some(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_unwrap_or_trap".to_string(),
                                args: vec![receiver.clone()],
                            },
                            ty: TypeId::CHAR,
                        }));
                    }
                    // Nullable text. `text?` reaches here either as a source
                    // Optional over STRING or already flattened to STRING (the
                    // text slot is itself nullable, and no `impl text` exists
                    // that could own `unwrap`). Either way the payload is a
                    // text, so the result MUST be typed STRING and lowered to
                    // the builtin checked unwrap. Left on the generic path it
                    // was typed ANY; a chained text method
                    // (`digest.byte_at(i)`) then could not be routed to
                    // `rt_string_byte_at` in MIR and the LLVM suffix-match
                    // fallback bound it to an unrelated same-leaf user method
                    // (`StrictSdnReaderV1.byte_at`), so the rebuilt stage2
                    // AV'd in every native-build worker.
                    // doc/08_tracking/bug/stage2_new3_native_build_worker_av_c01_2026-11-07.md
                    if self.module.types.optional_inner(receiver.ty) == Some(TypeId::STRING)
                        || (receiver.ty == TypeId::STRING && self.is_slot_yielding_array_accessor(&receiver))
                    {
                        return Ok(Some(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_unwrap_or_trap".to_string(),
                                args: vec![receiver.clone()],
                            },
                            ty: TypeId::STRING,
                        }));
                    }
                    let nullable_named_inner = match self.module.types.get(receiver.ty) {
                        Some(HirType::Pointer { inner, .. })
                            if matches!(self.module.types.get(*inner), Some(HirType::Struct { .. } | HirType::Enum { .. })) => Some(*inner),
                        _ => None,
                    };
                    if let Some(inner) = nullable_named_inner {
                        let local_idx = ctx.add_local(
                            "$nullable_unwrap_subject".to_string(),
                            receiver.ty,
                            simple_parser::ast::Mutability::Immutable,
                        );
                        return Ok(Some(self.build_nullable_unwrap(receiver.clone(), local_idx, inner)));
                    }
                    // `.unwrap()` on an optional over a BoxInt-family scalar
                    // (`i64?`, `i32?`, ...): route through `rt_unwrap_or_trap`
                    // so an absent flat-nil or boxed `None` traps ("called
                    // unwrap on None"), while a present tagged int or boxed
                    // `Some` is returned and decoded by MIR's `UnboxInt` arm.
                    // Previously `rt_unwrap_or_self` passed a flat-nil word
                    // back unchanged (seed_jit_absent_i64_optional_unwrap_does_not_stop_2026-12-24).
                    if let Some(inner) = self.optional_boxint_scalar_inner(receiver.ty) {
                        return Ok(Some(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_unwrap_or_trap".to_string(),
                                args: vec![receiver.clone()],
                            },
                            ty: inner,
                        }));
                    }
                    // `u64?`: a large value sits in its own heap cell, so the
                    // slot is not BoxInt. Typed U64, the checked helper's
                    // payload is decoded by `rt_value_as_u64` in MIR. Left to
                    // dynamic dispatch, the address of the cell came back.
                    // `bool?`: the word of a present false is not 0 either.
                    if let Some(inner @ (TypeId::U64 | TypeId::BOOL)) = self.module.types.optional_inner(receiver.ty) {
                        return Ok(Some(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_unwrap_or_trap".to_string(),
                                args: vec![receiver.clone()],
                            },
                            ty: inner,
                        }));
                    }
                    // `f32?`/`f64?` / `Option<f32>`/`Option<f64>` unwrap:
                    // check presence with `rt_is_some`, read the exact payload
                    // with `rt_unwrap_or_self` (inlined by `float_option_inline`
                    // with zero heap allocation), and trap on the absent branch
                    // via `rt_unwrap_or_trap(nil)` so `a.pop().unwrap()` /
                    // `c.unwrap()` never forces a box per call while still
                    // trapping on None/nil.
                    // Bug: seed_jit_float_accessor_default_leaks_box_2026-12-24
                    let float_opt_inner = self
                        .module
                        .types
                        .optional_inner(receiver.ty)
                        .or_else(|| match self.module.types.get(receiver.ty) {
                            Some(HirType::Enum { name, .. }) if name == "Option" => {
                                self.enum_variant_payload_type_for_builtin_method(receiver.ty, "Some")
                            }
                            _ => None,
                        })
                        .filter(|ty| matches!(*ty, TypeId::F32 | TypeId::F64));
                    if let Some(inner) = float_opt_inner {
                        let build_unwrap = |subject: &HirExpr| -> HirExpr {
                            HirExpr {
                                kind: HirExprKind::If {
                                    condition: Box::new(HirExpr {
                                        kind: HirExprKind::BuiltinCall {
                                            name: "rt_is_some".to_string(),
                                            args: vec![subject.clone()],
                                        },
                                        ty: TypeId::BOOL,
                                    }),
                                    then_branch: Box::new(HirExpr {
                                        kind: HirExprKind::BuiltinCall {
                                            name: "rt_unwrap_or_self".to_string(),
                                            args: vec![subject.clone()],
                                        },
                                        ty: inner,
                                    }),
                                    else_branch: Some(Box::new(HirExpr {
                                        kind: HirExprKind::BuiltinCall {
                                            name: "rt_unwrap_or_trap".to_string(),
                                            args: vec![HirExpr {
                                                kind: HirExprKind::Nil,
                                                ty: TypeId::NIL,
                                            }],
                                        },
                                        ty: inner,
                                    })),
                                },
                                ty: inner,
                            }
                        };
                        if matches!(receiver.kind, HirExprKind::Local(_)) {
                            return Ok(Some(build_unwrap(&receiver)));
                        }
                        let local_idx = ctx.add_local(
                            "$float_opt_unwrap_subject".to_string(),
                            receiver.ty,
                            simple_parser::ast::Mutability::Immutable,
                        );
                        let subject_ref = HirExpr {
                            kind: HirExprKind::Local(local_idx),
                            ty: receiver.ty,
                        };
                        return Ok(Some(HirExpr {
                            kind: HirExprKind::LetIn {
                                local_idx,
                                value: Box::new(receiver.clone()),
                                body: Box::new(build_unwrap(&subject_ref)),
                            },
                            ty: inner,
                        }));
                    }
                    // `xs.pop()` on `[E]` is typed as the bare element. A user
                    // enum there IS the unwrapped value: the payload read below
                    // would hand back the payload of `E` in place of `E`.
                    // doc/08_tracking/bug/seed_unwrap_of_array_accessor_reads_user_enum_payload_2026-12-25.md
                    let is_enum_element = self.is_slot_yielding_array_accessor(&receiver)
                        && matches!(self.module.types.get(receiver.ty),
                            Some(HirType::Enum { name, .. }) if name != "Result" && name != "Option");
                    if let Some(payload_ty) = self
                        .enum_payload_type_for_builtin_method(receiver.ty)
                        .filter(|_| !is_enum_element && !self.has_declared_user_method(receiver.ty, "unwrap"))
                    {
                        let name = match self.module.types.get(receiver.ty) {
                            Some(HirType::Enum { name, .. }) if name == "Result" || name == "Option" => {
                                "rt_unwrap_or_trap"
                            }
                            _ => "rt_enum_payload",
                        };
                        return Ok(Some(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: name.to_string(),
                                args: vec![receiver.clone()],
                            },
                            ty: payload_ty,
                        }));
                    }
                    // Slot-yielding array accessor typed bare `T`. The result
                    // type table below deliberately types `[T].pop/first/last/
                    // remove` as the element (seed_hirtype_optional_plan.md),
                    // although the runtime value is a flat-nullable `T?`. Left
                    // here, `.unwrap()` fell through to dynamic dispatch typed
                    // ANY: no checked helper in MIR and no scalar unbox, so
                    // `xs.pop().unwrap()` was wrong on the JIT and nil-bound in
                    // the Stage-2 LLVM lane. Lower it to the CHECKED unwrap typed
                    // `T` — the same staging `lower_coalesce` uses for these
                    // accessors — mirroring the pure-Simple MIR checked unwrap
                    // (`rt_is_some` + panic). MIR defers the accessor's scalar
                    // unbox past the helper (`defer_accessor_unbox`).
                    // `get`/`min`/`max` and dict accessors stay on the staged
                    // plan: they have no shared typed-unbox site to defer.
                    // doc/08_tracking/bug/stage2_unwrap_on_array_pop_yields_nil_2026-09-13.md
                    if self.is_slot_yielding_array_accessor(&receiver) {
                        return Ok(Some(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_unwrap_or_trap".to_string(),
                                args: vec![receiver.clone()],
                            },
                            ty: receiver.ty,
                        }));
                    }
                }
                "unwrap_err" => {
                    if let Some(payload_ty) = self.enum_variant_payload_type_for_builtin_method(receiver.ty, "Err") {
                        return Ok(Some(HirExpr {
                            kind: HirExprKind::BuiltinCall {
                                name: "rt_enum_payload".to_string(),
                                args: vec![receiver.clone()],
                            },
                            ty: payload_ty,
                        }));
                    }
                }
                "is_some"
                    if matches!(receiver.ty, TypeId::ANY | TypeId::NIL)
                        || self.module.types.optional_inner(receiver.ty).is_some()
                        || self.enum_has_variant_for_builtin_method(receiver.ty, "Some") =>
                {
                    return Ok(Some(HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_is_some".to_string(),
                            args: vec![receiver.clone()],
                        },
                        ty: TypeId::BOOL,
                    }));
                }
                "is_none"
                    if matches!(receiver.ty, TypeId::ANY | TypeId::NIL)
                        || self.module.types.optional_inner(receiver.ty).is_some()
                        || self.enum_has_variant_for_builtin_method(receiver.ty, "None") =>
                {
                    return Ok(Some(HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_is_none".to_string(),
                            args: vec![receiver.clone()],
                        },
                        ty: TypeId::BOOL,
                    }));
                }
                "is_ok"
                    if matches!(receiver.ty, TypeId::ANY | TypeId::NIL)
                        || self.enum_has_variant_for_builtin_method(receiver.ty, "Ok") =>
                {
                    return Ok(Some(HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_enum_check_variant".to_string(),
                            args: vec![
                                receiver.clone(),
                                HirExpr {
                                    kind: HirExprKind::Integer(self.enum_runtime_id_for_type(receiver.ty)),
                                    ty: TypeId::I64,
                                },
                                HirExpr {
                                    kind: HirExprKind::Integer(self.enum_variant_discriminant_for_builtin_method(receiver.ty, None, "Ok")),
                                    ty: TypeId::I64,
                                },
                            ],
                        },
                        ty: TypeId::BOOL,
                    }));
                }
                "is_err"
                    if matches!(receiver.ty, TypeId::ANY | TypeId::NIL)
                        || self.enum_has_variant_for_builtin_method(receiver.ty, "Err") =>
                {
                    return Ok(Some(HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_enum_check_variant".to_string(),
                            args: vec![
                                receiver.clone(),
                                HirExpr {
                                    kind: HirExprKind::Integer(self.enum_runtime_id_for_type(receiver.ty)),
                                    ty: TypeId::I64,
                                },
                                HirExpr {
                                    kind: HirExprKind::Integer(
                                        self.enum_variant_discriminant_for_builtin_method(receiver.ty, None, "Err"),
                                    ),
                                    ty: TypeId::I64,
                                },
                            ],
                        },
                        ty: TypeId::BOOL,
                    }));
                }
                _ => {}
            }
        }

        if method == "map" && hir_args.len() == 1 {
            let mapped_payload_ty = hir_args.first().map_or(TypeId::ANY, |callback| {
                match self.module.types.get(callback.ty) {
                    Some(HirType::Function { ret, .. }) => *ret,
                    _ => TypeId::ANY,
                }
            });
            let mapped_result_ty = match self.module.types.get(receiver.ty) {
                Some(HirType::Pointer { .. }) if self.module.types.optional_inner(receiver.ty).is_some() => {
                    Some(self.module.types.register_optional(mapped_payload_ty))
                }
                Some(HirType::Enum { name, .. }) if name == "Option" => {
                    Some(self.module.types.register(HirType::Enum {
                        name: "Option".to_string(),
                        variants: vec![
                            ("Some".to_string(), Some(vec![mapped_payload_ty])),
                            ("None".to_string(), None),
                        ],
                        generic_params: vec!["T".to_string()],
                        is_generic_template: false,
                        type_bindings: std::collections::HashMap::from([("T".to_string(), mapped_payload_ty)]),
                    }))
                }
                Some(HirType::Enum { name, .. }) if name == "Result" => {
                    let err_ty = self
                        .enum_variant_payload_type_for_builtin_method(receiver.ty, "Err")
                        .unwrap_or(TypeId::ANY);
                    Some(self.module.types.register(HirType::Enum {
                        name: "Result".to_string(),
                        variants: vec![
                            ("Ok".to_string(), Some(vec![mapped_payload_ty])),
                            ("Err".to_string(), Some(vec![err_ty])),
                        ],
                        generic_params: vec!["T".to_string(), "E".to_string()],
                        is_generic_template: false,
                        type_bindings: std::collections::HashMap::from([
                            ("T".to_string(), mapped_payload_ty),
                            ("E".to_string(), err_ty),
                        ]),
                    }))
                }
                _ => None,
            };
            if let Some(ty) = mapped_result_ty {
                return Ok(Some(HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(receiver.clone()),
                        method: method.to_string(),
                        args: hir_args,
                        dispatch: DispatchMode::Static,
                        generic_args: Vec::new(),
                    },
                    ty,
                }));
            }
        }

        let is_string = matches!(self.module.types.get(receiver.ty), Some(HirType::String));
        let is_array = matches!(self.module.types.get(receiver.ty), Some(HirType::Array { .. }));

        if let Some(ty) = self.builtin_numeric_method_result_type(receiver.ty, method) {
            return Ok(Some(HirExpr {
                kind: HirExprKind::MethodCall {
                    receiver: Box::new(receiver.clone()),
                    method: method.to_string(),
                    args: hir_args,
                    dispatch: DispatchMode::Static,
                    generic_args: Vec::new(),
                },
                ty,
            }));
        }

        // A tuple `.len()` is its arity (rt_tuple_len, raw i64). Left untyped it
        // landed in an `any` slot undecoded and read as nil / a wrong count.
        // Bug: seed_jit_len_bound_proof_accepts_non_array_receiver_2026-11-27
        if method == "len"
            && hir_args.is_empty()
            && matches!(
                self.module.types.get(receiver.ty),
                Some(HirType::Tuple(_) | HirType::LabeledTuple(_))
            )
        {
            return Ok(Some(HirExpr {
                kind: HirExprKind::MethodCall {
                    receiver: Box::new(receiver.clone()),
                    method: method.to_string(),
                    args: hir_args,
                    dispatch: DispatchMode::Static,
                    generic_args: Vec::new(),
                },
                ty: TypeId::I64,
            }));
        }

        // String methods
        if is_string {
            let result_ty = match method {
                // "length" is a documented synonym of "len" (see codegen's
                // "len" | "length" => "rt_len" tables in
                // codegen/instr/{methods,calls,closures_structs}.rs and the
                // interpreter's method_dispatch.rs / string.rs). This table
                // is the ONLY place that recognizes "len" but forgot
                // "length" — so `.length()` fell through to generic dynamic
                // dispatch typed TypeId::ANY, which skips the int-boxing
                // step at the print()/call-arg lowering site (see
                // lowering_expr_builtin.rs `needs_int_boxing`), yielding a
                // raw untagged i64 fed straight into rt_println_value —
                // silently misdecoded as 0.0 (bug
                // jit_string_length_var_control_flow_wrong_value_2026-07-17.md).
                "len" | "length" => Some(TypeId::I64),
                // `s.is_empty()` (interpreter_method/string.rs "is_empty")
                // returns a raw i64 0/1 from `rt_is_empty`/equivalent — same
                // "raw i64 needs BoxInt/BoxBool before generic print/use" gap
                // class as `"length"` above. This table had `is_empty` for
                // arrays/dicts (below) but NOT for strings, so `s.is_empty()`
                // fell through to generic dynamic dispatch typed TypeId::ANY,
                // which skipped the bool-boxing step at the print()/call-arg
                // lowering site — printing the raw untagged int (`0`) instead
                // of `false`, and misdecoding the truthy case as `nil`
                // (bug jit_bool_result_type_gap_2026-07-29, lane BOOLRESULT).
                // The `is_*` character-class predicates return bool too, and
                // omitting them reproduced this bug exactly: `"123".is_digit()`
                // printed `nil` (truthy misdecoded) and `"12a".is_digit()`
                // printed `0` instead of `false`, even though the runtime
                // function was correctly wired at all seven other sites. A
                // dispatch entry alone is not enough for a bool-returning
                // method -- the result type must be declared here or the
                // bool-boxing step is skipped.
                "starts_with" | "ends_with" | "contains" | "is_empty" | "is_digit" | "is_numeric" | "is_alpha"
                | "is_alphabetic" | "is_alphanumeric" | "is_alnum" | "is_whitespace" => Some(TypeId::BOOL),
                "concat" | "slice" | "substring" | "replace" | "trim" | "trim_start" | "trim_end" | "lower"
                | "to_lower" | "upper" | "to_upper" => Some(TypeId::STRING),
                // `sep.join(parts)` (receiver-string form) returns a String.
                // Without this entry it fell through to the by-name
                // `.join` suffix search in `lookup_method_return_type_inner`
                // and was typed as an unrelated user method such as
                // `Thread.join() -> i64?`, so `"/" + "/".join(xs)` failed
                // lowering and dropped the whole module to the interpreter.
                // doc/08_tracking/bug/seed_receiver_text_join_resolves_to_thread_join_optional_2026-09-13.md
                "join" => Some(TypeId::STRING),
                // `appended`/`prepended` (= `concat` with swapped operand
                // order) return a fresh String — same shape as the
                // `concat`/`slice` entry just above. See the MIR expansion
                // in lowering_expr_method.rs (lane BATCH3). NOTE: `substr`/
                // `take` were deliberately NOT added here at first — `rt_slice`'s
                // string branch is byte-indexed while the interpreter is
                // char-indexed, a silent JIT-vs-interpreter divergence on
                // multi-byte UTF-8 receivers, so those two were reclassified
                // NEEDS-RUNTIME (need a char-aware slice symbol) rather than
                // CLEAN-LOWERING. `substr` now HAS that char-aware symbol
                // (`rt_string_substr`/`rt_string_substr_from`) and is listed
                // below; `take` is still open because it is also an array
                // method and needs receiver dispatch.
                "appended" | "prepended" => Some(TypeId::STRING),
                // Newly wired text methods (see calls.rs and
                // runtime/src/value/collections.rs). `char_count` returns a raw
                // i64 and the rest return a fresh String; both classes need
                // their result type declared here or the boxing step at the
                // print()/call-arg lowering site is skipped, exactly as it was
                // for `length` and the `is_*` predicates above.
                // `byte_len` maps to the same raw-i64 `rt_string_len` as `len`; with
                // no declared type its JIT result was printed/compared as a
                // tagged word (jit_text_byte_len_untagged_int_boxing_2026-11-06).
                "char_count" | "byte_len" => Some(TypeId::I64),
                // A raw machine address. Untyped, `s.ptr() as i64` unboxed it
                // like a tagged number and gave an eighth of the address.
                "ptr" if hir_args.is_empty() => Some(TypeId::I64),
                "capitalize" | "swapcase" | "title" | "titlecase" | "chomp" | "trim_start_matches"
                | "trim_end_matches" | "removeprefix" | "remove_prefix" | "removesuffix" | "remove_suffix"
                | "squeeze" | "replace_first" | "push_str" | "pad_left" | "pad_start" | "pad_right" | "pad_end"
                | "center" | "zfill" | "substr" | "reverse" | "rev" | "reversed" | "sorted" | "take" | "taken" | "drop"
                | "dropped" | "skip" => Some(TypeId::STRING),
                // `partition`/`rpartition` return [before, separator, after].
                "partition" | "rpartition" => Some(self.module.types.register(HirType::Array {
                    element: TypeId::STRING,
                    size: None,
                })),
                // `find_all`/`find_indices` return an array of BYTE offsets,
                // the same shape as `.bytes()`.
                "find_all" | "find_indices" => Some(self.module.types.register(HirType::Array {
                    element: TypeId::I64,
                    size: None,
                })),
                "split" => Some(self.module.types.register(HirType::Array {
                    element: TypeId::STRING,
                    size: None,
                })),
                // One `chars()` element is a one-codepoint String in both the
                // interpreter and `rt_string_chars`.  Keep that element type
                // precise so indexing the result remains a String receiver;
                // otherwise a following text builtin (for example
                // `s.chars()[0].char_code_at(0)`) is lowered from ANY and can
                // be stolen by an unrelated custom method owner.
                "chars" => Some(self.module.types.register(HirType::Array {
                    element: TypeId::STRING,
                    size: None,
                })),
                // `.lines()` / `.split_lines()` had NO codegen mapping at all
                // until `rt_string_lines` was added alongside the sibling
                // `rt_string_bytes`/`rt_string_chars` unary string->array
                // runtime helpers, so every compiled call failed at runtime
                // with `Function 'str.lines' not found` and the nil result made
                // `.len()` report `-1`. That `-1` is the ordinary "len of a nil
                // receiver" answer, NOT the `Dict.len()` native sentinel.
                "lines" | "split_lines" => Some(self.module.types.register(HirType::Array {
                    element: TypeId::STRING,
                    size: None,
                })),
                // find/rfind return -1 if not found, position if found (raw i64 from rt_string_find)
                "find" | "index_of" | "find_str" | "rfind" | "last_index_of" => Some(TypeId::I64),
                // `s.count(needle)` (interpreter_method/string.rs "count") is
                // `s.matches(&needle).count()`, a raw i64 — same "raw i64
                // needs BoxInt before generic print/use" gap class as
                // `index_of` above.
                "count" => Some(TypeId::I64),
                // `.bytes()` returns UTF-8 bytes as an array of ints (see
                // interpreter_method/string.rs `"bytes" => Vec<Value::Int>`,
                // and the native runtime's `rt_string_bytes`, which pushes
                // `RuntimeValue::from_int(b as i64)` per byte). This table
                // forgetting `"bytes"` is the SAME class of gap as the
                // `"length"` alias above: `.bytes()` fell through to generic
                // dynamic dispatch typed `TypeId::ANY`, so `byte_arr[idx]`
                // never got the `UnboxInt` MIR instruction that's gated on a
                // known int element type
                // (mir/lower/lowering_expr_struct.rs `needs_int_unbox`),
                // leaving each element as a raw tagged `RuntimeValue`
                // (`(v << 3) | TAG_INT`) that downstream relational ops
                // (`<`, `<=`, `>`, `>=`) and arithmetic (`+`, `-`) compiled as
                // raw native ops assuming an already-unboxed i64 — corrupting
                // results (bug
                // seed_interp_bytes_u8_relational_boxtag_shift_2026-07-17.md;
                // marker: seed_bytes_u8_boxtag_2026-07-17).
                "bytes" | "to_bytes" => Some(self.module.types.register(HirType::Array {
                    element: TypeId::I64,
                    size: None,
                })),
                // `parse_int` and its `to_int`/`to_i64` aliases all lower to the
                // runtime's `rt_string_to_int`, which returns a RAW (untagged)
                // i64 — see the identical
                // `"to_int" | "to_i64" | "parse_int" => "rt_string_to_int"`
                // arms in codegen/instr/calls.rs, codegen/instr/closures_structs.rs,
                // codegen/llvm/emitter.rs and codegen/llvm/functions{,/calls}.rs.
                // This table forgetting them is the SAME class of gap as the
                // `"length"` and `"bytes"` entries above: the call fell through
                // to generic dynamic dispatch typed `TypeId::ANY`, so MIR
                // emitted no int-boxing and the raw i64 was handed to
                // `rt_println_value`, which then decoded it BY BIT PATTERN
                // rather than by value. The parse itself was always correct —
                // only the decode was wrong, which is why the symptom looked
                // like a float: `"42"` printed as the f64 denormal of bit
                // pattern 42 (`0.000…0002`) and `"-7"` printed as
                // `<invalid-heap:0xfffffffffffffff9>` (raw -7 read as a
                // pointer), while `"0"` happened to be right because bit
                // pattern 0 decodes to 0.
                //
                // SPLIT (2026-08-17): `to_int`/`to_i64` are TOTAL — specified to
                // yield `0` on failure — so `TypeId::I64` is right for them and
                // they keep the bare-i64 `rt_string_to_int`. The `parse_*`
                // family is NOT total: it returns `Option`. Typing it `I64`
                // here erased that Option at the type level, which is why
                // `"42".parse_int()` evaluated to the plain integer `42` and
                // `.is_some()` on it died with `Function 'i64.is_some' not
                // found`. It now takes `TypeId::ANY` and the tagged
                // `rt_string_parse_int` (NIL on failure), exactly mirroring the
                // `parse_f64`/`parse_float` family below, which was already
                // ANY-typed and already behaved correctly — that working twin
                // is the template this follows rather than a new invention.
                // See doc/08_tracking/bug/parse_family_strips_option_jit_native_2026-08-02.md
                // `to_i8`/`to_i16`/`to_i32` are the SAME string-parse family as
                // `to_int`/`to_i64` (interpreter_method/string.rs matches
                // `"to_int" | "to_i64" | "to_i32" | "to_i16" | "to_i8"` in one
                // arm, and codegen routes the STRING receiver to
                // `rt_string_to_int` for every width). Omitting them here is
                // the identical gap class as the `parse_int` comment above:
                // the call fell through to generic dynamic dispatch typed
                // `TypeId::ANY`, so MIR print-lowering emitted no BoxInt and
                // the raw narrowed word reached `rt_println_value`, which
                // decoded it by bit pattern — `"42".to_i32()` printed the f64
                // denormal of bit pattern 42, `print("5".to_i32())` printed
                // `<value:0x5>`, while `+ 1` arithmetic was correct because
                // the raw value was right; only the tag was missing. The
                // interpreter half is fixed (8d100a8aa81); this is the JIT
                // half. Bug row:
                // jit_to_i32_returns_zero_and_leaks_mistagged_value_2026-08-26.md
                "to_i64" => Some(TypeId::I64),
                // text `to_int` is Option-returning (owner decision 2026-12-04):
                // typed `i64?` and renamed to `parse_int` below so every lane
                // (JIT/native/print rendering) reuses the parse_int path.
                "to_int" => Some(self.module.types.register_optional(TypeId::I64)),
                "to_i8" => Some(TypeId::I8),
                "to_i16" => Some(TypeId::I16),
                "to_i32" => Some(TypeId::I32),
                "to_f32" => Some(TypeId::F32),
                "to_float" | "to_f64" => Some(TypeId::F64),
                // `parse_*` is `i64?` (pure Simple), not ANY: the runtime
                // already returns a tagged int or NIL, and typing it as the
                // flat optional lets interpolation render `Option::Some(v)` /
                // `Option::None` like the interpreter. Bug:
                // parse_family_strips_option_jit_native_2026-08-02.md
                // `register_optional` (NOT raw `register`) is required: only
                // source-Optional ids land in `optional_type_ids`, and
                // `TypeRegistry::optional_inner` returns None for a bare
                // anonymous Pointer -- which made the match-binder's
                // `subject_is_optional` gate (stmt_lowering.rs) fall through
                // to bare `rt_enum_payload`, binding the nil sentinel on a
                // `case Some(n):` over a parse result (measured: 87 bound as
                // nil/3 on both lanes, corrupting e.g. the pure_sql reopen
                // validators). See
                // doc/08_tracking/bug/pure_sql_reopen_checkpointed_file_stack_overflow_2026-08-25.md
                "parse_int" | "parse_i32" | "parse_i64" => Some(self.module.types.register_optional(TypeId::I64)),
                // Float twin of the `parse_*` int arm directly above: the alias
                // tables route the whole family to `rt_string_to_float`, which
                // already returns the tagged-nullable ABI (a heap-boxed float
                // on success, `NIL` on failure) -- exactly what a flat `f64?`
                // slot holds. Typing it `ANY` (the fall-through dynamic table)
                // made BOTH lanes render a bare `1.5` / `nil` under
                // interpolation, diverging from the interpreter oracle's
                // `Option::Some(1.5)` / `Option::None` and from the int
                // family. Same `register_optional` requirement as the int arm.
                "parse_float" | "parse_f64" | "parse_f64_safe" => Some(self.module.types.register_optional(TypeId::F64)),
                _ => None,
            };

            if let Some(ty) = result_ty {
                return Ok(Some(HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(receiver.clone()),
                        method: if method == "to_int" { "parse_int".to_string() } else { method.to_string() },
                        args: hir_args,
                        dispatch: DispatchMode::Static,
                        generic_args: Vec::new(),
                    },
                    ty,
                }));
            }
        }

        // Array methods
        if is_array {
            let result_ty = match method {
                // "length" synonym — see the string-methods comment above.
                "len" | "length" => Some(TypeId::I64),
                // A raw machine address, see `ptr` in the string table.
                "ptr" | "data_ptr" if hir_args.is_empty() => Some(TypeId::I64),
                "push" => Some(receiver.ty), // Returns the new array (same type)
                // Commit the checked floating and flattened optional inputs
                // lowered above. Falling through to generic dispatch would
                // lower the AST arguments again and hand the original
                // erased/Option-wrapped value to the store.
                "set"
                    if matches!(element_ty, Some(TypeId::F32 | TypeId::F64))
                        || element_ty.is_some_and(|slot| self.flat_optional_array_inner(slot).is_some()) =>
                {
                    Some(TypeId::BOOL)
                }
                "append" | "extend"
                    if matches!(element_ty, Some(TypeId::F32 | TypeId::F64))
                        || element_ty.is_some_and(|slot| self.flat_optional_array_inner(slot).is_some()) =>
                {
                    Some(receiver.ty)
                }
                "clear" => Some(TypeId::VOID),
                // `[T].reserve(additional)` is the std `Reserve` trait's
                // capacity hint: unit return, never touches `len`. Without
                // this entry the call fell through to generic dynamic
                // dispatch typed ANY and codegen emitted a cross-module
                // fallback call to "Array.reserve", which no runtime defines
                // -- every seed-run spec touching `.reserve(...)` died with
                // "Function 'Array.reserve' not found" (dispatch gap, see
                // doc/08_tracking/bug/compiler_seed_missing_array_reserve_2026-11-12.md).
                "reserve" => Some(TypeId::VOID),
                // `pop` and `remove(index)` both yield the ELEMENT, so both take
                // the element type. `remove` was MISSING from this table, which
                // is the same gap class documented for `index_of` and `sum`
                // below: the call fell through to generic dynamic dispatch typed
                // `TypeId::ANY`, so no unboxing was emitted on the result and the
                // still-TAGGED element reached the caller. Measured on
                // `self.items.remove(0)` over `[7, 8, 9]` typed `[i64]`: `56`,
                // i.e. 7 << 3 — the element's value multiplied by 8, the
                // signature of a tag that was never stripped. `pop` was correct
                // purely because it is listed here.
                // doc/08_tracking/bug/array_remove_returns_mutated_array_not_removed_element_2026-07-20.md
                "pop" | "remove" => {
                    if let Some(HirType::Array { element, .. }) = self.module.types.get(receiver.ty) {
                        Some(*element)
                    } else {
                        Some(TypeId::ANY)
                    }
                }
                // `any`/`all` return the runtime's RAW 0/1 (rt_array_any /
                // rt_array_all, both lanes), so they must be typed BOOL like
                // `contains`; untyped, the raw word reached `print` as a
                // RuntimeValue (`all` printed `0`, `any` printed `nil`).
                "contains" | "is_empty" | "any" | "all" => Some(TypeId::BOOL),
                // `[T].index_of(v)` returns a raw i64 position (-1 when absent),
                // exactly like the string table's `index_of` above. This table
                // omitting it is the SAME class of gap as `"length"`/`"bytes"`:
                // the call fell through to generic dynamic dispatch typed
                // TypeId::ANY, so MIR emitted NO `BoxInt` on the result — the
                // raw i64 was then handed to `to_string`/`print` as if it were
                // an already-tagged RuntimeValue and misdecoded by its bit
                // pattern (0 -> "0", 1 -> "nil", 2 -> "0.0", -1 ->
                // "<value:0xffffffffffffffff>"). Typing it I64 restores the
                // BoxInt and preserves the converted needle from float_lookup_needle.
                "index_of" | "last_index_of" => Some(TypeId::I64),
                // `arr.sum()` (interpreter_method/collections.rs "sum")
                // accumulates signed and unsigned ints into an Int — same
                // "raw i64 needs BoxInt" gap class as `index_of` above. The
                // MIR lowering (lowering_expr_method.rs, task:
                // jit_method_dispatch_audit_2026-07-29) unboxes
                // `rt_array_sum`'s tag-boxed result to match this type.
                // `[f64]`/`[f32]`: `rt_array_sum` returns a boxed FLOAT, so the
                // result is F64 (an I64 type read the box handle as an int).
                // doc/08_tracking/bug/compiled_float_array_sum_reads_boxed_float_as_int_2026-11-24.md
                "sum" => match self.module.types.get(receiver.ty) {
                    Some(HirType::Array { element, .. }) if matches!(*element, TypeId::F32 | TypeId::F64) => {
                        Some(TypeId::F64)
                    }
                    _ => Some(TypeId::I64),
                },
                "join" => Some(TypeId::STRING),
                "slice" | "filter" => Some(receiver.ty),
                // `concat` returns a new dynamic-length array of the same
                // element type (strip any fixed size since the length grows).
                // Without this entry the result was untyped, so a chained
                // `x.concat(x).concat(x)` or `val p = x.concat(x); p.concat(x)`
                // lost its array type and MIR sent the second `concat` to the
                // text function, returning nil (len -1).
                // Bug: seed_jit_second_concat_on_a_list_gives_no_list_2026-12-25.
                "concat" if hir_args.len() == 1 => match self.module.types.get(receiver.ty) {
                    Some(HirType::Array { size: None, .. }) => Some(receiver.ty),
                    Some(HirType::Array { element, size: Some(_) }) => {
                        let element = *element;
                        Some(self.module.types.register(HirType::Array { element, size: None }))
                    }
                    _ => None,
                },
                "map" => hir_args.first().map(|callback| {
                    let element = match self.module.types.get(callback.ty) {
                        Some(HirType::Function { ret, .. }) => *ret,
                        _ => TypeId::ANY,
                    };
                    self.module.types.register(HirType::Array { element, size: None })
                }),
                // `arr.take(n)` / `arr.skip(n)` / `arr.drop(n)` all return a
                // NEW array of the same element type, clamped to [0, len] —
                // same shape as `slice`/`filter`/`map` above. `arr.insert(i,
                // v)` also always returns a new array (or an unchanged copy
                // when `i` is out of range) — see the MIR expansion in
                // lowering_expr_method.rs.
                "take" | "skip" | "drop" | "insert" => Some(receiver.ty),
                // `[T].enumerate()` yields `[(i64, T)]`: `rt_array_enumerate`
                // pushes a `rt_tuple_new(2)` of `(index, element)` per slot,
                // the same entry shape `Dict` iteration uses. Typing it `ANY`
                // left `for (i, v) in arr.enumerate()` bindings untyped, so a
                // struct `v` aliased the array element on the JIT.
                "enumerate" => match self.module.types.get(receiver.ty) {
                    Some(HirType::Array { element, .. }) => {
                        let element = *element;
                        let pair = self.module.types.register(HirType::Tuple(vec![TypeId::I64, element]));
                        Some(self.module.types.register(HirType::Array {
                            element: pair,
                            size: None,
                        }))
                    }
                    _ => Some(TypeId::ANY),
                },
                // `[T].at(i)` is the bounds-checked accessor and is the ONE
                // array method here whose result is genuinely optional, so it
                // types as `T?` (`HirType::Pointer`) rather than bare `T`.
                //
                // This is load-bearing, not cosmetic. `case Some(v)` desugars to
                // a `rt_enum_payload` builtin call whose HIR type decides
                // whether MIR emits `UnboxInt` (lowering_expr_builtin.rs: the
                // `needs_int_unbox` gate fires only for a concrete scalar
                // TypeId). The payload recovery in
                // `get_enum_variant_field_types_with_hint` only reaches `T`
                // when the subject is `HirType::Pointer { inner }`. With `at`
                // missing from this table the subject was `TypeId::ANY`, the
                // binding type was `ANY`, no `UnboxInt` was emitted, and the
                // bound value stayed tag-boxed — `xs.at(0)` on `[10, ...]`
                // bound `v = 80` (10 << 3) instead of `10`.
                //
                // See doc/08_tracking/bug/array_at_returns_nil_for_every_index_2026-08-01.md.
                //
                // `get` joins `at` here (owner decision 2026-11-09,
                // array_get_contract_drift_crypto_2026-10-18): `a.get(i)` is `T?`
                // on every lane, `a[i]` the direct form. Typing `get` as bare
                // `T` is what let the JIT bind the raw element against `Some(v)`.
                "at" | "get" => {
                    let element_ty = match self.module.types.get(receiver.ty) {
                        Some(HirType::Array { element, .. }) => Some(*element),
                        _ => None,
                    };
                    match element_ty {
                        Some(elem) => Some(self.module.types.register_optional(elem)),
                        None => Some(TypeId::ANY),
                    }
                }
                "first" | "last" | "max" | "min" => {
                    // Returns element type (or Option<element>)
                    if let Some(HirType::Array { element, .. }) = self.module.types.get(receiver.ty) {
                        Some(*element)
                    } else {
                        Some(TypeId::ANY)
                    }
                }
                // JIT method-dispatch audit batch 2 (jit_method_dispatch_audit_2026-07-29,
                // lane DISPATCH2). `copy`/`clone`/`unique`/`sorted`/`reversed`
                // all return a NEW array of the same element type as the
                // receiver — same shape as `take`/`skip`/`drop`/`insert`
                // above (see the MIR expansion in lowering_expr_method.rs).
                // `sort` also returns a NEW sorted array (interpreter_method
                // collections.rs). Untyped, a chained `xs.sort().join(",")` fell
                // to the by-name `.join` suffix search and was typed as an
                // unrelated user method returning `text?`.
                "copy" | "clone" | "unique" | "sorted" | "sort" | "reverse" | "rev" | "reversed" => Some(receiver.ty),
                // `sort_desc` (lane BATCH3) is the interpreter's non-mutating
                // "return a NEW descending-sorted array" sibling — same
                // shape as `sorted`/`reversed` just above. The MIR lowering
                // (lowering_expr_method.rs) composes `rt_array_sorted` +
                // `rt_array_reversed` rather than calling
                // `rt_array_sort_desc` directly, because that runtime symbol
                // mutates its argument in place (see the comment there).
                "sort_desc" => Some(receiver.ty),
                // `zip(other)` (lane BATCH3) returns an array of
                // `(a, b)` tuples — no single statically-resolvable element
                // type (the two arrays may have different element types),
                // so this falls back to ANY like the `flatten`/dict
                // `"items" | "entries"` entries below.
                "zip" => Some(TypeId::ANY),
                // `flatten` (one level of Array<Array<T>> -> Array<T>) has no
                // statically-resolvable element type in general (nested
                // arrays are frequently ANY-typed) — same ANY fallback the
                // dict `"items" | "entries"` entry below uses.
                "flatten" => Some(TypeId::ANY),
                // `all_truthy`/`any_truthy` (interpreter_method/collections.rs)
                // check truthiness with no predicate lambda and return a raw
                // i64 0/1 from `rt_array_all_truthy`/`rt_array_any_truthy` —
                // same "raw i64 needs generic boxing at print/use" gap class
                // as `index_of` above, typed BOOL instead of I64.
                "all_truthy" | "any_truthy" => Some(TypeId::BOOL),
                // `count_of(needle)` (interpreter_method/collections.rs)
                // counts elements equal to `needle`, a raw i64 from
                // `rt_array_count` — same raw-i64 gap class as `index_of`.
                "count_of" => Some(TypeId::I64),
                _ => None,
            };

            if let Some(ty) = result_ty {
                return Ok(Some(HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(receiver.clone()),
                        method: method.to_string(),
                        args: hir_args,
                        dispatch: DispatchMode::Static,
                        generic_args: Vec::new(),
                    },
                    ty,
                }));
            }
        }

        // Dict<K, V> methods — thread the key/value types through element
        // reads so field access on the retrieved value resolves against the
        // real struct layout instead of the global most-fields-wins ANY
        // resolver (task #104). Copy out K/V (TypeId is Copy) so the
        // immutable borrow is released before any `register` call below.
        let dict_kv: Option<(TypeId, TypeId)> = match self.module.types.get(receiver.ty) {
            Some(HirType::Dict { key, value }) => Some((*key, *value)),
            _ => None,
        };

        // Any type (Dict, generic containers) methods
        // These are dynamically typed at runtime
        let is_any = matches!(receiver.ty, TypeId::ANY)
            || matches!(self.module.types.get(receiver.ty), Some(HirType::Any))
            || dict_kv.is_some();

        if is_any {
            let result_ty = match method {
                // Dict/Map operations. For a typed Dict<K,V>, `remove` returns
                // the bare value V (the erased builtin dict returns the bare
                // stored word); `get` is `V?` (arm below). `keys`/`values`
                // return typed arrays.
                // `get_or` returns the bare value V (or the caller-supplied
                // default, itself V-typed) — same shape as `remove`.
                // Without this arm the whole `.get_or(...)` expr fell through
                // to the untyped-ANY default below while the MIR lowering
                // (lowering_expr_method.rs, task: dict_get_or_jit_not_found)
                // produces an UNBOXED V-typed result, so `val r =
                // d.get_or(...)` treated the raw native int as a tagged
                // RuntimeValue and misdecoded it (nil / <invalid-heap> /
                // garbage float) under the JIT — the exact ANY/unboxed-V
                // mismatch class documented just above for `index_of`.
                // `get` on a typed Dict<K, V> is `V?` (policy: Dict.get
                // returns Option); MIR builds it (lower_dict_get_option). A
                // `u64` value stays bare V: `u64? ?? d` is not decoded on the
                // JIT yet (optional_boxint_scalar_inner excludes u64), so
                // retyping it would regress `d.get(k) ?? 0` arithmetic.
                "get" if dict_kv.is_some_and(|(_, v)| v != TypeId::U64) && hir_args.len() == 1 => {
                    let v = dict_kv.map(|(_, v)| v).unwrap();
                    Some(if self.is_optional_source_type(v) {
                        v
                    } else {
                        self.module.types.register_optional(v)
                    })
                }
                "get" | "remove" | "get_or" => Some(dict_kv.map(|(_, v)| v).unwrap_or(TypeId::ANY)),
                "insert" | "set" | "put" | "clear" => Some(TypeId::VOID),
                // `has_key` is the same raw-bool rt_contains route (MIR
                // lowering_expr_method.rs matches all four). Left ANY, an `and`
                // operand was re-decoded through rt_value_truthy as a tagged word
                // and the raw 1 read as false.
                "contains_key" | "has_key" | "has" | "contains" => Some(TypeId::BOOL),
                // Same raw-result class on an untyped receiver: `any`/`all`
                // return a raw 0/1 and `index_of` (rt_index_of, array or text)
                // a raw i64 position, so they need the BOOL / BoxInt
                // conversion. Left ANY, `<value:0x1>` / nil reached `print`.
                // `any`/`all` only in the builtin shape (one callable
                // predicate: a lambda, a named function or a closure value):
                // a user class method named `any()` / `all(3)` reached through
                // an untyped receiver keeps its own (dynamic) result.
                "any" | "all" if hir_args.len() == 1 && self.is_callable_arg(&hir_args[0]) => Some(TypeId::BOOL),
                "index_of" => Some(TypeId::I64),
                // Text searches on an untyped receiver, same raw-result class.
                // `starts_with`/`ends_with`/`rfind` exist only on text and the
                // erased codegen path (codegen/instr/calls.rs) calls
                // `rt_string_*`, which return a raw bool / raw i64. `find` is
                // `rt_find`: a raw i64 position, EXCEPT for an array receiver
                // with a closure argument (then the tagged element), so it is
                // typed I64 only for a non-callable argument. Left ANY, an
                // untyped `x.starts_with(p)` printed `nil` / `0`, `if` took the
                // wrong branch and `x.rfind(p)` printed `<value:0x4>` under the
                // JIT. Bug row: interp_option_unwrapped_text_starts_with_nil_2026_10_19.
                "starts_with" | "ends_with" => Some(TypeId::BOOL),
                "rfind" | "last_index_of" => Some(TypeId::I64),
                "find" if hir_args.len() == 1 && !self.is_callable_arg(&hir_args[0]) => Some(TypeId::I64),
                // `byte_len`/`char_count` exist only on text and return a raw
                // i64 (`rt_string_len` / `rt_string_char_count`). #7174 added
                // them to the STRING-receiver table above but not here, so on
                // an erased receiver `val n = value.byte_len()` stayed ANY and
                // the raw word was misdecoded (20 -> `<value:0x14>`, 1 -> nil,
                // `a - b` -> a float), making `while start <= a - b` never
                // terminate. Bug row:
                // seed_untyped_byte_len_binding_raw_i64_misdecoded_2026_11_09.
                "byte_len" | "char_count" if hir_args.is_empty() => Some(TypeId::I64),
                // "length" synonym — see the string-methods comment above.
                "len" | "length" | "size" => Some(TypeId::I64),
                // Erased-receiver `.sum()` calls `rt_array_sum`, which returns
                // a tagged RuntimeValue (Int or Float depending on elements).
                // Bug: seed_jit_f64_list_sum_without_annotation_not_found_2026-12-25.
                "sum" if hir_args.is_empty() => Some(TypeId::ANY),
                "keys" => Some(match dict_kv {
                    Some((k, _)) => self.module.types.register(HirType::Array { element: k, size: None }),
                    None => TypeId::ANY,
                }),
                "values" => Some(match dict_kv {
                    Some((_, v)) => self.module.types.register(HirType::Array { element: v, size: None }),
                    None => TypeId::ANY,
                }),
                "items" | "entries" => Some(TypeId::ANY), // Returns iterator/list of pairs
                "is_empty" => Some(TypeId::BOOL),
                // Optional operations (for Option/Result types stored as Any)
                "is_some" | "is_none" | "is_ok" | "is_err" => Some(TypeId::BOOL),
                "unwrap" | "unwrap_or" | "unwrap_or_else" | "expect" => Some(TypeId::ANY),
                "map" | "and_then" | "or_else" => Some(TypeId::ANY),
                // Type conversion
                "to_string" | "to_text" => Some(TypeId::STRING),
                "to_i64" => Some(TypeId::I64),
                // Erased `to_int`: text parses to `Some(n)`/`None`, numbers
                // convert to an int (tagged), exactly like the interpreter.
                // Renamed below so every backend routes it to
                // `rt_any_to_int_opt` and types the result ANY (tagged).
                "to_int" => Some(TypeId::ANY),
                // The narrower integer casts produce the same RAW native result
                // as `to_i64` (codegen rt_any_to_int + narrow). Leaving them ANY
                // made consumers disagree: a `[u8]` push took the word raw while
                // `as i64` decoded it as tagged (`x.to_u8()` -> 64 / 8 for 104).
                "to_i8" => Some(TypeId::I8),
                "to_i16" => Some(TypeId::I16),
                "to_i32" => Some(TypeId::I32),
                "to_u8" => Some(TypeId::U8),
                "to_u16" => Some(TypeId::U16),
                "to_u32" => Some(TypeId::U32),
                "to_u64" => Some(TypeId::U64),
                "to_f32" => Some(TypeId::F32),
                "to_float" | "to_f64" => Some(TypeId::F64),
                "parse_f64" | "parse_float" | "parse_f64_safe" => Some(TypeId::ANY),
                "to_bool" => Some(TypeId::BOOL),
                _ => None,
            };
            // A trait-typed receiver is ANY in HIR, and MIR lowers the call
            // as a vtable dispatch whose result has the trait method's
            // declared type. A trait method that merely shares a builtin
            // collection name (`me size() -> (i32, i32)` on `ScreenHost`)
            // must keep that type: typing it I64 here made
            // `val (w, h) = host.size()` destructure tagged RuntimeValues
            // as raw integers under the JIT (1280 read as 10240). A typed
            // Dict receiver is never a trait object.
            let result_ty = match result_ty {
                Some(builtin_ty) if dict_kv.is_none() => {
                    if self.is_unannotated_erased_receiver(&receiver, ctx) {
                        // An unannotated/Any receiver may hold a builtin
                        // collection, a trait implementer, or an unrelated
                        // class whose method returns another type. Keep ANY
                        // when the builtin itself is polymorphic (`get`,
                        // `remove`, ...) or when any trait/class owner
                        // disagrees on the return type, so MIR can box each
                        // branch into ANY instead of reinterpreting it as the
                        // trait's or builtin's return type. Declared trait
                        // receivers (`ScreenHost`, `RenderBackend`, `Trait?`)
                        // take the `else` arm unchanged.
                        let trait_ret = self.agreed_trait_method_return_type(method);
                        let effective = if builtin_ty == TypeId::ANY {
                            TypeId::ANY
                        } else if let Some(tr) = trait_ret {
                            if tr != builtin_ty || self.has_disagreeing_method_owner(method, tr) {
                                TypeId::ANY
                            } else {
                                tr
                            }
                        } else if self.has_disagreeing_method_owner(method, builtin_ty) {
                            TypeId::ANY
                        } else {
                            builtin_ty
                        };
                        Some(effective)
                    } else {
                        Some(self.agreed_trait_method_return_type(method).unwrap_or(builtin_ty))
                    }
                }
                other => other,
            };

            // `byte_len` / `char_count` exist only on text. When the unit's
            // only free function of that name is one this module neither
            // defines nor imports, and no type declares such a method, the
            // receiver can only be a text: say so, so the call lowers as the
            // typed `str.byte_len` builtin instead of a bare name that codegen
            // binds to that out-of-scope function. See
            // `Lowerer::flatten_free_fn_out_of_scope`.
            let text_only_receiver = matches!(method, "byte_len" | "char_count")
                && hir_args.is_empty()
                && dict_kv.is_none()
                && self.flatten_free_fn_out_of_scope(method)
                && !self
                    .method_return_types
                    .keys()
                    .any(|key| key.rsplit_once('.').is_some_and(|(_, leaf)| leaf == method));
            if text_only_receiver {
                let mut text_receiver = receiver.clone();
                text_receiver.ty = TypeId::STRING;
                return Ok(Some(HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(text_receiver),
                        method: method.to_string(),
                        args: hir_args,
                        dispatch: DispatchMode::Static,
                        generic_args: Vec::new(),
                    },
                    ty: TypeId::I64,
                }));
            }

            // Erased-receiver `to_int` (no user type declares a `to_int`
            // method): Option for text, int for numbers. See the table above.
            let erased_to_int = method == "to_int"
                && hir_args.is_empty()
                && dict_kv.is_none()
                && !self
                    .method_return_types
                    .keys()
                    .any(|key| key.rsplit_once('.').is_some_and(|(_, leaf)| leaf == "to_int"));
            if erased_to_int {
                return Ok(Some(HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(receiver.clone()),
                        method: "to_int_any_opt".to_string(),
                        args: hir_args,
                        dispatch: DispatchMode::Static,
                        generic_args: Vec::new(),
                    },
                    ty: TypeId::ANY,
                }));
            }

            if let Some(ty) = result_ty {
                return Ok(Some(HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(receiver.clone()),
                        method: method.to_string(),
                        args: hir_args,
                        dispatch: DispatchMode::Dynamic, // Dynamic dispatch for Any types
                        generic_args: Vec::new(),
                    },
                    ty,
                }));
            }
        }

        Ok(None)
    }

    // ============================================================================
    // Path expressions (Type.method)
    // ============================================================================

    /// Lower a path expression like Type.method
    ///
    /// Provides helpful error messages for common mistakes:
    /// - `ClassName.new()` should be `ClassName()` (Python-style constructor)
    /// - Other static methods are not yet supported in native compilation
    fn lower_path(&mut self, segments: &[String], ctx: &mut FunctionContext) -> LowerResult<HirExpr> {
        if segments.len() == 2 {
            // Same-named flattened type: name the declaration the current
            // owner sees (flatten_struct_owner.rs).
            let scoped_class_name = self.module.types.scoped_name(&segments[0]).to_string();
            let class_name = &scoped_class_name;
            let method_name = &segments[1];

            // Special case: ClassName.new() should be ClassName()
            if method_name == "new" {
                if self.lenient_types {
                    let qualified = format!("{}.{}", class_name, method_name);
                    self.record_lenient_global(&qualified, LenientGlobalKind::ConstructorAsGlobal);
                    return Ok(HirExpr {
                        kind: HirExprKind::Global(qualified),
                        ty: TypeId::ANY,
                    });
                }
                return Err(LowerError::UseConstructorNotNew {
                    class_name: class_name.clone(),
                });
            }

            if self.module.types.lookup(class_name).is_some() {
                if let Some(expr) = self.try_lower_static_member_value_with_sugar(class_name, method_name, ctx)? {
                    return Ok(expr);
                }
            }

            // Static method reference — produce Global("ClassName.method")
            {
                let qualified = format!("{}.{}", class_name, method_name);
                let ty = self.method_return_types.get(&qualified).copied().unwrap_or(TypeId::ANY);
                return Ok(HirExpr {
                    kind: HirExprKind::Global(qualified),
                    ty,
                });
            }
        }

        if self.lenient_types {
            let joined = segments.join(".");
            self.record_lenient_global(&joined, LenientGlobalKind::UnresolvedPath);
            return Ok(HirExpr {
                kind: HirExprKind::Global(joined),
                ty: TypeId::ANY,
            });
        }

        // Generic path expression not supported
        Err(LowerError::Unsupported(format!("Path expression {:?}", segments)))
    }
}

#[cfg(test)]
mod trait_alias_tests {
    use super::*;
    use crate::hir::HirTraitInfo;

    #[test]
    fn trait_alias_does_not_change_erased_receiver_return_inference() {
        let mut lowerer = Lowerer::new();
        let mut bool_trait = HirTraitInfo::new("B".to_string());
        bool_trait.add_method("poll".to_string(), Vec::new(), TypeId::BOOL);
        let mut int_trait = HirTraitInfo::new("Z".to_string());
        int_trait.add_method("poll".to_string(), Vec::new(), TypeId::I64);
        lowerer.module.trait_infos.insert("B".to_string(), bool_trait);
        lowerer.module.trait_infos.insert("Z".to_string(), int_trait.clone());
        lowerer
            .method_return_types
            .insert("BoolImpl.poll".to_string(), TypeId::BOOL);
        lowerer
            .method_return_types
            .insert("IntImpl.poll".to_string(), TypeId::I64);

        assert_eq!(
            lowerer.lookup_method_return_type_inner(TypeId::ANY, "poll"),
            TypeId::BOOL,
            "canonical B must win the deterministic disagreement fallback"
        );

        // `use module.{Z as A}` adds an authored-name lookup key for MIR.
        // That alias sorts before B, but it still denotes canonical Z and must
        // not perturb inference for another erased trait receiver.
        lowerer.module.trait_infos.insert("A".to_string(), int_trait);
        assert_eq!(
            lowerer.lookup_method_return_type_inner(TypeId::ANY, "poll"),
            TypeId::BOOL,
            "an alias lookup key must not participate as a second trait"
        );
    }

    #[test]
    fn canonical_trait_key_wins_same_name_alias_metadata_collision() {
        let mut lowerer = Lowerer::new();
        let mut canonical = HirTraitInfo::new("Backend".to_string());
        canonical.add_method("poll".to_string(), Vec::new(), TypeId::BOOL);
        let mut stale_alias = HirTraitInfo::new("Backend".to_string());
        stale_alias.add_method("poll".to_string(), Vec::new(), TypeId::I64);

        lowerer
            .module
            .trait_infos
            .insert("ABackend".to_string(), stale_alias.clone());
        lowerer.module.trait_infos.insert("BBackend".to_string(), stale_alias);
        lowerer.module.trait_infos.insert("Backend".to_string(), canonical);

        let infos = lowerer.canonical_trait_infos();
        assert_eq!(infos.len(), 1, "alias snapshots are lookup entries, not declarations");
        assert_eq!(
            infos[0].get_method("poll").map(|method| method.return_type),
            Some(TypeId::BOOL),
            "the map entry keyed by the canonical name is authoritative"
        );
        assert_eq!(
            lowerer.lookup_method_return_type_inner(TypeId::ANY, "poll"),
            TypeId::BOOL,
            "canonical trait consensus must work before any impl methods are registered"
        );

        lowerer
            .method_return_types
            .insert("BoolImpl.poll".to_string(), TypeId::BOOL);
        lowerer
            .method_return_types
            .insert("IntImpl.poll".to_string(), TypeId::I64);
        assert_eq!(
            lowerer.lookup_method_return_type_inner(TypeId::ANY, "poll"),
            TypeId::BOOL,
            "same-name alias snapshots must not make fallback inference nondeterministic"
        );
    }
}
