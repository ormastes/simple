//! Expression lowering dispatcher for MIR.
//!
//! This module dispatches HIR expression kinds to their dedicated lowering
//! sub-modules. Implementation details live in:
//!
//! - `lowering_expr_literal`   — Integer, Float, Bool, String, Nil, ContractResult
//! - `lowering_expr_ident`     — Local, Global
//! - `lowering_expr_ops`       — Binary, Unary, Cast
//! - `lowering_expr_call`      — Call (direct + indirect)
//! - `lowering_expr_builtin`   — BuiltinCall
//! - `lowering_expr_method`    — MethodCall
//! - `lowering_expr_async`     — Lambda, Yield, GeneratorCreate, FutureCreate, Await, ActorSpawn
//! - `lowering_expr_collection`— Tuple, Array, VecLiteral, Dict, ArrayRepeat
//! - `lowering_expr_struct`    — StructInit, FieldAccess, Index
//! - `lowering_expr_ptr`       — PointerNew, Ref, Deref, ContractOld, NeighborAccess
//! - `lowering_expr_control`   — If, LetIn

use super::lowering_core::{MirLowerError, MirLowerResult, MirLowerer};
use crate::hir::{HirExpr, HirExprKind, HirType, PointerKind, TypeId};
use crate::mir::instructions::VReg;

impl<'a> MirLowerer<'a> {
    /// Class identity for a struct `FieldGet`/`FieldSet`: the first NAMED
    /// type among `primary` (usually the recovered local/param type), the
    /// expression's own `receiver.ty`, and a structural recovery. A local
    /// slot typed ANY/unnamed must not mask a named `receiver.ty`: a `None`
    /// owner makes native layout skip the vtable header word and write field
    /// N over slot N-1 (stage3_selfhost_vtable_field_offset_relro_segv).
    pub(super) fn field_owner_name(&mut self, receiver: &HirExpr, primary: TypeId) -> Option<String> {
        let registry = self.type_registry?;
        for ty in [primary, receiver.ty] {
            if let Some(name) = registry.get_type_name(ty) {
                return Some(name.to_owned());
            }
        }
        let recovered = self.recover_receiver_type(receiver)?;
        registry.get_type_name(recovered).map(str::to_owned)
    }

    /// Recover a named type for a method-call receiver whose own
    /// `receiver.ty` does not resolve to a named class via
    /// `TypeRegistry::get_type_name`.
    ///
    /// Round-16 introduced the Local-idx case (receiver is a bare local
    /// whose MIR local-table entry carries the user's `: T` annotation).
    /// Round-17 widens this to structural receivers whose sub-expression
    /// type is already registered:
    ///
    /// - `HirExprKind::FieldAccess { receiver, field_index }` — look up
    ///   `field_index` on `HirType::Struct { fields }` (also handles the
    ///   tuple-projection case `pair.0`, since tuples lower to
    ///   `FieldAccess` with a numeric index over `HirType::Tuple`).
    /// - `HirExprKind::Index { receiver, .. }` — element type of the
    ///   base's `HirType::Array` / `HirType::Simd` / `HirType::Pointer`.
    ///
    /// Each variant recurses: the base of a field access may itself be a
    /// field access (`self.a.b.init()`) or an array index
    /// (`containers[i].widget.init()`). A `Pointer` layer is transparently
    /// dereferenced because Simple classes are frequently passed by
    /// pointer at the MIR boundary.
    ///
    /// Returns `None` when no structural hop leads to a registered type —
    /// callers fall back to the bare method name, matching pre-Round-17
    /// behaviour.
    pub(super) fn recover_receiver_type(&mut self, expr: &HirExpr) -> Option<TypeId> {
        match &expr.kind {
            HirExprKind::Local(idx) => {
                let lookup_idx = *idx;
                if let Some((_, ty)) = self.lambda_param_types.iter().rev().find(|(index, _)| *index == lookup_idx) {
                    return Some(*ty);
                }
                self.with_func(|func, _| {
                    let nparams = func.params.len();
                    // Local indices include params first, then locals.
                    if lookup_idx < nparams {
                        Some(func.params[lookup_idx].ty)
                    } else {
                        let li = lookup_idx - nparams;
                        func.locals.get(li).map(|l| l.ty)
                    }
                })
                .ok()
                .flatten()
            }
            HirExprKind::FieldAccess {
                receiver: base,
                field_index,
            } => {
                // Base's own ty is preferred; if unnamed, walk through
                // another structural hop.
                let base_ty = if self.type_registry.and_then(|r| r.get_type_name(base.ty)).is_some() {
                    Some(base.ty)
                } else {
                    self.recover_receiver_type(base)
                }?;
                let registry = self.type_registry?;
                // Follow a single pointer layer — classes are commonly
                // wrapped in `Pointer { inner, .. }` at the MIR boundary.
                let mut ty = registry.get(base_ty)?;
                if let HirType::Pointer { inner, .. } = ty {
                    ty = registry.get(*inner)?;
                }
                match ty {
                    HirType::Struct { fields, .. } => fields.get(*field_index).map(|(_, fty)| *fty),
                    HirType::Tuple(elems) => elems.get(*field_index).copied(),
                    _ => None,
                }
            }
            HirExprKind::Index { receiver: base, .. } => {
                let base_ty = if self.type_registry.and_then(|r| r.get_type_name(base.ty)).is_some() {
                    Some(base.ty)
                } else {
                    self.recover_receiver_type(base)
                }?;
                let registry = self.type_registry?;
                let mut ty = registry.get(base_ty)?;
                if let HirType::Pointer { inner, .. } = ty {
                    ty = registry.get(*inner)?;
                }
                match ty {
                    HirType::Array { element, .. } => Some(*element),
                    HirType::Simd { element, .. } => Some(*element),
                    HirType::Pointer { inner, .. } => Some(*inner),
                    _ => None,
                }
            }
            // G5: `StructFoo { x: 1 }.method()` — the StructInit payload
            // already carries the target TypeId.
            HirExprKind::StructInit { ty, .. } => Some(*ty),
            // G1: `global_var.method()` — the Global expr's ty was resolved
            // from the globals table during HIR lowering; return it directly.
            HirExprKind::Global(_) => Some(expr.ty),
            // G7: `(&x).method()` — the Ref expr has type Pointer { inner: T };
            // strip one Pointer layer to recover T as the dispatch receiver type.
            HirExprKind::Ref(_inner) => {
                let registry = self.type_registry?;
                match registry.get(expr.ty)? {
                    HirType::Pointer { inner, .. } => Some(*inner),
                    _ => None,
                }
            }
            // G2: `(-x).method()` — unary ops preserve the operand's type;
            // recurse into the operand so the caller can dispatch correctly.
            HirExprKind::Unary { operand, .. } => self.recover_receiver_type(operand),
            // G9: `(x as Foo).method()` — the cast target is the receiver
            // type the dispatcher should qualify against.
            HirExprKind::Cast { target, .. } => Some(*target),
            // G8: `(*ptr).method()` — the inner expression has some
            // `Pointer { inner: T }` type; strip one Pointer layer and
            // return `T`. If the inner's own `ty` is unnamed, recurse so
            // chains like `(*(*pp)).init()` still resolve. Mirrors the
            // pointer-strip pattern used by FieldAccess / Index.
            HirExprKind::Deref(inner) => {
                let inner_ty = if self.type_registry.and_then(|r| r.get_type_name(inner.ty)).is_some() {
                    Some(inner.ty)
                } else {
                    self.recover_receiver_type(inner)
                }
                .unwrap_or(inner.ty);
                let registry = self.type_registry?;
                match registry.get(inner_ty)? {
                    HirType::Pointer { inner, .. } => Some(*inner),
                    _ => None,
                }
            }
            // G6: `(if c then a else b).method()` — both branches share the
            // same type by type-checking; recurse into `then_branch`.
            HirExprKind::If { then_branch, .. } => self.recover_receiver_type(then_branch),
            // G13: `(let x = v in expr).method()` — the expression type comes
            // from the body; recurse into it.
            HirExprKind::LetIn { body, .. } => self.recover_receiver_type(body),
            // G3: `f(x).method()` — the Call expr's `ty` is already set to the
            // function's return type by the HIR lowerer; return it directly.
            // If the return type is unnamed (Any), `get_type_name` will return
            // None at the call site and dispatch falls back gracefully.
            HirExprKind::Call { .. } => Some(expr.ty),
            // G4: `obj.a().b()` — the inner MethodCall expr's `ty` is the
            // return type of `.a()`; return it so `.b()` qualifies correctly.
            HirExprKind::MethodCall { .. } => Some(expr.ty),
            // G11: `future.await.method()` — the HIR lowerer sets expr.ty to
            // the unwrapped T (Future<T> → T); return it directly.
            HirExprKind::Await(_) => Some(expr.ty),
            // G12: `old(x).method()` — contract-spec construct; the inner
            // expression's type is preserved through the old() wrapper.
            HirExprKind::ContractOld(inner) => self.recover_receiver_type(inner),
            _ => None,
        }
    }

    pub(super) fn lower_expr(&mut self, expr: &HirExpr) -> MirLowerResult<VReg> {
        let key = expr as *const HirExpr as usize;
        let pending = !self.fresh_obj_pending.is_empty() && self.fresh_obj_pending.contains(&key);
        // Todo 611: an unbound class temporary whose consumer may free it.
        let temp = !self.temp_object_releases.sources.is_empty() && self.temp_object_releases.sources.contains(&key);
        // A fresh struct call passed by value to a copying parameter
        // (`StructReturnReleases::arg_temp_sources`).
        let arg_temp = !self.struct_return_releases.arg_temp_sources.is_empty()
            && self.struct_return_releases.arg_temp_sources.contains(&key);
        // Todo 1125: the fresh-text receiver of the method call being lowered.
        let text_receiver = matches!(self.fresh_text_receiver, Some((k, None)) if k == key);
        // An array local stored into a container or rebound, whose source or
        // new holder may be written in place afterwards (`stored_array_copy.rs`).
        if !self.stored_array_copies.is_empty() && self.stored_array_copies.contains(&key) {
            let reg = self.lower_expr_kind(expr)?;
            if !self.deep_array_copies.is_empty() && self.deep_array_copies.contains(&key) {
                return self.copy_container_value_with_depth(reg, expr.ty, None);
            }
            return self.copy_stored_array(reg, expr.ty);
        }
        // A value-struct place stored or rebound, whose array fields the copy
        // that stores it must give private buffers (`decide_struct`).
        if !self.struct_array_copies.is_empty() {
            if let Some(paths) = self.struct_array_copies.get(&key).cloned() {
                let reg = self.lower_expr_kind(expr)?;
                let mut place = format!("{:?}", expr.kind);
                place.truncate(160);
                let ty = self.type_registry.and_then(|r| r.get_type_name(expr.ty)).unwrap_or("?").to_owned();
                self.pending_struct_array_copies
                    .insert(reg, (paths, format!("{ty} {place}")));
                return Ok(reg);
            }
        }
        let is_return_leaf = !self.return_value_exprs.is_empty()
            && self.return_value_exprs.contains(&key)
            && !matches!(
                expr.kind,
                HirExprKind::If { .. }
                    | HirExprKind::LetIn { .. }
                    | HirExprKind::Block(_)
                    | HirExprKind::UnsafeBlock { .. }
            );
        if !pending && !temp && !arg_temp && !text_receiver && !is_return_leaf {
            return self.lower_expr_kind(expr);
        }
        let mut reg = self.lower_expr_kind(expr)?;
        if is_return_leaf && self.expr_is_still_held_at_return(expr) {
            let copy_ty = if expr.ty == TypeId::ANY {
                self.current_return_value_type().unwrap_or(expr.ty)
            } else {
                expr.ty
            };
            reg = self.copy_returned_value_if_needed(reg, copy_ty)?;
        }
        if text_receiver {
            let block = self.with_func(|_, current_block| current_block)?;
            self.fresh_text_receiver = Some((key, Some((reg, block))));
        }
        if arg_temp {
            self.record_struct_arg_temp(expr, reg);
        }
        if pending {
            self.confirm_fresh_object_source(expr, reg)?;
        }
        if temp {
            self.record_temp_object(expr, reg)?;
        }
        Ok(reg)
    }

    /// Todo 611: `expr` consumes planned class temporaries
    /// (`TempObjectReleases::consumers`).
    fn consumes_temp_objects(&self, expr: &HirExpr) -> bool {
        !self.temp_object_releases.consumers.is_empty()
            && self
                .temp_object_releases
                .consumers
                .contains_key(&(expr as *const HirExpr as usize))
    }

    fn lower_expr_kind(&mut self, expr: &HirExpr) -> MirLowerResult<VReg> {
        let expr_ty = expr.ty;

        match &expr.kind {
            HirExprKind::Integer(n) => self.lower_typed_integer_expr(*n, expr_ty),
            HirExprKind::Float(f) => {
                let wide = self.lower_float_expr(*f)?;
                // `0.1f32` as an operand must already have f32 width, or
                // `x == 0.1f32` compares against the f64 value.
                if expr_ty == TypeId::F32 {
                    return Ok(self.convert_float_for_slot(TypeId::F32, TypeId::F64, wide)?.0);
                }
                Ok(wide)
            }
            HirExprKind::Bool(b) => self.lower_bool_expr(*b),
            HirExprKind::String(s) => self.lower_string_expr(s.clone()),
            HirExprKind::Nil => self.lower_nil_expr(),
            HirExprKind::ContractResult => self.lower_contract_result_expr(),

            HirExprKind::Local(idx) => self.lower_local_expr(*idx, expr_ty),
            HirExprKind::Global(name) => self.lower_global_expr(name.clone(), expr_ty),

            HirExprKind::Binary { op, left, right } => self.lower_binary_expr(*op, left, right),
            HirExprKind::Unary { op, operand } => self.lower_unary_expr(*op, operand),
            HirExprKind::Cast { expr: inner, target } => self.lower_cast_expr(inner, *target),

            HirExprKind::Call { func: callee, args } => {
                self.current_call_is_return_value =
                    self.return_value_exprs.contains(&(expr as *const HirExpr as usize));
                let reg = self.lower_call_expr(callee, args, expr_ty)?;
                if self.consumes_temp_objects(expr) {
                    let plain = self.last_plain_call.clone();
                    self.release_temp_objects(expr, reg, plain.as_ref())?;
                }
                self.release_struct_arg_temps(expr, reg)?;
                self.confirm_param_copy_lends(expr, reg)?;
                Ok(reg)
            }
            HirExprKind::BuiltinCall { name, args } => self.lower_builtin_call_expr(name, args, expr_ty),
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
                dispatch,
                generic_args,
            } => {
                // Todo 611: a receiver the object release proof lent to `T.method`
                // must reach exactly that static call (`check_object_lend`).
                // Arguments lent to `self`-relative position `pos + 1` too.
                let lent: Vec<(usize, TypeId)> = std::iter::once(&**receiver)
                    .chain(args.iter())
                    .enumerate()
                    .filter_map(|(pos, e)| self.lent_object_local(e).map(|_| (pos, e.ty)))
                    .collect();
                let lent = (!lent.is_empty()).then_some(lent);
                // Todo 878: a released scalar-array local passed as an
                // argument was admitted only as a lend to a borrowing `T.m`.
                let array_lent: Vec<(usize, TypeId)> = args
                    .iter()
                    .enumerate()
                    .filter_map(|(pos, e)| self.released_array_local_elem(e).map(|elem| (pos + 1, elem)))
                    .collect();
                let temps = self.consumes_temp_objects(expr);
                // A method-factory `Let` confirms its register through
                // `last_method_result` (JIT release lane only).
                let track = lent.is_some() || temps || self.block_array_release || !array_lent.is_empty();
                if track {
                    self.last_plain_method = None;
                }
                // Todo 1125: a fresh-text receiver no name holds dies with
                // a builtin text query whose scalar result cannot alias it.
                let text_temp = self.is_fresh_text_temp_receiver(receiver, method, args.len(), expr_ty);
                let outer_capture = if text_temp {
                    self.fresh_text_receiver
                        .replace((&**receiver as *const HirExpr as usize, None))
                } else {
                    None
                };
                let reg = match self.try_lower_dict_stored_fn_call(receiver, method, args, expr_ty)? {
                    Some(reg) => reg,
                    None => self.lower_method_call_expr_with_generics(
                        receiver,
                        method,
                        args,
                        dispatch,
                        generic_args,
                        expr_ty,
                    )?,
                };
                if text_temp {
                    let captured = std::mem::replace(&mut self.fresh_text_receiver, outer_capture);
                    if let Some((_, Some((recv, recv_block)))) = captured {
                        // A text result must be the confirmed runtime call
                        // (never the receiver); a scalar one cannot alias it.
                        if self.is_owned_fresh_text(receiver, recv)
                            && (expr_ty != TypeId::STRING || self.fresh_text_call_regs.contains(&reg))
                        {
                            self.with_func(|func, current_block| {
                                // Only in straight-line code: the receiver's
                                // block must still be current so the drop
                                // follows the call on every path.
                                if current_block == recv_block {
                                    func.block_mut(current_block).unwrap().instructions.push(crate::mir::instructions::MirInst::Drop {
                                        value: recv,
                                        ty: TypeId::STRING,
                                    });
                                }
                            })?;
                        }
                    }
                }
                // Todo 1125, fail closed: the release analysis reads a text
                // local through this method as a pure read
                // (`scan_pure_string_consumer`) on the premise that it
                // lowers to its runtime function, whose result is never the
                // receiver; that emission confirms the result register.
                if self.block_array_release
                    && super::array_move::is_fresh_text_method(expr)
                    && !self.borrow_summary.shadows_fresh_text_method(method)
                    && !self.fresh_text_call_regs.contains(&reg)
                {
                    return Err(MirLowerError::Unsupported(format!(
                        "internal: text method `.{method}` did not lower to its runtime function although the \
                         string release analysis read its receiver as a pure read"
                    )));
                }
                let plain = if track {
                    self.last_plain_method.take()
                } else {
                    None
                };
                self.last_method_result = plain.clone().filter(|(_, r)| *r == reg);
                // Todo 1125: the `MethodCallStatic` of a `T.m` summarized as
                // returning fresh text (`BorrowSummary::returns_fresh_text`).
                if self.block_array_release
                    && expr_ty == TypeId::STRING
                    && self.last_method_result.as_ref().is_some_and(|(n, _)| {
                        self.borrow_summary.returns_fresh_text(n)
                            && self
                                .type_registry
                                .and_then(|r| super::object_borrow::method_factory_key(r, expr))
                                .as_deref()
                                == Some(n.as_str())
                    })
                {
                    self.fresh_text_call_regs.insert(reg);
                }
                if let Some(lent) = lent {
                    self.check_object_lend(
                        &format!("method call `.{method}`"),
                        plain.as_ref(),
                        reg,
                        args.len() + 1,
                        &lent,
                    )?;
                }
                if !array_lent.is_empty() {
                    self.check_array_method_lend(method, plain.as_ref(), reg, args.len() + 1, &array_lent)?;
                }
                if temps {
                    self.release_temp_objects(expr, reg, plain.as_ref())?;
                }
                Ok(reg)
            }
            HirExprKind::TypeParamStaticCall {
                type_param,
                method,
                args,
                ..
            } => self.lower_type_param_static_call_expr(type_param, method, args),
            HirExprKind::ConstGeneric(name) => self.lower_const_generic_expr(name),

            HirExprKind::Lambda {
                params,
                param_local_indices,
                body,
                captures,
            } => self.lower_lambda_expr(params, param_local_indices, body, captures),
            HirExprKind::Yield(value) => self.lower_yield_expr(value),
            HirExprKind::GeneratorCreate { body } => self.lower_generator_create_expr(body),
            HirExprKind::FutureCreate { body } => self.lower_future_create_expr(body),
            HirExprKind::Await(future) => self.lower_await_expr(future),
            HirExprKind::ActorSpawn { body } => self.lower_actor_spawn_expr(body),

            HirExprKind::Tuple(elements) => self.lower_tuple_expr(elements),
            HirExprKind::Array(elements) => self.lower_array_expr(elements, expr_ty),
            HirExprKind::VecLiteral(elements) => self.lower_vec_literal_expr(elements),
            HirExprKind::Dict(pairs) => self.lower_dict_expr(pairs),
            HirExprKind::ArrayRepeat { value, count } => self.lower_array_repeat_expr(value, count, expr_ty),

            HirExprKind::StructInit { ty, fields } => self.lower_struct_init_expr(*ty, fields),
            HirExprKind::FieldAccess { receiver, field_index } => {
                let reg = self.lower_field_access_expr(receiver, *field_index, expr_ty)?;
                if self.consumes_temp_objects(expr) {
                    self.release_temp_objects(expr, reg, None)?;
                }
                Ok(reg)
            }
            HirExprKind::Index { receiver, index } => self.lower_index_expr(receiver, index, expr_ty),

            HirExprKind::PointerNew { kind, value } => self.lower_pointer_new_expr(*kind, value),
            HirExprKind::Ref(inner) => self.lower_ref_expr(inner),
            HirExprKind::Deref(inner) => self.lower_deref_expr(inner),
            HirExprKind::ContractOld(inner) => self.lower_contract_old_expr(inner),
            HirExprKind::NeighborAccess { array, direction } => self.lower_neighbor_access_expr(array, direction),
            HirExprKind::GpuIntrinsic { intrinsic, args } => self.lower_typed_gpu_intrinsic(*intrinsic, args, expr_ty),

            HirExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => self.lower_if_expr(condition, then_branch, else_branch, expr_ty),
            HirExprKind::Block(stmts) => self.lower_block_expr(stmts, expr_ty),
            HirExprKind::UnsafeBlock { statements, .. } => self.lower_block_expr(statements, expr_ty),
            HirExprKind::LetIn { local_idx, value, body } => self.lower_let_in_expr(*local_idx, value, body, expr_ty),
        }
    }
}
