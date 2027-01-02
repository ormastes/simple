//! Function call expression lowering
//!
//! This module contains expression lowering logic for function calls,
//! including special builtins (async, I/O, math/conversion) and spawn.

use simple_parser::{self as ast, Expr, Span};

use crate::hir::lower::context::FunctionContext;
use crate::hir::lower::deprecation_warning::DeprecationWarning;
use crate::hir::lower::error::{LowerError, LowerResult};
use crate::hir::lower::lowerer::{BorrowedParam, LiteralRange, Lowerer};
use crate::hir::types::*;
use crate::value::{BUILTIN_JOIN, BUILTIN_RECV, BUILTIN_REPLY, BUILTIN_SEND, BUILTIN_SPAWN};

impl Lowerer {
    /// Pick which of the two visible definitions of `name`
    /// (`flatten_call_site_candidates`: [own, imported]) a call's arguments
    /// select. Arity (declared defaults honoured) first, then each argument's
    /// inferred type: an exact parameter match outranks an
    /// untyped/`Any`/generic slot; named arguments do not rank. A unique best wins; identical signatures keep the
    /// module's own definition (the documented own-wins tie-break); anything
    /// else -- two distinct viable signatures, or none -- is a compile error,
    /// never a silent wrong-body call. Bug: seed_same_name_fn_binding_2026-11-27.
    fn select_flatten_call_candidate(
        &mut self,
        name: &str,
        candidates: &[String; 2],
        args: &[ast::Argument],
        ctx: &FunctionContext,
    ) -> LowerResult<HirExpr> {
        // `infer_type` types an argument without lowering it (the call's
        // args are lowered once, after the callee); Any/unknown fits any slot.
        // Named arguments can be reordered/defaulted, so they do not rank:
        // two arity-fitting candidates with different signatures then tie.
        let named = args.iter().any(|a| a.name.is_some());
        let arg_tys: Vec<Option<TypeId>> = args
            .iter()
            .map(|a| self.infer_type(&a.value, ctx).ok().filter(|t| *t != TypeId::ANY))
            .collect();
        let mut scored: Vec<(usize, String, TypeId, Vec<TypeId>)> = Vec::new();
        let mut sigs: Vec<String> = Vec::new();
        for symbol in candidates {
            let Some(fn_ty) = self.named_callable_value_type(symbol) else {
                continue;
            };
            let Some(HirType::Function { params, .. }) = self.module.types.get(fn_ty).cloned() else {
                continue;
            };
            sigs.push(format!("({})", params.iter().map(|p| format!("{p:?}")).collect::<Vec<_>>().join(", ")));
            let required = self
                .fn_param_defaults
                .get(symbol)
                .filter(|d| d.len() == params.len())
                .map_or(params.len(), |d| d.iter().filter(|slot| slot.is_none()).count());
            if args.len() < required || args.len() > params.len() {
                continue;
            }
            let mut score = 0usize;
            let mut fits = true;
            if !named {
                for (arg_ty, param) in arg_tys.iter().zip(params.iter()) {
                    match arg_ty {
                        Some(a) if a == param && !self.type_has_any(*param, 0) => score += 2,
                        Some(a) if self.arg_fits_slot(*a, *param, 0) => score += 1,
                        Some(_) => fits = false,
                        None => score += 1,
                    }
                }
            }
            if fits {
                scored.push((score, symbol.clone(), fn_ty, params));
            }
        }
        scored.sort_by(|a, b| b.0.cmp(&a.0));
        let pick = match scored.as_slice() {
            [] => None,
            [only] => Some(only),
            [best, next, ..] if best.0 > next.0 || best.3 == next.3 => {
                // Equal signatures: [own, imported] order puts own first.
                Some(if best.0 > next.0 { best } else if best.1 == candidates[0] { best } else { next })
            }
            _ => None,
        };
        let Some((_, symbol, ty, _)) = pick else {
            let render = |t: &Option<TypeId>| t.map_or("?".to_string(), |t| format!("{t:?}"));
            return Err(LowerError::AmbiguousCallable(format!(
                "{} call to `{name}`: this module defines `{name}` and also imports one ({}); the argument types ({}) {}. Rename one definition or import the other under an alias. [compiler_cross_module_private_symbol_collision]",
                if scored.is_empty() { "unresolvable" } else { "ambiguous" },
                sigs.join(" vs "),
                arg_tys.iter().map(render).collect::<Vec<_>>().join(", "),
                if scored.is_empty() { "fit neither definition" } else { "fit both definitions equally" },
            )));
        };
        self.gate_private_fn_ref(name);
        Ok(HirExpr {
            kind: HirExprKind::Global(symbol.clone()),
            ty: *ty,
        })
    }

    /// An argument of type `arg` can bind a parameter slot of type `param`
    /// without being an exact match: Any/generic (generic params resolve to
    /// Any, also inside `[T]`/tuples) or an int-to-int literal widening.
    fn arg_fits_slot(&self, arg: TypeId, param: TypeId, depth: usize) -> bool {
        if arg == param || param == TypeId::ANY || arg == TypeId::ANY {
            return true;
        }
        if Self::is_int_type(arg) && Self::is_int_type(param) {
            return true;
        }
        if depth > 8 {
            return false;
        }
        match (self.module.types.get(arg), self.module.types.get(param)) {
            (Some(HirType::Array { element: a, .. }), Some(HirType::Array { element: p, .. })) => {
                let (a, p) = (*a, *p);
                self.arg_fits_slot(a, p, depth + 1)
            }
            (Some(HirType::Tuple(a)), Some(HirType::Tuple(p))) if a.len() == p.len() => {
                let pairs: Vec<(TypeId, TypeId)> = a.iter().copied().zip(p.iter().copied()).collect();
                pairs.into_iter().all(|(a, p)| self.arg_fits_slot(a, p, depth + 1))
            }
            _ => false,
        }
    }

    /// True when `ty` is, or contains, Any (a generic slot): such a slot
    /// never counts as an exact match, so it ranks like Any.
    fn type_has_any(&self, ty: TypeId, depth: usize) -> bool {
        if ty == TypeId::ANY {
            return true;
        }
        if depth > 8 {
            return false;
        }
        match self.module.types.get(ty) {
            Some(HirType::Array { element, .. }) => self.type_has_any(*element, depth + 1),
            Some(HirType::Tuple(elems)) => elems.iter().any(|e| self.type_has_any(*e, depth + 1)),
            _ => false,
        }
    }

    fn is_int_type(ty: TypeId) -> bool {
        matches!(
            ty,
            TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
        )
    }

    /// The function type of a global symbol used as a value or callee, when
    /// it is known for sure. A function whose body is not lowered yet (one
    /// declared after the use) is typed by its RESULT in `globals`, so
    /// `e.ty` alone would call `fn later() -> i64` an integer and
    /// `fn mk() -> fn(i64) -> i64` a `fn(i64) -> i64`. Taken from the
    /// lowered function (memoised per symbol: the type registry does not
    /// intern; an unannotated result is inferred there, VOID at
    /// registration), else the signature recorded at registration
    /// (`declared_function_value_types`) or import; `None` for anything else
    /// (a forward flatten-owned or generic function, a global value).
    pub(in crate::hir::lower) fn global_fn_value_type(&mut self, e: &HirExpr) -> Option<TypeId> {
        let HirExprKind::Global(symbol) = &e.kind else {
            return None;
        };
        let symbol = symbol.clone();
        self.lowered_fn_value_type(&symbol).or_else(|| {
            self.declared_function_value_types
                .get(&symbol)
                .or_else(|| self.imported_function_value_types.get(&symbol))
                .copied()
        })
    }

    pub(super) fn named_call_slots<T>(
        callee: &str,
        names: &[String],
        args: &[ast::Argument],
        values: impl IntoIterator<Item = T>,
    ) -> LowerResult<Vec<Option<(usize, T)>>> {
        // Two passes, as the interpreter binds: every NAMED argument takes its
        // declared slot first, then positional arguments fill the lowest
        // UNFILLED slots in order. So `f(1, c: 3, 2, 4)` is a=1, b=2, c=3, d=4
        // and `f(2, a: 1)` is a=1, b=2. A single pass that let a positional
        // argument claim slot 0 before a LATER `a:` collided ("parameter N
        // more than once or beyond its arity") and demoted the whole module
        // (seed_jit_hir_positional_after_named_arg_2026-11-04,
        // jit_named_method_args_bound_by_position_2026-12-02).
        // Each slot keeps the SOURCE index of the argument that fills it.
        let mut slots: Vec<Option<(usize, T)>> = (0..names.len()).map(|_| None).collect();
        let mut positional: Vec<(usize, T)> = Vec::new();
        for (src, (arg, hir)) in args.iter().zip(values).enumerate() {
            let hir = (src, hir);
            let Some(n) = arg.name.as_deref() else {
                positional.push(hir);
                continue;
            };
            let index = names.iter().position(|p| p == n).ok_or_else(|| {
                LowerError::Unsupported(format!("call to `{callee}` names unknown parameter `{n}`"))
            })?;
            match slots.get_mut(index) {
                Some(slot @ None) => *slot = Some(hir),
                _ => {
                    return Err(LowerError::Unsupported(format!(
                        "call to `{callee}` passes parameter `{n}` more than once"
                    )));
                }
            }
        }
        let mut next_positional = 0usize;
        for hir in positional {
            while next_positional < slots.len() && slots[next_positional].is_some() {
                next_positional += 1;
            }
            match slots.get_mut(next_positional) {
                Some(slot) => *slot = Some(hir),
                None => {
                    return Err(LowerError::Unsupported(format!(
                        "call to `{callee}` passes more arguments than its {} parameter(s)",
                        names.len()
                    )));
                }
            }
            next_positional += 1;
        }
        Ok(slots)
    }

    fn literal_array_argument_targets(
        &mut self,
        callee: &Expr,
        function: &HirExpr,
        args: &[ast::Argument],
    ) -> LowerResult<Vec<Option<TypeId>>> {
        if args.iter().any(|arg| matches!(arg.value, Expr::Spread(_))) {
            return Ok(Vec::new());
        }
        let fn_ty = self.global_fn_value_type(function).unwrap_or(function.ty);
        let Some(HirType::Function { params, .. }) = self.module.types.get(fn_ty) else { return Ok(Vec::new()) };
        let is_float_or_opt_float = |t: TypeId| {
            matches!(t, TypeId::F32 | TypeId::F64)
                || matches!(
                    self.option_payload(t).or_else(|| self.optional_enum_payload_inner(t)),
                    Some(TypeId::F32 | TypeId::F64)
                )
        };
        let is_optional_elem_array = |t: TypeId| {
            matches!(
                self.module.types.get(t),
                Some(HirType::Array { element, .. }) if self.is_optional_source_type(*element)
            )
        };
        let target = |i: usize| {
            params.get(i).copied().filter(|t| {
                *t == TypeId::BOOL
                    || is_float_or_opt_float(*t)
                    || matches!(self.module.types.get(*t), Some(HirType::Array { .. }))
            })
        };
        if args.iter().all(|arg| arg.name.is_none()) {
            let targets: Vec<Option<TypeId>> = (0..args.len())
                .map(|i| {
                    let t = target(i)?;
                    if t == TypeId::BOOL
                        || is_float_or_opt_float(t)
                        || is_optional_elem_array(t)
                        || matches!(args[i].value, Expr::Array(_) | Expr::ArrayRepeat { .. })
                    {
                        Some(t)
                    } else {
                        None
                    }
                })
                .collect();
            return Ok(targets);
        }
        let (Expr::Identifier(name), HirExprKind::Global(symbol)) = (callee, &function.kind) else { return Ok(Vec::new()) };
        let names = self.fn_param_names.get(symbol).or_else(|| {
            if self.own_declared_function_names.contains(name) { return None; }
            self.current_file.as_ref().and_then(|path| {
                self.imported_fn_param_names.get(&crate::interpreter::normalize_path_key(path))?.get(name)
            })
        });
        let Some(names) = names else { return Ok(Vec::new()) };
        let mut by_source = vec![None; args.len()];
        for (i, slot) in Self::named_call_slots(name, names, args, std::iter::repeat(()))?.into_iter().enumerate() {
            if let Some((source, ())) = slot {
                if let Some(t) = target(i) {
                    if t == TypeId::BOOL
                        || is_float_or_opt_float(t)
                        || is_optional_elem_array(t)
                        || matches!(args[source].value, Expr::Array(_) | Expr::ArrayRepeat { .. })
                    {
                        by_source[source] = Some(t);
                    }
                }
            }
        }
        Ok(by_source)
    }

    /// The value type of the lowered function `symbol`, registered once per
    /// symbol (the type registry does not intern). One with no annotated
    /// result is recorded in `unannotated_fn_value_owner`.
    pub(in crate::hir::lower) fn lowered_fn_value_type(&mut self, symbol: &str) -> Option<TypeId> {
        if let Some(ty) = self.global_fn_value_type_memo.get(symbol) {
            return Some(*ty);
        }
        let function = self.module.functions.iter().find(|f| f.name == symbol)?;
        let fn_ty = HirType::Function {
            params: function.params.iter().map(|param| param.ty).collect(),
            ret: function.return_type,
        };
        let ty = self.module.types.register(fn_ty);
        let resolved_project_row = self.project_borrowed_params.as_ref().and_then(|project| {
            project.functions.get(symbol).or_else(|| {
                (!self.own_declared_function_names.contains(symbol))
                    .then(|| {
                        self.qualified_import_functions
                            .as_ref()
                            .and_then(|m| m.get(symbol))
                            .and_then(|mangled| project.functions.get(mangled))
                    })
                    .flatten()
            })
        });
        if let Some(row) = resolved_project_row
            .cloned()
            .or_else(|| self.fn_param_borrowed.get(symbol).cloned())
        {
            if row.iter().any(Option::is_some) {
                self.fn_type_borrowed_params.insert(ty, row);
            }
        }
        self.global_fn_value_type_memo.insert(symbol.to_string(), ty);
        if self.unannotated_fn_results.contains_key(symbol) {
            self.unannotated_fn_value_owner.insert(ty, symbol.to_string());
        }
        Some(ty)
    }

    /// Record return paths once while the body is available. Each fn-slot use
    /// can then check the result without searching or walking lowered functions.
    pub(in crate::hir::lower) fn unannotated_body_result(
        &self,
        body: &[HirStmt],
        ctx: &FunctionContext,
    ) -> Option<Vec<(TypeId, Option<LiteralRange>)>> {
        let mut paths = Vec::new();
        let mut complete = true;
        super::control::walk_return_stmts(body, &mut |value| {
            complete &= value.is_some_and(|e| self.expr_value_paths(e, ctx, &mut paths));
        });
        (complete && self.body_tail_value_paths(body, ctx, &mut paths) && !paths.is_empty()).then_some(paths)
    }

    /// The value of a literal expression (`5`, `-1`, `2.5`, `5i64`), whatever
    /// type the expected-target context gave it.
    fn literal_range(e: &HirExpr) -> Option<LiteralRange> {
        let (neg, inner) = match &e.kind {
            HirExprKind::Unary { op: UnaryOp::Neg, operand } => (true, operand.as_ref()),
            _ => (false, e),
        };
        match inner.kind {
            HirExprKind::Integer(n) if Self::is_int_type(inner.ty) => {
                let v = if neg { n.checked_neg()? } else { n };
                Some(LiteralRange::Int(v, v))
            }
            HirExprKind::Float(f) if Self::is_float_result(inner.ty) => {
                let v = if neg { -f } else { f };
                Some(LiteralRange::Float(v, v))
            }
            _ => None,
        }
    }

    /// A function declared `-> <int>` returning an integer literal outside
    /// that type's range (`-> i32` returning `5000000000`, `-> u8` returning
    /// `300` or `-1`) is an E1003 type mismatch on every return path: the
    /// tail, `return`, a nested `return`, an if/else tail (todo 1133). The
    /// JIT silently truncated it. Judged by the literal's value, not by the
    /// type the expected-target context gave it; a non-integer slot (int ->
    /// f64 is allowed) and `u64` (a literal above `i64::MAX` is held wrapped)
    /// are not judged.
    ///
    /// A value `if` / `match` behind `return` (`return if c: 5000000000
    /// else: 7`) is judged by every literal arm (`value_int_literals`, todo
    /// 1134).
    pub(in crate::hir::lower) fn reject_out_of_range_return_literal(
        &self,
        expected: TypeId,
        expr: &HirExpr,
    ) -> LowerResult<()> {
        match self.out_of_range_literal(expected, expr) {
            Some((expected, value)) => {
                let func = self.current_function_name.clone().unwrap_or_default();
                let want = self.join_type_name(expected);
                Err(LowerError::Unsupported(format!(
                    "{} type mismatch: `{func}` is declared to return `{want}` but returns the literal `{value}`, which is out of range for `{want}`",
                    crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG
                )))
            }
            None => Ok(()),
        }
    }

    /// An integer literal stored into a narrow integer slot (a typed
    /// binding, an assignment target, a function or method argument) must
    /// be a value of that slot: `val y: i32 = 5000000000`, `f(300)` for a
    /// `u8` parameter and `-1` into `u8` are E1003 (todo 1134; the JIT
    /// truncated them). Same rule as `reject_out_of_range_return_literal`.
    pub(in crate::hir::lower) fn reject_out_of_range_literal(
        &self,
        expected: TypeId,
        value: &HirExpr,
        slot: &str,
    ) -> LowerResult<()> {
        match self.out_of_range_literal(expected, value) {
            Some((expected, literal)) => {
                let want = self.join_type_name(expected);
                Err(LowerError::Unsupported(format!(
                    "{} type mismatch: {slot} is declared as `{want}` but receives the literal `{literal}`, which is out of range for `{want}`",
                    crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG
                )))
            }
            None => Ok(()),
        }
    }

    fn has_narrow_integer_payload(&self, ty: TypeId) -> bool {
        if let Some(inner) = self.module.types.optional_inner(ty) {
            return self.has_narrow_integer_payload(inner);
        }
        match self.module.types.get(ty) {
            Some(HirType::Array { element, .. }) => self.has_narrow_integer_payload(*element),
            _ => matches!(ty, TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::U8 | TypeId::U16 | TypeId::U32),
        }
    }

    /// The literal `value` can produce that does not fit the integer slot
    /// `expected`, if any. Judged by the literals' range (smallest and
    /// largest, a negated literal included), not by the type the
    /// expected-target context gave them; a non-integer slot (int -> f64 is
    /// allowed) and `u64` (a literal above `i64::MAX` is held wrapped) are
    /// not judged.
    fn out_of_range_literal(&self, expected: TypeId, value: &HirExpr) -> Option<(TypeId, i64)> {
        if let Some(inner) = self.module.types.optional_inner(expected) {
            return self.out_of_range_literal(inner, value);
        }
        if let Some(HirType::Array { element, .. }) = self.module.types.get(expected) {
            return match &value.kind {
                HirExprKind::Array(values) if self.has_narrow_integer_payload(*element) => {
                    values.iter().find_map(|v| self.out_of_range_literal(*element, v))
                }
                HirExprKind::ArrayRepeat { value, .. } => self.out_of_range_literal(*element, value),
                _ => None,
            };
        }
        if !Self::is_int_type(expected) || expected == TypeId::U64 {
            return None;
        }
        let (lo, hi) = Self::value_int_literals(value)?;
        if Self::literal_fits(expected, LiteralRange::Int(lo, hi)) {
            return None;
        }
        Some((expected, if Self::literal_fits(expected, LiteralRange::Int(lo, lo)) { hi } else { lo }))
    }

    /// The range of every integer literal an expression yields as its
    /// value: the literal itself, or the arms of a value `if` (a `match`
    /// lowers to an `if` chain, possibly under a `LetIn` binding its
    /// scrutinee) and the tail of a block arm. Computed arms are not judged.
    pub(super) fn value_int_literals(e: &HirExpr) -> Option<(i64, i64)> {
        fn walk(e: &HirExpr, acc: &mut Option<(i64, i64)>) {
            if let Some(LiteralRange::Int(v, _)) = Lowerer::literal_range(e) {
                *acc = Some(acc.map_or((v, v), |(lo, hi)| (lo.min(v), hi.max(v))));
                return;
            }
            match &e.kind {
                HirExprKind::If {
                    then_branch, else_branch, ..
                } => {
                    walk(then_branch, acc);
                    if let Some(else_branch) = else_branch {
                        walk(else_branch, acc);
                    }
                }
                HirExprKind::LetIn { body, .. } => walk(body, acc),
                HirExprKind::Block(stmts) => {
                    if let Some(HirStmt::Expr(tail)) = stmts.last() {
                        walk(tail, acc);
                    }
                }
                _ => {}
            }
        }
        let mut acc = None;
        walk(e, &mut acc);
        acc
    }

    fn is_float_result(ty: TypeId) -> bool {
        ty == TypeId::F32 || ty == TypeId::F64
    }

    /// Every literal in `range` is a value of `slot`: an integer range inside
    /// the slot's bounds (`300` / `-1` are not `u8`); a float range into
    /// `f64`, or into `f32` when every bound is finite and within f32's
    /// range (`2.5`, `0.1` fit; `1e300` does not). No int -> float.
    fn literal_fits(slot: TypeId, range: LiteralRange) -> bool {
        match range {
            LiteralRange::Int(lo, hi) => {
                let (min, max): (i128, i128) = match slot {
                    TypeId::I8 => (i8::MIN.into(), i8::MAX.into()),
                    TypeId::I16 => (i16::MIN.into(), i16::MAX.into()),
                    TypeId::I32 => (i32::MIN.into(), i32::MAX.into()),
                    TypeId::I64 => (i64::MIN.into(), i64::MAX.into()),
                    TypeId::U8 => (0, u8::MAX.into()),
                    TypeId::U16 => (0, u16::MAX.into()),
                    TypeId::U32 => (0, u32::MAX.into()),
                    TypeId::U64 => (0, u64::MAX.into()),
                    _ => return false,
                };
                min <= i128::from(lo) && i128::from(hi) <= max
            }
            LiteralRange::Float(lo, hi) => match slot {
                TypeId::F64 => true,
                TypeId::F32 => [lo, hi].iter().all(|v| v.is_finite() && v.abs() <= f64::from(f32::MAX)),
                _ => false,
            },
        }
    }

    /// Every value of integer type `value` is a value of `slot`: the same
    /// signedness and no wider, or unsigned and strictly narrower than a
    /// signed slot (`u8` into `i64`). `x + 5000000000` read through an `i32`
    /// result is not (the JIT truncated it, the interpreter did not).
    fn int_result_widens(value: TypeId, slot: TypeId) -> bool {
        let shape = |t: TypeId| match t {
            TypeId::I8 => (8, true),
            TypeId::I16 => (16, true),
            TypeId::I32 => (32, true),
            TypeId::I64 => (64, true),
            TypeId::U8 => (8, false),
            TypeId::U16 => (16, false),
            TypeId::U32 => (32, false),
            _ => (64, false),
        };
        let ((vb, vs), (sb, ss)) = (shape(value), shape(slot));
        (vs == ss && vb <= sb) || (!vs && ss && vb < sb)
    }

    /// A use before the definition is checked after all bodies are lowered.
    pub(in crate::hir::lower) fn judge_unannotated_fn_result(
        &mut self,
        symbol: String,
        slot: TypeId,
        prefix: String,
    ) -> LowerResult<()> {
        if slot == TypeId::VOID || self.fn_position_is_open(slot) {
            return Ok(());
        }
        if self.unannotated_fn_results.contains_key(&symbol) {
            self.check_named_result_paths(&symbol, slot, &prefix)
        } else {
            self.pending_fn_result_checks.push((symbol, slot, prefix));
            Ok(())
        }
    }

    fn check_named_result_paths(&self, symbol: &str, slot: TypeId, prefix: &str) -> LowerResult<()> {
        if self.unannotated_fn_results.get(symbol).and_then(Option::as_ref).is_some_and(|paths| {
            paths.iter().all(|&(ty, literal)| self.proven_path_fits(slot, ty, literal))
        }) {
            return Ok(());
        }
        Err(LowerError::CallableResultMismatch(format!(
            "{prefix} `{symbol}`, whose body does not return `{}` on every value path; annotate the function result to establish its type",
            self.signature_type_name(slot),
        )))
    }

    fn proven_path_fits(&self, slot: TypeId, ty: TypeId, literal: Option<LiteralRange>) -> bool {
        if self.unproven_array_literals.contains(&ty)
            || matches!(ty, TypeId::ANY | TypeId::NIL | TypeId::VOID)
            || self.suffix_guessed_return_types.contains(&ty)
            || matches!(self.module.types.get(ty), None | Some(HirType::Any | HirType::Nil))
        {
            return false;
        }
        if let Some(range) = literal {
            return Self::literal_fits(slot, range);
        }
        if Self::is_int_type(slot) && Self::is_int_type(ty) {
            return Self::int_result_widens(ty, slot);
        }
        self.literal_result_fits(slot, ty)
    }

    /// The value paths of a body's tail: the tail expression, the branches of
    /// a tail `if` (statement or expression; a `match` lowers to one), a
    /// block's or `LetIn`'s tail. `false` when a path yields no value. A tail
    /// `return` was collected with the other returns; a tail that diverges
    /// (`match` exhausted panic) yields nothing to judge.
    fn body_tail_value_paths(&self, body: &[HirStmt], ctx: &FunctionContext, out: &mut Vec<(TypeId, Option<LiteralRange>)>) -> bool {
        match body.last() {
            Some(HirStmt::Return(_)) => true,
            Some(HirStmt::Expr(e)) => self.expr_value_paths(e, ctx, out),
            Some(HirStmt::If {
                then_block,
                else_block: Some(else_block),
                ..
            }) => self.body_tail_value_paths(then_block, ctx, out) && self.body_tail_value_paths(else_block, ctx, out),
            _ => false,
        }
    }

    fn expr_value_paths(&self, e: &HirExpr, ctx: &FunctionContext, out: &mut Vec<(TypeId, Option<LiteralRange>)>) -> bool {
        if e.is_match_exhausted_panic() {
            return true;
        }
        match &e.kind {
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => self.expr_value_paths(then_branch, ctx, out) && self.expr_value_paths(else_branch, ctx, out),
            HirExprKind::If { else_branch: None, .. } => false,
            HirExprKind::Block(stmts) => self.body_tail_value_paths(stmts, ctx, out),
            HirExprKind::LetIn { body, .. } => self.expr_value_paths(body, ctx, out),
            _ => {
                if self.value_has_unproven_array(e, ctx) {
                    return false;
                }
                out.push((e.ty, Self::literal_range(e)));
                true
            }
        }
    }

    /// Once every body is lowered: the fn-value argument result checks that
    /// named a function with no annotated result before its body was lowered.
    pub(crate) fn judge_pending_fn_result_checks(&mut self) -> LowerResult<()> {
        for (symbol, slot_ret, prefix) in std::mem::take(&mut self.pending_fn_result_checks) {
            self.check_named_result_paths(&symbol, slot_ret, &prefix)?;
        }
        Ok(())
    }

    /// Whether a lambda body result `value` is one of the declared result
    /// `slot` up to what an array LITERAL leaves undetermined. `[]` is typed
    /// `[i32; 0]` and `["a"]` is typed `[text; 1]`, so a body ending in
    /// `(0, [], "")` did not match a declared `-> (i64, [text], text)`
    /// although every value it produces is one. One direction only, and
    /// nothing is inferred:
    /// - the same type;
    /// - tuples of the same arity whose elements fit;
    /// - a zero-length array literal into an unsized `[T]` slot;
    /// - a sized array into an unsized slot, or one of the same length, when
    ///   the elements fit.
    /// `[i64; 1]` into `[text]`, `f64` into `i64`, another arity, another
    /// length and an unsized value into a sized slot stay a mismatch.
    pub(crate) fn literal_result_fits(&self, slot: TypeId, value: TypeId) -> bool {
        let mut visited = std::collections::HashSet::new();
        if self.hir_types_structurally_equal(slot, value, &mut visited, 0) {
            return true;
        }
        match (self.module.types.get(slot), self.module.types.get(value)) {
            (Some(HirType::Tuple(ss)), Some(HirType::Tuple(vs))) => {
                ss.len() == vs.len() && ss.iter().zip(vs.iter()).all(|(&s, &v)| self.literal_result_fits(s, v))
            }
            (Some(HirType::Array { element: es, size: ss }), Some(HirType::Array { element: ev, size: sv })) => {
                match (ss, sv) {
                    (None, Some(0)) => true,
                    (None, Some(_)) => self.literal_result_fits(*es, *ev),
                    (Some(a), Some(b)) if a == b => self.literal_result_fits(*es, *ev),
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// A lambda closure whose parameters unify with the slot's and whose
    /// body result differs from the declared result only by array literals
    /// (`literal_result_fits`). Closures only: a named function keeps the
    /// result type it was compiled with. Callers also establish tail-only
    /// closure results (`closure_result_is_tail_only`) and judge every explicit
    /// early `return` in the closure body against the slot's result
    /// (`first_mismatched_lambda_early_return`).
    pub(crate) fn closure_literal_result_fits(&mut self, slot_ty: TypeId, value_ty: TypeId) -> bool {
        let (Some(HirType::Function { ret: slot_ret, .. }), Some(HirType::Function { ret: value_ret, .. })) =
            (self.module.types.get(slot_ty).cloned(), self.module.types.get(value_ty).cloned())
        else {
            return false;
        };
        if !self.literal_result_fits(slot_ret, value_ret) {
            return false;
        }
        match self.open_fn_results(slot_ty, value_ty) {
            Some((slot_params, value_params)) => {
                self.fn_types_equal(slot_params, value_params) || self.unify_fn_types(slot_params, value_params).is_some()
            }
            None => false,
        }
    }

    /// todo 1146: a lambda closure with an untyped parameter answering an
    /// array literal (`\x: [x, x]`, typed `fn(any) -> [any; 2]`) against a
    /// concrete slot (`fn(f64) -> [f64]`). The parameter is an open position
    /// and takes the slot's type. An `any` element is not proof of anything:
    /// every element must be PROVEN (`proof`, see `array_elem_proof`) to be
    /// the slot's element type -- the lambda's parameter itself, typed by the
    /// slot's parameter at that position, or an element of a concrete type
    /// that fits strictly. Array sizes follow `array_types_agree`, and a
    /// sized slot needs exactly that many elements. Closures only; the caller
    /// binds the closure local to the slot's signature, so it keeps that one
    /// signature from here on ("like Rust", todo 1110).
    pub(crate) fn closure_open_array_result_fits(
        &mut self,
        slot_ty: TypeId,
        value_ty: TypeId,
        proof: &[crate::hir::lower::context::ArrayElemProof],
    ) -> bool {
        use crate::hir::lower::context::ArrayElemProof;
        let (Some(HirType::Function { params: ps, ret: slot_ret }), Some(HirType::Function { params: pv, ret: value_ret })) =
            (self.module.types.get(slot_ty).cloned(), self.module.types.get(value_ty).cloned())
        else {
            return false;
        };
        if ps.len() != pv.len() {
            return false;
        }
        let (Some(HirType::Array { element: es, size: ss }), Some(HirType::Array { element: ev, size: sv })) =
            (self.module.types.get(slot_ret).cloned(), self.module.types.get(value_ret).cloned())
        else {
            return false;
        };
        if matches!((ss, sv), (Some(a), Some(b)) if a != b) || ss.is_some_and(|n| n != proof.len()) {
            return false;
        }
        let fits = |this: &Self, t: TypeId| this.literal_result_fits(es, t);
        // A concrete element type the closure already has (its own, or the
        // signature a first slot bound it to) must fit as well: `\x: []`
        // bound to `-> [text]` is not then a `-> [i64]`.
        if !self.fn_position_is_open(ev) && !fits(self, ev) {
            return false;
        }
        for p in proof {
            let t = match *p {
                ArrayElemProof::Param(k) => match (pv.get(k), ps.get(k)) {
                    (Some(&v), Some(&s)) => {
                        if self.fn_position_is_open(v) {
                            s
                        } else {
                            v
                        }
                    }
                    _ => return false,
                },
                ArrayElemProof::Typed(t) => t,
            };
            if !fits(self, t) {
                return false;
            }
        }
        ps.iter().zip(pv.iter()).all(|(&s, &v)| self.fn_positions_unify(s, v))
    }

    fn array_lengths_fit(&self, target: TypeId, source: TypeId) -> bool {
        match (self.module.types.get(target), self.module.types.get(source)) {
            (Some(HirType::Array { size: expected, element: e }), Some(HirType::Array { size: actual, element: a })) =>
                (expected.is_none() || expected == actual) && self.array_lengths_fit(*e, *a),
            _ => true,
        }
    }

    /// A projected scalar can share its primitive TypeId with good values.
    /// Follow its producer or local rather than marking that shared TypeId.
    pub(crate) fn value_has_unproven_array(&self, value: &HirExpr, ctx: &FunctionContext) -> bool {
        if self.unproven_array_literals.contains(&value.ty) {
            return true;
        }
        match &value.kind {
            HirExprKind::Local(i) => ctx.unproven_value_locals.contains(i),
            HirExprKind::Index { receiver, .. } | HirExprKind::FieldAccess { receiver, .. } =>
                self.value_has_unproven_array(receiver, ctx),
            HirExprKind::If { then_branch, else_branch, .. } =>
                self.value_has_unproven_array(then_branch, ctx)
                    || else_branch.as_ref().is_some_and(|tail| self.value_has_unproven_array(tail, ctx)),
            HirExprKind::Block(stmts) => matches!(stmts.last(), Some(HirStmt::Expr(tail)) if self.value_has_unproven_array(tail, ctx)),
            HirExprKind::LetIn { body, .. } => self.value_has_unproven_array(body, ctx),
            _ => false,
        }
    }

    pub(crate) fn stable_named_function(value: &HirExpr, owner: &str, ctx: &FunctionContext) -> bool {
        match &value.kind {
            HirExprKind::Global(symbol) => symbol == owner,
            HirExprKind::Local(local) => ctx.stable_named_fn_locals.contains(local),
            _ => false,
        }
    }

    /// A nonuniform literal must be checked even when its inferred type
    /// (taken from element zero) appears to match the expected signature.
    pub(crate) fn check_callable_slot_evidence(
        &mut self,
        slot: TypeId,
        actual: TypeId,
        value: &HirExpr,
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        let (Some(HirType::Function { params: expected_params, ret: wanted }), Some(HirType::Function { params: actual_params, ret })) =
            (self.module.types.get(slot), self.module.types.get(actual))
        else {
            return Ok(());
        };
        if *wanted != TypeId::VOID && !self.fn_position_is_open(*wanted) {
            if self.unproven_lambda_results.contains(&actual) {
                return Err(LowerError::CallableResultMismatch(format!(
                    "{} type mismatch: the returned value is projected from an array with unproven element types",
                    crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG,
                )));
            }
            if let Some(owner) = self.unannotated_fn_value_owner.get(&actual) {
                if !Self::stable_named_function(value, owner, ctx) {
                    return Err(LowerError::Unsupported(format!(
                        "{} type mismatch: the current callable's inferred result cannot be established through a mutable binding",
                        crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG,
                    )));
                }
            }
        }
        // A caller can pass every permitted slot argument; returned arrays
        // must meet the slot result size. These checks run in opposite directions.
        if !expected_params.iter().zip(actual_params).all(|(&expected, &actual)| self.array_lengths_fit(actual, expected))
            || !self.array_lengths_fit(*wanted, *ret)
        {
            let detail = self.fn_signature_difference(slot, actual)
                .unwrap_or_else(|| "a fixed array length would be required of an unsized value".to_owned());
            return Err(LowerError::Unsupported(format!(
                "{} type mismatch: array dimensions of `{}` do not satisfy `{}` ({detail})",
                crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG, self.signature_type_name(actual), self.signature_type_name(slot),
            )));
        }
        if !self.unproven_array_literals.contains(ret)
            || *wanted == TypeId::VOID
            || self.fn_position_is_open(*wanted)
            || matches!(self.module.types.get(*wanted), Some(HirType::Array { element, .. }) if self.fn_position_is_open(*element))
        {
            return Ok(());
        }
        if self.array_elem_proof(value, ctx).is_some_and(|proof| self.closure_open_array_result_fits(slot, actual, &proof)) {
            return Ok(());
        }
        Err(LowerError::CallableResultMismatch(format!(
            "{} type mismatch: not every element of the returned array fits `{}`",
            crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG, self.signature_type_name(slot)
        )))
    }

    /// The element proof of a lambda whose body is exactly an array literal
    /// (nothing before it could rebind a parameter): per element, the
    /// lambda's own parameter, or a concrete type (not `any`, `nil`, `void`
    /// or a suffix guess). `None` when any element proves nothing.
    pub(crate) fn lambda_array_proof(&self, e: &HirExpr, ctx: &FunctionContext) -> Option<Vec<crate::hir::lower::context::ArrayElemProof>> {
        use crate::hir::lower::context::ArrayElemProof;
        let HirExprKind::Lambda { param_local_indices, body, .. } = &e.kind else {
            return None;
        };
        let items = match &body.kind {
            HirExprKind::Array(items) => items,
            HirExprKind::Block(stmts) => match stmts.as_slice() {
                [HirStmt::Expr(HirExpr { kind: HirExprKind::Array(items), .. })] => items,
                _ => return None,
            },
            _ => return None,
        };
        items
            .iter()
            .map(|item| {
                let item = super::numeric_array::unconverted_any_input(item);
                if let HirExprKind::Local(i) = item.kind {
                    if let Some(k) = param_local_indices.iter().position(|&p| p == i) {
                        return Some(ArrayElemProof::Param(k));
                    }
                }
                let ty = item.ty;
                let open = self.value_has_unproven_array(item, ctx)
                    || matches!(ty, TypeId::ANY | TypeId::NIL | TypeId::VOID)
                    || self.suffix_guessed_return_types.contains(&ty)
                    || matches!(self.module.types.get(ty), None | Some(HirType::Any | HirType::Nil));
                (!open).then_some(ArrayElemProof::Typed(ty))
            })
            .collect()
    }

    /// `lambda_array_proof` of a closure value: a lambda literal, or a local
    /// bound to one (recorded at its binding, shared by aliases).
    pub(crate) fn array_elem_proof(
        &self,
        e: &HirExpr,
        ctx: &FunctionContext,
    ) -> Option<Vec<crate::hir::lower::context::ArrayElemProof>> {
        match &e.kind {
            HirExprKind::Lambda { .. } => self.lambda_array_proof(e, ctx),
            HirExprKind::Local(i) => ctx
                .fn_local_array_proofs
                .get(&ctx.canonical_fn_local(*i))
                .or_else(|| ctx.fn_local_array_proofs.get(i))
                .cloned(),
            _ => None,
        }
    }

    /// `(slot, value)` with both results opened (ANY): only the parameters
    /// are judged by the caller, the result separately.
    pub(in crate::hir::lower) fn open_fn_results(&mut self, slot: TypeId, value: TypeId) -> Option<(TypeId, TypeId)> {
        let (Some(HirType::Function { params: ps, .. }), Some(HirType::Function { params: pv, .. })) =
            (self.module.types.get(slot).cloned(), self.module.types.get(value).cloned())
        else {
            return None;
        };
        let slot_borrowed = self.fn_type_borrowed_params.get(&slot).cloned();
        let value_borrowed = self.fn_type_borrowed_params.get(&value).cloned();
        let slot = self.module.types.register(HirType::Function { params: ps, ret: TypeId::ANY });
        let value = self.module.types.register(HirType::Function { params: pv, ret: TypeId::ANY });
        if let Some(row) = slot_borrowed {
            self.fn_type_borrowed_params.insert(slot, row);
        }
        if let Some(row) = value_borrowed {
            self.fn_type_borrowed_params.insert(value, row);
        }
        Some((slot, value))
    }

    /// todo 1123 ("like Rust", owner decision 2026-12-08 / todo 1110): a
    /// function value passed to a parameter declared with a function type is
    /// judged against that type. Before this, nothing checked it, so
    /// `apply(half, 7)` with `g: fn(i64) -> i64` and `half: fn(f64) -> f64`
    /// lowered and the JIT called `half` with a raw i64 (garbage).
    ///
    /// Accepted: the same signature, or one whose open positions (`any`, a
    /// generic parameter, an unannotated lambda parameter or result) unify
    /// with the parameter's; an open lambda local is bound to the unified
    /// signature from here on, as on a write into a local. A function with
    /// no annotated result is judged by its body's result
    /// (`unannotated_body_result`, deferred to `judge_pending_fn_result_checks`
    /// when not lowered yet); a no-return slot, or a VOID result of unknown
    /// origin, leaves the result unjudged.
    /// Rejected (E1003): two concrete positions that differ, a different
    /// arity, and a non-callable value. Function-type positions are
    /// invariant: an int -> f64 conversion happens for a scalar argument at
    /// the call, never inside a function type (the callee calls through its
    /// declared parameter type, so a `fn(f64)` passed as `fn(i64)` would
    /// receive raw i64 bits). Positional calls only (named or spread
    /// arguments keep the old path).
    pub(in crate::hir::lower) fn check_fn_value_call_args(
        &mut self,
        callee_ty: TypeId,
        args: &[ast::Argument],
        args_hir: &[HirExpr],
        callee_name: &str,
        ctx: &mut FunctionContext,
    ) -> LowerResult<()> {
        if args.iter().any(|a| a.name.is_some() || matches!(a.value, Expr::Spread(_))) {
            return Ok(());
        }
        let Some(HirType::Function { params, .. }) = self.module.types.get(callee_ty).cloned() else {
            return Ok(());
        };
        for (i, (arg, &slot_ty)) in args_hir.iter().zip(params.iter()).enumerate() {
            if !matches!(self.module.types.get(slot_ty), Some(HirType::Function { .. })) {
                continue;
            }
            // A global symbol is judged by its declared function type; one
            // whose type is not known for sure is left alone (see
            // `global_fn_value_type`).
            let arg_ty = match &arg.kind {
                HirExprKind::Global(_) => match self.global_fn_value_type(arg) {
                    Some(ty) => ty,
                    None => continue,
                },
                _ => arg.ty,
            };
            if matches!(self.module.types.get(arg_ty), Some(HirType::Function { .. })) {
                let closure_sig = self.lambda_closure_signature(arg, ctx);
                let value_ty = closure_sig.unwrap_or(arg_ty);
                let (Some(HirType::Function { ret: slot_ret, .. }), Some(HirType::Function { ret: value_ret, .. })) =
                    (self.module.types.get(slot_ty).cloned(), self.module.types.get(value_ty).cloned())
                else {
                    continue;
                };
                // Every explicit early `return` inside a lambda closure must
                // fit the slot's declared result type, even when the lambda's
                // tail expression matches (or is VOID/NIL).
                let early_returns = self.closure_early_return_types(arg, ctx);
                if let Some(bad_ret) = self.first_mismatched_lambda_early_return(slot_ret, &early_returns) {
                    return Err(LowerError::Unsupported(format!(
                        "{} type mismatch: argument {} of `{callee_name}` is declared `{}` but is passed a closure whose early `return` has type `{}` (expected `{}`, result differs); \
                         a function value keeps one signature",
                        crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG,
                        i + 1,
                        self.signature_type_name(slot_ty),
                        self.signature_type_name(bad_ret),
                        self.signature_type_name(slot_ret),
                    )));
                }
                // A function with no annotated result is judged by the result
                // its body produces (now, or once that body is lowered); a
                // no-return slot discards any result; a VOID result of unknown
                // origin is not evidence of a procedure. In all three cases the
                // parameters alone are unified here.
                let unannotated = self.unannotated_fn_value_owner.get(&value_ty).cloned();
                let params_only = slot_ret == TypeId::VOID || unannotated.is_some() || value_ret == TypeId::VOID;
                let (slot_cmp, value_cmp) = if params_only {
                    match self.open_fn_results(slot_ty, value_ty) {
                        Some(pair) => pair,
                        None => continue,
                    }
                } else {
                    (slot_ty, value_ty)
                };
                self.check_callable_slot_evidence(slot_ty, value_ty, arg, ctx)?;
                let fits = self.fn_types_equal(slot_cmp, value_cmp) || self.unify_fn_types(slot_cmp, value_cmp).is_some();
                if fits {
                    if let (Some(symbol), false) = (unannotated, slot_ret == TypeId::VOID) {
                        let prefix = format!(
                            "{} type mismatch: argument {} of `{callee_name}` is declared `{}` but is passed the function",
                            crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG,
                            i + 1,
                            self.join_type_name(slot_ty)
                        );
                        self.judge_unannotated_fn_result(symbol, slot_ret, prefix)?;
                    } else if !params_only {
                        if let (Some(_), HirExprKind::Local(source)) = (closure_sig, &arg.kind) {
                            if let Some(unified) = self.unify_fn_types(slot_ty, value_ty) {
                                let origin = ctx.canonical_fn_local(*source);
                                ctx.fn_local_resolved_sigs.insert(origin, unified);
                            }
                        }
                    }
                    continue;
                }
                // An array literal in the closure's result (`[]`, `["a"]`) against
                // the declared unsized array (early `return` paths were already
                // verified against `slot_ret` above); the closure local is bound to
                // the declared signature from here on, as on any other match.
                if !params_only
                    && closure_sig.is_some()
                    && (self.closure_literal_result_fits(slot_ty, value_ty)
                        || self
                            .array_elem_proof(arg, ctx)
                            .is_some_and(|proof| self.closure_open_array_result_fits(slot_ty, value_ty, &proof)))
                {
                    if let HirExprKind::Local(source) = &arg.kind {
                        let origin = ctx.canonical_fn_local(*source);
                        ctx.fn_local_resolved_sigs.insert(origin, slot_ty);
                    }
                    continue;
                }
                let detail = self
                    .fn_signature_difference(slot_cmp, value_cmp)
                    .map(|d| format!(" ({d})"))
                    .unwrap_or_default();
                return Err(LowerError::Unsupported(format!(
                    "{} type mismatch: argument {} of `{callee_name}` is declared `{}` but is passed a function `{}`{detail}; \
                     a function value keeps one signature",
                    crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG,
                    i + 1,
                    self.signature_type_name(slot_ty),
                    self.signature_type_name(value_ty)
                )));
            }
            // Same exceptions as `reject_scalar_into_function_local`: the
            // function-valued operators are typed from an operand, and a
            // suffix-guessed return type is not evidence.
            if matches!(
                arg.kind,
                HirExprKind::Binary { op, .. }
                    if matches!(op, BinOp::PipeForward | BinOp::LayerConnect | BinOp::Parallel)
            ) || self.suffix_guessed_return_types.contains(&arg.ty)
            {
                continue;
            }
            let found = match self.module.types.get(arg.ty) {
                Some(HirType::Nil) if ctx.unsafe_depth == 0 => "a nil",
                Some(HirType::Int { .. }) => "an integer",
                Some(HirType::Float { .. }) => "a float",
                Some(HirType::Bool) => "a bool",
                Some(HirType::Char) => "a char",
                Some(HirType::String) => "a text",
                Some(HirType::Tuple(_) | HirType::LabeledTuple(_)) => "a tuple",
                Some(HirType::Array { .. } | HirType::Dict { .. }) => "a collection",
                _ => continue,
            };
            return Err(LowerError::Unsupported(format!(
                "{} type mismatch: argument {} of `{callee_name}` is declared `{}` but is passed {found} value, which is not callable",
                crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG,
                i + 1,
                self.join_type_name(slot_ty)
            )));
        }
        Ok(())
    }

    /// todo 1146 review: a direct call of a lambda local that a fn-typed slot
    /// bound to a concrete signature (`fn_local_resolved_sigs`): an argument
    /// in a position the lambda left open is judged against the bound
    /// parameter, since the closure is now called through that signature
    /// elsewhere (`val h = \x: [x, x]; apply(h, 2.5); h("s")` read text as
    /// f64 bits). Only open positions are judged, and only a concrete
    /// argument of another kind is a mismatch (an integer into an integer or
    /// float parameter converts at the call).
    fn check_bound_closure_call_args(
        &self,
        own_ty: TypeId,
        bound_ty: TypeId,
        args: &[ast::Argument],
        args_hir: &[HirExpr],
        callee_name: &str,
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        let (Some(HirType::Function { params: own, .. }), Some(HirType::Function { params: bound, .. })) =
            (self.module.types.get(own_ty), self.module.types.get(bound_ty))
        else {
            return Ok(());
        };
        if args.iter().any(|a| matches!(a.value, Expr::Spread(_))) && own.iter().zip(bound).any(|(&o, &b)| {
            self.fn_position_is_open(o) && !self.fn_position_is_open(b)
        }) {
            return Err(LowerError::Unsupported(format!(
                "{} type mismatch: a spread into `{callee_name}` cannot prove the bound parameter types",
                crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG,
            )));
        }
        for (i, ((arg, &own_p), &bound_p)) in args_hir.iter().zip(own.iter()).zip(bound.iter()).enumerate() {
            if !self.fn_position_is_open(bound_p)
                && (self.value_has_unproven_array(arg, ctx) || !self.array_lengths_fit(bound_p, arg.ty))
            {
                return Err(LowerError::Unsupported(format!(
                    "{} type mismatch: argument {} of `{callee_name}` does not establish the bound parameter type `{}`",
                    crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG, i + 1, self.signature_type_name(bound_p),
                )));
            }
            if !self.fn_position_is_open(own_p) || self.fn_position_is_open(bound_p) {
                continue;
            }
            let arg_ty = arg.ty;
            if Self::is_int_type(arg_ty) && (Self::is_int_type(bound_p) || Self::is_float_result(bound_p)) {
                continue;
            }
            let mut visited = std::collections::HashSet::new();
            if self.hir_types_structurally_equal(bound_p, arg_ty, &mut visited, 0) || self.array_types_agree(bound_p, arg_ty)
            {
                continue;
            }
            return Err(LowerError::Unsupported(format!(
                "{} type mismatch: argument {} of `{callee_name}` is `{}` (the lambda was bound to `{}`) but is passed `{}`; \
                 a function value keeps one signature",
                crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG,
                i + 1,
                self.signature_type_name(bound_p),
                self.signature_type_name(bound_ty),
                self.signature_type_name(arg_ty)
            )));
        }
        Ok(())
    }

    /// Lower a function call expression to HIR
    ///
    /// Handles:
    /// - Class/struct construction: ClassName(args) - Python-style constructors
    /// - Async/generator builtins (generator, future, await)
    /// - I/O builtins (print, println, eprint, eprintln)
    /// - Math/conversion builtins (abs, min, max, sqrt, etc.)
    /// - Actor spawn
    /// - Regular function calls
    ///
    /// Also enforces purity constraints in contract expressions.
    /// Return true when parameter `index` of global function `symbol` is
    /// declared as a non-optional trait (`Trait` or `dyn Trait`, whose HIR
    /// parameter slot type is erased to `TypeId::ANY`).
    fn is_non_optional_trait_slot_in(
        &self,
        key: &str,
        index: usize,
        optional_map: &std::collections::HashMap<String, Vec<bool>>,
        trait_map: &std::collections::HashMap<String, Vec<bool>>,
        type_name_map: &std::collections::HashMap<String, Vec<Option<String>>>,
    ) -> bool {
        let is_opt = optional_map
            .get(key)
            .and_then(|slots| slots.get(index))
            .copied()
            .unwrap_or(false);
        if is_opt {
            return false;
        }
        if trait_map
            .get(key)
            .and_then(|slots| slots.get(index))
            .copied()
            .unwrap_or(false)
        {
            return true;
        }
        let Some(name) = type_name_map
            .get(key)
            .and_then(|names| names.get(index))
            .and_then(|n| n.as_deref())
        else {
            return false;
        };
        self.module.trait_infos.contains_key(name)
    }

    pub(super) fn is_non_optional_trait_param(&self, symbol: &str, index: usize) -> bool {
        self.is_non_optional_trait_slot_in(
            symbol,
            index,
            &self.fn_param_optional_slots,
            &self.fn_param_trait_slots,
            &self.fn_param_type_names,
        )
    }

    pub(super) fn is_non_optional_trait_method_param(&self, key: &str, index: usize) -> bool {
        self.is_non_optional_trait_slot_in(
            key,
            index,
            &self.method_param_optional_slots,
            &self.method_param_trait_slots,
            &self.method_param_type_names,
        )
    }

    pub(super) fn arg_needs_presence_narrowing(&self, arg: &HirExpr, ctx: &FunctionContext) -> bool {
        self.is_slot_yielding_array_accessor(arg)
            || self.yields_array_accessor(arg)
            || self.is_scalar_join_with_nil(arg)
            || matches!(arg.kind, HirExprKind::Local(i) if ctx.narrowed_view_payloads.contains_key(&i))
            || Self::tested_accessor_subject(arg, ctx).is_some()
            || self.guarded_sequence_inner(arg, ctx).is_some()
            || self.guarded_payload_inner(arg, ctx).is_some()
    }

    /// Gives each argument the form its declared slot takes, and refuses a
    /// direct `a.pop()` for a plain slot. `args_hir` is in slot order.
    pub(super) fn narrow_method_args_for_key(
        &mut self,
        key: &str,
        args_hir: &mut [HirExpr],
        ctx: &mut FunctionContext,
    ) -> LowerResult<()> {
        for (i, arg) in args_hir.iter_mut().enumerate() {
            if !self.arg_needs_presence_narrowing(arg, ctx) {
                continue;
            }
            let is_opt = self
                .method_param_optional_slots
                .get(key)
                .and_then(|slots| slots.get(i))
                .copied()
                .unwrap_or(false);
            let name = self.method_param_type_names.get(key).and_then(|names| names.get(i)?.as_deref());
            let inner = name.and_then(|n| self.lookup_type_resolving_alias(n));
            if is_opt || inner.is_some_and(|ty| self.is_optional_source_type(ty)) {
                let payload = inner.and_then(|ty| self.option_payload(ty)).or(inner);
                *arg = self.optional_slot_value(arg.clone(), payload, ctx);
            } else if self.is_non_optional_trait_method_param(key, i) {
                *arg = self.narrowed_value_for_trait_slot(arg.clone(), ctx);
            } else if let Some(slot_ty) = inner {
                self.reject_accessor_argument(slot_ty, arg, i, key)?;
                *arg = self.narrowed_value_for_slot(arg.clone(), slot_ty, ctx);
            }
        }
        Ok(())
    }

    pub(super) fn narrow_fn_args_for_symbol(
        &mut self,
        symbol: &str,
        fallback_symbol: Option<&str>,
        args_hir: &mut [HirExpr],
        ctx: &mut FunctionContext,
    ) -> LowerResult<()> {
        let key = if self.fn_param_type_names.contains_key(symbol) {
            symbol
        } else if let Some(fb) = fallback_symbol.filter(|fb| self.fn_param_type_names.contains_key(*fb)) {
            fb
        } else {
            symbol
        };
        let fn_params = self
            .imported_function_value_types
            .get(key)
            .and_then(|ty| match self.module.types.get(*ty) {
                Some(HirType::Function { params, .. }) => Some(params.clone()),
                _ => None,
            });
        for (i, arg) in args_hir.iter_mut().enumerate() {
            if !self.arg_needs_presence_narrowing(arg, ctx) {
                continue;
            }
            let is_opt = self
                .fn_param_optional_slots
                .get(key)
                .and_then(|slots| slots.get(i))
                .copied()
                .unwrap_or(false);
            let name = self.fn_param_type_names.get(key).and_then(|names| names.get(i)?.as_deref());
            let resolved_slot = name
                .and_then(|n| self.lookup_type_resolving_alias(n))
                .or_else(|| fn_params.as_ref().and_then(|p| p.get(i).copied()));
            if is_opt || resolved_slot.is_some_and(|ty| self.is_optional_source_type(ty)) {
                let payload = resolved_slot
                    .and_then(|ty| self.option_payload(ty))
                    .or(resolved_slot);
                *arg = self.optional_slot_value(arg.clone(), payload, ctx);
            } else if self.is_non_optional_trait_param(key, i) {
                *arg = self.narrowed_value_for_trait_slot(arg.clone(), ctx);
            } else if let Some(slot_ty) = resolved_slot {
                self.reject_accessor_argument(slot_ty, arg, i, key)?;
                *arg = self.narrowed_value_for_slot(arg.clone(), slot_ty, ctx);
            }
        }
        Ok(())
    }

    pub(super) fn lower_call(
        &mut self,
        callee: &Expr,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let call_expected_target = self.expected_target_type.take();
        let orig_callee = callee;
        let callee = match callee {
            Expr::GenericInst { expr, .. } => expr.as_ref(),
            other => other,
        };
        // `IDENT<types>(` is always a generic call (one parse rule), so a
        // comparison chain `a < xs[i] > (c)` arrives here as a generic call on
        // the value `a`. A local or parameter is never generic (a closure takes
        // no type arguments), so explicit type arguments on one are a compile
        // error, as in pure HIR (Fable ruling 2026-12-11 item 1).
        // A declared non-generic module function (`fn foo(x: i64)` called as
        // `foo<i64>(x)`) takes no type arguments either.
        if let (Expr::GenericInst { .. }, Expr::Identifier(name)) = (orig_callee, callee) {
            if self.explicit_type_args_on_value(name, ctx) {
                return Err(LowerError::Unsupported(
                    crate::hir::lower::explicit_type_args_on_value_message(name),
                ));
            }
        }
        if let Expr::GenericInst { type_args, .. } = orig_callee {
            if let Some(n) = crate::hir::lower::value_named_type_arg(type_args, &|n| ctx.lookup(n).is_some()) {
                return Err(LowerError::Unsupported(crate::hir::lower::type_arg_names_value_message(n)));
            }
        }
        // PAREN-FORM STRUCT SPREAD: `S(..base, field: v)`.
        // `Expr::StructSpread` is produced ONLY by `parse_arguments`, so an
        // argument list carrying one is a struct-update construction and never
        // an ordinary call. Split it out here rather than threading an
        // `Option<&Expr>` through every builtin branch below.
        if args.iter().any(|a| matches!(a.value, Expr::StructSpread(_))) {
            return self.lower_ctor_with_spread(callee, args, ctx);
        }
        // A direct call of a local closure that leaves out defaulted arguments.
        // Calls with named arguments skip this branch so nested `fn`s bind by
        // name (including defaults) below and function values hit the
        // compile-time `[E-NAMED-ARG-FUNCTION-VALUE]` refusal.
        if let Expr::Identifier(name) = callee {
            if args.iter().all(|a| a.name.is_none()) {
                let defaults = ctx.lookup(name).and_then(|slot| ctx.closure_param_defaults.get(&slot));
                if let Some(omitted) = defaults.and_then(|d| d.get(args.len()..)).filter(|d| !d.is_empty()) {
                    let positional = args.iter().all(|a| !matches!(a.value, Expr::Spread(_)));
                    let filled: Option<Vec<ast::Argument>> = omitted
                        .iter()
                        .map(|d| d.clone().filter(Self::is_constant_default).map(|d| ast::Argument::new(None, d)))
                        .collect();
                    if !positional {
                        return Err(LowerError::Unsupported(format!(
                            "call to closure `{name}` leaves out a defaulted argument beside a named or spread one; \
                             pass every argument by position"
                        )));
                    }
                    let Some(filled) = filled else {
                        return Err(LowerError::Unsupported(format!(
                            "call to closure `{name}` omits an argument whose default is not a call-site constant; \
                             pass the argument explicitly"
                        )));
                    };
                    let mut full_args = args.to_vec();
                    full_args.extend(filled);
                    self.expected_target_type = call_expected_target;
                    return self.lower_call(orig_callee, &full_args, ctx);
                }
            }
        }
        // Check for special builtins: generator, future, spawn, await, print, etc.
        if let Expr::Identifier(name) = callee {
            if let Some(erased) = self.lower_record_unit_ctor(name, args, ctx)? {
                return Ok(erased);
            }
            self.check_unit_call_args(name, args, ctx)?;
            if let Some((type_name, "new")) = name.rsplit_once('.') {
                if let Some(type_id) = self.module.types.lookup(type_name) {
                    if matches!(self.module.types.get(type_id), Some(HirType::Bitfield { .. })) {
                        return self.lower_bitfield_constructor(type_id, args, ctx);
                    }
                }
            }

            if let Some((type_name, member)) = name.split_once("::").or_else(|| name.split_once('.')) {
                if let Some(type_id) = self.static_enum_variant_type(type_name, member) {
                    return self.lower_static_enum_variant_call(type_name, member, type_id, args, ctx);
                }
            }

            // Short enum-constructor grammar: Some(x), None(), Ok(x), Err(x).
            // Lower these as regular calls to the bare constructor symbol so MIR
            // can canonicalize them into Option*/Result* instructions.
            match (name.as_str(), args.len()) {
                ("Some", 1) | ("Ok", 1) | ("Err", 1) | ("None", 0) => {
                    let func_hir = Box::new(HirExpr {
                        kind: HirExprKind::Global(name.clone()),
                        ty: TypeId::ANY,
                    });
                    let expected_some_float_inner = if name == "Some" {
                        call_expected_target
                            .and_then(|ty| {
                                self.option_payload(ty)
                                    .or_else(|| self.optional_enum_payload_inner(ty))
                            })
                            .filter(|inner| matches!(*inner, TypeId::F32 | TypeId::F64))
                    } else {
                        None
                    };
                    let mut args_hir = if let Some(inner) = expected_some_float_inner {
                        let prev = std::mem::replace(&mut self.expected_target_type, Some(inner));
                        let lowered = self.lower_call_args(args, ctx);
                        self.expected_target_type = prev;
                        lowered?
                    } else {
                        self.lower_call_args(args, ctx)?
                    };
                    if let Some(inner) = expected_some_float_inner {
                        if let Some(arg) = args_hir.pop() {
                            args_hir.push(self.coerce_numeric_for_float_slot(arg, inner));
                        }
                    }
                    // Keep an already-known function or nominal record payload
                    // on Some, including record variables and call results.
                    // Otherwise `Some(owned)` binds ANY and a later field read
                    // loses its authored record owner. Other shapes stay erased;
                    // no field-name or layout guessing may create an owner.
                    let payload_ty = args_hir.first().map(|p| p.ty);
                    let ty = match (name.as_str(), payload_ty) {
                        ("Some", Some(payload_ty))
                            // An array/dict LITERAL payload carries only a guessed element
                            // type (`Some([0])` later reassigned `Some([1.5])`, mixed pushes),
                            // so it stays erased; only a payload with a declared type (local,
                            // call, field) is evidence for `Option<T>`.
                            if !args_hir.first().is_some_and(|p| {
                                matches!(p.kind, HirExprKind::Array(_) | HirExprKind::Dict(_))
                                    || super::control::hir_value_is_weak_empty(p)
                            }) && matches!(self.module.types.get(payload_ty), Some(HirType::Function { .. } | HirType::Struct { .. } | HirType::Array { .. } | HirType::Dict { .. })) =>
                        {
                            self.module.types.register(HirType::Enum {
                                name: "Option".to_string(),
                                variants: vec![
                                    ("Some".to_string(), Some(vec![payload_ty])),
                                    ("None".to_string(), None),
                                ],
                                generic_params: vec!["T".to_string()],
                                is_generic_template: false,
                                type_bindings: std::collections::HashMap::from([("T".to_string(), payload_ty)]),
                            })
                        }
                        _ => TypeId::ANY,
                    };
                    return Ok(HirExpr {
                        kind: HirExprKind::Call {
                            func: func_hir,
                            args: args_hir,
                        },
                        ty,
                    });
                }
                _ => {}
            }

            // Check if this is a class/struct constructor call: ClassName(args)
            // Python-style construction: Service() calls the class constructor
            //
            // Primitive type names (str, text, int, bool, ...) are registered
            // in the type registry too, but a call on them is a CAST, not a
            // constructor. Building a StructInit for e.g. `str(5)` produced a
            // bogus one-field struct typed STRING which rt_string_concat
            // rejected (len=-1 → NIL), dropping `"x=" + str(5)` to empty (#66).
            // Skip primitives here so lower_utility_builtin lowers them as Cast.
            let ctor_ty = self.resolve_constructor_type(name);
            if let Some(struct_ty) = ctor_ty {
                return self.lower_resolved_constructor(name, struct_ty, args, ctx);
            } else if self.lenient_types
                && name.starts_with(|c: char| c.is_ascii_uppercase())
                && args.iter().any(|a| a.name.is_some())
            {
                // In lenient mode, uppercase identifier with named arguments is likely
                // a struct construction even if the type isn't in the registry.
                // Use TypeId::ANY since we don't have the actual type info.
                // Struct type is unresolved (ANY) here, so
                // lower_struct_init_fields falls back to source-order lowering
                // (its "unresolvable struct" branch) — same effective
                // behavior as before, just centralized through one helper.
                let provided: Vec<(Option<&str>, &Expr)> = args.iter().map(|a| (a.name.as_deref(), &a.value)).collect();
                let (fields_hir, binding) = self.lower_struct_init_fields(name, TypeId::ANY, &provided, None, ctx)?;
                return Ok(Self::finish_struct_init(TypeId::ANY, fields_hir, binding));
            }

            let builtin_name = self.resolve_function_alias(name).unwrap_or(name.as_str()).to_string();

            // Handle special async/generator builtins
            if let Some(result) = self.lower_async_builtin(&builtin_name, args, ctx)? {
                return Ok(result);
            }

            // Handle I/O builtins
            if let Some(result) = self.lower_io_builtin(&builtin_name, args, ctx)? {
                return Ok(result);
            }

            // Handle math/conversion builtins
            if let Some(result) = self.lower_utility_builtin(&builtin_name, args, ctx)? {
                return Ok(result);
            }

            // Handle the abort builtin
            if let Some(result) = self.lower_abort_builtin(&builtin_name, args, ctx)? {
                return Ok(result);
            }

            // Check for spawn/join/reply language builtins, unless shadowed by a
            // local, declared, imported, or aliased callable of the same name.
            // Bug: imported_spawn_binds_language_builtin_in_run_2026-12-01.
            let has_user_binding = ctx.lookup(name).is_some()
                || self.module_value_globals.contains(name)
                || self.declared_function_returns.contains_key(name)
                || self.imported_function_names.contains(name)
                || self
                    .resolve_import_alias(name)
                    .is_some_and(|resolved| {
                        self.declared_function_returns.contains_key(resolved)
                            || self.imported_function_names.contains(resolved)
                    })
                || self.flatten_call_site_candidates(name).is_some();

            // `len(x)` is `x.len()`. Without this it reached the generic runtime
            // call, whose untyped result was read as a tagged value: `len("abc")`
            // became nil.
            if builtin_name == "len"
                && args.len() == 1
                && args[0].name.is_none()
                && !has_user_binding
                && !self.extern_fn_names.contains(name)
            {
                return self.lower_method_call(&args[0].value, "len", &[], ctx);
            }

            // Check for spawn
            if name == BUILTIN_SPAWN && args.len() == 1 && !has_user_binding {
                return self.lower_spawn(&args[0].value, ctx);
            }

            // Check for send
            if name == BUILTIN_SEND
                && args.len() == 2
                && args.iter().all(|a| a.name.is_none())
                && !has_user_binding
                && !self.extern_fn_names.contains(name)
            {
                let actor_hir = self.lower_expr(&args[0].value, ctx)?;
                let message_hir = self.lower_expr(&args[1].value, ctx)?;
                return Ok(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "send".to_string(),
                        args: vec![actor_hir, message_hir],
                    },
                    ty: TypeId::NIL,
                });
            }

            // Check for recv
            if name == BUILTIN_RECV
                && args.is_empty()
                && args.iter().all(|a| a.name.is_none())
                && !has_user_binding
                && !self.extern_fn_names.contains(name)
            {
                return Ok(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "recv".to_string(),
                        args: vec![],
                    },
                    ty: TypeId::ANY,
                });
            }

            // Check for join
            if name == BUILTIN_JOIN && args.len() == 1 && !has_user_binding {
                let actor_hir = self.lower_expr(&args[0].value, ctx)?;
                return Ok(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "join".to_string(),
                        args: vec![actor_hir],
                    },
                    ty: TypeId::I64,
                });
            }

            // Check for reply
            if name == BUILTIN_REPLY && args.len() == 1 && !has_user_binding {
                let message_hir = self.lower_expr(&args[0].value, ctx)?;
                return Ok(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "reply".to_string(),
                        args: vec![message_hir],
                    },
                    ty: TypeId::NIL,
                });
            }

            // GPU intrinsics: gpu_global_id_x, gpu_local_id_x, gpu_syncthreads, etc.
            if let Some(gpu_result) = self.lower_gpu_function_intrinsic(name, args, ctx)? {
                return Ok(gpu_result);
            }

            // CTR-030-032: Check for impure function calls in contract expressions
            if ctx.contract_ctx.is_some() {
                self.check_contract_purity(name)?;
            }

            // Check for deprecated function usage
            if self.is_deprecated(name) {
                let message = self.deprecation_message(name).map(|s| s.to_string());
                let suggestion = self.find_non_deprecated_function_alternative(name);
                let span = if let Expr::Identifier(_) = callee {
                    // Use a dummy span for now - in a real implementation we'd get the actual span
                    Span::new(0, 0, 1, 1)
                } else {
                    Span::new(0, 0, 1, 1)
                };
                self.deprecation_warnings
                    .add(DeprecationWarning::function(span, name.clone(), message, suggestion));
            }
        }

        // Handle static method calls: ClassName.method(args)
        // This handles Expr::Path with 2 segments like Container.with_profile()
        if let Expr::Path(segments) = callee {
            if segments.len() == 2 {
                if self.active_fn_generic_params.iter().any(|p| p == &segments[0]) {
                    let args_hir = self.lower_call_args(args, ctx)?;
                    let trait_name = self
                        .active_fn_generic_bounds
                        .iter()
                        .find(|b| b.type_param == segments[0])
                        .and_then(|b| b.bounds.first().map(|tb| tb.trait_name.clone()));
                    return Ok(HirExpr {
                        kind: HirExprKind::TypeParamStaticCall {
                            type_param: segments[0].clone(),
                            trait_name,
                            method: segments[1].clone(),
                            args: args_hir,
                        },
                        ty: TypeId::ANY,
                    });
                }
                if let Some(prim_default) = (segments[1] == "default" && args.is_empty())
                    .then(|| Self::primitive_default_hir_expr(&segments[0]))
                    .flatten()
                {
                    return Ok(prim_default);
                }
                if let Some(type_id) = self.module.types.lookup(&segments[0]) {
                    if matches!(self.module.types.get(type_id), Some(HirType::Bitfield { .. })) && segments[1] == "new"
                    {
                        return self.lower_bitfield_constructor(type_id, args, ctx);
                    }
                }
                return self.lower_static_member_call_with_sugar(&segments[0], &segments[1], args, ctx);
            }
        }

        // Regular function call. A bare name the module both declares and
        // selectively imports is chosen by the arguments, not by name alone.
        let call_site_pick = match callee {
            Expr::Identifier(name) if ctx.lookup(name).is_none() => self
                .flatten_call_site_candidates(name)
                .map(|candidates| self.select_flatten_call_candidate(name, &candidates, args, ctx))
                .transpose()?,
            _ => None,
        };
        // A body-less `@extern("runtime", "rt_x")` alias binds the target the
        // CALLER's module sees (todo 1138), not a module-wide last-wins name.
        let call_site_pick = match (call_site_pick, callee) {
            (None, Expr::Identifier(name)) if ctx.lookup(name).is_none() => {
                self.owner_scoped_extern_alias(name)?.map(|decl| HirExpr {
                    kind: HirExprKind::Global(decl.target.clone()),
                    ty: decl.ret,
                })
            }
            (pick, _) => pick,
        };
        let mut func_hir = Box::new(match call_site_pick {
            Some(picked) => picked,
            None => {
                ctx.lowering_direct_callee = matches!(callee, Expr::Identifier(_));
                self.lower_expr(callee, ctx)?
            }
        });
        // Decision 35: a function value carries no parameter names in its type,
        // so named arguments on lambdas, `fn(..)` literals, aliases, callback
        // parameters, fields, list elements, or call results are refused at
        // compile time with `[E-NAMED-ARG-FUNCTION-VALUE]`. A nested `fn`
        // called by its own name stays allowed and is bound by name below.
        if let Some(named) = args.iter().find_map(|a| a.name.as_deref()) {
            if let Some(what) = self.function_value_named_arg_label(callee, &func_hir, ctx) {
                return Err(LowerError::Unsupported(
                    crate::hir::lower::named_arg_function_value_message(&what, named),
                ));
            }
        }
        // Direct call through a bound closure local (`val e = \x: x; api(e); e(2.5)`):
        // judge arguments and return type against the canonical bound signature.
        let mut bound_closure_call = None;
        if let HirExprKind::Local(local_idx) = func_hir.kind {
            let origin = ctx.canonical_fn_local(local_idx);
            if let Some(&bound_ty) = ctx.fn_local_resolved_sigs.get(&origin) {
                if matches!(self.module.types.get(bound_ty), Some(HirType::Function { .. })) {
                    bound_closure_call = Some((origin, func_hir.ty, bound_ty));
                    func_hir.ty = bound_ty;
                }
            }
        }
        // Preserve the resolved symbol even before its body has been lowered:
        // forward and recursive callees can still carry a scalar return type.
        // A local or parameter (`HirExprKind::Local`) shadows any global or
        // extern function of the same name: its return type comes strictly from
        // its own `HirType::Function` (or optional `Function`) annotation, else `ANY`.
        let ret_ty = match (&func_hir.kind, callee) {
            (HirExprKind::Local(_), _) => match self.module.types.get(func_hir.ty) {
                Some(HirType::Function { ret, .. }) => *ret,
                Some(HirType::Pointer { inner, .. }) => match self.module.types.get(*inner) {
                    Some(HirType::Function { ret, .. }) => *ret,
                    _ => TypeId::ANY,
                },
                Some(HirType::Enum { name, type_bindings, .. }) if name == "Option" => type_bindings
                    .get("T")
                    .and_then(|p| self.module.types.get(*p))
                    .and_then(|t| match t {
                        HirType::Function { ret, .. } => Some(*ret),
                        _ => None,
                    })
                    .unwrap_or(TypeId::ANY),
                _ => TypeId::ANY,
            },
            (HirExprKind::Global(symbol), Expr::Identifier(_)) => {
                self.call_return_type(&Expr::Identifier(symbol.clone()), func_hir.ty)
            }
            _ => self.call_return_type(callee, func_hir.ty),
        };
        let resolved_callee_symbol = match (&func_hir.kind, callee) {
            (HirExprKind::Local(_), _) => None,
            (HirExprKind::Global(symbol), Expr::Identifier(_)) => Some(symbol.as_str()),
            (_, Expr::Identifier(name)) => Some(name.as_str()),
            (HirExprKind::Global(symbol), _) => Some(symbol.as_str()),
            _ => None,
        };
        let ret_ty = match (&func_hir.kind, callee) {
            (HirExprKind::Local(_), _) => ret_ty,
            (_, Expr::Identifier(name)) => self.owner_scoped_extern_return(name).unwrap_or(ret_ty),
            _ => ret_ty,
        };
        let erased_ret_ty = ret_ty;
        // Only a callee that resolved to a global function has a generic
        // signature to instantiate: a local callable (lambda, fn-typed
        // parameter) that shadows a same-named function does not.
        let ret_ty = match &func_hir.kind {
            HirExprKind::Global(symbol) => {
                self.refine_generic_identity_return(orig_callee, Some(symbol.as_str()), args, ret_ty, ctx)
            }
            _ => ret_ty,
        };
        // Check the RESOLVED symbol, not the bare callee name: in a flattened
        // unit with a cross-module same-named collision, `func_hir.kind` may
        // carry a different (owner-mangled) symbol than `callee`'s bare text,
        // and `proven_nonescaping_functions`/other per-symbol sets below are
        // keyed by the symbol `lower_function` actually emitted
        // (`flatten_emitted_symbol`), not by the ambiguous bare name.
        let proven_nonescaping = resolved_callee_symbol
            .is_some_and(|symbol| self.proven_nonescaping_functions.contains(symbol))
            && !self.is_reference_type(ret_ty);
        // Foreign-callee out-param borrows live only for the call itself (bug
        // sffi_out_param_capability_violation_blocks_stage2_2026-08-27): a
        // `&mut` argument handed to an `extern fn` out-slot must not stay in
        // the capability env after the call, or the canonical retry/fallback
        // idiom — sequential disjoint re-borrows of the same local at later
        // extern calls — is rejected with "Aliasing violation: reference N
        // already has Exclusive capability". The snapshot wraps argument
        // lowering only: borrows acquired before the call remain active, and
        // two `&mut` of the same local inside ONE call's argument list still
        // conflict.
        let extern_callee_capability_checkpoint = if resolved_callee_symbol
            .is_some_and(|symbol| self.extern_fn_names.contains(symbol))
            || matches!(callee, Expr::Identifier(name) if self.extern_fn_names.contains(name))
        {
            Some(self.capability_env.clone())
        } else {
            None
        };
        // A lambda passed positionally OR by name to a fn-typed parameter takes
        // that parameter's declared callback param types AND its full
        // `fn(...) -> R` expected target type (so an optional result like
        // `fn([f64]) -> f64?` lifts a direct accessor body to `T?` instead of
        // bare `T`).
        // Bug: seed_jit_lambda_accessor_refused_for_optional_result_2026-12-24
        let callee_sig_ty = self.global_fn_value_type(&func_hir).unwrap_or(func_hir.ty);
        let callee_fn_param_types: Vec<Option<(TypeId, Vec<TypeId>)>> = match self.module.types.get(callee_sig_ty) {
            Some(HirType::Function { params, .. }) if args.iter().all(|a| a.name.is_none()) => params
                .clone()
                .into_iter()
                .map(|p| match self.module.types.get(p) {
                    Some(HirType::Function { params, .. }) => Some((p, params.clone())),
                    _ => None,
                })
                .collect(),
            Some(HirType::Function { params, .. }) if !args.iter().any(|a| matches!(a.value, Expr::Spread(_))) => {
                let param_fns: Vec<Option<(TypeId, Vec<TypeId>)>> = params
                    .clone()
                    .into_iter()
                    .map(|p| match self.module.types.get(p) {
                        Some(HirType::Function { params, .. }) => Some((p, params.clone())),
                        _ => None,
                    })
                    .collect();
                let mut by_source = vec![None; args.len()];
                if let (Expr::Identifier(name), HirExprKind::Global(symbol)) = (callee, &func_hir.kind) {
                    let names = self.fn_param_names.get(symbol).or_else(|| {
                        if self.own_declared_function_names.contains(name) {
                            return None;
                        }
                        self.current_file.as_ref().and_then(|path| {
                            self.imported_fn_param_names
                                .get(&crate::interpreter::normalize_path_key(path))?
                                .get(name)
                        })
                    });
                    if let Some(names) = names.cloned() {
                        if let Ok(slots) = Self::named_call_slots(name, &names, args, std::iter::repeat(())) {
                            for (i, slot) in slots.into_iter().enumerate() {
                                if let Some((source, ())) = slot {
                                    if let Some(Some(cb)) = param_fns.get(i) {
                                        by_source[source] = Some(cb.clone());
                                    }
                                }
                            }
                        }
                    }
                }
                by_source
            }
            _ => Vec::new(),
        };
        let has_typed_lambda_arg = args.iter().enumerate().any(|(i, a)| {
            matches!(a.value, Expr::Lambda { .. }) && matches!(callee_fn_param_types.get(i), Some(Some(_)))
        });
        let array_targets = self.literal_array_argument_targets(callee, &func_hir, args)?;
        let mut args_hir = if has_typed_lambda_arg || array_targets.iter().any(Option::is_some) {
            let capability_checkpoint = proven_nonescaping.then(|| self.capability_env.clone());
            let mut out = Vec::with_capacity(args.len());
            for (i, arg) in args.iter().enumerate() {
                match (&arg.value, callee_fn_param_types.get(i)) {
                    (
                        Expr::Lambda {
                            params,
                            body,
                            capture_all,
                            return_type,
                            ..
                        },
                        Some(Some((fn_param_ty, param_tys))),
                    ) => {
                        let fn_param_ty = *fn_param_ty;
                        let param_tys = param_tys.clone();
                        let saved = std::mem::replace(&mut self.expected_target_type, Some(fn_param_ty));
                        let res = self.lower_lambda_with_param_types(
                            params,
                            body,
                            *capture_all,
                            return_type.as_deref(),
                            ctx,
                            &param_tys,
                        );
                        self.expected_target_type = saved;
                        out.push(res?);
                    }
                    (_, _) if array_targets.get(i).copied().flatten().is_some() => {
                        let target_ty = array_targets[i];
                        let saved = std::mem::replace(&mut self.expected_target_type, target_ty);
                        let result = self.lower_expr(&arg.value, ctx);
                        self.expected_target_type = saved;
                        let lowered = result?;
                        let lowered = match target_ty {
                            Some(slot) => self.coerce_numeric_for_float_slot(lowered, slot),
                            None => lowered,
                        };
                        out.push(lowered);
                    }
                    _ => out.push(self.lower_expr(&arg.value, ctx)?),
                }
            }
            if let Some(checkpoint) = capability_checkpoint {
                self.capability_env = checkpoint;
            }
            out
        } else if proven_nonescaping {
            self.lower_nonescaping_call_args(args, ctx)?
        } else if matches!(callee, Expr::Identifier(name) if name == "array_sort_by")
            && matches!(args, [_, ast::Argument { value: Expr::Lambda { .. }, .. }])
        {
            let first = self.lower_expr(&args[0].value, ctx)?;
            let callback = if let (
                Some(HirType::Array { element, .. }),
                Expr::Lambda {
                    params,
                    body,
                    capture_all,
                    return_type,
                    ..
                },
            ) = (self.module.types.get(first.ty), &args[1].value)
            {
                let element = *element;
                self.lower_lambda_with_param_types(
                    params,
                    body,
                    *capture_all,
                    return_type.as_deref(),
                    ctx,
                    &[element, element],
                )?
            } else {
                self.lower_expr(&args[1].value, ctx)?
            };
            vec![first, callback]
        } else {
            self.lower_call_args(args, ctx)?
        };
        // A presence-narrowed name passed positionally takes the form its
        // parameter declares: the Option for `T?`, the payload for `T` or a
        // non-optional trait slot (whose `TypeId` is erased to `ANY`).
        let mut args_hir = if args.iter().all(|a| a.name.is_none() && !matches!(a.value, Expr::Spread(_)))
            && args_hir.iter().any(|a| self.arg_needs_presence_narrowing(a, ctx))
        {
            let callee_ty = self.global_fn_value_type(&func_hir).unwrap_or(func_hir.ty);
            let callee_symbol = match &func_hir.kind {
                HirExprKind::Global(symbol) => Some(symbol.as_str()),
                _ => None,
            };
            match self.module.types.get(callee_ty).cloned() {
                Some(HirType::Function { params, .. }) => args_hir
                    .into_iter()
                    .enumerate()
                    .map(|(i, arg)| {
                        if callee_symbol.is_some_and(|sym| self.is_non_optional_trait_param(sym, i)) {
                            self.narrowed_value_for_trait_slot(arg, ctx)
                        } else if let Some(&param) = params.get(i) {
                            self.narrowed_value_for_slot(arg, param, ctx)
                        } else {
                            arg
                        }
                    })
                    .collect(),
                _ => args_hir,
            }
        } else {
            args_hir
        };
        if let Some(checkpoint) = extern_callee_capability_checkpoint {
            self.capability_env = checkpoint;
        }
        // Decision 35: a nested `fn` called by its own name retains its
        // declared parameter names; reorder named arguments into slot order
        // (and fill any omitted constant defaults) once here so every lane
        // evaluates and binds them identically.
        let mut nested_fn_named_bound = false;
        if args.iter().any(|a| a.name.is_some()) && !args.iter().any(|a| matches!(a.value, Expr::Spread(_))) {
            if let (Expr::Identifier(name), HirExprKind::Local(local_idx)) = (callee, &func_hir.kind) {
                if let Some(names) = ctx.nested_fn_param_names.get(local_idx).cloned() {
                    let defaults = ctx.closure_param_defaults.get(local_idx).cloned().unwrap_or_default();
                    args_hir = self.bind_named_call_args(name, &names, &defaults, args, args_hir, ctx)?;
                    nested_fn_named_bound = true;
                }
            }
        }
        // todo 1123: a function value passed to a fn-typed parameter.
        {
            let callee_name = match callee {
                Expr::Identifier(name) => name.as_str(),
                _ => "the callee",
            };
            // A callee declared after this call is typed by its result here.
            let callee_ty = self.global_fn_value_type(&func_hir).unwrap_or(func_hir.ty);
            self.check_fn_value_call_args(callee_ty, args, &args_hir, callee_name, ctx)?;
            if let Some((origin, own_ty, bound_ty)) = bound_closure_call.filter(|(_, own, bound)| {
                own != bound || args_hir.iter().any(|arg| self.value_has_unproven_array(arg, ctx)
                    || matches!(self.module.types.get(arg.ty), Some(HirType::Array { .. })))
            }) {
                if !nested_fn_named_bound && args.iter().any(|arg| arg.name.is_some()) {
                    let names = ctx.fn_local_param_names.get(&origin).cloned().ok_or_else(|| {
                        LowerError::Unsupported(format!(
                            "{} type mismatch: parameter names of lambda `{callee_name}` are unknown",
                            crate::hir::lower::error::LOWERING_TYPE_ERROR_TAG,
                        ))
                    })?;
                    args_hir = self.bind_named_call_args(callee_name, &names, &[], args, args_hir, ctx)?;
                }
                self.check_bound_closure_call_args(own_ty, bound_ty, args, &args_hir, callee_name, ctx)?;
            }
        }

        // BOOL-ARG STATIC ADMISSION (doc/08_tracking/bug/bool_typed_parameter_accepts_non_bool_and_jit_corrupts_it_2026-08-04):
        // lowering-side mirror of the interpreter pre-scan in `bind_args`: a
        // literal non-bool argument at a `bool`-declared parameter of a
        // directly-named function is a lowering error, so the JIT lane cannot
        // re-tag it into a corrupt value. Existence probes (`x.?`), Option
        // payloads, and non-literal expressions keep the runtime PRESENCE
        // contract. Spreads are statically uncounted and keep the runtime
        // contract for every spread-touched slot.
        if let (Expr::Identifier(_), HirExprKind::Global(symbol)) = (callee, &func_hir.kind) {
            if let Some(slots) = self.fn_param_bool.get(symbol) {
                if !slots.is_empty() && !args.iter().any(|a| matches!(a.value, Expr::Spread(_))) {
                    let named: std::collections::HashSet<&str> =
                        args.iter().filter_map(|a| a.name.as_deref()).collect();
                    let names = self.fn_param_names.get(symbol);
                    let mut cursor = 0usize;
                    for arg in args {
                        let slot = match arg.name.as_deref() {
                            Some(n) => names.and_then(|ns| ns.iter().position(|p| p == n)),
                            None => {
                                // Advance past slots a named argument claimed.
                                while cursor < slots.len() {
                                    let claimed = names
                                        .and_then(|ns| ns.get(cursor))
                                        .map(|p| named.contains(p.as_str()))
                                        .unwrap_or(false);
                                    if !claimed {
                                        break;
                                    }
                                    cursor += 1;
                                }
                                let s = (cursor < slots.len()).then_some(cursor);
                                cursor += 1;
                                s
                            }
                        };
                        if let Some(i) = slot {
                            if slots[i] {
                                if let Some(kind) =
                                    crate::interpreter::interpreter_call::non_bool_literal_arg_kind(&arg.value)
                                {
                                    let pname = names
                                        .and_then(|ns| ns.get(i))
                                        .map(String::as_str)
                                        .unwrap_or("?");
                                    return Err(LowerError::Unsupported(format!(
                                        "type mismatch: parameter '{pname}' is declared 'bool' but the argument is a {kind} literal"
                                    )));
                                }
                            }
                        }
                    }
                }
            }
        }

        // Safe code never passes a literal `None` to a parameter that is not
        // declared `T?` (nil only inside `unsafe`; the empty value is an
        // Option). Checked against the callee's HIR parameter types, so it
        // covers imported functions without a new table, and only when some
        // positional argument IS a literal `None` (one scan of `args`).
        // Erased (`Any`) and type-parameter slots keep the runtime contract.
        if ctx.unsafe_depth == 0
            && args.iter().any(|a| a.name.is_none() && matches!(&a.value, Expr::Identifier(n) if n == "None"))
            && args.iter().all(|a| a.name.is_none() && !matches!(a.value, Expr::Spread(_)))
        {
            if let (Expr::Identifier(_), HirExprKind::Global(_)) = (callee, &func_hir.kind) {
                if let Some(HirType::Function { params, .. }) = self.module.types.get(func_hir.ty) {
                    let params = params.clone();
                    for (i, arg) in args.iter().enumerate() {
                        if !matches!(&arg.value, Expr::Identifier(n) if n == "None") {
                            continue;
                        }
                        let Some(&pty) = params.get(i) else { break };
                        let erased = matches!(
                            self.module.types.get(pty),
                            None | Some(HirType::Any) | Some(HirType::Nil) | Some(HirType::Void)
                        );
                        if !erased && !self.is_optional_source_type(pty) {
                            return Err(LowerError::Unsupported(format!(
                                "call to `{callee_name}` passes None to argument {} whose parameter is not declared optional (`T?`); \
                                 wrap the parameter type in `T?` or pass a value (nil only inside `unsafe`)",
                                i + 1,
                                callee_name = match callee { Expr::Identifier(n) => n.as_str(), _ => "?" }
                            )));
                        }
                    }
                }
            }
        }

        // M12 3b: fill omitted trailing arguments from the callee's parameter
        // defaults, for a directly-named free function called purely
        // positionally (same-module table first, then the importing file's
        // cross-module contract table). A default that cannot be materialised
        // at the call site is a compile error (`fill_omitted_default_args`):
        // codegen would otherwise pad the slot with tagged nil.
        // True once `args_hir` is known to be in declared slot order.
        let mut args_in_slot_order = nested_fn_named_bound || args.iter().all(|a| a.name.is_none());
        if let (Expr::Identifier(name), HirExprKind::Global(symbol)) = (callee, &func_hir.kind) {
            let own = self.own_declared_function_names.contains(name);
            let params = self.fn_param_defaults.get(symbol).or_else(|| {
                if own { return None; }
                self.current_file.as_ref().and_then(|path| {
                    self.imported_fn_param_defaults
                        .get(&crate::interpreter::normalize_path_key(path))
                        .and_then(|contracts| contracts.get(name))
                })
            }).cloned();
            if args.iter().all(|a| a.name.is_none()) {
                if let Some(params) = params {
                    self.fill_omitted_default_args(symbol, &params, &mut args_hir, ctx)?;
                    let names = self.fn_param_names.get(symbol).or_else(|| {
                        if own { return None; }
                        self.current_file.as_ref().and_then(|path| {
                            self.imported_fn_param_names
                                .get(&crate::interpreter::normalize_path_key(path))
                                .and_then(|contracts| contracts.get(name))
                        })
                    });
                    if let Some(names) = names {
                        let has_spread = args.iter().any(|a| matches!(a.value, Expr::Spread(_)));
                        let inject_flags = self.fn_inject_params.get(symbol).map(|v| v.as_slice());
                        Self::check_positional_call_arity_with_inject(
                            symbol,
                            names,
                            Some(&params),
                            inject_flags,
                            args_hir.len(),
                            has_spread,
                        )?;
                    }
                }
            } else if let Some(params) = params {
                // Named arguments: map every argument onto its declared slot
                // and fill the rest from constant defaults. Without this the
                // args were passed in source order with omitted slots left
                // unset (tagged nil) - bug
                // jit_layout_run_full_with_ports_nil_receiver (rc=139).
                let names = self.fn_param_names.get(symbol).or_else(|| {
                    if own { return None; }
                    self.current_file.as_ref().and_then(|path| {
                        self.imported_fn_param_names
                            .get(&crate::interpreter::normalize_path_key(path))
                            .and_then(|contracts| contracts.get(name))
                    })
                }).cloned();
                let Some(names) = names else {
                    return Err(LowerError::Unsupported(format!(
                        "call to `{symbol}` uses named arguments but its parameter names are unknown here; \
                         pass the arguments positionally"
                    )));
                };
                // Empty names = variadic callee: keep the legacy path.
                if !names.is_empty() {
                    args_hir = self.bind_named_call_args(symbol, &names, &params, args, args_hir, ctx)?;
                    args_in_slot_order = true;
                }
            }
        }

        // A function or type (constructor) value can never inhabit an
        // enum-typed parameter. Checked on the FINAL slot-ordered arguments
        // (after named binding and default fill); a named-argument call that
        // was not re-ordered above is skipped rather than checked against the
        // wrong slot. See `reject_callable_for_enum_slot`.
        if args_in_slot_order && !args.iter().any(|a| matches!(a.value, Expr::Spread(_))) {
            // The callee's HIR value type when it is already a `Function`;
            // otherwise (callee declared after the caller) the declared
            // parameter type names recorded for the resolved symbol.
            let slot_types: Vec<Option<TypeId>> = match self.module.types.get(func_hir.ty) {
                Some(HirType::Function { params, .. }) => params.iter().map(|p| Some(*p)).collect(),
                _ => match (callee, &func_hir.kind) {
                    (Expr::Identifier(_), HirExprKind::Global(symbol)) => self
                        .fn_param_type_names
                        .get(symbol)
                        .map(|names| {
                            names
                                .iter()
                                .map(|n| n.as_deref().and_then(|n| self.lookup_type_resolving_alias(n)))
                                .collect()
                        })
                        .unwrap_or_default(),
                    _ => Vec::new(),
                },
            };
            let callee_name = match callee {
                Expr::Identifier(n) => n.as_str(),
                _ => "?",
            };
            // The name row above drops a declared `?`; a forward callee's
            // `x: T?` slot accepts an unguarded `T?` binding.
            let is_forward_callee = !matches!(self.module.types.get(func_hir.ty), Some(HirType::Function { .. }));
            let callee_symbol = match (callee, &func_hir.kind) {
                (Expr::Identifier(_), HirExprKind::Global(symbol)) => Some(symbol.as_str()),
                _ => None,
            };
            let optional_slots = match callee_symbol {
                Some(symbol) if is_forward_callee => self.fn_param_optional_slots.get(symbol).cloned(),
                _ => None,
            };
            // Only now do named arguments (and forward-declared callees) have
            // the same order as the slots.
            if args_hir.iter().any(|a| self.arg_needs_presence_narrowing(a, ctx)) {
                for (i, arg) in args_hir.iter_mut().enumerate() {
                    let slot = slot_types.get(i).and_then(|s| *s);
                    let is_trait_slot = callee_symbol.is_some_and(|sym| self.is_non_optional_trait_param(sym, i));
                    let is_optional = is_forward_callee && optional_slots.as_ref().and_then(|s| s.get(i)).copied().unwrap_or(false);
                    if (slot.is_some() || is_optional || is_trait_slot) && self.arg_needs_presence_narrowing(arg, ctx) {
                        *arg = if is_optional {
                            self.optional_slot_value(arg.clone(), slot, ctx)
                        } else if is_trait_slot {
                            self.narrowed_value_for_trait_slot(arg.clone(), ctx)
                        } else if let Some(ty) = slot {
                            self.narrowed_value_for_slot(arg.clone(), ty, ctx)
                        } else {
                            arg.clone()
                        };
                    }
                }
            }
            let is_extern_callee = callee_symbol.is_some_and(|symbol| self.extern_fn_names.contains(symbol))
                || matches!(callee, Expr::Identifier(name) if self.extern_fn_names.contains(name));
            for (i, (arg, pty)) in args_hir.iter().zip(slot_types.iter()).enumerate() {
                if let Some(pty) = pty {
                    if !optional_slots.as_ref().and_then(|s| s.get(i)).copied().unwrap_or(false) {
                        self.check_optional_binding_argument(arg, *pty, callee_name, i, ctx)?;
                        self.reject_accessor_argument(*pty, arg, i, callee_name)?;
                        self.census_option_slot(*pty, arg, &format!("argument {} of `{callee_name}`", i + 1), ctx)?;
                    }
                    self.reject_callable_for_enum_slot(*pty, arg, &format!("argument {} of `{callee_name}`", i + 1))?;
                    self.reject_float_for_int_slot(*pty, arg, &format!("argument {} of `{callee_name}`", i + 1))?;
                    if !is_extern_callee {
                        self.reject_scalar_for_struct_slot(*pty, arg, &format!("argument {} of `{callee_name}`", i + 1), Some(ctx))?;
                    }
                    self.reject_out_of_range_literal(*pty, arg, &format!("argument {} of `{callee_name}`", i + 1))?;
                }
            }
            // Safe code never hands a value struct to a parameter declared
            // `any`: the erased slot has no static type to copy by, so the
            // JIT/native callee would alias the caller's block while the
            // interpreter copies (inside `unsafe` the aliasing stays, by
            // contract). Value-struct snapshots are made where the type is
            // statically known; `any` is the one place it never is.
            if ctx.unsafe_depth == 0 {
                if let (Expr::Identifier(name), HirExprKind::Global(symbol)) = (callee, &func_hir.kind) {
                    if let Some(names) = self.fn_param_type_names.get(symbol) {
                        for (i, arg) in args_hir.iter().enumerate() {
                            if names.get(i).and_then(|n| n.as_deref()) != Some("any") {
                                continue;
                            }
                            let Some(HirType::Struct { name: struct_name, .. }) = self.module.types.get(arg.ty) else {
                                continue;
                            };
                            if self.module.type_is_value_kind(struct_name) != Some(true) {
                                continue;
                            }
                            let message = format!(
                                "call to `{name}` passes a value struct (`{struct_name}`) to argument {} declared `any`; \
                                 an `any` slot cannot copy it, so the callee would alias the caller's value. Declare the parameter \
                                 as `{struct_name}` or a generic `T`, or call from `unsafe` (`any` is allowed only inside `unsafe`)",
                                i + 1
                            );
                            match any_value_struct_policy() {
                                AnyValueStructPolicy::Error => return Err(LowerError::Unsupported(format!("E-ANY-VALUE-STRUCT: {message}"))),
                                AnyValueStructPolicy::Warn => eprintln!("warning[E-ANY-VALUE-STRUCT]: {message}"),
                            }
                        }
                    }
                }
            }
            // A callee declared after the caller: its array parameter types
            // are not in the name row above, so check the recorded elements.
            if !matches!(self.module.types.get(func_hir.ty), Some(HirType::Function { .. })) {
                if let (Expr::Identifier(_), HirExprKind::Global(symbol)) = (callee, &func_hir.kind) {
                    if let Some(row) = self.fn_param_array_elems.get(symbol) {
                        self.reject_u8_arrays_in_row(row, None, &args_hir, callee_name)?;
                    }
                }
            }
        }

        // When co-compiled modules declare the same extern with differing
        // parameter types (e.g. `rt_tuple_get(i64, i64)` vs
        // `rt_tuple_get((i64, i64), i64)`), stamp the calling module's own
        // `HirType::Function` onto `func_hir.ty` so MIR's `callee_param_types`
        // uses this module's parameter slots rather than the last-wins flat
        // `extern_param_types` map.
        if let (HirExprKind::Global(symbol), Expr::Identifier(name)) = (&func_hir.kind, callee) {
            if symbol == name && self.extern_fn_names.contains(name) {
                if let Some(owner_fn_ty) = self.owner_scoped_extern_fn_type(name) {
                    func_hir.ty = owner_fn_ty;
                }
            }
        }

        // Prefer the declared return type for the named callee when we know it.
        // This keeps local variables initialized from imported/helper calls on a
        // concrete type path instead of degrading to ANY at the next field access.
        let call = HirExpr {
            kind: HirExprKind::Call {
                func: func_hir,
                args: args_hir,
            },
            ty: erased_ret_ty,
        };
        Ok(self.instantiate_generic_call(call, ret_ty))
    }

    /// `f(place)` for a parameter `p: &mut T`: the callee leaves the final value
    /// of `p` in the runtime's out slots, and the caller stores it into `place`
    /// after the call. A list or a value struct needs none of this: the callee
    /// writes the caller's own block.
    /// Human-readable label for a function-value callee that must refuse named
    /// arguments per Decision 35 (`[E-NAMED-ARG-FUNCTION-VALUE]`), or `None`
    /// when the callee is a declared function, nested `fn` called by its own
    /// name, or non-function callable object.
    fn function_value_named_arg_label(
        &self,
        callee: &Expr,
        func_hir: &HirExpr,
        ctx: &FunctionContext,
    ) -> Option<String> {
        let ty_is_function_value = |ty: TypeId| -> bool {
            if ty == TypeId::ANY {
                return true;
            }
            match self.module.types.get(ty) {
                Some(HirType::Function { .. }) => true,
                Some(HirType::Pointer { inner, .. }) => {
                    matches!(self.module.types.get(*inner), Some(HirType::Function { .. }))
                }
                Some(HirType::Enum { name, type_bindings, .. }) if name == "Option" => type_bindings
                    .get("T")
                    .and_then(|p| self.module.types.get(*p))
                    .is_some_and(|t| matches!(t, HirType::Function { .. })),
                _ => false,
            }
        };
        match &func_hir.kind {
            HirExprKind::Lambda { .. } => Some("a lambda".to_string()),
            HirExprKind::Local(local_idx) => {
                if matches!(callee, Expr::Identifier(_)) && ctx.nested_fn_param_names.contains_key(local_idx) {
                    return None;
                }
                let origin = ctx.canonical_fn_local(*local_idx);
                let is_fn_val = ty_is_function_value(func_hir.ty)
                    || ctx.fn_local_resolved_sigs.contains_key(&origin)
                    || ctx.fn_local_param_names.contains_key(&origin)
                    || ctx.closure_param_defaults.contains_key(local_idx)
                    || ctx.stable_named_fn_locals.contains(local_idx);
                if !is_fn_val {
                    return None;
                }
                match callee {
                    Expr::Identifier(name) => Some(format!("`{name}`")),
                    _ => Some("the function value".to_string()),
                }
            }
            HirExprKind::Global(symbol) => {
                if !self.module_value_globals.contains(symbol) {
                    return None;
                }
                if !ty_is_function_value(func_hir.ty) && !self.global_init_functions.contains_key(symbol) {
                    return None;
                }
                match callee {
                    Expr::Identifier(name) => Some(format!("`{name}`")),
                    _ => Some(format!("`{symbol}`")),
                }
            }
            HirExprKind::Index { .. } => {
                if !ty_is_function_value(func_hir.ty) {
                    return None;
                }
                Some("an element".to_string())
            }
            HirExprKind::FieldAccess { .. } => {
                if !ty_is_function_value(func_hir.ty) {
                    return None;
                }
                match callee {
                    Expr::FieldAccess { field, .. } => Some(format!("the field `{field}`")),
                    _ => Some("the field".to_string()),
                }
            }
            HirExprKind::Call { .. } | HirExprKind::MethodCall { .. } => {
                if !ty_is_function_value(func_hir.ty) {
                    return None;
                }
                Some("a call result".to_string())
            }
            _ => {
                if !ty_is_function_value(func_hir.ty) {
                    return None;
                }
                Some("the function value".to_string())
            }
        }
    }

    /// `HirType::Function` type of a callable struct field (`holder.cb`), if
    /// `call`'s receiver is a struct whose field named `method` holds a function.
    pub(super) fn callable_struct_field_fn_type(&self, receiver: &HirExpr, method: &str) -> Option<TypeId> {
        let mut owner = receiver.ty;
        while let Some(HirType::Pointer { inner, .. }) = self.module.types.get(owner) {
            owner = *inner;
        }
        let Some(HirType::Struct { fields, .. }) = self.module.types.get(owner) else {
            return None;
        };
        let (_, field_ty) = fields.iter().find(|(field_name, _)| field_name == method)?;
        matches!(self.module.types.get(*field_ty), Some(HirType::Function { .. })).then_some(*field_ty)
    }

    pub(super) fn write_back_borrowed_args(&mut self, mut call: HirExpr, ctx: &mut FunctionContext) -> HirExpr {
        let row = self.borrowed_params_of_call(&call, ctx);
        // The position of the first argument among the callee's parameters.
        // Callable struct fields (`holder.cb(n)`) carry no `self` argument.
        let (first, args) = match &mut call.kind {
            HirExprKind::Call { args, .. } => (0, args),
            HirExprKind::MethodCall { receiver, method, args, .. } => {
                let is_field = self.callable_struct_field_fn_type(receiver, method).is_some();
                (if is_field { 0 } else { 1 }, args)
            }
            _ => return call,
        };
        let mut stores = Vec::new();
        for (index, (arg, borrowed)) in args.iter_mut().zip(row).enumerate() {
            let Some(borrowed) = borrowed else {
                continue;
            };
            let place = match &mut arg.kind {
                HirExprKind::Ref(place) => place.as_mut(),
                _ => arg,
            };
            if self.borrow_writes_in_place(&borrowed, place.ty) {
                continue;
            }
            if let Some(target) = Self::place_again(place, ctx) {
                let ty = target.ty;
                stores.push(HirStmt::Assign {
                    target,
                    value: HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_mut_param_take".to_string(),
                            args: vec![HirExpr {
                                kind: HirExprKind::Integer((first + index) as i64),
                                ty: TypeId::I64,
                            }],
                        },
                        ty,
                    },
                });
            }
        }
        if stores.is_empty() {
            return call;
        }
        let ty = call.ty;
        if ty == TypeId::VOID {
            stores.insert(0, HirStmt::Expr(call));
        } else {
            let local_index = ctx.add_local(
                format!("$borrowed_result_{}", ctx.locals.len()),
                ty,
                simple_parser::ast::Mutability::Immutable,
            );
            stores.insert(
                0,
                HirStmt::Let {
                    local_index,
                    ty,
                    value: Some(call),
                },
            );
            stores.push(HirStmt::Expr(HirExpr {
                kind: HirExprKind::Local(local_index),
                ty,
            }));
        }
        HirExpr {
            kind: HirExprKind::Block(stores),
            ty,
        }
    }

    /// The `&mut` parameters of the callee, one entry per argument (see
    /// `fn_param_borrowed`). Empty for an extern function or an unknown callee.
    fn borrowed_params_of_call(&self, call: &HirExpr, ctx: &FunctionContext) -> Vec<Option<BorrowedParam>> {
        match &call.kind {
            HirExprKind::Call { func, args } => {
                let HirExprKind::Global(symbol) = &func.kind else {
                    return self
                        .fn_type_borrowed_params
                        .get(&func.ty)
                        .cloned()
                        .unwrap_or_default();
                };
                if self.extern_fn_names.contains(symbol) {
                    return Vec::new();
                }
                if let Some(project) = self.project_borrowed_params.as_ref() {
                    if let Some(row) = project.functions.get(symbol) {
                        return row.clone();
                    }
                    if !self.own_declared_function_names.contains(symbol) {
                        if let Some(mangled) = self.qualified_import_functions.as_ref().and_then(|m| m.get(symbol)) {
                            if let Some(row) = project.functions.get(mangled) {
                                return row.clone();
                            }
                        }
                    }
                }
                if let Some(row) = self.fn_param_borrowed.get(symbol) {
                    return row.clone();
                }
                if let Some(row) = self.method_param_borrowed.get(symbol) {
                    let mut row = row.clone();
                    // An instance method called by name takes `self` first.
                    if args.len() == row.len() + 1 {
                        row.insert(0, None);
                    }
                    return row;
                }
                Vec::new()
            }
            HirExprKind::MethodCall { receiver, method, .. } => {
                if let Some(field_fn_ty) = self.callable_struct_field_fn_type(receiver, method) {
                    return self
                        .fn_type_borrowed_params
                        .get(&field_fn_ty)
                        .cloned()
                        .unwrap_or_default();
                }
                let mut owner = receiver.ty;
                while let Some(HirType::Pointer { inner, .. }) = self.module.types.get(owner) {
                    owner = *inner;
                }
                let Some(HirType::Struct { name, .. } | HirType::Enum { name, .. }) = self.module.types.get(owner) else {
                    if let Some((trait_name, _, _)) = self.trait_method_param_rows(receiver, method, ctx) {
                        let bare = trait_name.rsplit('.').next().unwrap_or(&trait_name);
                        return self
                            .method_param_borrowed
                            .get(&format!("{bare}.{method}"))
                            .cloned()
                            .unwrap_or_default();
                    }
                    return Vec::new();
                };
                let bare = name.rsplit('.').next().unwrap_or(name);
                self.method_param_borrowed
                    .get(&format!("{bare}.{method}"))
                    .cloned()
                    .unwrap_or_default()
            }
            _ => Vec::new(),
        }
    }

    /// A list or a value struct: the callee's parameter is the caller's block.
    /// The declaration of the callee says so too, for a `ty` that is unknown
    /// here (a struct that this file does not import).
    fn borrow_writes_in_place(&self, borrowed: &BorrowedParam, ty: TypeId) -> bool {
        let declared = match borrowed {
            BorrowedParam::Generic | BorrowedParam::WriteBack => return false,
            BorrowedParam::List | BorrowedParam::InPlace => return true,
            BorrowedParam::Named(name) => {
                let local_resolved = self.module.type_is_value_kind(name).or_else(|| {
                    self.module.types.lookup(name).and_then(|tid| match self.module.types.get(tid) {
                        Some(HirType::Array { .. }) => Some(true),
                        Some(HirType::Struct { name: target, .. }) => self.module.type_is_value_kind(target),
                        _ => None,
                    })
                });
                let project = self
                    .project_borrowed_params
                    .as_ref()
                    .and_then(|project| project.value_kinds.get(name))
                    .copied();
                local_resolved.or(project) == Some(true)
            }
            BorrowedParam::Other => false,
        };
        declared || match self.module.types.get(ty) {
            Some(HirType::Array { .. }) => true,
            Some(HirType::Struct { name, .. }) => self.module.type_is_value_kind(name) == Some(true),
            _ => false,
        }
    }

    /// `place` once more, as the target of a store after the call. An index is
    /// evaluated once: `place` keeps its value in a local. `None` when `place`
    /// is no variable, field or element.
    fn place_again(place: &mut HirExpr, ctx: &mut FunctionContext) -> Option<HirExpr> {
        let ty = place.ty;
        let kind = match &mut place.kind {
            HirExprKind::Local(_) | HirExprKind::Global(_) => return Some(place.clone()),
            HirExprKind::FieldAccess { receiver, field_index } => HirExprKind::FieldAccess {
                receiver: Box::new(Self::place_again(receiver, ctx)?),
                field_index: *field_index,
            },
            HirExprKind::Index { receiver, index } => {
                let receiver = Box::new(Self::place_again(receiver, ctx)?);
                if !matches!(index.kind, HirExprKind::Integer(_) | HirExprKind::String(_)) {
                    let index_ty = index.ty;
                    let local_idx = ctx.add_local(
                        format!("$borrowed_index_{}", ctx.locals.len()),
                        index_ty,
                        simple_parser::ast::Mutability::Immutable,
                    );
                    let value = std::mem::replace(
                        index.as_mut(),
                        HirExpr {
                            kind: HirExprKind::Nil,
                            ty: TypeId::NIL,
                        },
                    );
                    let local = HirExpr {
                        kind: HirExprKind::Local(local_idx),
                        ty: index_ty,
                    };
                    **index = HirExpr {
                        kind: HirExprKind::LetIn {
                            local_idx,
                            value: Box::new(value),
                            body: Box::new(local.clone()),
                        },
                        ty: index_ty,
                    };
                    return Some(HirExpr {
                        kind: HirExprKind::Index {
                            receiver,
                            index: Box::new(local),
                        },
                        ty,
                    });
                }
                HirExprKind::Index {
                    receiver,
                    index: index.clone(),
                }
            }
            _ => return None,
        };
        Some(HirExpr { kind, ty })
    }

    /// Check only proven optional locals at their final argument position.
    /// An immutable match binding or local can carry an absent value even
    /// when the enclosing variant matched. Guarded views use the payload.
    fn check_optional_binding_argument(
        &self,
        arg: &HirExpr,
        expected: TypeId,
        callee: &str,
        position: usize,
        ctx: &FunctionContext,
    ) -> LowerResult<()> {
        let HirExprKind::Local(index) = arg.kind else { return Ok(()) };
        let Some(arg_inner) = self.module.types.optional_inner(arg.ty) else {
            return Ok(());
        };
        if ctx.unsafe_depth != 0
            || (arg_inner != expected && !self.module.types.same_declared_type(arg_inner, expected))
            || ctx.presence_guarded.contains(&index)
            || ctx.narrowed_view_payloads.contains_key(&index)
            || !ctx.locals.get(index).is_some_and(|local| local.mutability == simple_parser::ast::Mutability::Immutable)
        {
            return Ok(());
        }
        let name: String = match self.module.types.get(expected) {
            Some(HirType::Struct { name, .. } | HirType::Enum { name, .. }) => name.clone(),
            Some(HirType::Int { bits, signedness }) => {
                let prefix = if matches!(signedness, crate::hir::Signedness::Unsigned) { "u" } else { "i" };
                format!("{prefix}{bits}")
            }
            Some(HirType::Float { bits }) => format!("f{bits}"),
            Some(HirType::Bool) => "bool".to_string(),
            Some(HirType::Char) => "char".to_string(),
            Some(HirType::String) => "text".to_string(),
            _ => return Ok(()),
        };
        Err(LowerError::Unsupported(format!(
            "{} E-OPTION-ARG: argument {} of `{callee}` expected `{name}`, found `{name}?` without a presence guard",
            crate::hir::LOWERING_TYPE_ERROR_TAG,
            position + 1,
        )))
    }

    /// Reject a function or type (constructor) value bound to an enum-typed
    /// slot: a free-function parameter, a typed `val`/`var`, or a field of a
    /// class declared in the same file (method arguments are not covered: no
    /// resolved parameter list at that HIR site). Such a value can never be an enum value, but the JIT used to
    /// accept it and then `match` silently fell to `case _:` (or a
    /// `case Some(V):` arm over `T?` matched it outright). Bug:
    /// doc/08_tracking/bug/match_on_callable_scrutinee_silently_takes_first_arm_2026-11-14.md
    ///
    /// Deliberately narrow, because the seed's aggregate typing is not
    /// authoritative (see `validate_declared_return_type`): it fires only when
    /// the slot is a user enum (also through `T?`; never `Option`/`Result`)
    /// and the value is either typed `Function` or is a bare reference to a
    /// type name (`Global("Vec4f")` typed as struct/enum `Vec4f`, which is how
    /// a class name used as a value lowers). Struct-typed locals and every
    /// erased slot keep the existing contract.
    pub(crate) fn reject_callable_for_enum_slot(
        &self,
        expected: TypeId,
        value: &HirExpr,
        slot: &str,
    ) -> LowerResult<()> {
        let slot_ty = self.module.types.optional_inner(expected).unwrap_or(expected);
        let enum_name = match self.module.types.get(slot_ty) {
            Some(HirType::Enum { name, .. }) if name != "Option" && name != "Result" => name.clone(),
            _ => return Ok(()),
        };
        let found = match (&value.kind, self.module.types.get(value.ty)) {
            (_, Some(HirType::Function { .. })) => match &value.kind {
                HirExprKind::Global(symbol) => format!("the function `{symbol}`"),
                _ => "a function value".to_string(),
            },
            (HirExprKind::Global(symbol), Some(HirType::Struct { name, .. })) if Self::names_type(symbol, name) => {
                format!("the type `{name}` (a constructor value, not an instance)")
            }
            (HirExprKind::Global(symbol), Some(HirType::Enum { name, .. })) if Self::names_type(symbol, name) => {
                format!("the enum type `{name}` itself, not one of its variants")
            }
            _ => return Ok(()),
        };
        Err(LowerError::Unsupported(format!(
            "type mismatch: {slot} is declared as enum `{enum_name}` but receives {found}; \
             a function or type value can never be an enum value"
        )))
    }

    /// `symbol` is a bare reference to the type `type_name` (possibly
    /// module-qualified with `.` on either side), not a variable that holds
    /// one. A `::` path is an enum variant (`Kind::I8`, and `Token::Token` for
    /// a variant spelled like its enum), never a type reference.
    fn names_type(symbol: &str, type_name: &str) -> bool {
        if symbol.contains("::") {
            return false;
        }
        let tail = |s: &str| s.rsplit('.').next().unwrap_or(s).to_string();
        symbol == type_name || tail(symbol) == tail(type_name)
    }

    /// Map a call that uses named arguments onto the callee's declared slots.
    /// Positional arguments fill slots 0..n, each named argument fills the
    /// slot of the same name, and every remaining slot takes its constant
    /// default (lowered in the caller, once). A required slot left unfilled,
    /// an unknown or duplicated name, or a non-constant default is a hard
    /// lowering error - never an unset slot that codegen pads with nil.
    /// Arguments are passed in declared slot order.
    pub(super) fn bind_named_call_args(
        &mut self,
        callee: &str,
        names: &[String],
        defaults: &[Option<Expr>],
        args: &[ast::Argument],
        args_hir: Vec<HirExpr>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<Vec<HirExpr>> {
        let slots = Self::named_call_slots(callee, names, args, args_hir)?;
        let mut out = Vec::with_capacity(slots.len());
        let mut sources: Vec<Option<usize>> = Vec::with_capacity(slots.len());
        for (index, slot) in slots.into_iter().enumerate() {
            sources.push(slot.as_ref().map(|(src, _)| *src));
            match slot {
                Some((_, hir)) => out.push(hir),
                None => match defaults.get(index).and_then(|d| d.as_ref()) {
                    Some(expr) if self.is_fillable_default(callee, expr) => {
                        out.push(self.lower_default_expr_in_callee_scope(callee, expr, ctx)?)
                    }
                    Some(_) => {
                        return Err(LowerError::Unsupported(format!(
                            "call to `{callee}` omits argument {} whose default is not a call-site constant; \
                             a cross-module/native call cannot evaluate it, pass the argument explicitly",
                            index + 1
                        )));
                    }
                    None => {
                        return Err(LowerError::Unsupported(format!(
                            "call to `{callee}` omits required argument {} (`{}`)",
                            index + 1, names[index]
                        )));
                    }
                },
            }
        }
        Ok(self.keep_source_evaluation_order(out, &sources, ctx))
    }

    /// The slot-ordered arguments of `bind_named_call_args` are EVALUATED in
    /// slot order, but the interpreter evaluates them in SOURCE order before
    /// binding by name (`w.m(b: next(), a: next())` is a=2, b=1). Where the
    /// two orders could observe each other, bind the source-earlier
    /// arguments to `LetIn` temporaries in source order first.
    ///
    /// Each argument is inert (literal, immutable local: nothing can change
    /// it), pure (also a `var` local, global, field chain or literal
    /// constructor of pure parts: reads, no effect) or impure. Two arguments
    /// whose order flips conflict unless one is inert or both are pure.
    /// With no conflict the call is returned unchanged (the common case, so
    /// codegen is identical). Otherwise every non-inert argument up to the
    /// last overtaken one is bound, in source order; the rest stay inline in
    /// their slots, after the bound ones, already in source order.
    ///
    /// The bindings wrap slot 0, the first argument the call evaluates, so
    /// they still run after the receiver of a method call. A constructor
    /// literal (`Pt(x: next())`) binds its fields, not itself, so it stays
    /// the direct argument the unbound-temporary release frees (todo 611);
    /// bindings that land in a slot-0 literal or direct call go inside its
    /// first operand for the same reason. Any other bound class value (an
    /// overtaken fresh-factory call, an overtaken `var` class local) is a
    /// `LetIn` local or mention, which no object release proof admits: it
    /// leaks, it is never freed twice
    /// (jit_named_method_args_bound_by_position_2026-12-02).
    fn keep_source_evaluation_order(
        &self,
        mut out: Vec<HirExpr>,
        sources: &[Option<usize>],
        ctx: &mut FunctionContext,
    ) -> Vec<HirExpr> {
        #[derive(Clone, Copy, PartialEq)]
        enum Effect {
            Inert,
            Pure,
            Impure,
        }
        fn effect(e: &HirExpr, ctx: &FunctionContext) -> Effect {
            match &e.kind {
                HirExprKind::Integer(_)
                | HirExprKind::Float(_)
                | HirExprKind::String(_)
                | HirExprKind::Bool(_)
                | HirExprKind::Nil => Effect::Inert,
                HirExprKind::Local(i) => match ctx.locals.get(*i) {
                    Some(l) if !l.is_mutable() => Effect::Inert,
                    _ => Effect::Pure,
                },
                // A closure value is built, never run, here.
                HirExprKind::Global(_) | HirExprKind::Lambda { .. } => Effect::Pure,
                HirExprKind::FieldAccess { receiver, .. } => match effect(receiver, ctx) {
                    Effect::Impure => Effect::Impure,
                    _ => Effect::Pure,
                },
                HirExprKind::StructInit { fields, .. } => {
                    if fields.iter().all(|f| effect(f, ctx) != Effect::Impure) {
                        Effect::Pure
                    } else {
                        Effect::Impure
                    }
                }
                _ => Effect::Impure,
            }
        }
        // (source index, slot) of every explicit argument.
        let placed: Vec<(usize, usize)> =
            sources.iter().enumerate().filter_map(|(slot, src)| src.map(|s| (s, slot))).collect();
        let effects: Vec<Effect> = out.iter().map(|e| effect(e, ctx)).collect();
        let conflict = |a: usize, b: usize| {
            let (ea, eb) = (effects[a], effects[b]);
            ea != Effect::Inert && eb != Effect::Inert && !(ea == Effect::Pure && eb == Effect::Pure)
        };
        // Highest source index overtaken by a conflicting later argument.
        let mut last_overtaken: Option<usize> = None;
        for &(si, slot_i) in &placed {
            for &(sj, slot_j) in &placed {
                if si < sj && slot_i > slot_j && conflict(slot_i, slot_j) {
                    last_overtaken = Some(last_overtaken.map_or(si, |m: usize| m.max(si)));
                }
            }
        }
        let Some(last) = last_overtaken else {
            return out;
        };
        let mut hoist: Vec<(usize, usize)> = placed
            .into_iter()
            .filter(|&(src, slot)| src <= last && effects[slot] != Effect::Inert)
            .collect();
        hoist.sort();
        // Bind `e` (a constructor literal: its non-inert fields, so the
        // literal itself stays a direct argument the todo 611 release
        // still frees) and return what takes its place.
        fn bind(e: HirExpr, ctx: &mut FunctionContext, bindings: &mut Vec<(usize, HirExpr)>) -> HirExpr {
            if effect(&e, ctx) == Effect::Inert {
                return e;
            }
            if let HirExprKind::StructInit { ty, fields } = e.kind {
                let fields = fields.into_iter().map(|f| bind(f, ctx, bindings)).collect();
                return HirExpr { kind: HirExprKind::StructInit { ty, fields }, ty: e.ty };
            }
            let ty = e.ty;
            let local_idx = ctx.add_local(
                format!("$named_arg_{}", ctx.locals.len()),
                ty,
                simple_parser::ast::Mutability::Immutable,
            );
            bindings.push((local_idx, e));
            HirExpr { kind: HirExprKind::Local(local_idx), ty }
        }
        // Run the bindings before everything else `e` evaluates: inside
        // the first field of a constructor literal (fields are evaluated
        // before the allocation, which stays the literal's last
        // instruction), else around `e`.
        fn wrap_first(e: HirExpr, bindings: Vec<(usize, HirExpr)>) -> HirExpr {
            match e.kind {
                HirExprKind::StructInit { ty, mut fields } if !fields.is_empty() => {
                    let head = fields.remove(0);
                    fields.insert(0, wrap_first(head, bindings));
                    HirExpr { kind: HirExprKind::StructInit { ty, fields }, ty: e.ty }
                }
                // Likewise the first argument of a direct call, so a
                // fresh-factory call in slot 0 stays a direct argument.
                HirExprKind::Call { func, mut args }
                    if !args.is_empty() && matches!(func.kind, HirExprKind::Global(_)) =>
                {
                    let head = args.remove(0);
                    args.insert(0, wrap_first(head, bindings));
                    HirExpr { kind: HirExprKind::Call { func, args }, ty: e.ty }
                }
                kind => {
                    let ty = e.ty;
                    bindings.into_iter().rev().fold(HirExpr { kind, ty }, |body, (local_idx, value)| HirExpr {
                        kind: HirExprKind::LetIn {
                            local_idx,
                            value: Box::new(value),
                            body: Box::new(body),
                        },
                        ty,
                    })
                }
            }
        }
        let mut bindings: Vec<(usize, HirExpr)> = Vec::with_capacity(hoist.len());
        for (_, slot) in hoist {
            let arg = std::mem::replace(&mut out[slot], HirExpr { kind: HirExprKind::Nil, ty: TypeId::NIL });
            out[slot] = bind(arg, ctx, &mut bindings);
        }
        if !bindings.is_empty() {
            let first = std::mem::replace(&mut out[0], HirExpr { kind: HirExprKind::Nil, ty: TypeId::NIL });
            out[0] = wrap_first(first, bindings);
        }
        out
    }

    /// Append the callee's default for every omitted trailing positional
    /// argument. Defaults are lowered in the CALLER, left to right, once per
    /// call, after all explicit arguments - so only self-contained constant
    /// expressions (`is_constant_default`) are admitted: they cannot name
    /// caller-scope locals, sibling parameters, or callee-module globals the
    /// caller may not import. Any other omitted default is a compile error
    /// rather than an unfilled slot, because native codegen pads a missing
    /// argument with tagged nil and the callee then reads garbage (bug class:
    /// stage3 `lower_module` SIGSEGV on an omitted `[MirFunction] = []`).
    /// A slot without a default (a required parameter) stops the fill and is
    /// left to arity checking.
    pub(super) fn check_positional_call_arity(
        callee: &str,
        names: &[String],
        defaults: Option<&[Option<Expr>]>,
        provided_len: usize,
        has_spread: bool,
    ) -> LowerResult<()> {
        Self::check_positional_call_arity_with_inject(callee, names, defaults, None, provided_len, has_spread)
    }

    pub(super) fn check_positional_call_arity_with_inject(
        callee: &str,
        names: &[String],
        defaults: Option<&[Option<Expr>]>,
        inject_flags: Option<&[bool]>,
        provided_len: usize,
        has_spread: bool,
    ) -> LowerResult<()> {
        if has_spread {
            return Ok(());
        }
        let expected_len = names.len();
        if let Some(d) = defaults {
            if d.len() != expected_len {
                return Ok(());
            }
        }
        if provided_len > expected_len {
            return Err(LowerError::Unsupported(format!(
                "function '{callee}' accepts at most {expected_len} argument(s), but {provided_len} were provided"
            )));
        }
        if provided_len < expected_len {
            let mut missing: Vec<&str> = Vec::new();
            for (idx, name) in names.iter().enumerate().skip(provided_len) {
                let has_default = defaults
                    .and_then(|d| d.get(idx))
                    .is_some_and(Option::is_some);
                let is_injected = inject_flags
                    .and_then(|flags| flags.get(idx))
                    .copied()
                    .unwrap_or(false);
                if !has_default && !is_injected {
                    missing.push(name.as_str());
                }
            }
            if !missing.is_empty() {
                return Err(LowerError::Unsupported(format!(
                    "function '{callee}' requires argument(s) {}, but {provided_len} were provided",
                    missing.join(", ")
                )));
            }
        }
        Ok(())
    }

    pub(super) fn fill_omitted_default_args(
        &mut self,
        callee: &str,
        defaults: &[Option<Expr>],
        args_hir: &mut Vec<HirExpr>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<()> {
        let first_omitted = args_hir.len();
        for (index, slot) in defaults.iter().enumerate().skip(first_omitted) {
            match slot {
                Some(expr) if self.is_fillable_default(callee, expr) => {
                    let lowered = self.lower_default_expr_in_callee_scope(callee, expr, ctx)?;
                    args_hir.push(lowered);
                }
                Some(_) => {
                    return Err(LowerError::Unsupported(format!(
                        "call to `{callee}` omits argument {} whose default is not a call-site constant; \
                         a cross-module/native call cannot evaluate it, pass the argument explicitly",
                        index + 1
                    )));
                }
                None => break,
            }
        }
        Ok(())
    }

    /// A trait method's default belongs to the implementation that runs (`impl` may
    /// declare another one), so a receiver of unknown type -- typed by the trait, by a
    /// bound, or not at all -- cannot omit it.
    pub(super) fn reject_default_of_unknown_receiver(
        &self,
        receiver: TypeId,
        method: &str,
        args: &[ast::Argument],
    ) -> LowerResult<()> {
        match self.trait_defaulted_method_arity.get(method) {
            Some(arity)
                if args.len() < *arity
                    && receiver == TypeId::ANY
                    && !args.iter().any(|a| matches!(a.value, Expr::Spread(_))) =>
            {
                Err(LowerError::Unsupported(format!(
                    "call to `.{method}` omits an argument whose default depends on the type of the receiver, \
                     which is not known here; pass the argument explicitly"
                )))
            }
            _ => Ok(()),
        }
    }

    /// Named arguments on a METHOD call (`q.m(b: p, a: o)`, `Q.s(b:, a:)`):
    /// map them onto the declared slots exactly like a free function
    /// (`bind_named_call_args`). Without this the arguments were passed in
    /// SOURCE order: `p` bound to `a`
    /// (jit_named_method_args_bound_by_position_2026-12-02).
    ///
    /// Names come from `method_param_names[Owner.method]`, trying the owner as
    /// given and then bare (module path and generic arguments stripped). With
    /// no row for the owner, another declaration's row is adopted ONLY when
    /// nothing at all is recorded for the owner (a receiver typed by a trait
    /// bound, a type parameter, or erased), every `*.method` row agrees, and
    /// the call fills every slot (so no candidate's defaults are consulted).
    /// Otherwise the source-order call is kept only if source order equals
    /// declared order for EVERY candidate, else it is a lowering error (the
    /// JIT runs the module interpreted, which binds by name) - never another
    /// type's row re-binding a call. No visible declaration keeps source order.
    /// The flag is true when the arguments were re-bound into slot order.
    pub(super) fn bind_named_method_args(
        &mut self,
        owner: Option<&str>,
        method: &str,
        args: &[ast::Argument],
        args_hir: Vec<HirExpr>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<(Vec<HirExpr>, bool)> {
        let bare_owner = owner.map(|o| {
            let o = o.split('<').next().unwrap_or(o);
            o.rsplit('.').next().unwrap_or(o).to_string()
        });
        let owned_key = [owner.map(str::to_string), bare_owner.clone()]
            .into_iter()
            .flatten()
            .map(|o| format!("{o}.{method}"))
            .find(|k| self.method_param_names.get(k).is_some_and(|row| !row.is_empty()));
        if let Some(key) = owned_key {
            let names = self.method_param_names[&key].clone();
            let defaults = self
                .fn_param_defaults
                .get(&key)
                .or_else(|| self.global_method_param_defaults.as_ref().and_then(|defs| defs.get(&key)))
                .cloned()
                .unwrap_or_else(|| vec![None; names.len()]);
            return Ok((self.bind_named_call_args(&key, &names, &defaults, args, args_hir, ctx)?, true));
        }
        let mut rows: Vec<(String, Vec<String>)> = self
            .method_param_names
            .iter()
            .filter(|(k, row)| !row.is_empty() && k.rsplit_once('.').is_some_and(|(_, m)| m == method))
            .map(|(k, row)| (k.clone(), row.clone()))
            .collect();
        rows.sort();
        // No declaration of `.method` is visible at all (builtin, extern,
        // unresolved import): keep the source-order call, as before.
        let Some((first_key, first_row)) = rows.first().cloned() else {
            return Ok((args_hir, false));
        };
        let owner_unknown = bare_owner.as_deref().map_or(true, |o| {
            let prefix = format!("{o}.");
            !self.method_param_names.keys().any(|k| k.starts_with(&prefix))
        });
        if owner_unknown && args.len() == first_row.len() && rows.iter().all(|(_, row)| *row == first_row) {
            let no_defaults = vec![None; first_row.len()];
            return Ok((self.bind_named_call_args(&first_key, &first_row, &no_defaults, args, args_hir, ctx)?, true));
        }
        if rows.iter().all(|(_, row)| {
            args.len() <= row.len()
                && args.iter().enumerate().all(|(i, a)| a.name.as_ref().map_or(true, |n| row[i] == *n))
        }) {
            // Source order IS declared order for every candidate: the
            // source-order call is the by-name binding whichever method runs.
            return Ok((args_hir, false));
        }
        Err(LowerError::Unsupported(format!(
            "method call `.{method}(...)` uses named arguments out of declared order, but the declared \
             parameter names of `{}.{method}` are not known here ({} candidate declaration(s)); \
             pass the arguments positionally",
            owner.unwrap_or("?"),
            rows.len()
        )))
    }

    fn lower_default_expr_in_callee_scope(
        &mut self,
        callee: &str,
        expr: &Expr,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        if let Some(callee_owner) = self.fn_param_default_owners.get(callee).cloned() {
            if callee_owner != self.current_function_owner {
                return self.lower_expr_in_owner_scope(callee_owner, expr, ctx);
            }
        }
        self.lower_expr(expr, ctx)
    }

    /// Lower `expr` as code of the module `owner`.
    pub(in crate::hir::lower) fn lower_expr_in_owner_scope(
        &mut self,
        owner: Option<String>,
        expr: &Expr,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let prev_owner = std::mem::replace(&mut self.current_function_owner, owner);
        let prev_scope = self.enter_flatten_struct_scope();
        let res = self.lower_expr(expr, ctx);
        self.module.types.replace_scope_aliases(prev_scope);
        self.current_function_owner = prev_owner;
        res
    }

    /// Lower the `= default` of a field of `type_name` as code of the module that
    /// declares the type: its names are never the constructing function's locals,
    /// nor what the constructing module imports.
    pub(super) fn lower_field_default(
        &mut self,
        type_name: &str,
        expr: &Expr,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let owner = self.struct_field_default_owners.get(type_name).cloned().flatten();
        let caller_names = std::mem::take(&mut ctx.local_map);
        let res = self.lower_expr_in_owner_scope(owner, expr, ctx);
        ctx.local_map = caller_names;
        res
    }

    fn is_flattened_unit(&self) -> bool {
        !self.flatten_owner_import_bindings.is_empty()
            || !self.flatten_owner_glob_sources.is_empty()
            || self
                .flatten_fn_owners
                .values()
                .any(|owners| owners.iter().any(Option::is_some))
            || self
                .flatten_all_type_owners
                .values()
                .any(|owners| owners.iter().any(Option::is_some))
    }

    fn flatten_type_owner_defines(&self, owner: Option<&str>, name: &str) -> bool {
        self.flatten_all_type_owners
            .get(name)
            .is_some_and(|owners| owners.iter().any(|o| o.as_deref() == owner))
    }

    fn flatten_reexport_type_definer(&self, importer: &str, source_owner: &str, source_name: &str) -> Option<(String, String)> {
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
            if self.flatten_type_owner_defines(Some(&owner), &name) {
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
        }
        found
    }

    fn flattened_ctor_type_matches_callee(&self, fn_name: &str, type_name: &str) -> bool {
        let Some(callee_owner) = self.fn_param_default_owners.get(fn_name).map(|o| o.as_deref()) else {
            return false;
        };
        let caller_owner = self.current_function_owner.as_deref();
        if !self.flatten_type_owner_defines(callee_owner, type_name) {
            return false;
        }
        if callee_owner == caller_owner {
            return self.resolve_constructor_type(type_name).is_some();
        }
        // Caller-local same-named struct shadows the callee's default type.
        if self.flatten_type_owner_defines(caller_owner, type_name) {
            return false;
        }
        let caller_importer = caller_owner.unwrap_or("<entry>");
        if let Some((source_owner, source_name)) = self
            .flatten_owner_import_bindings
            .get(caller_importer)
            .and_then(|bindings| bindings.get(type_name))
        {
            match self.flatten_reexport_type_definer(caller_importer, source_owner, source_name) {
                Some((owner, orig_name)) if Some(owner.as_str()) == callee_owner && orig_name == type_name => {}
                _ => return false,
            }
        }
        if let Some(globs) = self.flatten_owner_glob_sources.get(caller_importer) {
            for glob_owner in globs {
                if let Some((owner, _)) = self.flatten_reexport_type_definer(caller_importer, glob_owner, type_name) {
                    if Some(owner.as_str()) != callee_owner {
                        return false;
                    }
                }
            }
        }
        let scoped_name = if !self.flatten_struct_owners.is_empty() {
            super::super::module_lowering::resolve_owned_struct(
                &self.flatten_struct_owners,
                &self.flatten_owner_import_bindings,
                &self.flatten_owner_glob_sources,
                callee_owner,
                type_name,
            )
            .unwrap_or_else(|| type_name.to_string())
        } else {
            type_name.to_string()
        };
        self.resolve_constructor_type(&scoped_name).is_some()
    }

    /// The constructor type the caller sees must be the very type the callee
    /// module declares: the callee has exactly one defining file, and the
    /// caller imported or resolved `type_name` from that single file and no
    /// other (an unrelated same-named type, directly or via glob, adds a second
    /// owner).
    fn ctor_type_matches_callee(&self, callee: &str, type_name: &str) -> bool {
        let fn_owners = self.imported_fn_owners.get(callee).or_else(|| {
            self.resolve_function_alias(callee)
                .and_then(|original| self.imported_fn_owners.get(original))
        });
        match (fn_owners, self.imported_type_owners.get(type_name)) {
            (Some(f), Some(t)) => f.len() == 1 && f == t,
            _ => false,
        }
    }

    /// `is_constant_default`, plus a constructor call `T(const, ...)` whose `T`
    /// resolves to the callee's own struct/class (imported or resolved from the
    /// callee's defining module) and is not shadowed by a caller-local or
    /// unrelated imported `T`. Constructor arguments must themselves be
    /// fillable, so nothing captures caller scope.
    /// (lean_native_constructor_default_argument_2026_10_21)
    pub(super) fn is_fillable_default(&self, fn_name: &str, expr: &Expr) -> bool {
        if Self::is_constant_default(expr) || self.is_unit_enum_variant(expr) {
            return true;
        }
        match expr {
            Expr::Call { callee, args } => match callee.as_ref() {
                Expr::Identifier(name) => {
                    let ctor_ok = if self.is_flattened_unit() {
                        self.flattened_ctor_type_matches_callee(fn_name, name)
                    } else if self.own_declared_function_names.contains(fn_name)
                        && !self.imported_fn_owners.contains_key(fn_name)
                    {
                        self.own_declared_type_names.contains(name)
                            && !self.imported_type_owners.contains_key(name)
                            && self.resolve_constructor_type(name).is_some()
                    } else {
                        !self.own_declared_type_names.contains(name)
                            && self.resolve_constructor_type(name).is_some()
                            && self.ctor_type_matches_callee(fn_name, name)
                    };
                    ctor_ok && args.iter().all(|a| self.is_fillable_default(fn_name, &a.value))
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// `Enum.Variant` / `Enum::Variant` naming a payload-free variant of an
    /// enum the caller resolves (local registry or `global_enum_defs`, the
    /// same sources `lower_field_access` uses). It lowers to the variant
    /// global and captures nothing from caller scope.
    fn is_unit_enum_variant(&self, expr: &Expr) -> bool {
        let (enum_name, variant) = match expr {
            Expr::FieldAccess { receiver, field } => match receiver.as_ref() {
                Expr::Identifier(name) => (name.as_str(), field.as_str()),
                _ => return false,
            },
            Expr::Path(segments) if segments.len() == 2 => (segments[0].as_str(), segments[1].as_str()),
            _ => return false,
        };
        let scoped = self.module.types.scoped_name(enum_name).to_string();
        if let Some(HirType::Enum { variants, .. }) = self.module.types.lookup(&scoped).and_then(|id| self.module.types.get(id)) {
            if !variants.is_empty() {
                return variants
                    .iter()
                    .any(|(name, payload)| name == variant && payload.as_ref().map_or(true, |p| p.is_empty()));
            }
        }
        self.global_enum_defs.as_ref().and_then(|defs| defs.get(&scoped)).is_some_and(|variants| {
            variants
                .iter()
                .any(|(name, payload)| name == variant && payload.as_ref().map_or(true, |p| p.is_empty()))
        })
    }

    /// True for default-value expressions that are self-contained constants —
    /// safe to lower at a call site because they cannot reference caller-scope
    /// locals or sibling parameters. Conservative: anything not provably
    /// constant (identifiers, calls, field access, …) returns false and is left
    /// unfilled rather than risk a silent miscompile.
    pub(super) fn is_constant_default(expr: &Expr) -> bool {
        match expr {
            Expr::Integer(_)
            | Expr::Float(_)
            | Expr::String(_)
            | Expr::Bool(_)
            | Expr::Nil
            | Expr::Symbol(_)
            | Expr::Atom(_) => true,
            // A bare `None` lowers to HirExprKind::Nil exactly like `nil`
            // (lower_identifier), so an Option-typed `= None` default is a
            // self-contained constant too. `lower_function` rejects a `= None`
            // default on a non-optional parameter, so this never fills a
            // non-optional slot with None.
            Expr::Identifier(name) if name == "None" => true,
            // Ordinary quoted strings use FString syntax too. Only literal
            // parts are safe here; interpolation must not capture caller scope.
            Expr::FString { parts, .. } => parts.iter().all(|part| matches!(part, ast::FStringPart::Literal(_))),
            Expr::TypedInteger(..) | Expr::TypedFloat(..) | Expr::TypedString(..) => true,
            Expr::Unary { operand, .. } => Self::is_constant_default(operand),
            Expr::Binary { left, right, .. } => Self::is_constant_default(left) && Self::is_constant_default(right),
            // Container literals allocate a FRESH value per call, which is the
            // per-call default semantics; admitted when every element is itself
            // a constant (an empty literal vacuously).
            Expr::Array(items) | Expr::VecLiteral(items) | Expr::Tuple(items) => {
                items.iter().all(Self::is_constant_default)
            }
            Expr::Dict(entries) => entries
                .iter()
                .all(|(key, value)| Self::is_constant_default(key) && Self::is_constant_default(value)),
            _ => false,
        }
    }

    /// Resolve `name` to the struct/class TypeId a paren-call constructor
    /// would build, or `None` when `name` is not a constructor.
    ///
    /// Primitive type names (`str`, `text`, `int`, `bool`, ...) are registered
    /// in the type registry too, but a call on them is a CAST, not a
    /// constructor. Building a StructInit for e.g. `str(5)` produced a bogus
    /// one-field struct typed STRING which rt_string_concat rejected
    /// (len=-1 -> NIL), dropping `"x=" + str(5)` to empty (#66). They are
    /// excluded here so `lower_utility_builtin` lowers them as Cast.
    pub(super) fn resolve_constructor_type(&self, name: &str) -> Option<TypeId> {
        let bare_ctor_ty = self.module.types.lookup(name);
        let bare_is_primitive = bare_ctor_ty.is_some_and(|ty_id| {
            matches!(
                self.module.types.get(ty_id),
                Some(
                    HirType::Void
                        | HirType::Bool
                        | HirType::Any
                        | HirType::Char
                        | HirType::Int { .. }
                        | HirType::Float { .. }
                        | HirType::String
                        | HirType::Nil
                )
            )
        });
        if bare_is_primitive {
            return None;
        }
        self.global_struct_key_for_name(name)
            .and_then(|key| self.module.types.lookup(&key))
            .or(bare_ctor_ty)
    }

    pub(super) fn lower_resolved_constructor(
        &mut self,
        name: &str,
        struct_ty: TypeId,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        if matches!(self.module.types.get(struct_ty), Some(HirType::Bitfield { .. })) {
            return self.lower_bitfield_constructor(struct_ty, args, ctx);
        }
        self.reject_initializer_construction(name, struct_ty, args.len())?;
        // Reorder named args to declared field slots and fill defaulted/omitted fields.
        let provided: Vec<(Option<&str>, &Expr)> = args.iter().map(|a| (a.name.as_deref(), &a.value)).collect();
        let (fields_hir, binding) = self.lower_struct_init_fields(name, struct_ty, &provided, None, ctx)?;
        Ok(self.instantiate_constructed(Self::finish_struct_init(struct_ty, fields_hir, binding)))
    }

    /// `T(args)` runs `T.__init__`, or a `new` of that arity without a return type
    /// (`instantiate_class_with_def`). Compiled construction only stores `args` in the
    /// fields, which skips that body and leaves its omitted parameters unset.
    fn reject_initializer_construction(&self, name: &str, struct_ty: TypeId, arg_count: usize) -> LowerResult<()> {
        let owner = self.module.types.get_type_name(struct_ty).unwrap_or(name);
        let runs_new = self.initializer_new_types.contains(owner)
            && self.method_param_names.get(&format!("{owner}.new")).is_some_and(|names| names.len() == arg_count);
        if runs_new || self.method_param_names.contains_key(&format!("{owner}.__init__")) {
            return Err(LowerError::Unsupported(format!(
                "construction `{name}(...)` runs the initializer `{}` of the class, which compiled code cannot do; \
                 use a `static fn` that returns the object",
                if runs_new { "new" } else { "__init__" }
            )));
        }
        Ok(())
    }

    /// Lower a PAREN-form struct-update construction `S(..base, field: v)`.
    ///
    /// Reached only when `lower_call` saw an `Expr::StructSpread` argument.
    /// Every failure path here is a HARD ERROR: `..base` in a position that is
    /// not a struct construction used to parse as `Expr::Range { start: None,
    /// end: base }`, lower to `rt_range(0, <tagged object pointer>)` and HANG
    /// the compiler materialising billions of elements
    /// (`doc/08_tracking/bug/struct_spread_paren_form_parses_as_range_2026-08-30.md`).
    /// A loud diagnostic is the whole point; nothing here may fall through to
    /// a generic call.
    fn lower_ctor_with_spread(
        &mut self,
        callee: &Expr,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let spreads: Vec<&Expr> = args
            .iter()
            .filter_map(|a| match &a.value {
                Expr::StructSpread(base) => Some(base.as_ref()),
                _ => None,
            })
            .collect();
        if spreads.len() > 1 {
            return Err(LowerError::Unsupported(format!(
                "{} struct spreads (`..base`) in one construction: at most one is allowed",
                spreads.len()
            )));
        }
        let base = spreads[0];

        let Expr::Identifier(name) = callee else {
            return Err(LowerError::Unsupported(
                "struct spread `..base` is only valid in a struct/class construction such as \
                 `S(..base, field: value)`"
                    .to_string(),
            ));
        };

        let Some(struct_ty) = self.resolve_constructor_type(name) else {
            return Err(LowerError::Unsupported(format!(
                "struct spread `..base` in a call to `{name}`, which does not name a struct or \
                 class constructor"
            )));
        };
        if matches!(self.module.types.get(struct_ty), Some(HirType::Bitfield { .. })) {
            return Err(LowerError::Unsupported(format!(
                "struct spread `..base` is not supported for bitfield `{name}`"
            )));
        }

        let provided: Vec<(Option<&str>, &Expr)> = args
            .iter()
            .filter(|a| !matches!(a.value, Expr::StructSpread(_)))
            .map(|a| (a.name.as_deref(), &a.value))
            .collect();
        let (fields_hir, binding) = self.lower_struct_init_fields(name, struct_ty, &provided, Some(base), ctx)?;
        Ok(self.instantiate_constructed(Self::finish_struct_init(struct_ty, fields_hir, binding)))
    }

    pub(super) fn lower_bitfield_constructor(
        &mut self,
        bitfield_ty: TypeId,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        if args.len() != 1 || args[0].name.is_some() {
            return Err(LowerError::Unsupported(
                "bitfield constructors currently accept exactly one positional raw value".to_string(),
            ));
        }

        let value_hir = self.lower_expr(&args[0].value, ctx)?;
        Ok(HirExpr {
            kind: HirExprKind::Cast {
                expr: Box::new(value_hir),
                target: bitfield_ty,
            },
            ty: bitfield_ty,
        })
    }

    /// Handle async/generator builtins: generator, future, await
    ///
    /// Returns Some(HirExpr) if the name matches a builtin, None otherwise.
    fn lower_async_builtin(
        &mut self,
        name: &str,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<HirExpr>> {
        match name {
            "generator" => {
                if args.len() == 1 {
                    let body_hir = Box::new(self.lower_expr(&args[0].value, ctx)?);
                    return Ok(Some(HirExpr {
                        kind: HirExprKind::GeneratorCreate { body: body_hir },
                        ty: TypeId::I64,
                    }));
                }
                // 2+ args → not a builtin, fall through to regular call
                Ok(None)
            }
            "future" => {
                if args.len() != 1 {
                    return Err(LowerError::Unsupported(
                        "future expects exactly one argument".to_string(),
                    ));
                }
                let body_hir = Box::new(self.lower_expr(&args[0].value, ctx)?);
                let payload_ty = body_hir.ty;
                Ok(Some(HirExpr {
                    kind: HirExprKind::FutureCreate { body: body_hir },
                    ty: payload_ty,
                }))
            }
            "await" => {
                if args.len() != 1 {
                    return Err(LowerError::Unsupported(
                        "await expects exactly one argument".to_string(),
                    ));
                }
                let future_hir = Box::new(self.lower_expr(&args[0].value, ctx)?);
                let result_ty = future_hir.ty;
                Ok(Some(HirExpr {
                    kind: HirExprKind::Await(future_hir),
                    ty: result_ty,
                }))
            }
            _ => Ok(None),
        }
    }

    /// Handle I/O builtins: print, print_raw, eprint, eprint_raw, dprint
    ///
    /// Note: println and eprintln are deprecated (show runtime errors)
    /// Returns Some(HirExpr) if the name matches a builtin, None otherwise.
    fn lower_io_builtin(
        &mut self,
        name: &str,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<HirExpr>> {
        if matches!(
            name,
            "print" | "print_raw" | "eprint" | "eprint_raw" | "dprint" | "println" | "eprintln"
        ) {
            Ok(Some(self.lower_builtin_call(name, args, TypeId::NIL, ctx)?))
        } else {
            Ok(None)
        }
    }

    /// Handle the `panic(msg)` abort builtin.
    ///
    /// `panic` is a registered runtime builtin everywhere else in the compiler —
    /// the interpreter extern table (`insert_simple!("panic", ...)`), the native
    /// binary stub list, and the C runtime (`void panic(int64_t msg)`) — but HIR
    /// lowering never knew it. That made `panic(...)` lower as a plain
    /// identifier, fail with `UnknownVariable: panic`, and (because a HIR
    /// lowering error discards the WHOLE module) drop every module that
    /// transitively uses it back to the interpreter. `FailSafeResult.unwrap` is
    /// the load-bearing case: it is on the web render path.
    ///
    /// Type is ANY, not NIL: `panic` diverges, so it must unify with whatever
    /// the surrounding expression needs (e.g. the `case Err(e): panic(...)` arm
    /// of a `-> T` match). Stamping NIL would inject a bogus concrete type.
    /// Returns Some(HirExpr) if the name matches, None otherwise.
    fn lower_abort_builtin(
        &mut self,
        name: &str,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<HirExpr>> {
        if name != "panic" {
            return Ok(None);
        }
        match args.len() {
            // Bare `panic()` — the interpreter defaults the message to "panic";
            // the native symbol takes one argument, so synthesize it here.
            0 => Ok(Some(HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "panic".to_string(),
                    args: vec![HirExpr {
                        kind: HirExprKind::String("panic".to_string()),
                        ty: TypeId::STRING,
                    }],
                },
                ty: TypeId::ANY,
            })),
            1 => Ok(Some(self.lower_builtin_call(name, args, TypeId::ANY, ctx)?)),
            n => Err(LowerError::Unsupported(format!(
                "panic expects at most one argument, got {n}"
            ))),
        }
    }

    /// Handle math/conversion builtins
    ///
    /// Includes: abs, min, max, sqrt, floor, ceil, pow, to_string, to_int,
    /// and cast-style calls: int(x), text(x), bool(x), char(x), i8(x)..u64(x), f32(x), f64(x).
    /// Returns Some(HirExpr) if the name matches a builtin, None otherwise.
    fn lower_utility_builtin(
        &mut self,
        name: &str,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<HirExpr>> {
        // A module-level or imported `fn` of the same name wins over the cast,
        // as in the interpreter (`builtin_wins_over_user_fn`; only `exit`,
        // `dprint`, `panic` are unshadowable, and none is a cast).
        // doc/08_tracking/bug/jit_user_fn_named_like_primitive_calls_cast_2026-11-24.md
        let user_fn = self.declared_function_returns.contains_key(name);
        if args.len() == 1 {
            let cast_target = match name {
                "i8" => Some(TypeId::I8),
                "i16" => Some(TypeId::I16),
                "i32" => Some(TypeId::I32),
                "i64" | "int" => Some(TypeId::I64),
                "u8" => Some(TypeId::U8),
                "u16" => Some(TypeId::U16),
                "u32" => Some(TypeId::U32),
                "u64" => Some(TypeId::U64),
                "f32" => Some(TypeId::F32),
                "f64" | "float" => Some(TypeId::F64),
                "bool" => Some(TypeId::BOOL),
                "text" | "str" | "String" => Some(TypeId::STRING),
                "char" => Some(TypeId::CHAR),
                _ => None,
            };
            if let Some(target) = cast_target.filter(|_| !user_fn) {
                let inner = self.lower_expr(&args[0].value, ctx)?;
                // The CALL form `f64(text)` / `i32(text)` PARSES its text, like
                // `text.to_f64()` / `text.to_int()` and the interpreter's `T(x)`
                // builtins (unparsable -> 0.0 / 0). It must not share the
                // `x as T` Cast, whose text->number rule is the single-character
                // code point (`"x" as f64 == 120.0`, `"5" as i32 == 53`).
                // doc/08_tracking/bug/float_parse_call_failure_value_differs_from_seed_2026-10-10.md
                if inner.ty == TypeId::STRING {
                    let is_float = matches!(target, TypeId::F32 | TypeId::F64);
                    let is_int = matches!(
                        target,
                        TypeId::I8
                            | TypeId::I16
                            | TypeId::I32
                            | TypeId::I64
                            | TypeId::U8
                            | TypeId::U16
                            | TypeId::U32
                            | TypeId::U64
                    );
                    if is_float || is_int {
                        // The int target must NOT reuse `text.to_int()`: since
                        // bdcbec5bd33 `rt_string_to_int` answers a failed parse
                        // of a ONE-character text with its code point (the
                        // `ch.to_i32()` checksum contract), so `int("-")` was
                        // 45 and `int("x")` 120. `int(text)` is the total
                        // leading-digit parse (0 on failure), which is
                        // `rt_string_to_int_lenient` — the same entry the
                        // codegen `int`/`i64` builtin arm calls, defined in the
                        // Rust runtime, the C runtime and simple_core. It returns
                        // a raw i64, like `rt_string_to_int`.
                        // doc/08_tracking/bug/seed_jit_conversion_call_text_parse_2026-11-06.md
                        let parsed_ty = if is_float { TypeId::F64 } else { TypeId::I64 };
                        let parsed = if is_float {
                            HirExpr {
                                kind: HirExprKind::MethodCall {
                                    receiver: Box::new(inner),
                                    method: "to_f64".to_string(),
                                    args: Vec::new(),
                                    dispatch: DispatchMode::Static,
                                    generic_args: vec![],
                                },
                                ty: parsed_ty,
                            }
                        } else {
                            HirExpr {
                                kind: HirExprKind::BuiltinCall {
                                    name: "rt_string_to_int_lenient".to_string(),
                                    args: vec![inner],
                                },
                                ty: parsed_ty,
                            }
                        };
                        if target == parsed_ty {
                            return Ok(Some(parsed));
                        }
                        return Ok(Some(HirExpr {
                            kind: HirExprKind::Cast {
                                expr: Box::new(parsed),
                                target,
                            },
                            ty: target,
                        }));
                    }
                }
                return Ok(Some(HirExpr {
                    kind: HirExprKind::Cast {
                        expr: Box::new(inner),
                        target,
                    },
                    ty: target,
                }));
            }
        }

        match name {
            "range" => {
                if !(1..=3).contains(&args.len()) {
                    return Err(LowerError::Unsupported(
                        "range expects one to three arguments".to_string(),
                    ));
                }
                let mut args_hir = self.lower_call_args(args, ctx)?;
                if args_hir.len() == 1 {
                    args_hir.insert(
                        0,
                        HirExpr {
                            kind: HirExprKind::Integer(0),
                            ty: TypeId::I64,
                        },
                    );
                }
                Ok(Some(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: if args_hir.len() == 3 {
                            "rt_array_range".to_string()
                        } else {
                            "rt_range".to_string()
                        },
                        args: args_hir,
                    },
                    ty: TypeId::ANY,
                }))
            }
            // Result type is DERIVED FROM THE ARGUMENTS, not hard-coded.
            //
            // These seven were pinned to `TypeId::I64` unconditionally. The MIR
            // lowering and both backends are already float-correct for
            // `min`/`max`/`abs` (they lower to a compare + a typed select, and
            // codegen picks fcmp vs icmp off `vreg_types`) — the ONLY thing
            // wrong for float arguments was this label. The observable symptom
            // was `print min(1.5, 2.5)` printing `4609434218613702656`, the
            // verbatim IEEE-754 bit pattern of the correct answer 1.5, because
            // the i64 stamp made `print` render the bits as an integer. Bind
            // the same call to a `val x: f64` and it always printed `1.5`, which
            // is what isolated this to the type and not the computation.
            //
            // Integer callers are unaffected: with i64 arguments this still
            // yields TypeId::I64, exactly as before.
            //
            // `sqrt`/`floor`/`ceil`/`pow` had a SECOND, independent defect that
            // this type derivation did not fix (they fell through to a generic
            // external `Call` to libm using the integer ABI, so they read a
            // return register libm never wrote). That is fixed separately in
            // `lower_libm_math` in mir/lower/lowering_expr_builtin.rs, which
            // routes them to the `rt_math_*` symbols' real f64 ABI — and which
            // depends on the result type derived HERE to decide whether to cast
            // the f64 result back to i64 for integer callers.
            // doc/08_tracking/bug/numeric_builtins_hardcode_i64_result_type_2026-08-10.md
            "abs" | "min" | "max" | "sqrt" | "floor" | "ceil" | "pow" => {
                let args_hir = self.lower_call_args(args, ctx)?;
                let ret_ty = if matches!(name, "min" | "max")
                    && !args_hir.is_empty()
                    && args_hir.iter().all(|a| {
                        matches!(
                            a.ty,
                            TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
                        )
                    }) {
                    if args_hir.iter().any(|a| a.ty == TypeId::U64) {
                        TypeId::U64
                    } else if args_hir.iter().any(|a| a.ty == TypeId::U32) {
                        TypeId::U32
                    } else if args_hir.iter().any(|a| a.ty == TypeId::U16) {
                        TypeId::U16
                    } else {
                        TypeId::U8
                    }
                } else {
                    Self::numeric_builtin_result_ty(&args_hir)
                };
                Ok(Some(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: name.to_string(),
                        args: args_hir,
                    },
                    ty: ret_ty,
                }))
            }
            "to_string" => Ok(Some(self.lower_builtin_call(name, args, TypeId::STRING, ctx)?)),
            "to_int" => Ok(Some(self.lower_builtin_call(name, args, TypeId::I64, ctx)?)),
            "panic" => Ok(Some(self.lower_builtin_call("rt_panic", args, TypeId::NIL, ctx)?)),
            // `exit` must lower as a builtin for the same reason `panic` does,
            // and for one more: it is process control. Names this dispatch does
            // NOT recognize fall through to ordinary function resolution, so a
            // top-level `fn exit` anywhere in the transitive import closure won
            // dispatch in the JIT/native lanes -- and because such a shim need
            // not terminate, failure paths kept running and the process exited
            // 0. (The interpreter lane had the same hole via a different
            // mechanism, the Priority-1 `has_local_def` hatch in
            // interpreter_call/mod.rs; both are fenced now, and this name is
            // listed in `PRELUDE_UNSHADOWABLE`.)
            // doc/08_tracking/bug/prelude_builtins_rebindable_by_transitive_import_2026-08-10.md
            //
            // Exception: when the current module itself declares `extern fn exit`
            // (e.g. `core_process.spl` / `core_string.spl`), keep the direct call
            // to `exit` so `rt_exit` calls libc `exit` instead of recursing into
            // itself and overflowing the stack.
            // Bug: seed_built_simple_core_rt_exit_calls_itself_2026-12-25
            "exit" if !(self.local_globals.contains("exit") && self.extern_fn_names.contains("exit")) => {
                Ok(Some(self.lower_builtin_call("rt_exit", args, TypeId::NIL, ctx)?))
            }
            // Option/Result constructors (needed for stdlib)
            "Some" | "Ok" => {
                // Wrap value in Some/Ok variant - return ANY since it's a generic wrapper
                Ok(Some(self.lower_builtin_call(name, args, TypeId::ANY, ctx)?))
            }
            "None" | "Err" => {
                // None/Err variants - no argument needed for None
                Ok(Some(self.lower_builtin_call(name, args, TypeId::ANY, ctx)?))
            }
            _ => Ok(None),
        }
    }

    /// Result type for the numeric builtins `abs`/`min`/`max`/`sqrt`/`floor`/
    /// `ceil`/`pow`, derived from the lowered argument types.
    ///
    /// Rule: the result is floating point if ANY argument is floating point,
    /// widening to the widest float present (`f64` beats `f32`); otherwise it
    /// keeps the previous `i64` behaviour. A mixed `pow(2.0, 3)` therefore
    /// yields `f64`, matching how the arithmetic actually evaluates, and an
    /// all-integer call is bit-for-bit unchanged from before this fix.
    ///
    /// `TypeId::ANY` arguments (erased/unknown) deliberately do NOT force a
    /// float: nothing is known about them, and defaulting them to float would
    /// regress every integer caller whose argument type inference is
    /// incomplete. They fall through to the `i64` default, which is the
    /// pre-existing behaviour for those callers.
    fn numeric_builtin_result_ty(args: &[HirExpr]) -> TypeId {
        if args.iter().any(|a| a.ty == TypeId::F64) {
            TypeId::F64
        } else if args.iter().any(|a| a.ty == TypeId::F32) {
            TypeId::F32
        } else {
            TypeId::I64
        }
    }

    /// Check if a function can be called in contract expressions
    ///
    /// Contract expressions (in:, out:, invariant:) must only call pure functions.
    /// Some functions are implicitly pure (math builtins, accessors, converters).
    /// Other functions must be explicitly marked as pure.
    fn check_contract_purity(&self, name: &str) -> LowerResult<()> {
        let is_implicitly_pure = matches!(
            name,
            "abs"
                | "min"
                | "max"
                | "sqrt"
                | "floor"
                | "ceil"
                | "pow"
                | "len"
                | "is_empty"
                | "contains"
                | "to_string"
                | "to_int"
                | "old"     // Contract expression: captures value at function entry
                | "result" // Contract expression: accesses return value in postcondition
        );
        if !is_implicitly_pure && !self.is_pure_function(name) {
            return Err(LowerError::ImpureFunctionInContract {
                func_name: name.to_string(),
            });
        }
        Ok(())
    }

    fn has_function_in_scope(&self, name: &str, ctx: &FunctionContext) -> bool {
        ctx.lookup(name).is_some()
            || self.globals.contains_key(name)
            || self.fn_param_names.contains_key(name)
            || self.imported_function_value_types.contains_key(name)
            || self.declared_function_value_types.contains_key(name)
            || self.module.functions.iter().any(|f| f.name == name)
    }

    fn normalize_kernel_launch_dim(&mut self, dim: HirExpr, which: &str) -> LowerResult<HirExpr> {
        let is_int_ty = |ty: TypeId| {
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
        if is_int_ty(dim.ty) {
            let x_i64 = if dim.ty == TypeId::I64 {
                dim
            } else {
                HirExpr {
                    kind: HirExprKind::Cast {
                        expr: Box::new(dim),
                        target: TypeId::I64,
                    },
                    ty: TypeId::I64,
                }
            };
            let one = HirExpr {
                kind: HirExprKind::Integer(1),
                ty: TypeId::I64,
            };
            let tuple_ty = self
                .module
                .types
                .register(HirType::Tuple(vec![TypeId::I64, TypeId::I64, TypeId::I64]));
            return Ok(HirExpr {
                kind: HirExprKind::Tuple(vec![x_i64, one.clone(), one]),
                ty: tuple_ty,
            });
        }
        if matches!(
            self.module.types.get(dim.ty),
            Some(HirType::Tuple(elems))
                if elems.len() == 3 && elems.iter().all(|e| is_int_ty(*e) || *e == TypeId::ANY)
        ) {
            return Ok(dim);
        }
        Err(LowerError::Unsupported(format!(
            "kernel launch `<<<>>>` {which} must be an int or a 3-tuple of ints, got {}",
            self.type_display_name(dim.ty)
        )))
    }

    /// Lower `kernel<<<grid: g, block: b[, stream: s][, shared: n]>>>(args)` to
    /// the host executor `gpu_launch_emulated(grid, block, \ -> kernel(args))`
    /// matching interpreter `eval_kernel_launch` semantics.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_kernel_launch(
        &mut self,
        kernel: &Expr,
        grid: &Expr,
        block: &Expr,
        stream: Option<&Expr>,
        shared: Option<&Expr>,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        const LAUNCHER: &str = "gpu_launch_emulated";
        if !self.has_function_in_scope(LAUNCHER, ctx) {
            return Err(LowerError::Unsupported(format!(
                "kernel launch `<<<>>>` requires `use std.gc_async_mut.gpu_ops.*` (import `{LAUNCHER}`)"
            )));
        }

        let grid_hir = self.lower_expr(grid, ctx)?;
        let grid_tuple = self.normalize_kernel_launch_dim(grid_hir, "grid")?;
        let block_hir = self.lower_expr(block, ctx)?;
        let block_tuple = self.normalize_kernel_launch_dim(block_hir, "block")?;

        let is_negative_int_literal = |expr: &HirExpr| -> bool {
            match &expr.kind {
                HirExprKind::Integer(n) => *n < 0,
                HirExprKind::Unary {
                    op: UnaryOp::Neg,
                    operand,
                } => matches!(operand.kind, HirExprKind::Integer(n) if n > 0),
                _ => false,
            }
        };

        let mut pre_stmts = Vec::new();
        if let Some(shared_expr) = shared {
            let shared_hir = self.lower_expr(shared_expr, ctx)?;
            let is_int = matches!(
                shared_hir.ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
                    | TypeId::ANY
            );
            let is_neg_lit = is_negative_int_literal(&shared_hir);
            if !is_int || is_neg_lit {
                return Err(LowerError::Unsupported(format!(
                    "kernel launch `<<<>>>` shared slot must be a non-negative int byte count, got {}",
                    self.type_display_name(shared_hir.ty)
                )));
            }
            pre_stmts.push(HirStmt::Expr(shared_hir));
        }
        if let Some(stream_expr) = stream {
            let stream_hir = self.lower_expr(stream_expr, ctx)?;
            let is_valid_ty = matches!(
                stream_hir.ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
                    | TypeId::ANY
            ) || matches!(
                self.module.types.get(stream_hir.ty),
                Some(HirType::Struct { fields, .. }) if fields.iter().any(|(name, _)| name == "handle")
            );
            let is_neg_lit = is_negative_int_literal(&stream_hir);
            if !is_valid_ty || is_neg_lit {
                return Err(LowerError::Unsupported(format!(
                    "kernel launch `<<<>>>` stream slot must be a non-negative int handle or CudaStream, got {}",
                    self.type_display_name(stream_hir.ty)
                )));
            }
            pre_stmts.push(HirStmt::Expr(stream_hir));
        }

        let call_body = Expr::Call {
            callee: Box::new(kernel.clone()),
            args: args.to_vec(),
        };
        let closure_hir = self.lower_lambda(&[], &call_body, false, None, ctx)?;

        let launcher_expr = Expr::Identifier(LAUNCHER.to_string());
        let launcher_hir = self.lower_expr(&launcher_expr, ctx)?;
        let ret_ty = self.call_return_type(&launcher_expr, launcher_hir.ty);
        let ret_ty = if ret_ty == TypeId::ANY { TypeId::I64 } else { ret_ty };
        let launch_call = HirExpr {
            kind: HirExprKind::Call {
                func: Box::new(launcher_hir),
                args: vec![grid_tuple, block_tuple, closure_hir],
            },
            ty: ret_ty,
        };

        if pre_stmts.is_empty() {
            Ok(launch_call)
        } else {
            pre_stmts.push(HirStmt::Expr(launch_call));
            Ok(HirExpr {
                kind: HirExprKind::Block(pre_stmts),
                ty: ret_ty,
            })
        }
    }

    /// Recognize gpu_*_x/y/z function calls as GPU intrinsics.
    fn lower_gpu_function_intrinsic(
        &mut self,
        name: &str,
        args: &[ast::Argument],
        ctx: &mut FunctionContext,
    ) -> LowerResult<Option<HirExpr>> {
        // When running host/CPU code that imports `std.gc_async_mut.gpu_ops`,
        // `gpu_global_id_x()` etc. are real Simple functions reading the
        // host-emulation executor state updated by `gpu_launch_emulated`.
        // Only lower to device GPU intrinsics inside `@gpu`/`@gpu_kernel`
        // functions or when no non-extern Simple function of that name is in
        // scope.
        if !ctx.is_gpu_kernel
            && !self.extern_fn_names.contains(name)
            && self.has_function_in_scope(name, ctx)
        {
            return Ok(None);
        }
        let (kind, dim) = match name {
            "gpu_global_id_x" => (GpuIntrinsicKind::GlobalId, 0u8),
            "gpu_global_id_y" => (GpuIntrinsicKind::GlobalId, 1),
            "gpu_global_id_z" => (GpuIntrinsicKind::GlobalId, 2),
            "gpu_thread_id_x" => (GpuIntrinsicKind::LocalId, 0),
            "gpu_thread_id_y" => (GpuIntrinsicKind::LocalId, 1),
            "gpu_thread_id_z" => (GpuIntrinsicKind::LocalId, 2),
            "gpu_local_id_x" => (GpuIntrinsicKind::LocalId, 0),
            "gpu_local_id_y" => (GpuIntrinsicKind::LocalId, 1),
            "gpu_local_id_z" => (GpuIntrinsicKind::LocalId, 2),
            "gpu_block_id_x" => (GpuIntrinsicKind::GroupId, 0),
            "gpu_block_id_y" => (GpuIntrinsicKind::GroupId, 1),
            "gpu_block_id_z" => (GpuIntrinsicKind::GroupId, 2),
            "gpu_block_dim_x" => (GpuIntrinsicKind::LocalSize, 0),
            "gpu_block_dim_y" => (GpuIntrinsicKind::LocalSize, 1),
            "gpu_block_dim_z" => (GpuIntrinsicKind::LocalSize, 2),
            "gpu_grid_dim_x" => (GpuIntrinsicKind::NumGroups, 0),
            "gpu_grid_dim_y" => (GpuIntrinsicKind::NumGroups, 1),
            "gpu_grid_dim_z" => (GpuIntrinsicKind::NumGroups, 2),
            "gpu_syncthreads" => {
                return Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::Barrier,
                        args: vec![],
                    },
                    ty: TypeId::NIL,
                }));
            }
            // GPU memory load/store intrinsics with arguments
            "gpu_load_f64" => {
                let ptr_arg = self.lower_expr(&args[0].value, ctx)?;
                let index_arg = self.lower_expr(&args[1].value, ctx)?;
                return Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::GpuLoadF64,
                        args: vec![ptr_arg, index_arg],
                    },
                    ty: TypeId::F64,
                }));
            }
            "gpu_store_f64" => {
                let ptr_arg = self.lower_expr(&args[0].value, ctx)?;
                let index_arg = self.lower_expr(&args[1].value, ctx)?;
                let value_arg = self.lower_expr(&args[2].value, ctx)?;
                return Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::GpuStoreF64,
                        args: vec![ptr_arg, index_arg, value_arg],
                    },
                    ty: TypeId::NIL,
                }));
            }
            "gpu_load_i64" => {
                let ptr_arg = self.lower_expr(&args[0].value, ctx)?;
                let index_arg = self.lower_expr(&args[1].value, ctx)?;
                return Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::GpuLoadI64,
                        args: vec![ptr_arg, index_arg],
                    },
                    ty: TypeId::I64,
                }));
            }
            "gpu_store_i64" => {
                let ptr_arg = self.lower_expr(&args[0].value, ctx)?;
                let index_arg = self.lower_expr(&args[1].value, ctx)?;
                let value_arg = self.lower_expr(&args[2].value, ctx)?;
                return Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::GpuStoreI64,
                        args: vec![ptr_arg, index_arg, value_arg],
                    },
                    ty: TypeId::NIL,
                }));
            }
            _ => return Ok(None),
        };

        // Create a constant dimension argument
        let dim_arg = HirExpr {
            kind: HirExprKind::Integer(dim as i64),
            ty: TypeId::I64,
        };
        Ok(Some(HirExpr {
            kind: HirExprKind::GpuIntrinsic {
                intrinsic: kind,
                args: vec![dim_arg],
            },
            ty: TypeId::I64,
        }))
    }
}


#[cfg(test)]
mod some_record_payload_tests {
    use crate::hir::lower::tests::parse_and_lower;
    use crate::hir::types::{HirModule, HirStmt, HirType, TypeId};

    fn returned_type(module: &HirModule, name: &str) -> TypeId {
        module.functions.iter().find(|f| f.name == name).expect("fixture function")
            .body.iter().find_map(|statement| match statement {
                HirStmt::Return(Some(value)) => Some(value.ty),
                _ => None,
            }).expect("fixture return expression")
    }

    fn assert_nominal_record_binding(declaration: &str) {
        let source = format!(
            "{declaration} Record:\n    reducer: i64\n\nclass Decoy:\n    reducer: bool\n\nfn probe(value: Record) -> i64:\n    return match Some(value):\n        Some(owned): owned.reducer\n        nil: -1\n"
        );
        let module = parse_and_lower(&source).expect("Some(record variable) must lower with its nominal field owner");
        let probe = module.functions.iter().find(|f| f.name == "probe").expect("probe");
        let expected = probe.params.iter().find(|local| local.name == "value").expect("record input").ty;
        let owned = probe.locals.iter().find(|local| local.name == "owned").expect("payload binding");
        assert_eq!(owned.ty, expected, "Some payload must keep the input's exact nominal TypeId");
        assert!(matches!(module.types.get(owned.ty), Some(HirType::Struct { name, .. }) if name == "Record"),
            "payload owner must be Record, never the same-field Decoy: {:?}", module.types.get(owned.ty));
    }

    #[test]
    fn some_class_variable_retains_its_exact_nominal_payload_owner() {
        assert_nominal_record_binding("class");
    }

    #[test]
    fn some_struct_variable_retains_its_exact_nominal_payload_owner() {
        assert_nominal_record_binding("struct");
    }

    #[test]
    fn scalar_and_dynamic_payloads_keep_the_existing_erased_route() {
        for parameter in ["i64", "any"] {
            let source = format!("fn wrap(value: {parameter}) -> any:\n    return Some(value)\n");
            let module = parse_and_lower(&source).expect("unchanged Some fallback fixture");
            assert_eq!(returned_type(&module, "wrap"), TypeId::ANY,
                "non-record/function payload {parameter} must not acquire a nominal owner");
        }
    }

    // #12253: `Some(<array with a declared type>)` is `Option<[T]>`, not erased.
    #[test]
    fn array_payload_with_a_declared_type_is_typed_option() {
        let source = "fn wrap(value: [i64]) -> any:\n    return Some(value)\n";
        let module = parse_and_lower(source).expect("typed array payload fixture");
        let Some(HirType::Enum { name, type_bindings, .. }) = module.types.get(returned_type(&module, "wrap")) else {
            panic!("Some([i64] local) must be an Option enum");
        };
        assert_eq!(name, "Option");
        let payload = type_bindings.get("T").copied().expect("Option<T> binding");
        assert!(matches!(module.types.get(payload), Some(HirType::Array { element, .. }) if *element == TypeId::I64));
    }

    #[test]
    fn existing_some_function_payload_keeps_its_function_binding() {
        let module = parse_and_lower(
            "fn wrap() -> any:\n    val callback = \\x: x + 1\n    return Some(callback)\n"
        ).expect("existing Some(function) route");
        let ty = returned_type(&module, "wrap");
        match module.types.get(ty) {
            Some(HirType::Enum { name, variants, type_bindings, .. }) => {
                assert_eq!(name, "Option");
                let payloads = variants.iter().find(|(variant, _)| variant == "Some")
                    .and_then(|(_, payload)| payload.as_ref()).expect("Some function payload");
                assert_eq!(payloads.len(), 1, "Some must retain exactly one function payload");
                let payload = payloads[0];
                assert!(matches!(module.types.get(payload), Some(HirType::Function { .. })));
                assert_eq!(type_bindings.get("T"), Some(&payload));
            }
            other => panic!("Some(function) lost its typed Option: {other:?}"),
        }
    }

    #[test]
    fn some_dynamic_payload_does_not_guess_an_unrelated_same_named_field_owner() {
        let source = "class Record:\n    reducer: i64\n\nclass Decoy:\n    reducer: bool\n\nfn probe(value: any) -> i64:\n    return match Some(value):\n        Some(owned): owned.reducer\n        nil: -1\n";
        let diagnostic = parse_and_lower(source).err()
            .expect("a dynamic payload must not bypass the ambiguous field-owner rejection")
            .to_string();
        assert!(diagnostic.contains("cannot infer field type")
            && diagnostic.contains("struct 'ANY'")
            && diagnostic.contains("field 'reducer'"),
            "expected the actual ambiguous dynamic-field diagnostic, got {diagnostic}");
    }
}

/// What a safe-code call that hands a value struct to an `any` parameter
/// does (`E-ANY-VALUE-STRUCT`). `SIMPLE_ANY_VALUE_STRUCT=warn` downgrades the
/// error to a warning on stderr, to find the sites a codebase still has.
#[derive(Clone, Copy, PartialEq, Eq)]
enum AnyValueStructPolicy {
    Error,
    Warn,
}

fn any_value_struct_policy() -> AnyValueStructPolicy {
    match std::env::var("SIMPLE_ANY_VALUE_STRUCT").as_deref() {
        Ok("warn") => AnyValueStructPolicy::Warn,
        _ => AnyValueStructPolicy::Error,
    }
}
