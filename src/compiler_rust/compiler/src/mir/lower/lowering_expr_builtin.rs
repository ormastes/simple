//! Built-in call expression lowering (rt_* and print/println family).

use super::lowering_core::{MirLowerResult, MirLowerer};
use crate::hir::{BinOp, HirExpr, HirExprKind, HirType, TypeId};
use crate::mir::effects::CallTarget;
use crate::mir::instructions::{MirInst, UnitOverflowBehavior, VReg};

impl<'a> MirLowerer<'a> {
    /// Render an optional scalar to a runtime string, for `print` and for a
    /// text alike. The slot of a `T?` holds a tagged value, an Option enum, or
    /// nil (`slot_holds_tagged_value`). Under owner decision 2026-12-05, `{x}`
    /// and `print x` render `T?` scalars bare (payload or `nil`), while `{x:?}`
    /// routes through `rt_opt_f64_value_to_string` / `rt_opt_value_to_string`.
    /// Returns `Ok(None)` for every other type, including heap optionals and
    /// `[T?]` elements.
    fn render_optional_scalar_to_string(&mut self, arg: &HirExpr, arg_reg: VReg) -> MirLowerResult<Option<VReg>> {
        // Elements of `[T?]` already carry their exact runtime value (bare tagged
        // scalar / `nil` for `[1, nil]`, or `Option::Some` / `Option::None` for
        // `[Some(1), None]`). Leave them to generic `rt_value_to_string` / `print`,
        // matching `[text?]` and the Rust seed interpreter.
        if self.is_array_optional_element(arg) {
            return Ok(None);
        }
        // An untyped/erased function (`fn relay(x): x`, return_type == TypeId::ANY)
        // returns an erased RuntimeValue (Option::Some / Option::None across the
        // `any` boundary), even if HIR narrowed the call expression type from the
        // argument. Leave it to generic `rt_value_to_string`, matching the interpreter.
        if let HirExprKind::Call { func, .. } = &arg.kind {
            if let HirExprKind::Global(name) = &func.kind {
                if self
                    .hir_functions_by_name
                    .get(name.as_str())
                    .is_some_and(|f| f.return_type == TypeId::ANY)
                {
                    return Ok(None);
                }
            }
        }
        // `val p: Option<i64> = a.last()` renders bare, matching the interpreter.
        let from_accessor = matches!(arg.kind, HirExprKind::Local(index)
            if self.accessor_option_locals.get(&index) == Some(&true));
        if self.is_option_enum(arg.ty) {
            if from_accessor {
                if self.is_f64_optional(arg) {
                    return Ok(Some(self.emit_f64_optional_bare_to_string(arg_reg)?));
                }
                return Ok(Some(self.emit_tagged_optional_bare_to_string(arg_reg)?));
            }
            if self.is_f64_optional(arg) {
                let dest = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: CallTarget::from_name("rt_opt_f64_value_to_string"),
                        args: vec![arg_reg],
                    });
                    dest
                })?;
                return Ok(Some(dest));
            }
            return Ok(None);
        }
        let scalar_inner = match self.type_registry.and_then(|tr| tr.get(arg.ty)) {
            Some(HirType::Pointer { inner, .. }) if Self::is_raw_scalar_type(*inner) => Some(*inner),
            _ => None,
        };
        if let Some(inner) = scalar_inner {
            let dest = match inner {
                TypeId::F32 => self.emit_f32_optional_bare_to_string(arg_reg)?,
                TypeId::F64 => self.emit_f64_optional_bare_to_string(arg_reg)?,
                _ => self.emit_tagged_optional_bare_to_string(arg_reg)?,
            };
            return Ok(Some(dest));
        }
        // Direct untyped `Some(1.5)` expression whose static type is `ANY`.
        if self.is_f64_optional(arg) {
            let dest = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name("rt_opt_f64_value_to_string"),
                    args: vec![arg_reg],
                });
                dest
            })?;
            return Ok(Some(dest));
        }
        Ok(None)
    }

    /// Render a non-float optional scalar (`i8?`..`u64?`, `bool?`) bare:
    /// unwraps `Option::Some(v)` -> `v` and `Option::None` -> `nil`, leaving
    /// flat tagged values and `nil` unchanged before calling `rt_to_string`.
    fn emit_tagged_optional_bare_to_string(&mut self, value: VReg) -> MirLowerResult<VReg> {
        self.with_func(|func, current_block| {
            let unwrapped = func.new_vreg();
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(unwrapped),
                target: CallTarget::from_name("rt_unwrap_or_self"),
                args: vec![value],
            });
            block.instructions.push(MirInst::Call {
                dest: Some(dest),
                target: CallTarget::from_name("rt_to_string"),
                args: vec![unwrapped],
            });
            dest
        })
    }

    /// Render an `f64?` optional bare: unwraps `Option::Some(raw_f64_bits)` to
    /// a temporary `BoxFloat`, maps `Option::None` to `nil`, leaves flat
    /// `HeapFloat` and `nil` as-is, calls `rt_to_string`, and releases any
    /// temporary float box immediately afterwards.
    fn emit_f64_optional_bare_to_string(&mut self, value: VReg) -> MirLowerResult<VReg> {
        let track = self.struct_releases && !self.variant_tests_shadowed && !self.option_payload_helpers_shadowed;
        let (coerced, releases) = self.f64_option_some_as_tagged_float(value, track, false, false, false)?;
        self.with_func(|func, current_block| {
            let unwrapped = func.new_vreg();
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(unwrapped),
                target: CallTarget::from_name("rt_unwrap_or_self"),
                args: vec![coerced],
            });
            block.instructions.push(MirInst::Call {
                dest: Some(dest),
                target: CallTarget::from_name("rt_to_string"),
                args: vec![unwrapped],
            });
            for (release_fn, release_args) in releases {
                block.instructions.push(MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name(release_fn),
                    args: release_args,
                });
            }
            dest
        })
    }

    /// Render an `f32?` optional bare with shortest `f32` digits when present
    /// and `"nil"` when absent (`NIL` or `Option::None`).
    fn emit_f32_optional_bare_to_string(&mut self, value: VReg) -> MirLowerResult<VReg> {
        use crate::mir::effects::LocalKind;
        use crate::mir::function::MirLocal;

        let (slot_addr, none_id, some_id, merge_id) = self.with_func(|func, current_block| {
            let is_none = func.new_vreg();
            let local_index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("$f32_opt_str_{}", local_index),
                ty: TypeId::STRING,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            let addr = func.new_vreg();
            let none_id = func.new_block();
            let some_id = func.new_block();
            let merge_id = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(is_none),
                target: CallTarget::from_name("rt_is_none"),
                args: vec![value],
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index,
            });
            block.terminator = crate::mir::Terminator::Branch {
                cond: is_none,
                then_block: none_id,
                else_block: some_id,
            };
            (addr, none_id, some_id, merge_id)
        })?;

        self.set_current_block(none_id)?;
        self.with_func(|func, current_block| {
            let nil_val = func.new_vreg();
            let rendered = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt {
                dest: nil_val,
                value: 3, // RuntimeValue::NIL
            });
            block.instructions.push(MirInst::Call {
                dest: Some(rendered),
                target: CallTarget::from_name("rt_to_string"),
                args: vec![nil_val],
            });
            block.instructions.push(MirInst::Store {
                addr: slot_addr,
                value: rendered,
                ty: TypeId::STRING,
            });
        })?;
        self.finalize_block_jump(merge_id)?;

        self.set_current_block(some_id)?;
        self.with_func(|func, current_block| {
            let bits = func.new_vreg();
            let float = func.new_vreg();
            let rendered = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(bits),
                target: CallTarget::from_name("rt_option_float_bits"),
                args: vec![value],
            });
            block.instructions.push(MirInst::Cast {
                dest: float,
                source: bits,
                from_ty: TypeId::F64,
                to_ty: TypeId::F64,
            });
            block.instructions.push(MirInst::Call {
                dest: Some(rendered),
                target: CallTarget::from_name("rt_raw_f32_to_string"),
                args: vec![float],
            });
            block.instructions.push(MirInst::Store {
                addr: slot_addr,
                value: rendered,
                ty: TypeId::STRING,
            });
        })?;
        self.finalize_block_jump(merge_id)?;

        self.set_current_block(merge_id)?;
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Load {
                dest,
                addr: slot_addr,
                ty: TypeId::STRING,
            });
            dest
        })
    }

    pub(super) fn is_option_enum(&self, ty: TypeId) -> bool {
        matches!(self.type_registry.and_then(|tr| tr.get(ty)), Some(HirType::Enum { name, .. }) if name == "Option")
    }

    /// Materialize `if cond_reg: then_reg else: else_reg` from already-lowered
    /// VRegs (not `HirExpr`s). Mirrors the block/temp-local machinery of
    /// `lower_if_expr` (temp local -> branch -> per-arm store -> merge ->
    /// load), but deliberately does NOT re-lower `then`/`else` from source:
    /// `lower_min_max_abs` below calls this with VRegs it already computed
    /// once, and re-lowering the same `HirExpr` a second time would
    /// double-evaluate any side effects the argument expression has (e.g. a
    /// function call passed as one of `min`'s two arguments).
    pub(super) fn lower_select_from_regs(
        &mut self,
        cond_reg: VReg,
        then_reg: VReg,
        else_reg: VReg,
        ty: TypeId,
    ) -> MirLowerResult<VReg> {
        use crate::mir::effects::LocalKind;
        use crate::mir::function::MirLocal;

        let temp_local_index = self.with_func(|func, _| {
            let index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("$select_merge_{}", index),
                ty,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            index
        })?;

        let temp_addr = self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: temp_local_index,
            });
            addr
        })?;

        let (then_id, else_id, merge_id) = self.with_func(|func, current_block| {
            let then_id = func.new_block();
            let else_id = func.new_block();
            let merge_id = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.terminator = crate::mir::Terminator::Branch {
                cond: cond_reg,
                then_block: then_id,
                else_block: else_id,
            };
            (then_id, else_id, merge_id)
        })?;

        self.set_current_block(then_id)?;
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Store {
                addr: temp_addr,
                value: then_reg,
                ty,
            });
        })?;
        self.finalize_block_jump(merge_id)?;

        self.set_current_block(else_id)?;
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Store {
                addr: temp_addr,
                value: else_reg,
                ty,
            });
        })?;
        self.finalize_block_jump(merge_id)?;

        self.set_current_block(merge_id)?;
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Load {
                dest,
                addr: temp_addr,
                ty,
            });
            dest
        })
    }

    /// Lower bare `min(a, b)` / `max(a, b)` / `abs(a)` directly as
    /// comparisons + a select, instead of a call to an external symbol
    /// literally named "min"/"max"/"abs" (gap 6: no runtime/libc symbol by
    /// those names exists — bare `min`/`max`/`abs` fell through to a generic
    /// external `Call` that only ever links by accident, and never for the
    /// JIT/cranelift backend, which has no such symbol registered at all).
    /// The sibling `sqrt`/`floor`/`ceil`/`pow` builtins in this same dispatch
    /// DO map to real libm symbols, but linking to them was not enough: that
    /// same generic `Call` used the integer ABI, which libm does not answer.
    /// See `lower_libm_math` below (Defect B).
    ///
    /// Contract matched here is the interpreter's own (PROVED by reading
    /// `interpreter_extern/math.rs`): `min`/`max` take exactly 2 args,
    /// `abs` exactly 1, all `i64`-typed, non-variadic — HIR lowering already
    /// enforces this shape (`lower_utility_builtin` in
    /// `hir/lower/expr/calls.rs` routes `abs`/`min`/`max` through
    /// `lower_builtin_call(name, args, TypeId::I64, ctx)`), so this only
    /// needs to special-case the exact arities the HIR side always produces
    /// for these three names; anything else falls through to the previous
    /// (already-broken) generic path unchanged.
    ///
    /// This lives at the MIR-lowering layer, upstream of every backend
    /// (interpreter-over-MIR if any, cranelift/JIT, LLVM/native), so it is a
    /// single fix point rather than a per-backend one — matching the same
    /// `if a < b: a else: b` semantics `src/lib/*/runtime_wrappers.spl`
    /// already hand-writes in pure Simple as a workaround (confirmed by
    /// reading those files; not touched here).
    fn lower_min_max_abs(&mut self, name: &str, args: &[HirExpr], expr_ty: TypeId) -> Option<MirLowerResult<VReg>> {
        match (name, args.len()) {
            ("min", 2) | ("max", 2) => Some((|| {
                let a_reg = self.lower_expr(&args[0])?;
                let b_reg = self.lower_expr(&args[1])?;
                let cmp_op = if name == "min" { BinOp::Lt } else { BinOp::Gt };
                let cond_reg = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::BinOp {
                        dest,
                        op: cmp_op,
                        left: a_reg,
                        right: b_reg,
                    });
                    dest
                })?;
                // min: cond (a<b) true -> a, false -> b.
                // max: cond (a>b) true -> a, false -> b.
                self.lower_select_from_regs(cond_reg, a_reg, b_reg, expr_ty)
            })()),
            ("abs", 1) => Some((|| {
                let a_reg = self.lower_expr(&args[0])?;
                let (cond_reg, neg_reg) = self.with_func(|func, current_block| {
                    let zero = func.new_vreg();
                    let cond = func.new_vreg();
                    let neg = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
                    block.instructions.push(MirInst::BinOp {
                        dest: cond,
                        op: BinOp::Lt,
                        left: a_reg,
                        right: zero,
                    });
                    block.instructions.push(MirInst::BinOp {
                        dest: neg,
                        op: BinOp::Sub,
                        left: zero,
                        right: a_reg,
                    });
                    (cond, neg)
                })?;
                // cond (a<0) true -> -a, false -> a.
                self.lower_select_from_regs(cond_reg, neg_reg, a_reg, expr_ty)
            })()),
            _ => None,
        }
    }

    /// Emit `Cast { source, from_ty, to_ty }` unless it would be a no-op.
    fn cast_reg(&mut self, source: VReg, from_ty: TypeId, to_ty: TypeId) -> MirLowerResult<VReg> {
        if from_ty == to_ty {
            return Ok(source);
        }
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Cast {
                dest,
                source,
                from_ty,
                to_ty,
            });
            dest
        })
    }

    /// Lower bare `sqrt(x)` / `floor(x)` / `ceil(x)` / `pow(a, b)` as a call to
    /// the **`rt_math_*` runtime symbols**, whose signatures are declared as
    /// `f64 -> f64` (`f64, f64 -> f64` for `pow`) in
    /// `codegen/runtime_sffi.rs::RUNTIME_FUNCS`, with explicit `Cast`s into and
    /// out of `f64`.
    ///
    /// DEFECT B (doc/08_tracking/bug/numeric_builtins_hardcode_i64_result_type_2026-08-10.md).
    /// Previously these four fell through to a generic external `MirInst::Call`
    /// to symbols literally named `sqrt`/`floor`/`ceil`/`pow`. Those link to
    /// **libm**, which takes and returns a `double` in `xmm0` — but the generic
    /// call is emitted with the **integer ABI**, so the arguments went into
    /// integer registers and the result was read from `rax`, which libm never
    /// wrote. The tell was `sqrt(16)` returning `0`: libm had correctly put
    /// `4.0` in `xmm0` and `rax` happened to be zero. Every other case read
    /// stale register/stack contents, which is why the same expression printed
    /// *different* garbage on consecutive runs and looked like uninitialised
    /// memory. It was not — it was an ABI mismatch.
    ///
    /// A float-ABI external-call path already existed and did not have to be
    /// built: `RUNTIME_FUNCS` carries real `F64` parameter/return signatures,
    /// `codegen/instr/calls.rs::adapt_args_to_signature` converts arguments to
    /// the declared types at the call site, and the `f64 **` operator in
    /// `codegen/instr/core.rs` already calls `rt_math_pow` this way. The fix is
    /// therefore to route these four onto that existing path rather than to
    /// teach the generic integer call about floats.
    ///
    /// Why MIR lowering and not a `.spl` site: like Defect A, this mapping from
    /// builtin name to emitted call exists **only** in the Rust seed's MIR
    /// lowering. There is no pure-Simple file that expresses it, so the repo's
    /// "fix `.spl` not Rust" default has nothing to apply to. Fixing it here —
    /// one layer upstream of every backend (interpreter-over-MIR, cranelift/JIT,
    /// LLVM/native) — is a single fix point rather than a per-backend one,
    /// exactly as `lower_min_max_abs` above.
    ///
    /// Integer callers keep integer results: `expr_ty` is already derived from
    /// the argument types by `numeric_builtin_result_ty` (Defect A), so
    /// `sqrt(16)` computes in `f64` and casts back to `i64` => `4`, matching the
    /// interpreter-fallback lane (`interpreter_extern/math.rs`) exactly.
    fn lower_libm_math(&mut self, name: &str, args: &[HirExpr], expr_ty: TypeId) -> Option<MirLowerResult<VReg>> {
        let rt_name = match (name, args.len()) {
            ("sqrt", 1) => "rt_math_sqrt",
            ("floor", 1) => "rt_math_floor",
            ("ceil", 1) => "rt_math_ceil",
            ("pow", 2) => "rt_math_pow",
            _ => return None,
        };
        Some((|| {
            let mut arg_regs = Vec::with_capacity(args.len());
            for arg in args {
                let reg = self.lower_expr(arg)?;
                // Anything not already a float is treated as an integer, which
                // is what the previous behaviour assumed too (TypeId::ANY
                // included) — so incomplete inference keeps the integer path.
                let from_ty = match arg.ty {
                    TypeId::F64 => TypeId::F64,
                    TypeId::F32 => TypeId::F32,
                    _ => TypeId::I64,
                };
                arg_regs.push(self.cast_reg(reg, from_ty, TypeId::F64)?);
            }
            let call_dest = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name(rt_name),
                    args: arg_regs,
                });
                dest
            })?;
            let result_ty = match expr_ty {
                TypeId::F64 => TypeId::F64,
                TypeId::F32 => TypeId::F32,
                _ => TypeId::I64,
            };
            self.cast_reg(call_dest, TypeId::F64, result_ty)
        })())
    }

    /// The enum cast forwards the constructor's word straight to the checked
    /// reader. Confirm the actual producer and cast before reclaiming its box.
    fn confirm_explicit_option_temporary(&mut self, operand: &HirExpr, reg: VReg) -> MirLowerResult<Option<VReg>> {
        if !self.scalar_option_releases {
            return Ok(None);
        }
        if self.is_plain_fresh_scalar_option_call(operand, reg) {
            return Ok(Some(reg));
        }
        let HirExprKind::Cast { expr, target } = &operand.kind else {
            return Ok(None);
        };
        if !matches!(self.type_registry.and_then(|registry| registry.get(*target)),
            Some(HirType::Enum { name, .. }) if name == "Option")
            || !(super::returned_struct_free::is_direct_scalar_some(expr)
                || super::returned_struct_free::is_direct_float_some(expr))
        {
            return Ok(None);
        }
        self.with_func(|func, block| match func.block_mut(block).unwrap().instructions.as_slice() {
            [.., MirInst::OptionSome { dest: owner, .. }, MirInst::Cast { dest, source, to_ty, .. }]
                if *dest == reg && *source == *owner && *to_ty == *target => Some(*owner),
            _ => None,
        })
    }

    pub(super) fn lower_builtin_call_expr(
        &mut self,
        name: &str,
        args: &[HirExpr],
        expr_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        if name == "rt_float_array_numeric_input" && !self.signed_word_lane {
            return Err(super::lowering_core::MirLowerError::Unsupported(
                "this target cannot check an erased floating-array input; supply a statically numeric value".into(),
            ));
        }
        if let Some(result) = self.lower_min_max_abs(name, args, expr_ty) {
            return result;
        }
        if let Some(result) = self.lower_libm_math(name, args, expr_ty) {
            return result;
        }

        // The BDD matcher builtins take tagged `RuntimeValue`s, but a typed
        // scalar operand reaches MIR raw. `expect(x).to_equal(0)` with `x: any`
        // compared a tagged word against a raw `0`, so equal values failed and
        // the message rendered nonsense ("Expected nil to equal 0"). Box each
        // operand by its static type, the same rule as an `any` parameter.
        // Bug: doc/08_tracking/bug/seed_jit_spec_files_never_jit_2026-11-04.md
        if matches!(name, "rt_bdd_expect_eq_rv" | "rt_bdd_expect_truthy_rv") {
            let mut regs = Vec::with_capacity(args.len());
            for arg in args {
                let reg = self.lower_expr(arg)?;
                regs.push(self.box_arg_for_any_param(reg, arg)?);
            }
            // The runtime matcher sees erased handles. Compare known value
            // structs like == while MIR still has the field layout. Reuse
            // the evaluated operands so calls with side effects run once.
            let mut name = name.to_string();
            if let ("rt_bdd_expect_eq_rv", [left, right]) = (name.as_str(), args) {
                if (left.ty == right.ty && self.copies_as_value_struct(left.ty))
                    || (self.has_user_eq_method(left.ty) && self.has_user_eq_method(right.ty))
                {
                    if let Some(equal) =
                        self.lower_struct_field_equality(BinOp::Eq, left.ty, right.ty, regs[0], regs[1])?
                    {
                        name = "rt_bdd_expect_truthy_rv".to_string();
                        regs = vec![equal];
                    }
                }
            }
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name(&name),
                    args: regs,
                });
                dest
            });
        }

        // The value a `&mut` parameter ended with, tagged for a scalar type.
        if let ("rt_mut_param_take", [index]) = (name, args) {
            let index = self.lower_expr(index)?;
            let tagged = self.with_func(|func, current_block| {
                let taken = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(taken),
                    target: CallTarget::from_name(name),
                    args: vec![index],
                });
                taken
            })?;
            return self.unbox_scalar_for_raw_slot(expr_ty, TypeId::ANY, tagged);
        }

        // Optional bool payloads use rt_value_bool, not BoxInt. After HIR
        // peels bool? for an if-val binding, decode the tagged payload into
        // a native bool. Do not use rt_is_some: Some(false) is present.
        if name == "rt_unwrap_or_self"
            && args.len() == 1
            && expr_ty == TypeId::BOOL
            && args[0].ty != TypeId::ANY
            && self.slot_holds_tagged_optional(args[0].ty)
        {
            let arg_reg = self.lower_expr(&args[0])?;
            return self.with_func(|func, current_block| {
                let payload = func.new_vreg();
                let boolean = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(payload),
                    target: CallTarget::from_name("rt_unwrap_or_self"),
                    args: vec![arg_reg],
                });
                block.instructions.push(MirInst::Call {
                    dest: Some(boolean),
                    target: CallTarget::from_name("rt_value_as_bool"),
                    args: vec![payload],
                });
                boolean
            });
        }

        // `rt_unwrap_or_self` returns a tagged RuntimeValue. When the HIR site
        // typed the RESULT as a BoxInt-family scalar while the ARGUMENT is a
        // tagged optional slot (`T?` over a scalar — never plain ANY, whose
        // pre-existing call sites keep their behavior), decode it here, the
        // same name-keyed unbox `rt_enum_payload` gets below. Both optional
        // representations are BoxInt'd for this family (raw migration form via
        // `box_scalar_for_tagged_slot`, enum `Some(x)` int payloads at
        // construction), so `UnboxInt` is the exact inverse either way.
        // Producers: `??` (hir lower_coalesce), `if val` bindings
        // (build_if_let_binding_stmts), `.unwrap()`.
        // Bug: doc/08_tracking/bug/optional_i64_return_payload_corruption_2026-08-31.md
        if name == "rt_unwrap_or_self"
            && args.len() == 1
            && args[0].ty != TypeId::ANY
            && self.slot_holds_tagged_optional(args[0].ty)
            && matches!(
                expr_ty,
                TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32
            )
        {
            let arg_reg = self.lower_expr(&args[0])?;
            let raw_result = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name("rt_unwrap_or_self"),
                    args: vec![arg_reg],
                });
                dest
            })?;
            let (to_bits, signed_opt): (u8, Option<bool>) = match expr_ty {
                TypeId::U8 => (8, Some(false)),
                TypeId::U16 => (16, Some(false)),
                TypeId::U32 => (32, Some(false)),
                TypeId::I8 => (8, Some(true)),
                TypeId::I16 => (16, Some(true)),
                TypeId::I32 => (32, Some(true)),
                _ => (0, None),
            };
            return self.with_func(|func, current_block| {
                let unboxed = func.new_vreg();
                let narrowed_opt = signed_opt.map(|_| func.new_vreg());
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::UnboxInt {
                    dest: unboxed,
                    value: raw_result,
                });
                if let (Some(narrowed), Some(signed)) = (narrowed_opt, signed_opt) {
                    block.instructions.push(MirInst::UnitNarrow {
                        dest: narrowed,
                        value: unboxed,
                        from_bits: 64,
                        to_bits,
                        signed,
                        overflow: UnitOverflowBehavior::Wrap,
                    });
                    narrowed
                } else {
                    unboxed
                }
            });
        }

        // Same contract for the non-BoxInt scalars a `T?` can hold: `bool?`
        // is tagged through `rt_value_bool` and `f64?` through
        // `rt_value_float`, so the decoders are `rt_value_truthy` and
        // `UnboxFloat` (exactly what `unbox_scalar_for_raw_slot` uses for a
        // raw bool/float local). Producer: `??` on `bool?`/`f32?`/`f64?`
        // (hir lower_coalesce), whose result is typed as the raw scalar.
        if name == "rt_unwrap_or_self"
            && args.len() == 1
            && args[0].ty != TypeId::ANY
            && self.slot_holds_tagged_optional(args[0].ty)
            && matches!(expr_ty, TypeId::BOOL | TypeId::F32 | TypeId::F64 | TypeId::U64)
        {
            let arg_reg = self.lower_expr(&args[0])?;
            // A float optional may be the Option enum holding RAW IEEE bits
            // (explicit `Some(x)`) or the flat tagged float; read either
            // exactly. seed_jit_explicit_f64_option_some_typed_readers_lose_low_mantissa_bits_2026-11-27
            if matches!(expr_ty, TypeId::F32 | TypeId::F64) {
                return self.read_present_float_option_payload(arg_reg, expr_ty);
            }
            let raw_result = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name("rt_unwrap_or_self"),
                    args: vec![arg_reg],
                });
                dest
            })?;
            // `u64` payloads (BoxInt or `rt_value_u64`-tagged) are decoded by
            // `rt_value_as_u64`. The explicit `Option<u64>` enum slot is not
            // `slot_holds_tagged_value`, so `unbox_scalar_for_raw_slot` would
            // skip the decode and leave the tagged word (5 printed as 40).
            if expr_ty == TypeId::U64 {
                return self.unbox_u64_runtime_value(raw_result);
            }
            return self.unbox_scalar_for_raw_slot(expr_ty, args[0].ty, raw_result);
        }

        // Both enum payload readers and checked unwrap return the payload in
        // the runtime's tagged slot. Decode a native scalar only after the
        // checked helper has had the chance to trap on None/Err.
        if matches!(name, "rt_enum_payload" | "rt_unwrap_or_trap") && args.len() == 1 {
            // `xs.pop().unwrap()` (and first/last/remove): the typed accessor
            // lowering unboxes scalar elements right after the runtime call,
            // which would hand this checked helper a NATIVE word — a present 3
            // reads as nil and an absent nil reads as 3. Ask the accessor to
            // return the raw slot; the unbox below then runs on the checked
            // payload. Only a direct (non-call) receiver is deferred so the
            // flag cannot be consumed by an inner accessor first.
            // doc/08_tracking/bug/stage2_unwrap_on_array_pop_yields_nil_2026-09-13.md
            let defers_accessor_unbox = name == "rt_unwrap_or_trap"
                && matches!(
                    &args[0].kind,
                    crate::hir::HirExprKind::MethodCall { receiver, method, args: accessor_args, .. }
                        if !matches!(receiver.kind, crate::hir::HirExprKind::MethodCall { .. })
                            && ((accessor_args.is_empty() && matches!(method.as_str(), "first" | "last" | "pop"))
                                || (accessor_args.len() == 1 && method == "remove"))
                );
            let previous = std::mem::replace(&mut self.defer_accessor_unbox, defers_accessor_unbox);
            let arg_reg = self.lower_expr(&args[0]);
            self.defer_accessor_unbox = previous;
            let arg_reg = arg_reg?;
            let owned_option = if name == "rt_unwrap_or_trap"
                && (super::returned_struct_free::is_direct_scalar_option_payload(expr_ty)
                    || matches!(expr_ty, TypeId::F64 | TypeId::F32))
            {
                self.confirm_explicit_option_temporary(&args[0], arg_reg)?
            } else {
                None
            };
            let owner = owned_option.map(|value| self.emit_object_unscoped_answer(value)).transpose()?;
            let is_erased_any = expr_ty == TypeId::ANY
                || matches!(self.type_registry.and_then(|r| r.get(expr_ty)), Some(HirType::Any));
            let payload_call_name = if self.signed_word_lane && is_erased_any {
                match name {
                    "rt_enum_payload" => "rt_enum_payload_tagged",
                    "rt_unwrap_or_trap" => "rt_unwrap_or_trap_tagged",
                    _ => name,
                }
            } else {
                name
            };
            let raw_result = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name(payload_call_name),
                    args: vec![arg_reg],
                });
                dest
            })?;
            if let (Some(value), Some(owner)) = (owned_option, owner) {
                // Keep empty here — release runs after `raw_result` is unboxed below
                // because `rt_option_release_local` also frees wide HeapInt/HeapUInt
                // payloads that `raw_result` still references.
                let _ = (value, owner);
            }

            // If the expected type is known to be a native int/float, unbox now.
            let needs_int_unbox = matches!(
                expr_ty,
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
            let needs_float_unbox = matches!(expr_ty, TypeId::F32 | TypeId::F64);

            let unboxed = if expr_ty == TypeId::U64 {
                self.unbox_u64_runtime_value(raw_result)?
            } else if expr_ty == TypeId::BOOL && name == "rt_unwrap_or_trap" {
                // A bool is no boxed int: the word of a present false is not 0.
                self.unbox_scalar_for_raw_slot(TypeId::BOOL, TypeId::ANY, raw_result)?
            } else if needs_int_unbox {
                // FR-DRIVER-0002b: narrow after UnboxInt so the dest VReg gets
                // stamped with the correct narrow TypeId (U8/U16/U32/I8/I16/I32).
                let (to_bits, signed_opt): (u8, Option<bool>) = match expr_ty {
                    TypeId::U8 => (8, Some(false)),
                    TypeId::U16 => (16, Some(false)),
                    TypeId::U32 => (32, Some(false)),
                    TypeId::I8 => (8, Some(true)),
                    TypeId::I16 => (16, Some(true)),
                    TypeId::I32 => (32, Some(true)),
                    // U64/I64/BOOL: keep i64-typed unboxed VReg unchanged.
                    _ => (0, None),
                };
                self.with_func(|func, current_block| {
                    let unboxed = func.new_vreg();
                    let narrowed_opt = signed_opt.map(|_| func.new_vreg());
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::UnboxInt {
                        dest: unboxed,
                        value: raw_result,
                    });
                    if let (Some(narrowed), Some(signed)) = (narrowed_opt, signed_opt) {
                        block.instructions.push(MirInst::UnitNarrow {
                            dest: narrowed,
                            value: unboxed,
                            from_bits: 64,
                            to_bits,
                            signed,
                            overflow: UnitOverflowBehavior::Wrap,
                        });
                        narrowed
                    } else {
                        unboxed
                    }
                })?
            } else if needs_float_unbox
                && name == "rt_unwrap_or_trap"
                && (defers_accessor_unbox || (args[0].ty != TypeId::ANY && self.slot_holds_tagged_optional(args[0].ty)))
            {
                // The checked value may be the bare boxed float (an array slot
                // word, a flat `f64?`) or a Some with raw bits.
                self.read_present_float_option_payload(arg_reg, expr_ty)?
            } else if expr_ty == TypeId::F64 {
                // Enum f64 payloads are stored RAW in the enum's 64-bit payload
                // slot: every construct site (Some/Ok/Err and user-enum
                // single-field, `box_enum_payload_if_needed` / the EnumWith
                // path) excludes floats from BoxInt/BoxFloat, so the slot holds
                // the verbatim IEEE-754 bit pattern and `rt_enum_payload`
                // returns that raw i64. Emitting `UnboxFloat` here would apply
                // the tagged-float mask `(bits >> 3) << 3`, zeroing the low 3
                // mantissa bits and corrupting any f64 with nonzero low bits
                // (e.g. 0.1) — the enum_payload f64 precision leak. `UnboxFloat`
                // must stay masked for genuinely BoxFloat'd values (array/dict
                // f64 in `lowering_expr_collection`), so it cannot be de-masked
                // globally.
                //
                // Instead reinterpret the raw bits with an F64->F64 self-cast:
                //   - cranelift: the float->float cast bitcasts an i64-typed
                //     source to f64 (see codegen `compile_cast`), the lossless
                //     reinterpret with no mask;
                //   - LLVM: `Cast` stamps the dest F64 in the type map while the
                //     tagged-i64 ABI coerces i64->f64 via `bitcast` at each typed
                //     use (`coerce_value_to_type`); without this stamp the value
                //     stays i64 and the `==` compare / return mis-handles it;
                //   - MIR interpreter: identity.
                self.with_func(|func, current_block| {
                    let casted = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Cast {
                        dest: casted,
                        source: raw_result,
                        from_ty: TypeId::F64,
                        to_ty: TypeId::F64,
                    });
                    casted
                })?
            } else if needs_float_unbox {
                // F32 enum payloads keep the existing tagged path. Their
                // construct-side representation (f32 stored via a separate
                // coercion) is a distinct concern from the f64 precision leak
                // and is out of scope here.
                self.with_func(|func, current_block| {
                    let unboxed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::UnboxFloat {
                        dest: unboxed,
                        value: raw_result,
                    });
                    unboxed
                })?
            } else {
                // Strings, arrays, objects are already valid as RuntimeValue pointers
                raw_result
            };
            if let (Some(value), Some(owner)) = (owned_option, owner) {
                self.emit_release_if_owner_live(owner, |lowerer| lowerer.emit_option_box_release(value))?;
            }
            return Ok(unboxed);
        }

        // Special handling for send (actor message send: box scalar payloads
        // so rt_actor_send always receives a valid tagged RuntimeValue).
        if name == "send" && args.len() == 2 {
            let actor_reg = self.lower_expr(&args[0])?;
            let message_reg = self.lower_expr(&args[1])?;
            let boxed_msg = self.box_arg_for_any_param(message_reg, &args[1])?;
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ActorSend {
                    actor: actor_reg,
                    message: boxed_msg,
                });
                // send returns nil (tagged RuntimeValue::NIL = 3)
                block.instructions.push(MirInst::ConstInt { dest, value: 3 });
                dest
            });
        }

        // Special handling for recv (actor mailbox receive -> tagged RuntimeValue)
        if name == "recv" && args.is_empty() {
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ActorRecv { dest });
                dest
            });
        }

        // Special handling for join
        if name == "join" && args.len() == 1 {
            let actor_reg = self.lower_expr(&args[0])?;
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ActorJoin { dest, actor: actor_reg });
                dest
            });
        }

        // Special handling for reply
        if name == "reply" && args.len() == 1 {
            let message_reg = self.lower_expr(&args[0])?;
            let boxed_msg = self.box_arg_for_any_param(message_reg, &args[0])?;
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ActorReply { message: boxed_msg });
                // Reply returns nil (tagged RuntimeValue::NIL = 3)
                block.instructions.push(MirInst::ConstInt { dest, value: 3 });
                dest
            });
        }

        // Special handling for rt_value_to_string and Option debug formatting (`{x:?}` / `{x.?:?}`)
        if matches!(
            name,
            "rt_value_to_string" | "rt_value_debug_to_string" | "rt_opt_value_to_string_debug"
        ) && args.len() == 1
        {
            let is_debug = name != "rt_value_to_string";
            let force_opt_debug = name == "rt_opt_value_to_string_debug";
            let arg = &args[0];
            let arg_reg = self.lower_expr(arg)?;

            // Under `{x:?}` / `{x.?:?}`, render Optional values in canonical
            // `Option::Some(v)` / `Option::None` debug form (even for plain
            // scalar joins or accessor locals).
            if is_debug {
                if self.is_f64_optional(arg) {
                    return self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::Call {
                            dest: Some(dest),
                            target: CallTarget::from_name("rt_opt_f64_value_to_string"),
                            args: vec![arg_reg],
                        });
                        dest
                    });
                }
                let is_opt_ty = self.is_option_enum(arg.ty)
                    || matches!(self.type_registry.and_then(|tr| tr.get(arg.ty)), Some(HirType::Pointer { .. }));
                if is_opt_ty || force_opt_debug {
                    let boxed_arg = if !is_opt_ty {
                        self.box_arg_for_any_param(arg_reg, arg)?
                    } else {
                        arg_reg
                    };
                    return self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::Call {
                            dest: Some(dest),
                            target: CallTarget::from_name("rt_opt_value_to_string"),
                            args: vec![boxed_arg],
                        });
                        dest
                    });
                }
                if arg.ty == TypeId::STRING
                    || matches!(self.type_registry.and_then(|tr| tr.get(arg.ty)), Some(HirType::String))
                {
                    return Ok(arg_reg);
                }
            }

            // Flat struct/class values have no runtime type header; render
            // them field by field (see emit_struct_to_string).
            if let Some(rendered) = self.emit_struct_to_string(arg_reg, arg.ty)? {
                return Ok(rendered);
            }

            // U64 and I64 must both bypass BoxInt: it packs the payload as
            // `(value << 3) | TAG_INT`, so only a signed 61-bit magnitude
            // survives (i64::MAX -> -1, 2^62 -> 0). Same reasoning as the
            // print-arg bypass below; see
            // doc/08_tracking/bug/stress_f02_i64_boxing_truncation_2026-07-17.md.
            if matches!(arg.ty, TypeId::U64 | TypeId::I64 | TypeId::F32) {
                let raw_fn = match arg.ty {
                    TypeId::U64 => "rt_raw_u64_to_string",
                    TypeId::F32 => "rt_raw_f32_to_string",
                    _ => "rt_raw_i64_to_string",
                };
                return self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: CallTarget::from_name(raw_fn),
                        args: vec![arg_reg],
                    });
                    dest
                });
            }

            // Optional scalar (`i64?`/`f64?`/`f32?`/`bool?`/etc., HirType::Pointer)
            // renders bare (payload or `nil`) under owner decision 2026-12-05;
            // explicit `Option<f64>`/`Option<f32>` keeps `Option::Some(v)`/`Option::None`.
            if let Some(rendered) = self.render_optional_scalar_to_string(arg, arg_reg)? {
                return Ok(rendered);
            }

            // Check if argument is a native integer or float type that needs boxing
            let needs_boxing = matches!(
                arg.ty,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
            );
            let needs_float_boxing = arg.ty == TypeId::F64;
            let needs_bool_boxing = arg.ty == TypeId::BOOL;

            return self.with_func(|func, current_block| {
                // Box the argument if it's a native type
                let boxed_arg = if needs_bool_boxing {
                    // Bool needs special boxing via rt_value_bool to preserve true/false
                    let boxed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(boxed),
                        target: CallTarget::from_name("rt_value_bool"),
                        args: vec![arg_reg],
                    });
                    boxed
                } else if needs_boxing {
                    let boxed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::BoxInt {
                        dest: boxed,
                        value: arg_reg,
                    });
                    boxed
                } else if needs_float_boxing {
                    let boxed = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::BoxFloat {
                        dest: boxed,
                        value: arg_reg,
                    });
                    boxed
                } else {
                    // Strings, arrays, etc. are already RuntimeValues
                    arg_reg
                };

                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name("rt_value_to_string"),
                    args: vec![boxed_arg],
                });
                dest
            });
        }

        // Runtime numeric kernels that return a scalar pack the result as RuntimeValue.
        // Unbox them when the HIR expects a native float.
        if matches!(
            name,
            "rt_numeric_dot_f32"
                | "rt_numeric_sum_f32"
                | "rt_numeric_min_f32"
                | "rt_numeric_max_f32"
                | "rt_numeric_sum_f64"
                | "rt_numeric_dot_f64"
                | "rt_numeric_xor_sum_u64"
        ) && matches!(expr_ty, TypeId::F32 | TypeId::F64)
        {
            let mut arg_regs = Vec::new();
            for arg in args {
                arg_regs.push(self.lower_expr(arg)?);
            }

            return self.with_func(|func, current_block| {
                let raw_result = func.new_vreg();
                let unboxed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(raw_result),
                    target: CallTarget::from_name(name),
                    args: arg_regs,
                });
                block.instructions.push(MirInst::UnboxFloat {
                    dest: unboxed,
                    value: raw_result,
                });
                unboxed
            });
        }

        if name == "rt_numeric_xor_sum_u64" && matches!(expr_ty, TypeId::U64) {
            let mut arg_regs = Vec::new();
            for arg in args {
                arg_regs.push(self.lower_expr(arg)?);
            }

            return self.with_func(|func, current_block| {
                let raw_result = func.new_vreg();
                let unboxed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(raw_result),
                    target: CallTarget::from_name(name),
                    args: arg_regs,
                });
                block.instructions.push(MirInst::UnboxInt {
                    dest: unboxed,
                    value: raw_result,
                });
                unboxed
            });
        }

        // Special handling for print/println/eprint/eprintln - box numeric args
        if matches!(
            name,
            "print" | "println" | "eprint" | "eprintln" | "print_raw" | "eprint_raw" | "dprint"
        ) {
            let mut boxed_arg_regs = Vec::new();
            let mut fresh_print_strings = Vec::new();
            for arg in args {
                let arg_reg = self.lower_expr(arg)?;
                if let Some(rendered) = self.emit_struct_to_string(arg_reg, arg.ty)? {
                    boxed_arg_regs.push(rendered);
                    continue;
                }
                // BoxInt/BoxFloat pack a value into the 61-bit tagged-int
                // RuntimeValue payload (`(value << 3) | TAG_INT`); any i64/u64
                // magnitude outside that range silently loses its top bits
                // (e.g. i64::MAX boxes to -1, 2^62 boxes to 0 -- see
                // doc/08_tracking/bug/stress_f02_i64_boxing_truncation_2026-07-17.md).
                // u64 already routes around this via rt_raw_u64_to_string;
                // I64 needs the signed counterpart for the same reason.
                // F32 routes via rt_raw_f32_to_string for shortest f32 digits.
                if matches!(arg.ty, TypeId::U64 | TypeId::I64 | TypeId::F32) {
                    let raw_to_string_fn = match arg.ty {
                        TypeId::U64 => "rt_raw_u64_to_string",
                        TypeId::F32 => "rt_raw_f32_to_string",
                        _ => "rt_raw_i64_to_string",
                    };
                    let stringified = self.with_func(|func, current_block| {
                        let stringified = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::Call {
                            dest: Some(stringified),
                            target: CallTarget::from_name(raw_to_string_fn),
                            args: vec![arg_reg],
                        });
                        stringified
                    })?;
                    fresh_print_strings.push(stringified);
                    boxed_arg_regs.push(stringified);
                    continue;
                }
                // An optional scalar is rendered identically for `print a` and
                // `print "{a}"` (bare payload or `nil`, owner decision 2026-12-05;
                // seed_jit_prints_optional_scalar_wrong_2026-12-23).
                if let Some(stringified) = self.render_optional_scalar_to_string(arg, arg_reg)? {
                    fresh_print_strings.push(stringified);
                    boxed_arg_regs.push(stringified);
                    continue;
                }
                // I64/U64 are handled above via the raw-to-string bypass (both can
                // exceed the 61-bit boxed-int range); this list only covers widths
                // that always fit.
                // `i8` is NOT a bool. TypeId::I8 and TypeId::BOOL both lower to the
                // cranelift `types::I8` machine type, and that coincidence was baked in
                // here as `arg.ty == TypeId::I8` being routed through `rt_value_bool`.
                // `rt_value_bool` takes a C `bool`; handing it an arbitrary i8 payload is
                // UB and in practice produced a TAG_SPECIAL word whose payload is the
                // raw integer, so `print 5i8` rendered `<special:5>`, `print 0i8` rendered
                // `false` and `print 1i8` rendered `true`. i8 must be tagged as an INT
                // exactly like i16/i32/u8.
                // doc/08_tracking/bug/i8_array_literal_reads_back_wrong_value_2026-08-17.md
                let needs_int_boxing = matches!(
                    arg.ty,
                    TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::U8 | TypeId::U16 | TypeId::U32
                );
                let needs_float_boxing = arg.ty == TypeId::F64;
                let needs_bool_boxing = arg.ty == TypeId::BOOL;
                if needs_int_boxing || needs_float_boxing || needs_bool_boxing {
                    let boxed = if needs_bool_boxing {
                        // Use rt_value_bool for bool → RuntimeValue conversion
                        self.with_func(|func, current_block| {
                            let boxed = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::Call {
                                dest: Some(boxed),
                                target: CallTarget::from_name("rt_value_bool"),
                                args: vec![arg_reg],
                            });
                            boxed
                        })?
                    } else {
                        self.with_func(|func, current_block| {
                            let boxed = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            if needs_int_boxing {
                                block.instructions.push(MirInst::BoxInt {
                                    dest: boxed,
                                    value: arg_reg,
                                });
                            } else {
                                block.instructions.push(MirInst::BoxFloat {
                                    dest: boxed,
                                    value: arg_reg,
                                });
                            }
                            boxed
                        })?
                    };
                    boxed_arg_regs.push(boxed);
                } else {
                    if self.is_owned_fresh_text(arg, arg_reg) {
                        fresh_print_strings.push(arg_reg);
                    }
                    boxed_arg_regs.push(arg_reg);
                }
            }
            let target = CallTarget::from_name(name);
            let drop_print_temps = self.block_array_release && !fresh_print_strings.is_empty();
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target,
                    args: boxed_arg_regs,
                });
                if drop_print_temps {
                    for temp in fresh_print_strings {
                        block.instructions.push(MirInst::Drop {
                            value: temp,
                            ty: TypeId::STRING,
                        });
                    }
                }
                dest
            });
        }

        // Lower all arguments
        let mut arg_regs = Vec::new();
        for (i, arg) in args.iter().enumerate() {
            let reg = self.lower_expr(arg)?;
            // `{expr:spec}` (rt_value_format_string): the runtime reads a
            // tagged RuntimeValue, so a native int/float/bool must be boxed by
            // its static type exactly like `{expr}` (rt_value_to_string).
            // Unboxed, an f64 printed as `<value:0x..>` and an int as a
            // denormal. The spec text (arg 1) is split into ptr/len by the
            // codegen text-arg table. See
            // doc/08_tracking/bug/native_fstring_format_spec_f64_prints_value_handle_2026-12-01.md
            let reg = if name == "rt_value_format_string" && i == 0 {
                self.box_arg_for_any_param(reg, arg)?
            } else {
                reg
            };
            arg_regs.push(reg);
        }

        // Drop fresh pieces of an interpolation chain after the call that
        // consumed them, exactly as string `+` does (lowering_expr_ops.rs).
        // `rt_string_concat` always copies both operands, so on every lane.
        // The conversions stay JIT-only: the C runtime's `rt_to_string`
        // returns a string argument unchanged, so freeing that argument could
        // free the result.
        let fresh_string_args: Vec<VReg> = if name == "rt_string_concat"
            || (self.block_array_release
                && matches!(
                    name,
                    "rt_value_to_string"
                        | "rt_value_format_string"
                        | "rt_value_debug_to_string"
                        | "rt_opt_value_to_string_debug"
                ))
        {
            args.iter()
                .zip(arg_regs.iter())
                .filter_map(|(arg, reg)| {
                    // Todo 1125: a fresh-text call result only as a concat
                    // piece. `rt_value_to_string` returns a string argument
                    // itself (Rust and C runtimes), so dropping one there
                    // would free the conversion's result.
                    (super::array_move::is_fresh_string_expr(arg)
                        || (name == "rt_string_concat" && self.is_owned_fresh_text(arg, *reg)))
                    .then_some(*reg)
                })
                .collect()
        } else {
            Vec::new()
        };

        // Create a call to the builtin function
        let target = CallTarget::from_name(name);
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(dest),
                target,
                args: arg_regs,
            });
            for reg in fresh_string_args {
                block.instructions.push(MirInst::Drop {
                    value: reg,
                    ty: TypeId::STRING,
                });
            }
            dest
        })
    }
}
