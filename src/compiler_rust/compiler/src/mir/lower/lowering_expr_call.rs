//! Direct and indirect function call expression lowering.

use super::lowering_core::{MirLowerError, MirLowerResult, MirLowerer};
use crate::hir::{DispatchMode, HirExpr, HirExprKind, HirStmt, HirType, TypeId};
use crate::method_registry::GLOBAL_REGISTRY;
use crate::mir::effects::CallTarget;
use crate::mir::instructions::{MirInst, VReg};

/// Frees a float box after a call unless it is the call's result.
const FLOAT_RELEASE_UNLESS_RETURNED: &str = "rt_float_release_fresh_unless_returned";

impl<'a> MirLowerer<'a> {
    pub(super) fn split_enum_qualified_name<'b>(name: &'b str) -> Option<(&'b str, &'b str)> {
        name.split_once("::")
            .or_else(|| name.split_once('.'))
            .or_else(|| name.split_once("_dot_"))
    }

    pub(super) fn is_known_enum_type_for_variant(&self, enum_name: &str, fallback_ty: TypeId) -> bool {
        if let Some(registry) = self.type_registry {
            // HIR has already resolved this expression in its module/import
            // scope.  Preserve that answer before consulting the registry's
            // compatibility bare-name index, which is necessarily last-wins
            // when two imported modules declare the same enum name.
            if matches!(registry.get(fallback_ty), Some(crate::hir::HirType::Enum { .. })) {
                return true;
            }
            if let Some(type_id) = registry.lookup(enum_name) {
                return matches!(registry.get(type_id), Some(crate::hir::HirType::Enum { .. }));
            }
        }
        false
    }

    /// Whether `enum_name` positively resolves to an enum type whose declared
    /// variant list contains `variant_name`.
    ///
    /// `None` means "cannot tell": the head does not resolve to a concrete
    /// enum in the type registry (unknown name, generic template not yet
    /// specialized, no registry at all). Callers MUST treat `None` as
    /// permissive and keep the previous behavior — only `Some(false)` is a
    /// positive "this enum does not have that name".
    /// #6953: `variant_name`'s index in its OWNING enum, resolved through
    /// `resolved_ty` / `enum_name` in this module's type registry. Carried on
    /// the MIR instruction so no backend re-derives it from the bare name.
    pub(super) fn owned_variant_discriminant(&self, enum_name: &str, variant_name: &str, resolved_ty: TypeId) -> u32 {
        let owned = self
            .type_registry
            .and_then(|registry| registry.owned_or_unique_variant_discriminant(resolved_ty, Some(enum_name), variant_name));
        owned.unwrap_or_else(|| crate::hir::name_only_variant_discriminant("mir enum constructor", variant_name)) as u32
    }

    pub(super) fn canonical_enum_runtime_name(&self, enum_name: &str) -> String {
        if matches!(enum_name, "Result" | "Option") {
            return enum_name.to_string();
        }
        if let Some(registry) = self.type_registry {
            if let Some(type_id) = registry.lookup(enum_name) {
                if let Some(HirType::Enum { name, .. }) = registry.get(type_id) {
                    return name.clone();
                }
            }
        }
        enum_name.to_string()
    }

    pub(super) fn enum_declares_variant(
        &self,
        enum_name: &str,
        variant_name: &str,
        resolved_ty: TypeId,
    ) -> Option<bool> {
        let registry = self.type_registry?;
        let type_id = if matches!(registry.get(resolved_ty), Some(HirType::Enum { .. })) {
            resolved_ty
        } else {
            registry.lookup(enum_name)?
        };
        match registry.get(type_id) {
            Some(HirType::Enum { variants, .. }) => Some(variants.iter().any(|(name, _)| name == variant_name)),
            _ => None,
        }
    }

    /// Render `" (declared variants: A, B, C)"` for the enum this rejection
    /// actually resolved, or `""` when the registry cannot name them.
    ///
    /// The `unknown variant or method` rejections surface through
    /// `MirLowerError::Unsupported`, so a suite log shows them as
    /// `MIR lowering: Unsupported HIR construct: ...` — which reads like a
    /// compiler limitation and is untriageable without opening the tree. The
    /// declared-variant list separates the two real causes at a glance:
    ///   * a near-miss spelling (`SkPathDirection.CW` against `Cw, Ccw`) is a
    ///     source typo, and the correction is right there in the message;
    ///   * a list from an unrelated same-named enum (`TokenKind.Integer` against
    ///     a `TokenKind` that has no `Integer`) exposes a duplicate enum NAME
    ///     across modules, where the guard resolved the wrong definition.
    /// Truncated so a wide enum cannot flood the log.
    pub(super) fn declared_variants_hint(&self, enum_name: &str, resolved_ty: TypeId) -> String {
        const MAX_LISTED: usize = 12;
        let Some(registry) = self.type_registry else {
            return String::new();
        };
        let type_id = if matches!(registry.get(resolved_ty), Some(HirType::Enum { .. })) {
            resolved_ty
        } else if let Some(type_id) = registry.lookup(enum_name) {
            type_id
        } else {
            return String::new();
        };
        let Some(HirType::Enum { variants, .. }) = registry.get(type_id) else {
            return String::new();
        };
        if variants.is_empty() {
            return String::new();
        }
        let listed: Vec<&str> = variants.iter().take(MAX_LISTED).map(|(n, _)| n.as_str()).collect();
        let ellipsis = if variants.len() > MAX_LISTED {
            format!(", ... ({} total)", variants.len())
        } else {
            String::new()
        };
        format!(" (declared variants: {}{})", listed.join(", "), ellipsis)
    }

    fn enum_payload_type_for_call_receiver(&self, ty: TypeId) -> Option<TypeId> {
        let registry = self.type_registry?;
        match registry.get(ty) {
            Some(HirType::Enum { variants, .. }) => variants
                .iter()
                .find_map(|(_, payload)| payload.as_ref().and_then(|fields| fields.first()).copied()),
            Some(HirType::Pointer { inner, .. }) if *inner != ty => self.enum_payload_type_for_call_receiver(*inner),
            _ => None,
        }
    }

    fn enum_variant_payload_type_for_call_receiver(&self, ty: TypeId, variant_name: &str) -> Option<TypeId> {
        let registry = self.type_registry?;
        match registry.get(ty) {
            Some(HirType::Enum { variants, .. }) => variants.iter().find_map(|(name, payload)| {
                if name == variant_name {
                    payload.as_ref().and_then(|fields| fields.first()).copied()
                } else {
                    None
                }
            }),
            Some(HirType::Pointer { inner, .. }) if *inner != ty => {
                self.enum_variant_payload_type_for_call_receiver(*inner, variant_name)
            }
            _ => None,
        }
    }

    fn non_callable_callee_reason(&self, callee: &HirExpr) -> Option<&'static str> {
        match &callee.kind {
            HirExprKind::Tuple(_) => return Some("the callee is a tuple/unit value, not a function"),
            HirExprKind::Integer(_)
            | HirExprKind::Float(_)
            | HirExprKind::Bool(_)
            | HirExprKind::String(_)
            | HirExprKind::Nil
            | HirExprKind::Array(_)
            | HirExprKind::Dict(_) => return Some("the callee is a literal value, not a function"),
            // A lambda, and every local, slot or arm holding one, is
            // function-typed in HIR (todo 1110), so its type decides.
            _ => {}
        }
        non_callable_type_reason(self.type_registry?, callee.ty)
    }

    /// `args` supplies the FALLBACK parameter types when the callee has no
    /// static function type. Recording what the caller actually passes (rather
    /// than a row of `ANY`) is what lets `mir::closure_call_types` check that a
    /// lambda's compiled parameter types agree with its call site before
    /// stamping them onto the boundary — a lambda compiled with `x: i64` that
    /// is handed a `text` handle must NOT be given a typed boundary.
    /// `(param types, return type, declared)`. `declared` is true when the
    /// signature is the callee's declared function type, false when it is
    /// only inferred from the argument types (see
    /// `MirInst::IndirectCall::signature_declared`).
    fn function_signature_for_callee(&self, callee: &HirExpr, args: &[HirExpr]) -> (Vec<TypeId>, TypeId, bool) {
        let arg_types = || args.iter().map(|arg| arg.ty).collect::<Vec<_>>();
        let Some(registry) = self.type_registry else {
            return (arg_types(), TypeId::ANY, false);
        };
        if let Some(HirType::Function { params, ret }) = registry.get(callee.ty) {
            return (params.clone(), *ret, true);
        }
        if let HirExprKind::Index { receiver, .. } = &callee.kind {
            if let Some(HirType::Array { element, .. }) = registry.get(receiver.ty) {
                if let Some(HirType::Function { params, ret }) = registry.get(*element) {
                    return (params.clone(), *ret, true);
                }
            }
        }
        (arg_types(), TypeId::ANY, false)
    }

    fn call_returns_array_of(&self, callee: &HirExpr, element_type: TypeId) -> bool {
        let Some(registry) = self.type_registry else {
            return false;
        };
        if matches!(registry.get(callee.ty), Some(HirType::Array { element, .. }) if *element == element_type) {
            return true;
        }
        let Some(HirType::Function { ret, .. }) = registry.get(callee.ty) else {
            return false;
        };
        matches!(registry.get(*ret), Some(HirType::Array { element, .. }) if *element == element_type)
    }

    /// Box a scalar payload value before storing it in an `Option`/`Result`
    /// enum object (`OptionSome`/`ResultOk`/`ResultErr`).
    ///
    /// `rt_enum_new` stores `payload` as an opaque `RuntimeValue` and
    /// `rt_enum_payload`/`rt_unwrap_or_self` return it verbatim — the
    /// convention everywhere else in this runtime is that such payloads are
    /// tagged (`(value << 3) | TAG_INT` for ints, `TAG_HEAP` for heap
    /// objects). Integer/bool literals lowered as MIR values are native
    /// (untagged) scalars, so storing them directly makes the enum's
    /// payload field hold a raw value with an accidental tag-bit pattern:
    /// `Some(9)` stores raw `9`, whose low 3 bits (`0b001`) happen to equal
    /// `TAG_HEAP`, so a later consumer (e.g. `print`) misreads it as an
    /// invalid heap pointer (`<invalid-heap:0x9>`) instead of the tagged int
    /// `9`. This mirrors the general enum-variant-payload boxing already
    /// done a few lines below for arbitrary user enums (see
    /// `doc/08_tracking/bug/enum_field_i64_zero_destructure_2026-04-28.md`);
    /// the `Some`/`Ok`/`Err` fast paths above bypassed that logic.
    pub(super) fn box_enum_payload_if_needed(&mut self, value: VReg, arg_ty: TypeId) -> MirLowerResult<VReg> {
        if arg_ty == TypeId::BOOL {
            // Enum payloads hold RuntimeValues. Boolean true is SPECIAL_TRUE
            // (11), not the tagged integer 1 (8) produced by BoxInt.
            return self.box_scalar_for_tagged_slot(TypeId::ANY, arg_ty, value);
        }
        if arg_ty == TypeId::U64 {
            return self.box_u64_runtime_value(value);
        }
        let needs_box = matches!(
            arg_ty,
            TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
        );
        if !needs_box {
            return Ok(value);
        }
        self.with_func(|func, current_block| {
            let boxed = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::BoxInt { dest: boxed, value });
            boxed
        })
    }

    /// Mark the payload of a typed `Some(<f64>)` / `Some(<f32>)` as a native float
    /// (widened to f64) so `mir::float_option_inline` can store it straight
    /// into an inline `(tag, bits)` local instead of allocating the Option enum.
    /// The cast preserves value semantics for every other consumer.
    pub(super) fn mark_typed_f64_option_payload(&mut self, value: VReg, arg_ty: TypeId) -> MirLowerResult<VReg> {
        if !matches!(arg_ty, TypeId::F32 | TypeId::F64) || crate::mir::float_option_inline::disabled() {
            return Ok(value);
        }
        self.with_func(|func, current_block| {
            let marked = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Cast {
                dest: marked,
                source: value,
                from_ty: arg_ty,
                to_ty: TypeId::F64,
            });
            marked
        })
    }

    pub(super) fn box_arg_for_any_param(&mut self, arg: VReg, arg_expr: &HirExpr) -> MirLowerResult<VReg> {
        let arg_ty = arg_expr.ty;
        let needs_int_box = matches!(
            arg_ty,
            TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
        ) || (arg_ty == TypeId::ANY && matches!(arg_expr.kind, HirExprKind::Integer(_)));
        if arg_ty == TypeId::U64 {
            self.box_u64_runtime_value(arg)
        } else if needs_int_box {
            self.with_func(|func, current_block| {
                let boxed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::BoxInt {
                    dest: boxed,
                    value: arg,
                });
                boxed
            })
        } else if matches!(arg_ty, TypeId::F32 | TypeId::F64)
            || (arg_ty == TypeId::ANY && matches!(arg_expr.kind, HirExprKind::Float(_)))
        {
            self.with_func(|func, current_block| {
                let boxed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::BoxFloat {
                    dest: boxed,
                    value: arg,
                });
                boxed
            })
        } else if arg_ty == TypeId::BOOL || (arg_ty == TypeId::ANY && matches!(arg_expr.kind, HirExprKind::Bool(_))) {
            // Bool completes the int/float pair above; without this arm a bool
            // argument reached an ANY parameter as a RAW 0/1 and every consumer
            // that assumes a tagged RuntimeValue misread it -- `show(true)` with
            // `fn show(a: Any)` printed "nil", because raw 1's low 3 bits are
            // read as a tag and land on SPECIAL_NIL.
            //
            // This MUST be a call to `rt_value_bool`, NOT `MirInst::BoxInt`.
            // Bool is TAG_SPECIAL (0b011) with SPECIAL_TRUE=1/SPECIAL_FALSE=2
            // (runtime/src/value/tags.rs), i.e. raw 11/19 -- BoxInt would emit a
            // tagged INT 1 and render "1" instead of "true". There is no
            // MirInst::BoxBool; that asymmetry is what left this gap open.
            self.with_func(|func, current_block| {
                let boxed = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(boxed),
                    target: CallTarget::from_name("rt_value_bool"),
                    args: vec![arg],
                });
                boxed
            })
        } else {
            Ok(arg)
        }
    }

    /// Declared parameter types of `callee`: the `HirType::Function` signature
    /// when the callee expression carries one, otherwise the full parameter list
    /// (including `self` for unbound instance method calls `Type.method(recv, ...)`)
    /// from `hir_functions_by_name`, or the per-module `function_param_types` table.
    fn callee_param_types(&self, callee: &HirExpr) -> Vec<TypeId> {
        if let Some(registry) = self.type_registry {
            if let Some(HirType::Function { params, .. }) = registry.get(callee.ty) {
                return params.clone();
            }
        }
        if let HirExprKind::Global(name) = &callee.kind {
            if let Some(func) = self.hir_functions_by_name.get(name.as_str()) {
                if func.params.first().is_some_and(|p| p.name == "self") {
                    return func.params.iter().map(|p| p.ty).collect();
                }
            }
            return self.function_param_types.get(name).cloned().unwrap_or_default();
        }
        Vec::new()
    }

    pub(super) fn box_args_for_any_params(
        &mut self,
        callee: &HirExpr,
        args: &[HirExpr],
        arg_regs: &mut [VReg],
    ) -> MirLowerResult<()> {
        self.box_args_for_any_params_with_options(callee, args, arg_regs, true)
    }

    pub(super) fn box_args_for_any_params_with_options(
        &mut self,
        callee: &HirExpr,
        args: &[HirExpr],
        arg_regs: &mut [VReg],
        coerce_options_for_any: bool,
    ) -> MirLowerResult<()> {
        let params = self.callee_param_types(callee);
        let callee_name = match &callee.kind {
            HirExprKind::Global(name) => Some(name.as_str()),
            _ => None,
        };
        self.copy_pending_struct_array_args(callee_name, args, arg_regs)?;
        self.coerce_args_for_param_slots_impl(&params, args, arg_regs, true, None, coerce_options_for_any, false)?;
        Ok(())
    }

    /// A literal that HIR typed `ANY` is still a RAW machine word (it is what
    /// `box_arg_for_any_param` boxes on the way INTO a tagged slot), so it must
    /// never be fed to the tagged->raw decoders.
    pub(super) fn is_raw_literal_typed_any(arg: &HirExpr) -> bool {
        arg.ty == TypeId::ANY
            && matches!(
                arg.kind,
                HirExprKind::Integer(_) | HirExprKind::Float(_) | HirExprKind::Bool(_) | HirExprKind::Nil
            )
    }

    /// Make every argument match the representation of its DECLARED parameter
    /// slot, in both directions:
    ///
    /// - raw scalar -> tagged slot (`any`, `T`, `i64?`): box, as before;
    /// - tagged value -> raw scalar slot (`i64`, `f64`, `u64`, ...): UNBOX.
    ///
    /// The second direction was missing. A generic type parameter `T` erases
    /// to `TypeId::ANY` (hir/lower/type_resolver.rs), so a read of an erased
    /// struct field (`Box<i64>.value`), a generic function's result
    /// (`id(7)`), or an untyped local holding either is a TAGGED word. `val`
    /// bindings, `return` and `if` merges already decode such a word into a
    /// raw slot (`unbox_scalar_for_raw_slot`), but a CALL argument did not, so
    /// `fn double_it(x: i64)` received `21 << 3 == 168` for `double_it(a.value)`
    /// and returned 336 — while `print "{a.value}"` (an ANY consumer) and
    /// `double_it(21)` (a raw literal) were both right.
    /// Bug: doc/08_tracking/bug/erased_field_arg_into_scalar_param_tagged_seed_2026-10-31.md
    ///
    /// `bool` parameters follow the interpreter's presence rule for a dynamic
    /// argument (nil -> false, present -> true, a real bool kept), see
    /// `present_any_as_bool_arg`. Direct calls apply it in
    /// `coerce_args_for_bool_params` BEFORE this pass and say so with
    /// `bool_params_already_decoded`, so the already-raw result is not
    /// decoded twice; method calls have no such pass and decode here.
    pub(super) fn coerce_args_for_param_slots(
        &mut self,
        params: &[TypeId],
        args: &[HirExpr],
        arg_regs: &mut [VReg],
        bool_params_already_decoded: bool,
    ) -> MirLowerResult<()> {
        self.coerce_args_for_param_slots_impl(params, args, arg_regs, bool_params_already_decoded, None, true, false)?;
        Ok(())
    }

    /// A `nil` argument is the tagged word 3 in a `ConstInt`, which gives its
    /// register the type i64: a call that goes to the interpreter
    /// (`compile_interp_call`) then tagged it again as the integer 3. The cast
    /// copies the word and gives the register the type `any`.
    fn mark_nil_args_tagged(
        &mut self,
        params: &[TypeId],
        args: &[HirExpr],
        arg_regs: &mut [VReg],
    ) -> MirLowerResult<()> {
        for (i, (arg, reg)) in args.iter().zip(arg_regs.iter_mut()).enumerate() {
            let raw_slot = params.get(i).is_some_and(|ty| Self::is_raw_scalar_type(*ty));
            if raw_slot || !matches!(arg.kind, HirExprKind::Nil) {
                continue;
            }
            let source = *reg;
            *reg = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Cast {
                    dest,
                    source,
                    from_ty: TypeId::ANY,
                    to_ty: TypeId::ANY,
                });
                dest
            })?;
        }
        Ok(())
    }

    fn coerce_args_for_param_slots_impl(
        &mut self,
        params: &[TypeId],
        args: &[HirExpr],
        arg_regs: &mut [VReg],
        bool_params_already_decoded: bool,
        release_for: Option<&str>,
        coerce_options_for_any: bool,
        forward_opt: bool,
    ) -> MirLowerResult<(Vec<(&'static str, Vec<VReg>)>, Vec<(&'static str, Vec<VReg>)>)> {
        let mut release_tokens = Vec::new();
        let mut forwarded_tokens = Vec::new();
        self.mark_nil_args_tagged(params, args, arg_regs)?;
        if params.is_empty() {
            return Ok((release_tokens, forwarded_tokens));
        }
        for (i, arg_reg) in arg_regs.iter_mut().enumerate() {
            let Some(param_ty) = params.get(i).copied() else {
                continue;
            };
            let Some(arg_expr) = args.get(i) else {
                continue;
            };
            *arg_reg = self.emit_union_wrap_if_needed(param_ty, arg_expr.ty, *arg_reg)?;
            // `takef(3)` / `takef(-3)` into `x: f64` passes a float constant.
            let float_reg = self.float_slot_from_int_literal(param_ty, arg_expr, *arg_reg)?;
            if float_reg != *arg_reg {
                *arg_reg = float_reg;
                continue;
            }
            // An integer variable/expression flowing into a declared `f32`/`f64`
            // parameter (including an indirect closure call `f(i)`) must be
            // converted numerically before crossing the call / inlining boundary.
            if matches!(param_ty, TypeId::F32 | TypeId::F64)
                && matches!(
                    arg_expr.ty,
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
                let from_ty = arg_expr.ty;
                let source = *arg_reg;
                *arg_reg = self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::Cast {
                        dest,
                        source,
                        from_ty,
                        to_ty: param_ty,
                    });
                    dest
                })?;
                continue;
            }
            // An explicit `Some(x)` of an `f64?`/`f32?` keeps x's raw IEEE bits in
            // the enum payload slot (readers recover them from the static
            // type). Past an erased `any` parameter of a Simple call, normalize
            // to `Option::Some(HeapFloat)` / `Option::None` (or raw tagged float
            // for externs) so erased pattern matching and `{x}` interpolation
            // both agree with the interpreter.
            // seed_jit_erased_f64_option_some_binds_raw_bits_2026-11-27
            // parse_family_strips_option_jit_native_2026-08-02
            let from_array_elem = self.is_array_optional_element(arg_expr);
            let coerce_options_for_any =
                coerce_options_for_any && !self.is_plain_scalar_join(arg_expr) && !from_array_elem;
            if param_ty == TypeId::ANY && self.is_f64_optional(arg_expr) {
                let track = release_for
                    .is_some_and(|name| self.borrow_summary.any_param_non_escaping(name, i, args.len()));
                let release_source = self.struct_releases
                    && !self.variant_tests_shadowed
                    && !self.option_payload_helpers_shadowed
                    && self.is_fresh_f64_option_temp(arg_expr);
                let wrap_some = coerce_options_for_any || from_array_elem;
                let wrap_flat = coerce_options_for_any;
                let (value, tokens) = self.f64_option_some_as_tagged_float(
                    *arg_reg,
                    track,
                    wrap_some,
                    wrap_flat,
                    release_source,
                )?;
                *arg_reg = value;
                release_tokens.extend(tokens);
                continue;
            }
            // `A?` of a type parameter reads a tagged payload, not the raw
            // bits of the float.
            if self.is_optional_any(param_ty) && self.is_f64_optional(arg_expr) {
                let track_here = release_for
                    .is_some_and(|name| self.borrow_summary.param_only_answered(name, i, args.len()));
                let track_fwd = !track_here
                    && forward_opt
                    && release_for.is_some_and(|name| {
                        self.borrow_summary.option_param_only_answered(name, i, args.len())
                    });
                let track = track_here || track_fwd;
                let release_source = self.struct_releases
                    && !self.variant_tests_shadowed
                    && !self.option_payload_helpers_shadowed
                    && self.is_fresh_f64_option_temp(arg_expr);
                let (value, tokens) =
                    self.f64_option_some_as_tagged_float(*arg_reg, track, true, false, release_source)?;
                *arg_reg = value;
                if track_fwd {
                    forwarded_tokens.extend(tokens);
                } else {
                    // The callee may answer the float box, never the option.
                    release_tokens.extend(tokens.into_iter().map(|(release, tokens)| match release {
                        "rt_float_release_fresh" => (FLOAT_RELEASE_UNLESS_RETURNED, tokens),
                        _ => (release, tokens),
                    }));
                }
                continue;
            }
            if coerce_options_for_any && param_ty == TypeId::ANY && self.is_non_float_optional_for_any(arg_expr.ty) {
                let track = self.releases_coerced_option_box()
                    && release_for
                        .is_some_and(|name| self.borrow_summary.any_param_non_escaping(name, i, args.len()));
                let (value, tokens) = self.tagged_option_for_any(*arg_reg, track)?;
                *arg_reg = value;
                release_tokens.extend(tokens);
                continue;
            }
            if let Some(boxed) = self.box_int_for_optional_float(param_ty, arg_expr.ty, *arg_reg)? {
                *arg_reg = boxed;
                continue;
            }
            // `Any?` params are tagged-value slots too -- see
            // `slot_holds_tagged_value`.
            if self.slot_holds_tagged_value(param_ty) {
                let is_erased_float_arg = (param_ty == TypeId::ANY || self.is_optional_any(param_ty))
                    && (matches!(arg_expr.ty, TypeId::F32 | TypeId::F64)
                        || (arg_expr.ty == TypeId::ANY && matches!(arg_expr.kind, HirExprKind::Float(_))));
                *arg_reg = self.box_arg_for_any_param(*arg_reg, arg_expr)?;
                let mut forward_float_token = false;
                let release = release_for.filter(|_| is_erased_float_arg).and_then(|name| {
                    if self.borrow_summary.any_param_non_escaping(name, i, args.len()) {
                        Some("rt_float_release_fresh")
                    } else if self.borrow_summary.param_only_answered(name, i, args.len()) {
                        Some(FLOAT_RELEASE_UNLESS_RETURNED)
                    } else if forward_opt
                        && self.is_optional_any(param_ty)
                        && self.borrow_summary.option_param_only_answered(name, i, args.len())
                    {
                        forward_float_token = true;
                        Some("rt_float_release_fresh")
                    } else {
                        None
                    }
                });
                if let Some(release) = release {
                    let token = self.with_func(|func, id| {
                        let token = func.new_vreg();
                        func.block_mut(id).unwrap().instructions.push(MirInst::Call {
                            dest: Some(token),
                            target: CallTarget::from_name("rt_float_unscoped_token"),
                            args: vec![*arg_reg],
                        });
                        token
                    })?;
                    if forward_float_token {
                        forwarded_tokens.push((release, vec![token]));
                    } else {
                        release_tokens.push((release, vec![token]));
                    }
                }
                continue;
            }
            if !Self::is_raw_scalar_type(param_ty)
                || !self.slot_holds_tagged_value(arg_expr.ty)
                || Self::is_raw_literal_typed_any(arg_expr)
            {
                continue;
            }
            if param_ty == TypeId::BOOL {
                if !bool_params_already_decoded && arg_expr.ty == TypeId::ANY {
                    *arg_reg = self.present_any_as_bool_arg(*arg_reg)?;
                }
                continue;
            }
            *arg_reg = self.unbox_scalar_for_raw_slot(param_ty, arg_expr.ty, *arg_reg)?;
        }
        Ok((release_tokens, forwarded_tokens))
    }

    /// Decode a DYNAMIC (`any`-typed) argument bound to a declared `bool`
    /// parameter with the interpreter's rule (`present_value_as_bool_arg`):
    /// a real bool keeps its value, everything else is its presence.
    ///
    ///     if rt_value_is_bool(v): rt_value_truthy(v) else: rt_is_some(v)
    ///
    /// Plain `rt_is_some` mapped a TAGGED `false` (a present, non-nil word, e.g.
    /// `Box<bool>(value: false).value`) to `true`.
    fn present_any_as_bool_arg(&mut self, value: VReg) -> MirLowerResult<VReg> {
        use crate::mir::effects::LocalKind;
        use crate::mir::function::MirLocal;

        let is_bool = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: Some(dest),
                target: CallTarget::from_name("rt_value_is_bool"),
                args: vec![value],
            });
            dest
        })?;
        let (slot_addr, then_id, else_id, merge_id) = self.with_func(|func, current_block| {
            let local_index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("$bool_arg_{}", local_index),
                ty: TypeId::BOOL,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            let addr = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index,
            });
            let then_id = func.new_block();
            let else_id = func.new_block();
            let merge_id = func.new_block();
            func.block_mut(current_block).unwrap().terminator = crate::mir::Terminator::Branch {
                cond: is_bool,
                then_block: then_id,
                else_block: else_id,
            };
            (addr, then_id, else_id, merge_id)
        })?;
        for (block_id, decoder) in [(then_id, "rt_value_truthy"), (else_id, "rt_is_some")] {
            self.set_current_block(block_id)?;
            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name(decoder),
                    args: vec![value],
                });
                block.instructions.push(MirInst::Store {
                    addr: slot_addr,
                    value: dest,
                    ty: TypeId::BOOL,
                });
            })?;
            self.finalize_block_jump(merge_id)?;
        }
        self.set_current_block(merge_id)?;
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Load {
                dest,
                addr: slot_addr,
                ty: TypeId::BOOL,
            });
            dest
        })
    }

    /// `f64?`/`f32?` (source `T?` provenance), `Option<f64>`/`Option<f32>`,
    /// or a direct `Some(<f64|f32>)` / `Option.Some(<f64|f32>)`.
    pub(super) fn is_f64_optional(&self, arg: &HirExpr) -> bool {
        if let HirExprKind::Call { func, args, .. } = &arg.kind {
            if let HirExprKind::Global(n) = &func.kind {
                let is_some = n == "Some" || Self::split_enum_qualified_name(n) == Some(("Option", "Some"));
                if is_some && matches!(args.as_slice(), [p] if matches!(p.ty, TypeId::F64 | TypeId::F32)) {
                    return true;
                }
            }
        }
        self.is_f64_optional_type(arg.ty)
    }

    pub(super) fn is_f64_optional_type(&self, ty: TypeId) -> bool {
        let Some(tr) = self.type_registry else {
            return false;
        };
        matches!(tr.optional_inner(ty), Some(TypeId::F64 | TypeId::F32))
            || matches!(tr.get(ty), Some(HirType::Enum { name, variants, .. })
                if name.as_str() == "Option"
                    && variants.iter().any(|(v, p)| v == "Some" && matches!(p.as_deref(), Some([TypeId::F64 | TypeId::F32]))))
    }

    /// True when `ty` is an optional scalar pointer (`i64?`, `f64?`, `bool?`, ...).
    pub(super) fn is_optional_scalar_pointer(&self, ty: TypeId) -> bool {
        matches!(
            self.type_registry.and_then(|tr| tr.get(ty)),
            Some(HirType::Pointer { inner, .. }) if Self::is_raw_scalar_type(*inner)
        )
    }

    /// True when `expr` reads an element from an array/list of optional scalars
    /// (`o[i]`, a local bound to `o[i]`, or the loop variable of `for x in o`).
    /// Array slots already hold their exact runtime value (bare tagged scalar or
    /// `nil` for `[1, nil]`, or `Option::Some`/`Option::None` for `[Some(1), None]`),
    /// so formatting and erased `any` boundaries must preserve the slot as-is
    /// rather than synthetically wrapping it as `Option::Some`/`Option::None`.
    pub(super) fn is_array_optional_element(&self, expr: &HirExpr) -> bool {
        match &expr.kind {
            HirExprKind::Local(index) => self.array_elem_option_locals.contains(index),
            HirExprKind::Index { receiver, .. } => self
                .type_registry
                .and_then(|tr| tr.get(receiver.ty))
                .is_some_and(|ty| match ty {
                    HirType::Array { element, .. } => self.is_optional_scalar_pointer(*element),
                    HirType::Struct { name, fields, .. } if name == "List" || name.starts_with("List<") => fields
                        .iter()
                        .find(|(fname, _)| fname == "items")
                        .and_then(|(_, fty)| self.type_registry.and_then(|tr| tr.get(*fty)))
                        .is_some_and(|fty| {
                            matches!(fty, HirType::Array { element, .. } if self.is_optional_scalar_pointer(*element))
                        }),
                    _ => false,
                }),
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => {
                matches!(stmts.last(), Some(HirStmt::Expr(v)) if self.is_array_optional_element(v))
            }
            HirExprKind::LetIn { body, .. } => self.is_array_optional_element(body),
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => {
                let then_arr = self.is_array_optional_element(then_branch);
                let else_arr = self.is_array_optional_element(else_branch);
                (then_arr || then_branch.ty == TypeId::NIL)
                    && (else_arr || else_branch.ty == TypeId::NIL)
                    && (then_arr || else_arr)
            }
            _ => false,
        }
    }

    /// `if c: 3 else: nil`, or a local that holds one: HIR types it `i64?` to
    /// keep nil apart from 3, but no `Some` was written. An erased place takes
    /// the bare value or nil, as the interpreter gives it, not an `Option`.
    /// The first arm with a value decides: `if c: opt() else: 3` is an `Option`.
    pub(super) fn is_plain_scalar_join(&self, expr: &HirExpr) -> bool {
        self.first_value_is_plain(expr) == Some(true)
    }

    /// Recognizes the `If { condition: rt_is_present(Local(local_idx)), else_branch: Nil }`
    /// body emitted by `lower_exists_check` (`x.?` in value position).
    /// `x.?` yields the bare payload or `nil` (never `Option::Some(...)` / `Option::None`).
    fn is_exists_check_body(local_idx: usize, body: &HirExpr) -> bool {
        matches!(
            &body.kind,
            HirExprKind::If {
                condition,
                else_branch: Some(else_branch),
                ..
            } if else_branch.ty == TypeId::NIL
                && matches!(
                    &condition.kind,
                    HirExprKind::BuiltinCall { name, args }
                        if name == "rt_is_present"
                            && matches!(
                                args.as_slice(),
                                [arg] if matches!(arg.kind, HirExprKind::Local(idx) if idx == local_idx)
                            )
                )
        )
    }

    /// Recognizes the full `LetIn(s, subject, If(rt_is_present(s), rt_unwrap_or_self(s), Nil))`
    /// shape emitted by HIR's `lower_exists_check` (`x.?` in value position) when
    /// the result type is a value struct.
    ///
    /// Restricts `then_branch` to `rt_unwrap_or_self(Local(local_idx))` so
    /// `Result` and float-option wrappers are excluded.
    pub(super) fn exists_check_value_struct_subject<'e>(&self, expr: &'e HirExpr) -> Option<&'e HirExpr> {
        let HirExprKind::LetIn {
            local_idx,
            value,
            body,
        } = &expr.kind
        else {
            return None;
        };
        if !self.copies_as_value_struct(expr.ty) {
            return None;
        }
        let is_exact_exists_if = matches!(
            &body.kind,
            HirExprKind::If {
                condition,
                then_branch,
                else_branch: Some(else_branch),
            } if matches!(else_branch.kind, HirExprKind::Nil)
                && matches!(
                    &condition.kind,
                    HirExprKind::BuiltinCall { name, args }
                        if name == "rt_is_present"
                            && matches!(
                                args.as_slice(),
                                [arg] if matches!(arg.kind, HirExprKind::Local(idx) if idx == *local_idx)
                            )
                )
                && matches!(
                    &then_branch.kind,
                    HirExprKind::BuiltinCall { name, args }
                        if name == "rt_unwrap_or_self"
                            && matches!(
                                args.as_slice(),
                                [arg] if matches!(arg.kind, HirExprKind::Local(idx) if idx == *local_idx)
                            )
                )
        );
        is_exact_exists_if.then_some(value.as_ref())
    }

    /// `None`: `expr` gives only nil, or no value at all.
    fn first_value_is_plain(&self, expr: &HirExpr) -> Option<bool> {
        fn tail(this: &MirLowerer<'_>, stmts: &[HirStmt]) -> Option<bool> {
            match stmts.last() {
                Some(HirStmt::Expr(value)) => this.first_value_is_plain(value),
                Some(HirStmt::If {
                    then_block,
                    else_block: Some(else_block),
                    ..
                }) => tail(this, then_block).or_else(|| tail(this, else_block)),
                _ => None,
            }
        }
        match &expr.kind {
            HirExprKind::Local(index) if self.plain_join_locals.contains(index) => Some(true),
            HirExprKind::Block(stmts) | HirExprKind::UnsafeBlock { statements: stmts, .. } => tail(self, stmts),
            HirExprKind::LetIn { local_idx, body, .. } => {
                if Self::is_exists_check_body(*local_idx, body) {
                    return Some(true);
                }
                self.first_value_is_plain(body)
            }
            HirExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => self
                .first_value_is_plain(then_branch)
                .or_else(|| self.first_value_is_plain(else_branch)),
            // `fn id<A>(x: A) -> A` gives back what it took.
            HirExprKind::Call { func, args } if !Self::is_raw_scalar_type(expr.ty) && expr.ty != TypeId::NIL => {
                let params = self.callee_param_types(func);
                Some(args.iter().zip(params).any(|(arg, param)| {
                    param == TypeId::ANY && arg.ty == expr.ty && self.is_plain_scalar_join(arg)
                }))
            }
            _ if expr.ty == TypeId::NIL => None,
            _ => Some(Self::is_raw_scalar_type(expr.ty)),
        }
    }

    /// True when `arg` is a freshly allocated `f64?`/`f32?` temporary that no
    /// other binding holds: a direct `Some(<float>)` literal or a direct call
    /// to a function proven to return a fresh float option.
    pub(super) fn is_fresh_f64_option_temp(&self, arg: &HirExpr) -> bool {
        if super::returned_struct_free::is_direct_float_some(arg) {
            return true;
        }
        if let HirExprKind::Call { func, .. } = &arg.kind {
            if let HirExprKind::Global(name) = &func.kind {
                return self.fresh_float_opt_returns.contains(name);
            }
        }
        false
    }

    /// `A?` of a type parameter, or `any?`.
    pub(super) fn is_optional_any(&self, ty: TypeId) -> bool {
        let Some(tr) = self.type_registry else {
            return false;
        };
        if tr.optional_inner(ty) == Some(TypeId::ANY) {
            return true;
        }
        matches!(
            tr.get(ty),
            Some(HirType::Enum { name, variants, .. })
                if name.as_str() == "Option"
                    && variants
                        .iter()
                        .any(|(v, p)| v == "Some" && matches!(p.as_deref(), Some([TypeId::ANY])))
        )
    }

    fn is_non_float_optional_for_any(&self, ty: TypeId) -> bool {
        let Some(tr) = self.type_registry else {
            return false;
        };
        match tr.get(ty) {
            Some(HirType::Pointer { inner, .. }) => *inner != TypeId::ANY && !matches!(*inner, TypeId::F64 | TypeId::F32),
            Some(HirType::Enum { name, variants, .. }) if name.as_str() == "Option" => !variants
                .iter()
                .any(|(v, p)| v == "Some" && matches!(p.as_deref(), Some([TypeId::F64 | TypeId::F32]))),
            _ => false,
        }
    }

    /// Coerce an optional value returned into an untyped (`TypeId::ANY`)
    /// function/lambda return slot to canonical `Option::Some` / `Option::None`.
    pub(super) fn coerce_option_for_any_return(
        &mut self,
        ret_ty: TypeId,
        expr: &HirExpr,
        value: VReg,
    ) -> MirLowerResult<VReg> {
        if ret_ty != TypeId::ANY {
            return Ok(value);
        }
        let is_rt = self.with_func(|func, _| func.name.starts_with("rt_"))?;
        if is_rt {
            return Ok(value);
        }
        let plain_join = self.is_plain_scalar_join(expr);
        let from_array_elem = self.is_array_optional_element(expr);
        if plain_join && self.is_f64_optional(expr) {
            return Ok(self.f64_option_some_as_tagged_float(value, false, false, false, false)?.0);
        }
        if from_array_elem && self.is_f64_optional(expr) {
            return Ok(self.f64_option_some_as_tagged_float(value, false, true, false, false)?.0);
        }
        if self.is_f64_optional(expr) {
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name("rt_box_flat_f64_option_for_any"),
                    args: vec![value],
                });
                dest
            });
        }
        if !plain_join && !from_array_elem && self.is_non_float_optional_for_any(expr.ty) {
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: CallTarget::from_name("rt_box_tagged_option_for_any"),
                    args: vec![value],
                });
                dest
            });
        }
        Ok(value)
    }

    /// Whether the `Option` box the runtime builds for an erased parameter is
    /// released after the call. JIT lane only: the Rust runtime allocates one
    /// per call, while the C runtime of a native build interns them, where the
    /// release would be a refused call on every iteration.
    fn releases_coerced_option_box(&self) -> bool {
        self.block_array_release
    }

    /// `rt_box_tagged_option_for_any(v)` and, with `track`, the box to release
    /// after the call. The coercion returns a `Some` box as it is and allocates
    /// an `Option` box for every other value (`None`, a flat payload), so its
    /// result is the caller's temporary exactly when it is not `v` itself; the
    /// token slot stays zero otherwise.
    /// seed_jit_option_wrapper_per_call_not_released_2026-12-22
    fn tagged_option_for_any(
        &mut self,
        value: VReg,
        track: bool,
    ) -> MirLowerResult<(VReg, Vec<(&'static str, Vec<VReg>)>)> {
        use crate::mir::effects::LocalKind;
        use crate::mir::function::MirLocal;

        let coerced = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: Some(dest),
                target: CallTarget::from_name("rt_box_tagged_option_for_any"),
                args: vec![value],
            });
            dest
        })?;
        if !track {
            return Ok((coerced, Vec::new()));
        }
        let (token_addr, fresh_id, merge_id) = self.with_func(|func, current_block| {
            let index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("$opt_any_token_{index}"),
                ty: TypeId::I64,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            let slot = func.new_vreg();
            let zero = func.new_vreg();
            let same = func.new_vreg();
            let fresh_id = func.new_block();
            let merge_id = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr { dest: slot, local_index: index });
            block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
            block.instructions.push(MirInst::Store { addr: slot, value: zero, ty: TypeId::I64 });
            block.instructions.push(MirInst::BinOp {
                dest: same,
                op: crate::hir::BinOp::Is,
                left: coerced,
                right: value,
            });
            block.terminator = crate::mir::Terminator::Branch {
                cond: same,
                then_block: merge_id,
                else_block: fresh_id,
            };
            (slot, fresh_id, merge_id)
        })?;
        self.set_current_block(fresh_id)?;
        self.with_func(|func, current_block| {
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Store {
                addr: token_addr,
                value: coerced,
                ty: TypeId::I64,
            });
        })?;
        self.finalize_block_jump(merge_id)?;
        self.set_current_block(merge_id)?;
        let token = self.with_func(|func, current_block| {
            let token = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Load {
                dest: token,
                addr: token_addr,
                ty: TypeId::I64,
            });
            token
        })?;
        Ok((coerced, vec![("rt_enum_release_fresh", vec![token])]))
    }

    /// `if rt_enum_check_variant(v, Option, Some): Option::Some(BoxFloat(payload bits))
    /// else: rt_box_flat_f64_option_for_any(v)` (when `wrap_for_any`; without
    /// `wrap_flat` a flat word stays as it is, for an `A?` slot), or raw
    /// `BoxFloat` / passthrough for `extern fn` calls.
    pub(super) fn f64_option_some_as_tagged_float(
        &mut self,
        value: VReg,
        track: bool,
        wrap_for_any: bool,
        wrap_flat: bool,
        release_source: bool,
    ) -> MirLowerResult<(VReg, Vec<(&'static str, Vec<VReg>)>)> {
        use crate::mir::effects::LocalKind;
        use crate::mir::function::MirLocal;

        let some_disc = Self::enum_variant_discriminant("Some");
        let track_coerced = track && wrap_flat && self.releases_coerced_option_box();
        let (slot_addr, token_addrs, coerced_payload_addr, then_id, else_id, merge_id) = self.with_func(|func, current_block| {
            let id_reg = func.new_vreg();
            let disc_reg = func.new_vreg();
            let is_some = func.new_vreg();
            let local_index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("$f64_opt_arg_{}", local_index),
                ty: TypeId::ANY,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            let addr = func.new_vreg();
            // A value passed through as it is belongs to the caller: the else
            // branch of an `extern fn` call leaves zero in the token slots.
            // The Some branch builds the float box (and the `Option::Some`
            // around it) and writes both. With `wrap_for_any` the else branch
            // gets an `Option` box from the runtime; unless that is the
            // argument itself, it writes the wrapper slot, and the box's
            // payload into a slot of its own. The wrapper is released before
            // the payload it points to.
            let releases: &[&'static str] = match (track, wrap_for_any) {
                (false, _) => &[],
                (true, false) => &["rt_float_release_fresh"],
                (true, true) => &["rt_enum_release_fresh", "rt_float_release_fresh"],
            };
            let token_addrs: Vec<(&'static str, VReg)> = releases.iter().map(|release| {
                let index = func.params.len() + func.locals.len();
                func.locals.push(MirLocal {
                    name: format!("$f64_opt_token_{index}"),
                    ty: TypeId::I64,
                    kind: LocalKind::Local,
                    is_ghost: false,
                });
                let slot = func.new_vreg();
                let zero = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::LocalAddr { dest: slot, local_index: index });
                block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
                block.instructions.push(MirInst::Store { addr: slot, value: zero, ty: TypeId::I64 });
                (*release, slot)
            }).collect();
            let coerced_payload_addr = track_coerced.then(|| {
                let index = func.params.len() + func.locals.len();
                func.locals.push(MirLocal {
                    name: format!("$f64_opt_token_{index}"),
                    ty: TypeId::I64,
                    kind: LocalKind::Local,
                    is_ghost: false,
                });
                let slot = func.new_vreg();
                let zero = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::LocalAddr { dest: slot, local_index: index });
                block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
                block.instructions.push(MirInst::Store { addr: slot, value: zero, ty: TypeId::I64 });
                slot
            });
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt { dest: id_reg, value: 1 });
            block.instructions.push(MirInst::ConstInt {
                dest: disc_reg,
                value: some_disc,
            });
            block.instructions.push(MirInst::Call {
                dest: Some(is_some),
                target: CallTarget::from_name("rt_enum_check_variant"),
                args: vec![value, id_reg, disc_reg],
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index,
            });
            let then_id = func.new_block();
            let else_id = func.new_block();
            let merge_id = func.new_block();
            func.block_mut(current_block).unwrap().terminator = crate::mir::Terminator::Branch {
                cond: is_some,
                then_block: then_id,
                else_block: else_id,
            };
            (addr, token_addrs, coerced_payload_addr, then_id, else_id, merge_id)
        })?;
        self.set_current_block(then_id)?;
        self.with_func(|func, current_block| {
            let bits = func.new_vreg();
            let float = func.new_vreg();
            let boxed = func.new_vreg();
            let token_slot = token_addrs.last().map(|(_, addr)| (func.new_vreg(), *addr));
            let wrapped_opt = wrap_for_any.then(|| func.new_vreg());
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(bits),
                target: CallTarget::from_name("rt_option_float_bits"),
                args: vec![value],
            });
            if release_source {
                block.instructions.push(MirInst::Call {
                    dest: None,
                    target: CallTarget::from_name("rt_float_option_release_word"),
                    args: vec![value],
                });
            }
            // Same lossless reinterpret as the typed f64 payload reader.
            block.instructions.push(MirInst::Cast {
                dest: float,
                source: bits,
                from_ty: TypeId::F64,
                to_ty: TypeId::F64,
            });
            block.instructions.push(MirInst::BoxFloat {
                dest: boxed,
                value: float,
            });
            if let Some((token, addr)) = token_slot {
                block.instructions.push(MirInst::Call {
                    dest: Some(token),
                    target: CallTarget::from_name("rt_float_unscoped_token"),
                    args: vec![boxed],
                });
                block.instructions.push(MirInst::Store { addr, value: token, ty: TypeId::I64 });
            }
            let stored = if let Some(wrapped) = wrapped_opt {
                block.instructions.push(MirInst::OptionSome {
                    dest: wrapped,
                    value: boxed,
                });
                if let [(_, addr), _] = token_addrs[..] {
                    block.instructions.push(MirInst::Store { addr, value: wrapped, ty: TypeId::I64 });
                }
                wrapped
            } else {
                boxed
            };
            block.instructions.push(MirInst::Store {
                addr: slot_addr,
                value: stored,
                ty: TypeId::ANY,
            });
        })?;
        self.finalize_block_jump(merge_id)?;
        self.set_current_block(else_id)?;
        let coerced_fresh = self.with_func(|func, current_block| {
            let (stored, fresh) = if wrap_flat {
                let coerced = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(coerced),
                    target: CallTarget::from_name("rt_box_flat_f64_option_for_any"),
                    args: vec![value],
                });
                let fresh = coerced_payload_addr.map(|_| {
                    let same = func.new_vreg();
                    let fresh_id = func.new_block();
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::BinOp {
                        dest: same,
                        op: crate::hir::BinOp::Is,
                        left: coerced,
                        right: value,
                    });
                    (same, fresh_id, coerced)
                });
                (coerced, fresh)
            } else {
                if track && release_source {
                    if let Some(&(_, float_addr)) = token_addrs.last() {
                        let token = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::Call {
                            dest: Some(token),
                            target: CallTarget::from_name("rt_float_unscoped_token"),
                            args: vec![value],
                        });
                        block.instructions.push(MirInst::Store {
                            addr: float_addr,
                            value: token,
                            ty: TypeId::I64,
                        });
                    }
                }
                (value, None)
            };
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Store {
                addr: slot_addr,
                value: stored,
                ty: TypeId::ANY,
            });
            fresh.map(|(same, fresh_id, coerced)| {
                block.terminator = crate::mir::Terminator::Branch {
                    cond: same,
                    then_block: merge_id,
                    else_block: fresh_id,
                };
                (fresh_id, coerced)
            })
        })?;
        self.finalize_block_jump(merge_id)?;
        if let (Some((fresh_id, coerced)), Some(&(_, wrapper_addr)), Some(payload_addr)) =
            (coerced_fresh, token_addrs.first(), coerced_payload_addr)
        {
            self.set_current_block(fresh_id)?;
            self.with_func(|func, current_block| {
                let payload = func.new_vreg();
                let token_opt = if release_source { Some(func.new_vreg()) } else { None };
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Store { addr: wrapper_addr, value: coerced, ty: TypeId::I64 });
                block.instructions.push(MirInst::Call {
                    dest: Some(payload),
                    target: CallTarget::from_name("rt_enum_payload"),
                    args: vec![coerced],
                });
                let stored_payload = if let Some(token) = token_opt {
                    block.instructions.push(MirInst::Call {
                        dest: Some(token),
                        target: CallTarget::from_name("rt_float_unscoped_token"),
                        args: vec![payload],
                    });
                    token
                } else {
                    payload
                };
                block.instructions.push(MirInst::Store {
                    addr: payload_addr,
                    value: stored_payload,
                    ty: TypeId::I64,
                });
            })?;
            self.finalize_block_jump(merge_id)?;
        }
        self.set_current_block(merge_id)?;
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Load {
                dest,
                addr: slot_addr,
                ty: TypeId::ANY,
            });
            let mut tokens: Vec<_> = token_addrs.iter().map(|&(release, addr)| {
                let token = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Load { dest: token, addr, ty: TypeId::I64 });
                (release, vec![token])
            }).collect();
            // The coerced box holds either the float box the runtime made for
            // it or the argument itself (a boxed float the caller owns).
            if let Some(addr) = coerced_payload_addr {
                let token = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Load { dest: token, addr, ty: TypeId::I64 });
                if release_source {
                    tokens.push(("rt_float_release_fresh", vec![token]));
                } else {
                    tokens.push((FLOAT_RELEASE_UNLESS_RETURNED, vec![token, value]));
                }
            }
            (dest, tokens)
        })
    }

    /// `&mut scalar_local` passed to an `extern fn` is an out slot: the foreign
    /// side writes through the pointer. Mark its `PointerRef` RawMut so codegen
    /// passes a real stack address and writes the slot back into the local
    /// after the call. A plain Borrow is passed through as the VALUE, so
    /// `spl_dlopen_checked(path, &mut handle)` received a null out pointer
    /// under the JIT. Only scalar locals: a `&mut [u8]` argument is a
    /// collection handle that the foreign side already reaches by value.
    /// doc/08_tracking/bug/jit_refmut_extern_out_param_passes_value_not_address_2026-10-05.md
    fn mark_extern_scalar_out_slots(&mut self, args: &[HirExpr], arg_regs: &[VReg]) -> MirLowerResult<()> {
        let mut out_regs: Vec<VReg> = Vec::new();
        for (arg, reg) in args.iter().zip(arg_regs.iter()) {
            let HirExprKind::Ref(inner) = &arg.kind else {
                continue;
            };
            let scalar = matches!(
                inner.ty,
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
            if scalar && matches!(inner.kind, HirExprKind::Local(_)) {
                out_regs.push(*reg);
            }
        }
        if out_regs.is_empty() {
            return Ok(());
        }
        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            for inst in block.instructions.iter_mut() {
                if let MirInst::PointerRef { dest, kind, .. } = inst {
                    if out_regs.contains(dest) {
                        *kind = crate::hir::PointerKind::RawMut;
                    }
                }
            }
        })
    }

    /// Apply the interpreter's authored bool-parameter boundary before MIR
    /// optimizations or a native ABI can narrow the argument to an i8.
    ///
    /// A declared bool parameter preserves a real bool, maps nil/None to
    /// false, and maps every other present value (including integer zero and
    /// empty text) to true. The tree interpreter applies the same rule while
    /// binding arguments in `present_value_as_bool_arg`.
    fn coerce_args_for_bool_params(
        &mut self,
        callee: &HirExpr,
        args: &[HirExpr],
        arg_regs: &mut [VReg],
    ) -> MirLowerResult<()> {
        let params = self.callee_param_types(callee);

        for (index, arg_reg) in arg_regs.iter_mut().enumerate() {
            if params.get(index) != Some(&TypeId::BOOL) {
                continue;
            }
            let Some(arg) = args.get(index) else {
                continue;
            };
            if arg.ty == TypeId::BOOL || (arg.ty == TypeId::ANY && matches!(arg.kind, HirExprKind::Bool(_))) {
                continue;
            }

            *arg_reg = if arg.ty == TypeId::NIL || matches!(arg.kind, HirExprKind::Nil) {
                self.lower_bool_expr(false)?
            } else if arg.ty == TypeId::ANY {
                // A dynamic word may BE a tagged bool (an erased `T` field or
                // generic result holding `false`); presence alone read it as
                // true. Keep a real bool, apply the presence rule to the rest.
                self.present_any_as_bool_arg(*arg_reg)?
            } else if self
                .type_registry
                .and_then(|registry| registry.get(arg.ty))
                .is_some_and(|ty| matches!(ty, HirType::Pointer { .. }))
            {
                self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: CallTarget::from_name("rt_is_some"),
                        args: vec![*arg_reg],
                    });
                    dest
                })?
            } else {
                self.lower_bool_expr(true)?
            };
        }
        Ok(())
    }

    /// Todo 1125: `reg`, the value `e` lowered to, is a string nothing else
    /// holds: a fresh string expression, or the result register of a plain
    /// direct call to a function summarized as returning one
    /// (`fresh_text_call_regs`). A register that went through any conversion
    /// after the call is not that result, so it is not admitted. An `any`
    /// typed one is an untyped lambda's result (`fresh_text_lambdas`): a
    /// fresh string or a non-heap number, and `rt_string_free` frees only a
    /// registered heap string.
    pub(super) fn is_owned_fresh_text(&self, e: &HirExpr, reg: VReg) -> bool {
        super::array_move::is_fresh_string_expr(e)
            || (matches!(e.ty, TypeId::STRING | TypeId::ANY)
                && matches!(e.kind, HirExprKind::Call { .. } | HirExprKind::MethodCall { .. })
                && self.fresh_text_call_regs.contains(&reg))
    }

    /// Lower a call. A callee the release proof summarized
    /// (`array_move::BorrowSummary`: borrowed parameters, fresh results) was
    /// analysed as an ordinary direct call of its own body, so it must come
    /// out of the plain `MirInst::Call` arm; any other dispatch is refused.
    pub(super) fn lower_call_expr(&mut self, callee: &HirExpr, args: &[HirExpr], expr_ty: TypeId) -> MirLowerResult<VReg> {
        let summarized = match &callee.kind {
            HirExprKind::Global(name) if self.borrow_summary.contains(name) => Some(name),
            _ => None,
        };
        // Todo 611: struct/class locals the object release proof lent to a
        // borrowing parameter (`check_object_lend`).
        let lent: Vec<(usize, TypeId)> = args
            .iter()
            .enumerate()
            .filter_map(|(pos, arg)| self.lent_object_local(arg).map(|_| (pos, arg.ty)))
            .collect();
        self.last_plain_call = None;
        let result = self.lower_call_expr_dispatch(callee, args, expr_ty)?;
        if !lent.is_empty() {
            let plain = match &callee.kind {
                HirExprKind::Global(name) => self.last_plain_call.clone().filter(|(n, _)| n == name),
                _ => None,
            };
            let what = match &callee.kind {
                HirExprKind::Global(name) => format!("call to `{name}`"),
                _ => "indirect call".to_string(),
            };
            self.check_object_lend(&what, plain.as_ref(), result, args.len(), &lent)?;
        }
        if let Some(name) = summarized {
            if !self.last_plain_call.as_ref().is_some_and(|(n, r)| n == name && *r == result) {
                return Err(MirLowerError::Unsupported(format!(
                    "internal: call to `{name}` did not lower as a direct call although the array release proof \
                     summarized its definition"
                )));
            }
        }
        match &callee.kind {
            HirExprKind::Global(name) if self.fresh_float_opt_returns.contains(name) => {
                self.own_fresh_float_option(result, expr_ty)
            }
            _ => Ok(result),
        }
    }

    /// Puts the fresh `f64?` of a call into a local of its own.
    /// `float_option_inline` frees the box of such a local, so that
    /// `use(last_of(a))` frees it as `val p = last_of(a)` does.
    fn own_fresh_float_option(&mut self, value: VReg, ty: TypeId) -> MirLowerResult<VReg> {
        if !self
            .type_registry
            .is_some_and(|tr| crate::mir::float_option_inline::is_float_option_type(tr, ty))
        {
            return Ok(value);
        }
        self.with_func(|func, current_block| {
            let local_index = func.params.len() + func.locals.len();
            func.locals.push(crate::mir::function::MirLocal {
                name: format!("$fresh_float_option_{local_index}"),
                ty,
                kind: crate::mir::effects::LocalKind::Local,
                is_ghost: false,
            });
            let (addr, owned) = (func.new_vreg(), func.new_vreg());
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr { dest: addr, local_index });
            block.instructions.push(MirInst::Store { addr, value, ty: TypeId::ANY });
            block.instructions.push(MirInst::Load { dest: owned, addr, ty: TypeId::ANY });
            owned
        })
    }

    fn copy_wrapped_struct_payload_if_shared(
        &mut self,
        arg_expr: Option<&HirExpr>,
        value: VReg,
        arg_ty: TypeId,
        call_is_return_value: bool,
        is_option_or_result: bool,
    ) -> MirLowerResult<VReg> {
        let Some(arg_expr) = arg_expr else {
            return Ok(value);
        };
        if (call_is_return_value || is_option_or_result) && self.expr_is_still_held_at_return(arg_expr) {
            return self.copy_returned_value_if_needed(value, arg_ty);
        }
        let needs_copy = !call_is_return_value && self.hir_expr_yields_shared_struct(arg_expr);
        if needs_copy || self.pending_struct_array_copies.contains_key(&value) {
            self.copy_if_value_type(value, arg_ty)
        } else {
            Ok(value)
        }
    }

    fn lower_call_expr_dispatch(
        &mut self,
        callee: &HirExpr,
        args: &[HirExpr],
        expr_ty: TypeId,
    ) -> MirLowerResult<VReg> {
        let call_is_return_value = std::mem::replace(&mut self.current_call_is_return_value, false);
        let forward_opt = std::mem::take(&mut self.track_forwarded_opt_tokens);
        if let HirExprKind::Global(name) = &callee.kind {
            if let Some((receiver_name, method_name)) = name.rsplit_once('.') {
                if matches!(method_name, "push" | "append" | "len") {
                    if let Some(receiver_ty) = self.global_types.get(receiver_name).copied() {
                        if self
                            .type_registry
                            .and_then(|registry| registry.get(receiver_ty))
                            .is_some_and(|ty| matches!(ty, HirType::Array { .. }))
                        {
                            let receiver_expr = HirExpr {
                                kind: HirExprKind::Global(receiver_name.to_string()),
                                ty: receiver_ty,
                            };
                            return self.lower_method_call_expr(
                                &receiver_expr,
                                method_name,
                                args,
                                &DispatchMode::Dynamic,
                                expr_ty,
                            );
                        }
                    }
                }
            }
        }

        if let HirExprKind::Global(name) = &callee.kind {
            // Standard-library trait defaults may arrive as module-mangled global
            // aliases. Re-enter normal concrete method lowering when the receiver
            // is a builtin type; leave all other aliases on the ordinary path.
            if let Some((_, method)) = GLOBAL_REGISTRY.compatibility_alias(name) {
                if let Some(receiver) = args.first() {
                    let receiver_ty = self.recover_receiver_type(receiver).unwrap_or(receiver.ty);
                    let receiver_type = self
                        .type_registry
                        .and_then(|registry| registry.get(receiver_ty))
                        .and_then(|ty| match ty {
                            HirType::Array { .. } => Some("Array"),
                            HirType::Dict { .. } => Some("Dict"),
                            HirType::Tuple(_) | HirType::LabeledTuple(_) => Some("Tuple"),
                            HirType::String => Some("String"),
                            HirType::Struct { name, .. } if name == "String" || name == "text" || name == "str" => {
                                Some("String")
                            }
                            _ => None,
                        });
                    if receiver_type.is_some_and(|type_name| GLOBAL_REGISTRY.has_method(type_name, method)) {
                        return self.lower_method_call_expr(receiver, method, &args[1..], &DispatchMode::Static, expr_ty);
                    }
                }
            }
        }

        let direct_callee_name = match &callee.kind {
            HirExprKind::Global(name)
                if self.struct_releases
                    && !self.variant_tests_shadowed
                    && !self.option_payload_helpers_shadowed
                    && !self.extern_fn_name_set.contains(name.as_str()) =>
            {
                Some(name.as_str())
            }
            _ => None,
        };
        let direct_params = direct_callee_name.map(|_| self.callee_param_types(callee));
        let mut arg_regs = Vec::new();
        for (i, arg) in args.iter().enumerate() {
            let param_is_opt = direct_params
                .as_ref()
                .and_then(|p| p.get(i).copied())
                .is_some_and(|pty| self.is_optional_any(pty));
            let can_forward = direct_callee_name.is_some_and(|name| {
                matches!(arg.kind, HirExprKind::Call { .. })
                    && self.is_optional_any(arg.ty)
                    && (self.borrow_summary.any_param_non_escaping(name, i, args.len())
                        || (param_is_opt && self.borrow_summary.param_only_answered(name, i, args.len()))
                        || (forward_opt
                            && param_is_opt
                            && self.borrow_summary.option_param_only_answered(name, i, args.len())))
            });
            let prev_forward = self.track_forwarded_opt_tokens;
            self.track_forwarded_opt_tokens = can_forward;
            let reg_res = self.lower_expr(arg);
            self.track_forwarded_opt_tokens = prev_forward;
            arg_regs.push(reg_res?);
        }
        // Todo 1125: each argument's own register, before any coercion.
        let raw_arg_regs = arg_regs.clone();

        // Direct call or indirect call?
        if let HirExprKind::Global(name) = &callee.kind {
            match (name.as_str(), arg_regs.as_slice()) {
                ("Some", [value]) => {
                    let arg_ty = args.first().map(|a| a.ty).unwrap_or(TypeId::ANY);
                    let value = self.copy_wrapped_struct_payload_if_shared(args.first(), *value, arg_ty, call_is_return_value, true)?;
                    let value = self.box_enum_payload_if_needed(value, arg_ty)?;
                    let value = self.mark_typed_f64_option_payload(value, arg_ty)?;
                    return self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::OptionSome { dest, value });
                        dest
                    });
                }
                ("Ok", [value]) => {
                    let arg_ty = args.first().map(|a| a.ty).unwrap_or(TypeId::ANY);
                    let value = self.copy_wrapped_struct_payload_if_shared(args.first(), *value, arg_ty, call_is_return_value, true)?;
                    let value = self.box_enum_payload_if_needed(value, arg_ty)?;
                    return self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::ResultOk { dest, value });
                        dest
                    });
                }
                ("Err", [value]) => {
                    let arg_ty = args.first().map(|a| a.ty).unwrap_or(TypeId::ANY);
                    let value = self.copy_wrapped_struct_payload_if_shared(args.first(), *value, arg_ty, call_is_return_value, true)?;
                    let value = self.box_enum_payload_if_needed(value, arg_ty)?;
                    return self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::ResultErr { dest, value });
                        dest
                    });
                }
                ("None", []) => {
                    return self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::OptionNone { dest });
                        dest
                    });
                }
                _ => {}
            }

            if self.function_value_globals.contains(name) {
                self.coerce_args_for_bool_params(callee, args, &mut arg_regs)?;
                self.box_args_for_any_params(callee, args, &mut arg_regs)?;
                let callee_reg = self.lower_global_expr(name.clone(), callee.ty)?;
                let (param_types, return_type, signature_declared) = self.function_signature_for_callee(callee, args);
                // The arguments above were coerced with `callee_param_types`,
                // which is the declared function type only when it agrees
                // with the signature recorded here.
                let signature_declared = signature_declared && self.callee_param_types(callee) == param_types;
                return self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::IndirectCall {
                        dest: Some(dest),
                        callee: callee_reg,
                        param_types,
                        return_type,
                        args: arg_regs,
                        effect: crate::mir::effects::Effect::Io,
                        signature_declared,
                    });
                    dest
                });
            }

            // Check if this is an enum variant constructor (e.g., "Color::Blue" or "Color.Blue")
            if let Some((enum_name, variant_name)) = Self::split_enum_qualified_name(name) {
                if arg_regs.len() == 1 && !self.function_param_types.contains_key(name) {
                    let receiver = args.first();
                    match variant_name {
                        "unwrap" => {
                            let payload_ty = receiver
                                .and_then(|arg| self.enum_payload_type_for_call_receiver(arg.ty))
                                .or_else(|| {
                                    self.type_registry
                                        .and_then(|registry| registry.lookup(enum_name))
                                        .and_then(|ty| self.enum_payload_type_for_call_receiver(ty))
                                });
                            if let (Some(payload_ty), Some(receiver)) = (payload_ty, receiver) {
                                return self.lower_builtin_call_expr(
                                    "rt_enum_payload",
                                    std::slice::from_ref(receiver),
                                    payload_ty,
                                );
                            }
                        }
                        "unwrap_err" => {
                            let payload_ty = receiver
                                .and_then(|arg| self.enum_variant_payload_type_for_call_receiver(arg.ty, "Err"))
                                .or_else(|| {
                                    self.type_registry
                                        .and_then(|registry| registry.lookup(enum_name))
                                        .and_then(|ty| self.enum_variant_payload_type_for_call_receiver(ty, "Err"))
                                });
                            if let (Some(payload_ty), Some(receiver)) = (payload_ty, receiver) {
                                return self.lower_builtin_call_expr(
                                    "rt_enum_payload",
                                    std::slice::from_ref(receiver),
                                    payload_ty,
                                );
                            }
                        }
                        "is_ok" | "is_err" => {
                            if let Some(receiver) = receiver {
                                let checked = if variant_name == "is_ok" { "Ok" } else { "Err" };
                                let expected = HirExpr {
                                    kind: HirExprKind::Integer(i64::from(self.owned_variant_discriminant(
                                        enum_name,
                                        checked,
                                        receiver.ty,
                                    ))),
                                    ty: TypeId::I64,
                                };
                                let expected_enum_id = HirExpr {
                                    kind: HirExprKind::Integer(i64::from(
                                        crate::codegen::shared::enum_runtime_type_id(enum_name),
                                    )),
                                    ty: TypeId::I64,
                                };
                                let builtin_args = [receiver.clone(), expected_enum_id, expected];
                                return self.lower_builtin_call_expr(
                                    "rt_enum_check_variant",
                                    &builtin_args,
                                    TypeId::BOOL,
                                );
                            }
                        }
                        _ => {}
                    }
                }

                match (enum_name, variant_name, arg_regs.as_slice()) {
                    ("Option", "Some" | "some", [value]) => {
                        let arg_ty = args.first().map(|a| a.ty).unwrap_or(TypeId::ANY);
                        let value = self.copy_wrapped_struct_payload_if_shared(args.first(), *value, arg_ty, call_is_return_value, true)?;
                        let value = self.box_enum_payload_if_needed(value, arg_ty)?;
                        let value = self.mark_typed_f64_option_payload(value, arg_ty)?;
                        return self.with_func(|func, current_block| {
                            let dest = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::OptionSome { dest, value });
                            dest
                        });
                    }
                    ("Option", "None" | "none", []) => {
                        return self.with_func(|func, current_block| {
                            let dest = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::OptionNone { dest });
                            dest
                        });
                    }
                    ("Result", "Ok", [value]) => {
                        let arg_ty = args.first().map(|a| a.ty).unwrap_or(TypeId::ANY);
                        let value = self.copy_wrapped_struct_payload_if_shared(args.first(), *value, arg_ty, call_is_return_value, true)?;
                        let value = self.box_enum_payload_if_needed(value, arg_ty)?;
                        return self.with_func(|func, current_block| {
                            let dest = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::ResultOk { dest, value });
                            dest
                        });
                    }
                    ("Result", "Err", [value]) => {
                        let arg_ty = args.first().map(|a| a.ty).unwrap_or(TypeId::ANY);
                        let value = self.copy_wrapped_struct_payload_if_shared(args.first(), *value, arg_ty, call_is_return_value, true)?;
                        let value = self.box_enum_payload_if_needed(value, arg_ty)?;
                        return self.with_func(|func, current_block| {
                            let dest = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::ResultErr { dest, value });
                            dest
                        });
                    }
                    _ => {}
                }

                // Check if this is an enum type via the type registry or callee type
                let is_enum = self.is_known_enum_type_for_variant(enum_name, callee.ty);

                // A dotted callee whose head is a KNOWN enum but whose tail is
                // neither a declared variant, nor a declared enum method
                // (registered as `Enum.method` in HIR globals), nor any lowered
                // function, must NOT be fabricated into an enum value.
                //
                // The `EnumUnit`/`EnumWith` emissions below do not consult the
                // enum's variant list, so `E1.no_such_name()` used to lower to
                // an enum-shaped value whose discriminant is a hash of the
                // undeclared name — matching no `case` arm and reported as no
                // error at all, while the interpreter correctly rejected the
                // same program. Report the miss instead of inventing a value.
                //
                // `enum_declares_variant` returns `None` whenever the head does
                // not positively resolve to a concrete enum, so unresolved and
                // generic-template heads keep the previous permissive path.
                if is_enum
                    && self.enum_declares_variant(enum_name, variant_name, callee.ty) == Some(false)
                    && !self.global_types.contains_key(name.as_str())
                    && !self.available_functions.contains(name.as_str())
                {
                    return Err(MirLowerError::Unsupported(format!(
                        "unknown variant or method '{}' on enum {}{}",
                        variant_name,
                        enum_name,
                        self.declared_variants_hint(enum_name, callee.ty)
                    )));
                }

                // A dotted callee whose head is a known enum but whose tail is
                // positively NOT a declared variant, and IS a real registered
                // function (`impl Enum:` static or enum-body `static fn`,
                // both registered into `global_types`/`available_functions`
                // identically — see doc/08_tracking/bug/
                // enum_impl_static_fn_scoping_2026-07-29.md), must not be
                // fabricated into an EnumUnit/EnumWith value: it must fall
                // through to the normal `MirInst::Call` path below so the
                // real function actually runs. Real variant constructors
                // (`enum_declares_variant == Some(true)`) and unresolved
                // heads (`None`, kept permissive) are unaffected — they
                // still fabricate exactly as before.
                let is_declared_static_fn = is_enum
                    && self.enum_declares_variant(enum_name, variant_name, callee.ty) == Some(false)
                    && (self.global_types.contains_key(name.as_str())
                        || self.available_functions.contains(name.as_str()));

                if is_enum && !is_declared_static_fn && !arg_regs.is_empty() {
                    let discriminant = self.owned_variant_discriminant(enum_name, variant_name, callee.ty);
                    // Single-arg variants store the argument directly as the
                    // enum payload. Primitive payloads still need runtime
                    // boxing, the same as multi-arg payload array entries.
                    let payload_reg = if arg_regs.len() == 1 {
                        let arg_ty = args.first().map(|a| a.ty).unwrap_or(TypeId::ANY);
                        let needs_box = matches!(
                            arg_ty,
                            TypeId::I8
                                | TypeId::I16
                                | TypeId::I32
                                | TypeId::I64
                                | TypeId::U8
                                | TypeId::U16
                                | TypeId::U32
                        );
                        if arg_ty == TypeId::BOOL {
                            self.box_scalar_for_tagged_slot(TypeId::ANY, arg_ty, arg_regs[0])?
                        } else if arg_ty == TypeId::U64 {
                            self.box_u64_runtime_value(arg_regs[0])?
                        } else if needs_box {
                            self.with_func(|func, current_block| {
                                let boxed = func.new_vreg();
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::BoxInt {
                                    dest: boxed,
                                    value: arg_regs[0],
                                });
                                boxed
                            })?
                        } else {
                            self.copy_wrapped_struct_payload_if_shared(args.first(), arg_regs[0], arg_ty, call_is_return_value, false)?
                        }
                    } else {
                        // The native rt_array_new ABI takes one capacity argument.
                        // A zero-argument call leaves the platform argument register
                        // holding a stale value, which can request an impossible
                        // allocation and turn this enum's payload into nil.
                        let capacity = i64::try_from(arg_regs.len()).map_err(|_| {
                            MirLowerError::Unsupported("enum payload exceeds native array capacity".into())
                        })?;
                        let array_reg = self.with_func(|func, current_block| {
                            let capacity_reg = func.new_vreg();
                            let dest = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::ConstInt {
                                dest: capacity_reg,
                                value: capacity,
                            });
                            block.instructions.push(MirInst::Call {
                                dest: Some(dest),
                                target: CallTarget::from_name("rt_array_new"),
                                args: vec![capacity_reg],
                            });
                            dest
                        })?;
                        // Push each arg into the array. `rt_array_push` expects
                        // tagged values. Integer args use BoxInt; bool args use
                        // rt_value_bool because bool has dedicated true/false
                        // tags and is not BoxInt-compatible.
                        // Without this, integer enum fields are stored untagged,
                        // and destructuring later applies DECODE_INT to a raw int,
                        // silently zeroing the field. See
                        // doc/08_tracking/bug/enum_field_i64_zero_destructure_2026-04-28.md.
                        for (i, arg) in arg_regs.iter().enumerate() {
                            let arg_ty = args.get(i).map(|a| a.ty).unwrap_or(TypeId::ANY);
                            let needs_box = matches!(
                                arg_ty,
                                TypeId::I8
                                    | TypeId::I16
                                    | TypeId::I32
                                    | TypeId::I64
                                    | TypeId::U8
                                    | TypeId::U16
                                    | TypeId::U32
                            );
                            // Float payloads need BoxFloat (lossless heap box):
                            // a raw double stored untagged loses its low 3
                            // mantissa bits to tag decoding on extraction —
                            // f64 enum payloads read back 0.09999999999999998.
                            // Mirrors the arr.push(float) fix in
                            // lowering_expr_method.rs; see
                            // doc/08_tracking/bug/seed_f64_array_element_precision_mask_2026-07-19.md.
                            let needs_float_box = matches!(arg_ty, TypeId::F32 | TypeId::F64);
                            let push_arg = if arg_ty == TypeId::BOOL {
                                self.box_scalar_for_tagged_slot(TypeId::ANY, arg_ty, *arg)?
                            } else if arg_ty == TypeId::U64 {
                                self.box_u64_runtime_value(*arg)?
                            } else if needs_box || needs_float_box {
                                self.with_func(|func, current_block| {
                                    let boxed = func.new_vreg();
                                    let block = func.block_mut(current_block).unwrap();
                                    if needs_float_box {
                                        block.instructions.push(MirInst::BoxFloat {
                                            dest: boxed,
                                            value: *arg,
                                        });
                                    } else {
                                        block.instructions.push(MirInst::BoxInt {
                                            dest: boxed,
                                            value: *arg,
                                        });
                                    }
                                    boxed
                                })?
                            } else {
                                self.copy_wrapped_struct_payload_if_shared(args.get(i), *arg, arg_ty, call_is_return_value, false)?
                            };
                            self.with_func(|func, current_block| {
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::Call {
                                    dest: None,
                                    target: CallTarget::from_name("rt_array_push"),
                                    args: vec![array_reg, push_arg],
                                });
                            })?;
                        }
                        array_reg
                    };
                    let runtime_enum_name = self.canonical_enum_runtime_name(enum_name);
                    return self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::EnumWith {
                            dest,
                            enum_name: runtime_enum_name,
                            variant_name: variant_name.to_string(),
                            discriminant,
                            payload: payload_reg,
                        });
                        dest
                    });
                }
                if is_enum && !is_declared_static_fn {
                    let discriminant = self.owned_variant_discriminant(enum_name, variant_name, callee.ty);
                    let runtime_enum_name = self.canonical_enum_runtime_name(enum_name);
                    return self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        let block = func.block_mut(current_block).unwrap();
                        block.instructions.push(MirInst::EnumUnit {
                            dest,
                            enum_name: runtime_enum_name,
                            variant_name: variant_name.to_string(),
                            discriminant,
                        });
                        dest
                    });
                }
            }

            // Direct call - DI injection is handled at the HIR level
            // The function signature already includes all parameters (including @inject ones)
            // So we don't inject at call sites during MIR lowering
            // NOTE: DI injection at MIR level was causing signature mismatches
            // because functions were registered with all params but calls tried to inject again

            self.coerce_args_for_bool_params(callee, args, &mut arg_regs)?;
            // Colliding private helpers were emitted under mangled names (see
            // `private_dup_overloads`): resolve this call site to the variant
            // whose parameter types exactly match the argument types. No exact
            // match: prefer an extern decl of the same name (the local defs
            // demonstrably have different signatures). Otherwise the call is
            // AMBIGUOUS and a compile error (owner decision 2026-11-09, bug
            // jit_co_compiled_definition_ambiguity_debt_2026-09-15) -- it used
            // to fall back to the LAST local definition, the silent
            // wrong-dispatch the record documents.
            let dup_resolved: Option<String> = match self.private_dup_overloads.get(name.as_str()) {
                None => None,
                Some(candidates) => {
                    let arg_tys: Vec<TypeId> = args.iter().map(|a| a.ty).collect();
                    // No exact match: the ONE candidate whose every other slot
                    // is an Any parameter (a generic `T` and an untyped
                    // parameter both lower to `TypeId::ANY` (TypeId(14)), or a
                    // registered `HirType::Any`) accepts the arguments, so `kind<T>(v: T)`
                    // beside `kind(o: Other)` takes `kind(Box(..))`. Taken
                    // only when every OTHER same-arity candidate provably
                    // rejects the call -- some position pairs a concrete
                    // argument with a parameter of a different kind -- so
                    // the JIT can never pick a body the interpreter's scoring
                    // would not (`f<T>(xs: [T])` beside `f<T>(v: T)` on
                    // `f([1, 2])` falls through to the error and the module
                    // demotes). Only the PARAMETER side is relaxed: an
                    // Any-typed argument matches no concrete slot, so a
                    // wrong-owner class offered to concrete class-typed
                    // overloads remains an error.
                    // Bug: interpreter_generic_overload_candidate_never_scores_2026-11-30.
                    let registry = self.type_registry;
                    let is_any_slot = |ty: TypeId| {
                        ty == TypeId::ANY
                            || matches!(registry.and_then(|r| r.get(ty)), Some(crate::hir::HirType::Any))
                    };
                    // The runtime kind a value of a concrete type always has,
                    // for the kinds the interpreter's scoring
                    // (`value_type_matches_name`) never crosses: a class (by
                    // identity), a number (int and float grouped, so no
                    // numeric widening is assumed away), text, bool. `None`
                    // (Any, arrays, generics, traits, ...) never rejects.
                    #[derive(PartialEq)]
                    enum Kind {
                        Class(TypeId),
                        Num,
                        Text,
                        Bool,
                    }
                    let kind = |ty: TypeId| match registry.and_then(|r| r.get(ty)) {
                        Some(crate::hir::HirType::Struct { .. }) => Some(Kind::Class(ty)),
                        Some(crate::hir::HirType::Int { .. } | crate::hir::HirType::Float { .. }) => Some(Kind::Num),
                        Some(crate::hir::HirType::String) => Some(Kind::Text),
                        Some(crate::hir::HirType::Bool) => Some(Kind::Bool),
                        _ => None,
                    };
                    // Some position pairs a concrete argument with a
                    // parameter of a different concrete kind, so the
                    // interpreter can never pick this candidate either.
                    let provably_rejects = |param_tys: &[TypeId]| {
                        param_tys.iter().zip(&arg_tys).any(|(p, a)| match (kind(*p), kind(*a)) {
                            (Some(pk), Some(ak)) => pk != ak,
                            _ => false,
                        })
                    };
                    // Every OTHER same-arity candidate provably rejects the
                    // call (see `provably_rejects`).
                    let others_reject = |selected: &String| {
                        candidates
                            .iter()
                            .filter(|(param_tys, mangled)| mangled != selected && param_tys.len() == arg_tys.len())
                            .all(|(param_tys, _)| provably_rejects(param_tys))
                    };
                    // An Any-typed argument (an untyped parameter relayed as
                    // `relay(v) -> kind(v)`) "exactly" matches an Any slot --
                    // a generic `T` or an untyped parameter -- but the
                    // interpreter dispatches on the RUNTIME value, so
                    // `kind(o: Other)` would run for an `Other`. With an Any
                    // argument the exact match is therefore taken only when
                    // every other same-arity candidate provably rejects the
                    // call; otherwise the call falls through to the error and
                    // the module demotes, matching the interpreter.
                    // Bug: interpreter_generic_overload_candidate_never_scores_2026-11-30
                    // (probe `a`).
                    let any_arg = arg_tys.iter().any(|a| is_any_slot(*a));
                    let exact = candidates
                        .iter()
                        .find(|(param_tys, _)| *param_tys == arg_tys)
                        .filter(|(_, mangled)| !any_arg || others_reject(mangled));
                    let generic_fit = || {
                        let fits = |param_tys: &[TypeId]| {
                            param_tys.len() == arg_tys.len()
                                && param_tys.iter().zip(&arg_tys).all(|(p, a)| p == a || is_any_slot(*p))
                        };
                        let mut fitting = candidates.iter().filter(|(param_tys, _)| fits(param_tys));
                        let only = match (fitting.next(), fitting.next()) {
                            (Some(only), None) => only,
                            _ => return None,
                        };
                        others_reject(&only.1).then_some(only)
                    };
                    // No exact type match (args may have inferred as Any): if the
                    // arity singles out one candidate, that is still unambiguous.
                    let by_arity = || {
                        let mut same_arity = candidates
                            .iter()
                            .filter(|(param_tys, _)| param_tys.len() == arg_tys.len());
                        match (same_arity.next(), same_arity.next()) {
                            (Some(only), None) => Some(only),
                            _ => None,
                        }
                    };
                    match exact.or_else(generic_fit).or_else(by_arity) {
                        Some((_, mangled)) => Some(mangled.clone()),
                        None if self.extern_fn_name_set.contains(name.as_str()) => None, // bare name → extern import
                        None => {
                            let render = |tys: &[TypeId]| {
                                tys.iter().map(|t| format!("{:?}", t)).collect::<Vec<_>>().join(", ")
                            };
                            return Err(MirLowerError::Unsupported(format!(
                                "ambiguous call to `{name}`: {} co-compiled definitions with differing \
                                 signatures ({}) and the argument types ({}) select none of them. Qualify \
                                 the call (annotate the arguments or import the intended definition \
                                 selectively) or rename the duplicate definitions to unique names. \
                                 [compiler_cross_module_private_symbol_collision]",
                                candidates.len(),
                                candidates
                                    .iter()
                                    .map(|(tys, _)| format!("({})", render(tys)))
                                    .collect::<Vec<_>>()
                                    .join(" vs "),
                                render(&arg_tys),
                            )));
                        }
                    }
                }
            };
            let call_target_name = if let Some(mangled) = dup_resolved.as_deref() {
                mangled
            } else if name == "rt_array_new_with_cap" && self.call_returns_array_of(callee, TypeId::U64) {
                "rt_array_new_with_cap_u64"
            } else {
                name
            };
            let specialized_call_target = self.specialize_named_call(call_target_name, args, Some(expr_ty), &[]);
            // The S2 release proof (`array_move::BorrowSummary`) analysed the
            // definitions of `name` itself. A summarized name is non-generic
            // and must never be redirected to a specialized body.
            if specialized_call_target != call_target_name
                && (self.borrow_summary.contains(name) || self.borrow_summary.has_text_borrows(name))
            {
                return Err(MirLowerError::Unsupported(format!(
                    "internal: call to `{name}` was specialized to `{specialized_call_target}` although its \
                     parameters were summarized as borrowed"
                )));
            }
            let (mut release_tokens, mut forwarded_tokens) = if self.extern_fn_name_set.contains(name.as_str()) {
                self.box_args_for_any_params_with_options(callee, args, &mut arg_regs, false)?;
                self.mark_extern_scalar_out_slots(args, &arg_regs)?;
                (Vec::new(), Vec::new())
            } else {
                // Before boxing: a struct argument is a heap word either way.
                // A plain call routed to a struct instantiation of a generic fn
                // is copied once, by that body's entry copy (not here too).
                let copy_callee = if self.private_dup_overloads.contains_key(name.as_str())
                    || !self.hir_functions_by_name.get(name.as_str()).is_some_and(|f| !f.generic_params.is_empty())
                {
                    name.to_string()
                } else {
                    self.specialize_named_call(name, args, Some(expr_ty), &[])
                };
                self.copy_struct_args_for_erased_params(&copy_callee, args, &mut arg_regs)?;
                self.copy_pending_struct_array_args(Some(name.as_str()), args, &mut arg_regs)?;
                let release_for = (self.struct_releases && dup_resolved.is_none() && specialized_call_target == call_target_name)
                    .then_some(name.as_str());
                let params = self.callee_param_types(callee);
                let coerce_options = !name.starts_with("rt_");
                let (mut rel, mut fwd) = self.coerce_args_for_param_slots_impl(
                    &params,
                    args,
                    &mut arg_regs,
                    true,
                    release_for,
                    coerce_options,
                    forward_opt,
                )?;
                if let Some(rname) = release_for {
                    for (pos, raw_reg) in raw_arg_regs.iter().enumerate() {
                        if arg_regs[pos] != *raw_reg {
                            continue;
                        }
                        if let Some(child_fwd) = self.forwarded_opt_tokens.remove(raw_reg) {
                            let param_is_opt = params
                                .get(pos)
                                .copied()
                                .is_some_and(|pty| self.is_optional_any(pty));
                            if self.borrow_summary.any_param_non_escaping(rname, pos, args.len()) {
                                rel.extend(child_fwd);
                            } else if param_is_opt && self.borrow_summary.param_only_answered(rname, pos, args.len()) {
                                rel.extend(child_fwd.into_iter().map(|(release, toks)| match release {
                                    "rt_float_release_fresh" => (FLOAT_RELEASE_UNLESS_RETURNED, toks),
                                    _ => (release, toks),
                                }));
                            } else if forward_opt
                                && param_is_opt
                                && self.borrow_summary.option_param_only_answered(rname, pos, args.len())
                            {
                                fwd.extend(child_fwd);
                            }
                        }
                    }
                }
                (rel, fwd)
            };

            // Todo 1125: a fresh text argument only this call holds, passed
            // unconverted to a parameter every definition of `name` only
            // reads (`BorrowSummary::text_param_borrows`), dies with the call.
            let text_arg_drops: Vec<VReg> = if self.block_array_release
                && specialized_call_target == call_target_name
                && !self.extern_fn_name_set.contains(name.as_str())
            {
                args.iter()
                    .enumerate()
                    .filter(|(pos, arg)| {
                        arg.ty == TypeId::STRING
                            && arg_regs[*pos] == raw_arg_regs[*pos]
                            && self.borrow_summary.text_param_borrows(name, *pos, args.len())
                            && self.is_owned_fresh_text(arg, raw_arg_regs[*pos])
                    })
                    .map(|(pos, _)| raw_arg_regs[pos])
                    .collect()
            } else {
                Vec::new()
            };
            // A fresh scalar-array argument only this call holds (from a
            // `returns_fresh` callee or scalar array literal), passed
            // unconverted to a parameter every definition of `name` only
            // borrows (`BorrowSummary::param_borrows`), dies with the call.
            let array_arg_drops: Vec<VReg> = if self.block_array_release
                && specialized_call_target == call_target_name
                && !self.extern_fn_name_set.contains(name.as_str())
            {
                args.iter()
                    .enumerate()
                    .filter(|(pos, arg)| {
                        if arg_regs[*pos] != raw_arg_regs[*pos] {
                            return false;
                        }
                        let Some(HirType::Array { element, .. }) = self.type_registry.and_then(|r| r.get(arg.ty))
                        else {
                            return false;
                        };
                        if !super::array_move::is_release_scalar(*element)
                            || !self
                                .borrow_summary
                                .holder_mut_copied_array_arg(name, *pos, args.len(), *element)
                        {
                            return false;
                        }
                        match &arg.kind {
                            HirExprKind::Call { func: inner_fn, .. } => matches!(
                                &inner_fn.kind,
                                HirExprKind::Global(callee)
                                    if self.borrow_summary.returns_fresh(callee) == Some(*element)
                            ),
                            HirExprKind::Array(items) => {
                                items.is_empty() || items.iter().all(|it| super::array_move::is_release_scalar(it.ty))
                            }
                            HirExprKind::ArrayRepeat { value: item, .. } => {
                                super::array_move::is_release_scalar(item.ty)
                            }
                            _ => false,
                        }
                    })
                    .map(|(pos, _)| raw_arg_regs[pos])
                    .collect()
            } else {
                Vec::new()
            };
            let call_target = CallTarget::from_name(&specialized_call_target);
            let dest = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: call_target,
                    args: arg_regs,
                });
                for value in text_arg_drops {
                    block.instructions.push(MirInst::Drop {
                        value,
                        ty: TypeId::STRING,
                    });
                }
                for value in array_arg_drops {
                    block.instructions.push(MirInst::Call {
                        dest: None,
                        target: CallTarget::from_name("rt_array_free"),
                        args: vec![value],
                    });
                }
                for (release, mut tokens) in release_tokens {
                    if release == FLOAT_RELEASE_UNLESS_RETURNED && tokens.len() == 1 {
                        tokens.push(dest);
                    }
                    block.instructions.push(MirInst::Call {
                        dest: None,
                        target: CallTarget::from_name(release),
                        args: tokens,
                    });
                }
                dest
            })?;
            if !forwarded_tokens.is_empty() && dup_resolved.is_none() && specialized_call_target == call_target_name {
                self.forwarded_opt_tokens.insert(dest, std::mem::take(&mut forwarded_tokens));
            }
            // The ABI leaves the upper bits of a narrow C result undefined, and a
            // zero-extended `-1` read as 4294967295 (`close(fd) < 0` was false).
            // seed_i32_extern_return_not_sign_extended_2026-12-22
            let dest = if matches!(expr_ty, TypeId::I8 | TypeId::I16 | TypeId::I32)
                && self.extern_fn_name_set.contains(name.as_str())
            {
                self.with_func(|func, current_block| {
                    let narrow = func.new_vreg();
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::Cast {
                        dest: narrow,
                        source: dest,
                        from_ty: TypeId::I64,
                        to_ty: expr_ty,
                    });
                    narrow
                })?
            } else {
                dest
            };
            // Recorded only when the call went to `name` itself (or the
            // `$dupN` definition of it that matches the arguments).
            self.last_plain_call = (specialized_call_target == call_target_name).then(|| (name.clone(), dest));
            if specialized_call_target == call_target_name
                && expr_ty == TypeId::STRING
                && self.borrow_summary.returns_fresh_text(name)
            {
                self.fresh_text_call_regs.insert(dest);
            }
            Ok(dest)
        } else {
            // Indirect call through closure/function pointer
            // Non-callable scalars, text, bool, float, int, and tuple/unit values
            // cannot produce a valid RuntimeClosure handle and would trap or
            // SIGSEGV at runtime; reject them in MIR lowering.
            if let Some(reason) = self.non_callable_callee_reason(callee) {
                return Err(MirLowerError::Unsupported(format!("value is not callable: {reason}")));
            }
            let callee_reg = self.lower_expr(callee)?;

            let (param_types, mut return_type, signature_declared) = self.function_signature_for_callee(callee, args);
            // An undeclared callee (an `any` value holding a closure) answers a
            // tagged word, but the call expression may be typed with a raw
            // scalar (before todo 1110 a lambda local had the body's type). When
            // that is a raw scalar, a consumer (a `-> i64` return, an `i64`
            // slot) takes the vreg as raw, and the closure boundary's result
            // was never decoded: the lambda's own boxed entry then boxed the
            // tagged word a second time (`inner(k)` returned `2 << 3`).
            // Recording the scalar here makes codegen decode it exactly once.
            // jit_error_paths_followups_2026-12-03.md item 13.
            if !signature_declared && return_type == TypeId::ANY && Self::is_raw_scalar_type(expr_ty) {
                return_type = expr_ty;
            }
            // The callee is unknown here, so it cannot copy for itself: a value
            // struct handed to an erased (`any` / unannotated) slot is
            // snapshotted by the caller, as the interpreter does at bind. The
            // copy is owned by nobody afterwards (+1 block per call) unless the
            // closure provably only reads scalars from it (freed below).
            // Bug: doc/08_tracking/bug/generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md
            // A snapshot that provably dies with the call is freed below
            // (`StructReturnReleases::closure_snapshot_frees`).
            let mut snapshots: Vec<(usize, VReg, TypeId)> = Vec::new();
            for (i, arg) in args.iter().enumerate() {
                if signature_declared && param_types.get(i).is_some_and(|t| *t != TypeId::ANY) {
                    continue;
                }
                if let Some(reg) = arg_regs.get(i).copied() {
                    let arg_ty = self.recover_receiver_type(arg).unwrap_or(arg.ty);
                    let copy = self.copy_if_value_type(reg, arg_ty)?;
                    if copy != reg {
                        snapshots.push((i, copy, arg_ty));
                    }
                    arg_regs[i] = copy;
                }
            }
            let callee_name = match &callee.kind {
                HirExprKind::Global(name) => Some(name.as_str()),
                _ => None,
            };
            self.copy_pending_struct_array_args(callee_name, args, &mut arg_regs)?;
            self.coerce_args_for_bool_params(callee, args, &mut arg_regs)?;
            let effective_param_types: Vec<TypeId> = if signature_declared {
                param_types.clone()
            } else {
                vec![TypeId::ANY; args.len()]
            };
            self.coerce_args_for_param_slots(&effective_param_types, args, &mut arg_regs, true)?;
            // Todo 1125: a fresh text argument in a parameter the untyped
            // lambda only reads (`fresh_text_lambda_borrowed_params`) dies
            // with the call; one it returns, stores or forwards is kept.
            let borrowed = match callee.kind {
                HirExprKind::Local(idx) => self.fresh_text_lambda_borrowed.get(&idx),
                _ => None,
            };
            let dynamic_proof = borrowed.is_none()
                && args.len() <= crate::mir::LambdaBoundaryFacts::MAX_PARAMS
                && self.closure_text_borrow_runtime_available();
            let mut text_arg_drops = Vec::new();
            let mut dynamic_args = Vec::new();
            for (pos, arg) in args.iter().enumerate() {
                let reg = raw_arg_regs[pos];
                if arg.ty != TypeId::STRING || arg_regs[pos] != reg
                    || reg == callee_reg || !self.is_owned_fresh_text(arg, reg)
                    || arg_regs.iter().filter(|&&other| other == reg).count() != 1 {
                    continue;
                }
                if borrowed.is_some_and(|marks| marks.get(pos) == Some(&true)) {
                    text_arg_drops.push(reg);
                } else if dynamic_proof {
                    dynamic_args.push((pos, reg));
                }
            }
            // Snapshot the actual target's proof while the call still holds the
            // closure. A factory result or a callback parameter can change per call.
            let mut guarded_drops = Vec::new();
            for (pos, value) in dynamic_args {
                let guard = self.with_func(|func, current_block| {
                    let requested = func.new_vreg();
                    let guard = func.new_vreg();
                    let insts = &mut func.block_mut(current_block).unwrap().instructions;
                    insts.push(MirInst::ConstInt {
                        dest: requested,
                        value: crate::mir::LambdaBoundaryFacts::arity_field(args.len()) | (1i64 << pos),
                    });
                    insts.push(MirInst::Call {
                        dest: Some(guard),
                        target: CallTarget::from_name("rt_closure_borrows_text"),
                        args: vec![callee_reg, requested],
                    });
                    guard
                })?;
                guarded_drops.push((guard, value));
            }

            let dest = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::IndirectCall {
                    dest: Some(dest),
                    callee: callee_reg,
                    param_types,
                    return_type,
                    args: arg_regs,
                    effect: crate::mir::effects::Effect::Io,
                    signature_declared,
                });
                for value in text_arg_drops {
                    block.instructions.push(MirInst::Drop {
                        value,
                        ty: TypeId::STRING,
                    });
                }
                dest
            })?;
            for (guard, value) in guarded_drops {
                let (release, resume) = self.with_func(|func, current_block| {
                    let release = func.new_block();
                    let resume = func.new_block();
                    func.block_mut(current_block).unwrap().terminator = crate::mir::Terminator::Branch {
                        cond: guard,
                        then_block: release,
                        else_block: resume,
                    };
                    func.block_mut(release).unwrap().instructions.push(MirInst::Drop {
                        value,
                        ty: TypeId::STRING,
                    });
                    (release, resume)
                })?;
                self.set_current_block(release)?;
                self.finalize_block_jump(resume)?;
                self.set_current_block(resume)?;
            }
            // Todo 1125: a call of a lambda local whose every result is a
            // fresh string (`fresh_text_lambdas`).
            if matches!(&callee.kind, HirExprKind::Local(idx) if self.fresh_text_lambdas.contains(idx))
                && matches!(expr_ty, TypeId::STRING | TypeId::ANY)
            {
                self.fresh_text_call_regs.insert(dest);
            }
            // The snapshot of a closure that only reads scalars from its
            // parameter has no holder once the call returned
            // (`returned_struct_free::plan_closure_snapshot_frees`).
            if let Some(positions) = self
                .struct_return_releases
                .closure_snapshot_frees
                .get(&(callee as *const HirExpr as usize))
                .cloned()
            {
                for (i, copy, ty) in &snapshots {
                    if positions.contains(i) {
                        let inner = self.entry_copy_deep_value_fields(*ty);
                        self.emit_guarded_struct_free_with_inner(*copy, *ty, &inner)?;
                    }
                }
            }
            // `\x: x` returns the snapshot itself: the caller owns the result
            // only when that position really was copied here.
            if let Some(k) = self
                .struct_return_releases
                .closure_result_calls
                .get(&(callee as *const HirExpr as usize))
                .copied()
            {
                if let Some((_, _, ty)) = snapshots.iter().find(|(i, ..)| *i == k) {
                    self.closure_owned_results.insert(dest, *ty);
                }
            }
            Ok(dest)
        }
    }
}

/// Why a value of type `ty` cannot be called, or `None` when it may be.
fn non_callable_type_reason(registry: &crate::hir::TypeRegistry, ty: TypeId) -> Option<&'static str> {
    match registry.get(ty) {
        Some(HirType::Tuple(_) | HirType::LabeledTuple(_)) => {
            Some("the callee is a tuple/unit value, not a function")
        }
        Some(HirType::String) => Some("the callee has type text, not a function"),
        Some(HirType::Bool) => Some("the callee has type bool, not a function"),
        Some(HirType::Char) => Some("the callee has type char, not a function"),
        Some(HirType::Float { .. }) => Some("the callee has a float type, not a function"),
        Some(HirType::Int { .. }) => Some("the callee has an integer type, not a function"),
        Some(HirType::Void | HirType::Nil) => Some("the callee has type nil/void, not a function"),
        Some(HirType::Array { .. } | HirType::Dict { .. } | HirType::Simd { .. } | HirType::UnitType { .. }) => {
            Some("the callee is not a function")
        }
        _ => None,
    }
}
