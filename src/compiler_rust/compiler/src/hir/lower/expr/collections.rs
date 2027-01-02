//! Collection literal expression lowering
//!
//! This module contains expression lowering logic for collection literals:
//! tuples, arrays, vector literals, struct initialization, and slice expressions.

use simple_parser::{Expr, TupleExprField};

use crate::hir::lower::context::FunctionContext;
use crate::hir::lower::error::{LowerError, LowerResult};
use crate::hir::lower::lowerer::Lowerer;
use crate::hir::types::*;

/// A struct-update spread's base expression, bound to a synthetic local so it
/// is evaluated exactly once. `finish_struct_init` turns this into the
/// enclosing `HirExprKind::LetIn`.
pub(super) struct SpreadBinding {
    pub local_idx: usize,
    pub value: HirExpr,
}

impl Lowerer {
    /// Lower a tuple literal to HIR
    ///
    /// Creates a tuple type from the types of all elements.
    pub(super) fn lower_tuple(&mut self, exprs: &[Expr], ctx: &mut FunctionContext) -> LowerResult<HirExpr> {
        let saved_target = self.expected_target_type.take();
        let elem_targets = saved_target.and_then(|ty| match self.module.types.get(ty) {
            Some(HirType::Tuple(ts)) if ts.len() == exprs.len() => Some(ts.clone()),
            _ => None,
        });

        let result = (|| -> LowerResult<HirExpr> {
            let mut hir_exprs = Vec::with_capacity(exprs.len());
            let mut types = Vec::with_capacity(exprs.len());
            for (i, e) in exprs.iter().enumerate() {
                let elem_target = elem_targets
                    .as_ref()
                    .map(|ts| ts[i])
                    .filter(|t| *t != TypeId::ANY && *t != TypeId::VOID);
                self.expected_target_type = elem_target;
                let hir = self.lower_expr(e, ctx)?;
                let hir = match elem_target {
                    Some(slot) => {
                        let hir = self.narrowed_value_for_slot(hir, slot, ctx);
                        self.coerce_numeric_for_float_slot(hir, slot)
                    }
                    None => hir,
                };
                // A lambda element is function-typed (todo 1109/1110).
                types.push(hir.ty);
                hir_exprs.push(hir);
            }
            self.expected_target_type = None;

            let tuple_ty = self.module.types.register(HirType::Tuple(types));
            if hir_exprs.iter().any(|item| self.value_has_unproven_array(item, ctx)) {
                self.unproven_array_literals.insert(tuple_ty);
            }

            Ok(HirExpr {
                kind: HirExprKind::Tuple(hir_exprs),
                ty: tuple_ty,
            })
        })();

        self.expected_target_type = saved_target;
        result
    }

    /// Lower a labeled tuple literal to HIR.
    ///
    /// Runtime storage stays positional, while the HIR type carries labels so
    /// `r.name` can lower to the corresponding tuple index.
    pub(super) fn lower_labeled_tuple(
        &mut self,
        fields: &[TupleExprField],
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let mut hir_exprs = Vec::new();
        let mut hir_fields = Vec::new();
        for field in fields {
            let hir = self.lower_expr(&field.value, ctx)?;
            hir_fields.push((field.label.clone(), hir.ty));
            hir_exprs.push(hir);
        }

        let tuple_ty = self.module.types.register(HirType::LabeledTuple(hir_fields));
        if hir_exprs.iter().any(|item| self.value_has_unproven_array(item, ctx)) {
            self.unproven_array_literals.insert(tuple_ty);
        }

        Ok(HirExpr {
            kind: HirExprKind::Tuple(hir_exprs),
            ty: tuple_ty,
        })
    }

    /// Lower an array literal to HIR
    ///
    /// Creates an array type with a fixed size.
    fn expected_array_element_type(&self, target_ty: Option<TypeId>) -> Option<TypeId> {
        target_ty.and_then(|ty| match self.module.types.get(ty) {
            Some(HirType::Array { element, .. }) if *element != TypeId::ANY && *element != TypeId::VOID => {
                Some(*element)
            }
            _ => None,
        })
    }

    /// Inner type `T` of a single-layer optional element type `T?` / `Option<T>`
    /// (excluding nested `T??` and `any?`).
    pub(super) fn flat_optional_array_inner(&self, elem_ty: TypeId) -> Option<TypeId> {
        let inner = self.option_payload(elem_ty)?;
        if inner == TypeId::ANY || self.option_payload(inner).is_some() {
            return None;
        }
        Some(inner)
    }

    /// Normalize an element stored into (or searched in) a declared `[T?]`
    /// array so `Some(x)` is stored bare like `x` and `None` as `nil`
    /// (bug seed_optional_array_some_element_not_equal_2026-12-23).
    pub(super) fn flatten_optional_array_element(&mut self, expr: HirExpr, inner_ty: TypeId) -> HirExpr {
        match expr.kind {
            HirExprKind::Call { func, mut args }
                if args.len() == 1
                    && matches!(&func.kind, HirExprKind::Global(name) if name == "Some" || name == "Option::Some") =>
            {
                args.remove(0)
            }
            HirExprKind::Global(ref name) if name == "None" || name == "Option::None" => HirExpr {
                kind: HirExprKind::Nil,
                ty: TypeId::NIL,
            },
            HirExprKind::Nil => expr,
            _ if self.is_optional_source_type(expr.ty) => {
                let helper = if matches!(inner_ty, TypeId::F32 | TypeId::F64) {
                    "rt_option_float_tagged"
                } else {
                    "rt_unwrap_or_self"
                };
                HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: helper.to_string(),
                        args: vec![expr],
                    },
                    ty: TypeId::ANY,
                }
            }
            _ => expr,
        }
    }

    /// Lower an array literal expression to HIR.
    /// Empty arrays use the configured default element type from type_inference_config.
    pub(super) fn lower_array(&mut self, exprs: &[Expr], ctx: &mut FunctionContext) -> LowerResult<HirExpr> {
        let saved_target = self.expected_target_type.take();
        let elem_target = self.expected_array_element_type(saved_target);
        let flat_opt_inner = elem_target.and_then(|slot| self.flat_optional_array_inner(slot));

        let result = (|| -> LowerResult<HirExpr> {
            let mut hir_exprs = Vec::with_capacity(exprs.len());
            for e in exprs {
                self.expected_target_type = elem_target;
                let element = self.lower_expr(e, ctx)?;
                let element = match elem_target {
                    Some(slot) => self.narrowed_value_for_slot(element, slot, ctx),
                    None => element,
                };
                hir_exprs.push(match flat_opt_inner {
                    Some(inner) => {
                        let flat = self.flatten_optional_array_element(element, inner);
                        self.coerce_numeric_for_float_slot(flat, inner)
                    }
                    None => element,
                });
            }
            self.expected_target_type = None;

            let declared = saved_target.and_then(|t| match self.module.types.get(t) {
                Some(HirType::Array { element, .. }) => Some(*element),
                _ => None,
            });
            let elem_ty = if let Some(first) = hir_exprs.first() {
                match declared {
                    Some(t @ (TypeId::F32 | TypeId::F64 | TypeId::ANY)) => t,
                    Some(t)
                        if self.module.types.optional_inner(t).is_some()
                            || self.optional_enum_payload_inner(t).is_some() =>
                    {
                        t
                    }
                    Some(_) => first.ty,
                    None => {
                        let non_nil: Vec<TypeId> =
                            hir_exprs.iter().map(|h| h.ty).filter(|&t| t != TypeId::NIL).collect();
                        let has_nil = non_nil.len() != hir_exprs.len();
                        self.optional_scalar_join(&non_nil, has_nil).unwrap_or_else(|| {
                            super::numeric_array::inferred_element(first.ty, hir_exprs[1..].iter().map(|h| h.ty))
                        })
                    }
                }
            } else if let Some(element) = declared {
                element
            } else {
                // Empty array - use configured default or error if strict mode
                if self.type_inference_config.strict_empty_collections {
                    return Err(LowerError::EmptyArrayNeedsType);
                }
                self.type_inference_config.empty_array_default
            };

            if declared.is_none() && elem_ty == TypeId::ANY && self.strict_any
                && hir_exprs.iter().any(|h| matches!(h.ty, TypeId::F32 | TypeId::F64))
            {
                for h in &hir_exprs {
                    self.reject_uninferred(h, "a numeric array with an uninferred element", ctx)?;
                }
            }
            // Converting an `any` element into a floating slot changes its
            // representation, not its evidence: the literal stays unproven
            // for fn-slot judgments (E1003), as it was before the conversion.
            let open_before_conversion = hir_exprs.iter().any(|h| self.fn_position_is_open(h.ty));
            let declared_is_float = matches!(declared, Some(TypeId::F32 | TypeId::F64));
            if matches!(elem_ty, TypeId::F32 | TypeId::F64)
                && (declared_is_float || hir_exprs.iter().all(|h| is_integer_type(h.ty) || matches!(h.ty, TypeId::F32 | TypeId::F64)))
            {
                hir_exprs = hir_exprs.into_iter().map(|h| self.float_array_input(h, elem_ty, ctx)).collect::<LowerResult<_>>()?;
            }

            let arr_ty = self.module.types.register(HirType::Array {
                element: elem_ty,
                size: Some(exprs.len()),
            });

            if open_before_conversion || hir_exprs.iter().any(|item| {
                self.fn_position_is_open(item.ty)
                    || item.ty == TypeId::NIL
                    || item.ty == TypeId::VOID
                    || self.value_has_unproven_array(item, ctx)
                    || (item.ty != elem_ty && !self.literal_result_fits(elem_ty, item.ty))
            }) {
                self.unproven_array_literals.insert(arr_ty);
            }

            Ok(HirExpr {
                kind: HirExprKind::Array(hir_exprs),
                ty: arr_ty,
            })
        })();

        self.expected_target_type = saved_target;
        result
    }

    /// Lower an array repeat expression to HIR: [value; count]
    ///
    /// Creates an array by repeating a value `count` times.
    /// The count must be a compile-time constant for static size inference.
    pub(super) fn lower_array_repeat(
        &mut self,
        value: &Expr,
        count: &Expr,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let saved_target = self.expected_target_type.take();
        let elem_target = self.expected_array_element_type(saved_target);

        let result = (|| -> LowerResult<HirExpr> {
            // `infer_type` returns VOID for an empty `[]` literal, so fall back to the
            // targeted element's lowered type when an outer array annotation supplied one.
            let flat_opt_inner = elem_target.and_then(|slot| self.flat_optional_array_inner(slot));
            self.expected_target_type = None;
            let inferred_ty = if let Some(slot) = elem_target.filter(|_| flat_opt_inner.is_some()) {
                slot
            } else {
                self.infer_type(value, ctx)?
            };
            self.expected_target_type = elem_target;
            let hir_value = self.lower_expr(value, ctx)?;
            // As in `lower_array`: a floating conversion of an `any` value
            // does not prove it, so the repeat stays unproven.
            let open_before_conversion = self.fn_position_is_open(hir_value.ty);
            let hir_value = match elem_target {
                Some(t @ (TypeId::F32 | TypeId::F64)) => self.float_array_input(hir_value, t, ctx)?,
                _ => match flat_opt_inner {
                    Some(inner) => {
                        let flat = self.flatten_optional_array_element(hir_value, inner);
                        self.coerce_numeric_for_float_slot(flat, inner)
                    }
                    None => hir_value,
                },
            };
            self.expected_target_type = None;

            let declared = saved_target.and_then(|t| match self.module.types.get(t) {
                Some(HirType::Array { element, .. }) => Some(*element),
                _ => None,
            });
            let elem_ty = match inferred_ty {
                _ if declared == Some(TypeId::ANY) => TypeId::ANY,
                _ if elem_target.is_some() && (inferred_ty == TypeId::VOID || elem_target == Some(hir_value.ty)) => {
                    hir_value.ty
                }
                _ if elem_target.is_some_and(|t| {
                    self.module.types.optional_inner(t).is_some() || self.optional_enum_payload_inner(t).is_some()
                }) =>
                {
                    elem_target.unwrap()
                }
                ty => ty,
            };


            // Try to evaluate count as a compile-time constant
            let size = match count {
                Expr::Integer(n) if *n >= 0 => Some(*n as usize),
                _ => None, // Dynamic size - will be runtime evaluated
            };

            let arr_ty = self.module.types.register(HirType::Array { element: elem_ty, size });
            if size != Some(0)
                && (open_before_conversion || self.value_has_unproven_array(&hir_value, ctx) || self.fn_position_is_open(elem_ty))
            {
                self.unproven_array_literals.insert(arr_ty);
            }

            // A large repeat of a pure scalar stays a runtime fill instead of
            // being unrolled: `[_KERN_EMPTY; 72200]` (a module global in
            // font_renderer) became a 72,200-element literal -- 144k MIR
            // instructions that Cranelift spent ~20 minutes compiling (2026-10-05).
            // The same unrolling made `[0u8; 16777216]` uncompileable seed-JIT
            // input (>600 s, 16 GB RSS; bug
            // jit_const_size_u8_repeat_literal_blowup_2026-11-27) -- `u8` now
            // stays a runtime fill too, lowered seed-side through the byte-packed
            // bulk path (`rt_byte_array_new_len` plus `rt_array_fill_span`, with
            // the fill skipped for a zero value). Restricted to scalar element
            // types (a fill shares ONE value, so a heap value would alias) and to
            // side-effect-free value expressions (unrolling evaluates the value
            // per element). `u64` keeps its literal path: a full-width u64 fill
            // reads back wrong through `rt_array_repeat` (`[u64::MAX; 300][0] ==
            // u64::MAX` was false while the unrolled literal is true -- the
            // interpreter also answers false, a pre-existing divergence recorded
            // in the bug doc).
            let large_scalar_fill = size.is_some_and(|n| n >= Self::ARRAY_REPEAT_UNROLL_LIMIT)
                && matches!(
                    elem_ty,
                    TypeId::U8
                        | TypeId::I8
                        | TypeId::I16
                        | TypeId::I32
                        | TypeId::I64
                        | TypeId::U16
                        | TypeId::U32
                        | TypeId::F32
                        | TypeId::F64
                        | TypeId::BOOL
                )
                && Self::is_pure_scalar_repeat_value(&hir_value);

            // Generate array elements by repeating the value
            // For compile-time known sizes, expand to explicit array
            if let Some(n) = size.filter(|_| !large_scalar_fill) {
                let hir_exprs: Vec<_> = std::iter::repeat_n(hir_value, n).collect();
                Ok(HirExpr {
                    kind: HirExprKind::Array(hir_exprs),
                    ty: arr_ty,
                })
            } else {
                // For dynamic sizes, lower count and use ArrayRepeat HIR node
                let hir_count = self.lower_expr(count, ctx)?;
                Ok(HirExpr {
                    kind: HirExprKind::ArrayRepeat {
                        value: Box::new(hir_value),
                        count: Box::new(hir_count),
                    },
                    ty: arr_ty,
                })
            }
        })();

        self.expected_target_type = saved_target;
        result
    }

    /// Repeat counts at or above this stay a runtime fill (see lower_array_repeat).
    pub(crate) const ARRAY_REPEAT_UNROLL_LIMIT: usize = 256;

    fn is_pure_scalar_repeat_value(value: &HirExpr) -> bool {
        match &value.kind {
            HirExprKind::Integer(_)
            | HirExprKind::Float(_)
            | HirExprKind::Bool(_)
            | HirExprKind::Local(_)
            | HirExprKind::Global(_) => true,
            HirExprKind::Unary { operand, .. } => Self::is_pure_scalar_repeat_value(operand),
            HirExprKind::Cast { expr, .. } => Self::is_pure_scalar_repeat_value(expr),
            _ => false,
        }
    }

    /// Lower a vector literal to HIR
    ///
    /// Creates a SIMD vector type with the number of lanes equal to the number of elements.
    /// Empty vectors use the configured default element type from type_inference_config.
    pub(super) fn lower_vec_literal(&mut self, exprs: &[Expr], ctx: &mut FunctionContext) -> LowerResult<HirExpr> {
        let mut hir_exprs = Vec::new();
        let elem_ty = if let Some(first) = exprs.first() {
            self.infer_type(first, ctx)?
        } else {
            // Empty vector - use configured default or error if strict mode
            if self.type_inference_config.strict_empty_collections {
                return Err(LowerError::EmptyArrayNeedsType);
            }
            self.type_inference_config.empty_vector_default
        };

        for e in exprs {
            hir_exprs.push(self.lower_expr(e, ctx)?);
        }

        let vec_ty = self.module.types.register(HirType::Simd {
            lanes: exprs.len() as u32,
            element: elem_ty,
        });

        Ok(HirExpr {
            kind: HirExprKind::VecLiteral(hir_exprs),
            ty: vec_ty,
        })
    }

    /// Lower a struct initialization expression to HIR
    ///
    /// Creates a struct instance with field initializers.
    /// Supports "Self" keyword to refer to the current class/struct type.
    pub(super) fn lower_struct_init(
        &mut self,
        name: &str,
        fields: &[(String, Expr)],
        spread: Option<&Expr>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        use crate::hir::lower::error::LowerError;

        for (field, value) in fields {
            self.check_unit_field_init(name, field, value, ctx)?;
        }

        // Resolve struct type (handle "Self" keyword)
        let struct_ty = if name == "Self" {
            if let Some(class_ty) = self.current_class_type {
                class_ty
            } else {
                return Err(LowerError::UnknownType {
                    type_name: "Self".to_string(),
                    available_types: vec![],
                });
            }
        } else {
            match self.module.types.lookup(name) {
                Some(ty) => ty,
                None if self.lenient_types => TypeId::ANY,
                None => {
                    return Err(LowerError::UnknownType {
                        type_name: name.to_string(),
                        available_types: self.module.types.all_type_names(),
                    });
                }
            }
        };

        // ROOT FIX (bug simpleos_native_build_field_defaults_and_boxed_trait_dispatch,
        // 2026-07-16): see `lower_struct_init_fields` doc comment below for the
        // full root-cause writeup. Brace-literal form (`S { field: v }`) always
        // gives every field a name, so route it through the same
        // declared-order-with-nil-fill resolver as the paren-call constructor
        // form (`S(field: v)`, hir/lower/expr/calls.rs) uses.
        let provided: Vec<(Option<&str>, &Expr)> = fields.iter().map(|(n, e)| (Some(n.as_str()), e)).collect();
        let (fields_hir, spread_binding) = self.lower_struct_init_fields(name, struct_ty, &provided, spread, ctx)?;

        Ok(self.instantiate_constructed(Self::finish_struct_init(struct_ty, fields_hir, spread_binding)))
    }

    /// Assemble the final `StructInit`, wrapping it in a `LetIn` when a
    /// struct-update spread bound its base to a temp local.
    ///
    /// The `LetIn` is what makes "the base expression is evaluated EXACTLY
    /// ONCE" true: every slot filled from the base reads `Local(idx)`, not a
    /// re-evaluation of the base expression.
    pub(super) fn finish_struct_init(
        struct_ty: TypeId,
        fields_hir: Vec<HirExpr>,
        spread_binding: Option<SpreadBinding>,
    ) -> HirExpr {
        let init = HirExpr {
            kind: HirExprKind::StructInit {
                ty: struct_ty,
                fields: fields_hir,
            },
            ty: struct_ty,
        };
        match spread_binding {
            None => init,
            Some(binding) => HirExpr {
                kind: HirExprKind::LetIn {
                    local_idx: binding.local_idx,
                    value: Box::new(binding.value),
                    body: Box::new(init),
                },
                ty: struct_ty,
            },
        }
    }

    /// Build the declared-order field HIR list for a struct/class
    /// construction (either AST shape: brace literal `S { field: v }` or
    /// paren-call constructor `S(field: v)`).
    ///
    /// ROOT FIX (bug simpleos_native_build_field_defaults_and_boxed_trait_dispatch,
    /// 2026-07-16): MIR's StructInit lowering (`lower_struct_init_expr` in
    /// mir/lower/lowering_expr_struct.rs) always derives
    /// `field_offsets`/`field_types` from the struct's FULL declared field
    /// list, in DECLARED order, via the type registry -- regardless of how
    /// many fields the construction site actually wrote out. Both HIR
    /// construction sites previously lowered exactly the arguments given, in
    /// the ORDER WRITTEN IN SOURCE (the paren-call site went further and
    /// dropped argument names entirely via `lower_call_args`, "lower
    /// arguments as positional field initializers"), with no regard for the
    /// field's declared name/index and no fill-in for omitted `= default`
    /// fields. Any call that (a) omits a field with a declared default
    /// (relying on the class-level default, e.g.
    /// `vulkan_backend: VulkanBackend? = nil`) or (b) writes fields out of
    /// declared order, silently shifted every later field's value into its
    /// neighbor's byte slot; omitted trailing fields were left holding
    /// whatever was already on the heap (poison), not the declared default.
    ///
    /// Resolve the struct's true declared field order -- locally via the type
    /// registry, falling back to the cross-module `global_struct_defs` map
    /// for closure-discovered types whose local TypeId erased to ANY (the
    /// same fallback `access.rs` already uses for field READS) -- and build
    /// the field list in THAT order: a named argument goes to its matching
    /// declared slot, a positional (unnamed) argument fills the next
    /// not-yet-assigned slot in declared order (preserving plain positional
    /// construction), and any declared slot nothing fills gets a `nil`
    /// placeholder instead of being left unset.
    /// STRUCT-UPDATE SPREAD (`S(..base, field: v)` / `S { field: v, ..base }`),
    /// added 2026-08-30 for bug
    /// `struct_spread_paren_form_parses_as_range_2026-08-30`.
    ///
    /// Semantics implemented here, stated explicitly:
    ///
    /// * **Precedence, highest first:** explicitly named field > positional
    ///   argument > **spread base** > the field's declared `= default` > `nil`
    ///   placeholder. The spread beats the declared default deliberately:
    ///   `..base` means "take the rest FROM base", so a base field must not be
    ///   silently replaced by the class-level default.
    /// * **The base is evaluated EXACTLY ONCE.** It is bound to a synthetic
    ///   immutable local (`$struct_spread_base`) via `HirExprKind::LetIn` (see
    ///   `finish_struct_init`) and every base-filled slot reads that local.
    ///   A side-effecting base (`S(..make_base(), x: 1)`) therefore runs its
    ///   effects once, not once per unlisted field.
    /// * **Evaluation ORDER:** the base is evaluated FIRST, before any of the
    ///   explicitly listed field expressions; the listed expressions then run
    ///   in the struct's DECLARED field order (not source order — that is
    ///   pre-existing behaviour of this resolver, unchanged).
    /// * **Aliasing:** each base-filled slot is a plain field READ of the temp.
    ///   Simple's value semantics are copy-on-write, so the new struct's slots
    ///   are copies of the base's field values, and mutating the result does
    ///   not write through to `base`.
    /// * **Field identity is by declared INDEX**: slot `i` of the result is
    ///   filled from field `i` of the base. Struct-update syntax is only
    ///   meaningful when the base has the same type as the constructed struct;
    ///   this is not verified here (no type check exists at this layer), and
    ///   is called out as a known gap.
    /// * **Hard errors, never a silent fill:** a spread whose struct layout
    ///   cannot be resolved (fully erased / lenient `ANY` type) is rejected
    ///   with `LowerError::Unsupported` rather than falling through to
    ///   source-order lowering, which would drop the spread on the floor.
    pub(super) fn lower_struct_init_fields(
        &mut self,
        name: &str,
        struct_ty: TypeId,
        provided: &[(Option<&str>, &Expr)],
        spread: Option<&Expr>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<(Vec<HirExpr>, Option<SpreadBinding>)> {
        // `from_registry` records whether `declared` came from the LOCAL type
        // registry (authoritative for this struct) or from the cross-module
        // `global_struct_defs` BARE-NAME fallback. The fallback keys on the
        // unqualified name, so two same-named structs in different modules
        // collide and it can hand back the wrong field list -- fine as a
        // best-effort ORDERING hint (its prior use), but not sound enough to
        // reject a name on. Only the registry list gates the hard error below.
        let registry_fields: Option<Vec<(String, TypeId)>> =
            self.module.types.get(struct_ty).and_then(|hir_ty| match hir_ty {
                HirType::Struct { fields: sf, .. } => Some(sf.clone()),
                _ => None,
            });
        let registry_declared: Option<Vec<String>> = registry_fields
            .as_ref()
            .map(|sf| sf.iter().map(|(n, _)| n.clone()).collect::<Vec<_>>());
        let from_registry = registry_declared.is_some();
        let declared_field_names = registry_declared.or_else(|| {
            self.global_struct_fields_for_name(name).map(|fields| {
                fields
                    .iter()
                    .map(|(field_name, _)| field_name.clone())
                    .collect::<Vec<_>>()
            })
        });

        let Some(declared) = declared_field_names else {
            // A struct-update spread NEEDS the declared field list: without it
            // there is no set of slots to fill from the base, and the only
            // alternative would be to lower the listed fields in source order
            // and DROP the spread — exactly the silent-wrongness this fix
            // exists to remove. Fail loudly instead.
            if spread.is_some() {
                return Err(crate::hir::lower::error::LowerError::Unsupported(format!(
                    "struct spread `..base` in a `{name}` construction: the declared field layout of \
                     `{name}` is not resolvable here (type fully erased), so the fields to copy from \
                     the base cannot be determined. Import the struct's declaring module, or list \
                     every field explicitly."
                )));
            }
            // Struct declaration not found anywhere (fully erased, no
            // registry entry) -- fall back to lowering exactly what was
            // written, in source order, matching prior behavior for this
            // unresolvable case.
            if crate::hir::lower::trace_field_get_enabled() {
                let fpath = self
                    .current_file
                    .as_ref()
                    .and_then(|p| p.file_name())
                    .and_then(|n| n.to_str())
                    .unwrap_or("unknown");
                eprintln!(
                    "[CTOR-TRACE] {name} ERASED source-order n={} in {fpath}",
                    provided.len()
                );
            }
            let mut out = Vec::with_capacity(provided.len());
            for (_, expr) in provided {
                out.push(self.lower_expr(expr, ctx)?);
            }
            return Ok((out, None));
        };

        // Same-bare-name variant selection: the local registry is
        // last-registration-wins, so `declared` may be a DIFFERENT module's
        // layout for this name. Only when that layout does NOT cover every
        // provided named argument — i.e. the construction would hit the
        // hard-error gate below — and exactly ONE recorded variant covers them
        // all, adopt that variant's layout. When the registry layout already
        // covers everything, keep it: swapping layouts for a covering
        // constructor risks writer/reader divergence, which is worse than the
        // de-JIT this avoids. Ambiguous coverage keeps the registry layout.
        let mut declared = declared;
        let bare_name = name.rsplit('.').next().unwrap_or(name);
        let provided_names: Vec<&str> = provided.iter().filter_map(|(n, _)| *n).collect();
        let registry_covers = provided_names.iter().all(|pn| declared.iter().any(|d| d == pn));
        if !registry_covers && !provided_names.is_empty() {
            if let Some(variants) = self
                .duplicate_global_struct_defs
                .as_ref()
                .and_then(|defs| defs.get(bare_name))
            {
                if variants.len() > 1 {
                    let mut covering = variants.iter().filter(|fields| {
                        provided_names
                            .iter()
                            .all(|pn| fields.iter().any(|(fname, _)| fname == pn))
                    });
                    let first = covering.next();
                    let second = covering.next();
                    if let (Some(best), None) = (first, second) {
                        declared = best.iter().map(|(n, _)| n.clone()).collect();
                    }
                }
            }
        }

        // ROOT FIX (bug jit_named_ctor_accepts_unknown_field_name, 2026-08-08):
        // reject a named argument whose name matches NO declared field.
        //
        // Before this check, an unknown name was inserted into `named` below,
        // never consumed by the declared-order loop (which only ever looks up
        // names it already knows), and never reported. The declared slot the
        // author meant to fill therefore stayed unfilled and fell through to
        // the `HirExprKind::Nil` placeholder at the bottom of that loop --
        // which MIR lowers to `ConstInt { value: 3 }`, the runtime NIL tag
        // (`TAG_SPECIAL=0b011 | SPECIAL_NIL=0`, see
        // mir/lower/lowering_expr_literal.rs `lower_nil_expr`). Read back
        // through an `i64`-typed field, that tag surfaces untagged as the
        // literal integer `3`. So ONE mistyped field name silently corrupted a
        // DIFFERENT, correctly-spelled field with a leaked discriminant, with
        // no diagnostic on any line: `class Font { id: i64, size: i64 }`
        // constructed as `Font(bogus: 111, size: 8)` printed `id=3 size=8`,
        // and `Font(id: 5, bogus: 999)` printed `size=3`.
        //
        // The `3` is NOT, as an earlier characterisation of this bug guessed,
        // the preceding argument's value -- a three-field class proves it:
        // `T3(b: 7, zzz: 99)` printed `a=3 b=7 c=3`, two independent slots
        // both holding the same tag.
        //
        // The interpreter already rejected this correctly
        // (interpreter_call/core/class_instantiation.rs, "class `X` has no
        // field named `Y`"); only the compiled/JIT path accepted it, and
        // `bin/simple run` is the JIT while `bin/simple test` is the
        // interpreter -- so the divergence was invisible to the test suite.
        //
        // Deliberately NOT gated on the bare-name fallback list (see
        // `from_registry` above), and NOT applied on the fully-erased/lenient
        // branch below, both of which can carry a field list that is merely a
        // guess.
        // SOUNDNESS GATE. Rejecting on `declared` alone false-positives at ~5%
        // of repo files (21/400 in a sweep on 2026-08-08: `Rect` field `x`,
        // `Span` field `end`, `Diagnostic` field `range` -- all obviously REAL
        // fields). Cause: this repo has many same-bare-named structs (7 `Rect`,
        // 7 `Span`), and the local registry can resolve `struct_ty` to a
        // DIFFERENT module's struct of that name than the call site meant. So
        // "not in `declared`" does NOT prove "typo"; it may only prove the
        // registry picked the wrong layout (a separate, pre-existing
        // resolution defect that this check must not be the messenger for).
        //
        // Only report a name that matches NO candidate layout carrying that
        // bare type name -- the local registry list UNION every cross-module
        // layout the driver recorded for the name. A genuine typo (`bogus`,
        // `zzz`) is in none of them; a collision victim is in at least one.
        // Only a struct DECLARED IN THIS SAME FILE is safe to reject against.
        // ~1,522 class/struct bare names are duplicated across src/{compiler,lib,app},
        // and `TypeRegistry::name_to_id` is bare-keyed and last-registration-wins,
        // so for an IMPORTED name `struct_ty` may resolve to a different module's
        // struct than the call site meant -- "not in `declared`" would then mean
        // only "the registry picked the wrong layout", a separate defect (the
        // `struct_field_order` collision family, fixed for MIR field READS in
        // b9e23914a0e). Measured on 2026-08-08: rejecting on `declared` alone fired
        // on 21 of 400 repo files, and every one inspected was a collision, not a
        // typo -- the same sweep reported BOTH `Span` field `end` AND `Span` field
        // `end_pos`, which is only possible with two different `Span` structs
        // (00.common/diagnostics/span.spl has `end`, 10.frontend/core/lexer_types.spl
        // has `end_pos`). Neither cross-module map above can rescue those: both are
        // populated only by the native_project driver and are None under
        // `simple run`, and the losing declaration is absent from the registry
        // entirely, so the collision is simply not observable from HIR here.
        //
        // Same-file declarations have no such ambiguity: the entry validated
        // against is provably the one the author wrote. That covers the reported
        // defect and rejects genuine typos with zero false positives (0 of 400 on
        // the same sweep). The imported-struct case stays permissive and is called
        // out as the remaining gap in the bug doc.
        let declared_here = from_registry
            && self
                .struct_decl_files
                .get(name.rsplit('.').next().unwrap_or(name))
                .is_some_and(|decl_file| *decl_file == self.current_file);
        if declared_here {
            for (opt_name, _) in provided {
                if let Some(n) = opt_name {
                    if !declared.iter().any(|d| d == n) {
                        return Err(crate::hir::lower::error::LowerError::CannotInferFieldType {
                            struct_name: name.to_string(),
                            field: (*n).to_string(),
                            available_fields: declared.clone(),
                        });
                    }
                }
            }
        }

        let mut named: std::collections::HashMap<&str, &Expr> = std::collections::HashMap::new();
        let mut positional: Vec<&Expr> = Vec::new();
        for (opt_name, expr) in provided {
            match opt_name {
                Some(n) => {
                    named.insert(n, expr);
                }
                None => positional.push(expr),
            }
        }

        // Bind the spread base to a synthetic local FIRST, so it is evaluated
        // exactly once and before any listed field expression. `declared` may
        // have been swapped to a variant layout above; only the registry
        // layout carries trustworthy field TypeIds, so fall back to ANY when
        // the two disagree.
        let spread_binding: Option<SpreadBinding> = match spread {
            None => None,
            Some(base_expr) => {
                let base_hir = self.lower_expr(base_expr, ctx)?;
                let base_hir = Self::narrowed_payload_read(base_hir, ctx);
                let local_idx = ctx.add_local(
                    "$struct_spread_base".to_string(),
                    struct_ty,
                    simple_parser::ast::Mutability::Immutable,
                );
                Some(SpreadBinding {
                    local_idx,
                    value: base_hir,
                })
            }
        };
        let spread_field_types: Vec<TypeId> = match (&spread_binding, &registry_fields) {
            (Some(_), Some(rf)) if rf.len() == declared.len() => rf.iter().map(|(_, t)| *t).collect(),
            (Some(_), _) => vec![TypeId::ANY; declared.len()],
            (None, _) => Vec::new(),
        };

        // Cross-module `= default` fallback (bug
        // native_struct_field_default_dropped_on_reexport_2026-10-25): a type
        // reached only through the global layout map (e.g. `use pkg.*` where
        // `pkg` re-exports the declaring module) is never `register_struct`ed
        // here, so `struct_field_defaults` has no entry and every omitted
        // field got the nil tag `3`. Borrow the declaring module's defaults,
        // but only when that owner's layout is exactly `declared`, so a
        // same-named type elsewhere can never lend its defaults.
        let global_defaults: Option<std::collections::HashMap<String, Expr>> = if self.struct_field_defaults.contains_key(bare_name) {
            None
        } else {
            self.global_struct_key_for_name(name).and_then(|owner| {
                let layout_matches = self
                    .global_struct_defs
                    .as_ref()
                    .and_then(|defs| defs.get(&owner))
                    .is_some_and(|fields| {
                        fields.len() == declared.len() && fields.iter().zip(declared.iter()).all(|((f, _), d)| f == d)
                    });
                if !layout_matches {
                    return None;
                }
                self.global_struct_field_defaults
                    .as_ref()
                    .and_then(|all| all.get(&owner))
                    .cloned()
            })
        };

        // Field TypeIds trusted for the enum-slot admission check: only a
        // struct declared in this same file whose registry layout is exactly
        // `declared` (same soundness gate as the unknown-field check above).
        let trusted_field_types: Option<Vec<TypeId>> = match &registry_fields {
            Some(rf)
                if declared_here
                    && rf.len() == declared.len()
                    && rf.iter().zip(declared.iter()).all(|((f, _), d)| f == d) =>
            {
                Some(rf.iter().map(|(_, t)| *t).collect())
            }
            _ => None,
        };

        let mut pos_iter = positional.into_iter();
        let mut out = Vec::with_capacity(declared.len());
        for (field_index, field_name) in declared.iter().enumerate() {
            // Cloned OUT of `self` first: an `if let` on a borrow of
            // `self.struct_field_defaults` would keep that borrow alive across
            // the `self.lower_expr(&mut self, ..)` call in its body.
            let declared_default: Option<Expr> = self
                .struct_field_defaults
                .get(bare_name)
                .and_then(|m| m.get(field_name.as_str()))
                .cloned();
            let provided_expr = match named.get(field_name.as_str()) {
                Some(expr) => Some(*expr),
                None => pos_iter.next(),
            };
            if let Some(expr) = provided_expr {
                // `flag: opt.?` or `flag: if c: opt.? else: false` into a `bool`
                // slot is a presence test, not a value: the value form is `T?`
                // and its nil word 3 reads back as true.
                let field_expected_ty = registry_fields
                    .as_ref()
                    .and_then(|rf| rf.iter().find(|(f, _)| f == field_name))
                    .map(|(_, t)| *t)
                    .or_else(|| trusted_field_types.as_ref().and_then(|t| t.get(field_index)).copied());
                let bool_slot = field_expected_ty == Some(TypeId::BOOL);
                let value = if bool_slot && matches!(expr, Expr::ExistsCheck(_)) {
                    self.lower_condition(expr, ctx)?
                } else {
                    let prev_expected = std::mem::replace(
                        &mut self.expected_target_type,
                        field_expected_ty.filter(|t| *t != TypeId::ANY && *t != TypeId::VOID),
                    );
                    let res = self.lower_expr(expr, ctx);
                    self.expected_target_type = prev_expected;
                    res?
                };
                let value = match field_expected_ty {
                    Some(slot) => self.coerce_numeric_for_float_slot(value, slot),
                    None => value,
                };
                let optional_slot = registry_fields
                    .as_ref()
                    .and_then(|rf| rf.iter().find(|(f, _)| f == field_name))
                    .map(|(_, ty)| *ty)
                    .filter(|ty| self.is_optional_source_type(*ty));
                let mut value = match optional_slot {
                    Some(slot) => self.narrowed_value_for_slot(value, slot, ctx),
                    None => value,
                };
                if let Some(field_ty) = trusted_field_types.as_ref().and_then(|t| t.get(field_index)) {
                    value = self.narrowed_value_for_slot(value, *field_ty, ctx);
                    let slot = format!("field `{name}.{field_name}`");
                    self.reject_callable_for_enum_slot(*field_ty, &value, &slot)?;
                    self.reject_scalar_for_struct_slot(*field_ty, &value, &slot, Some(ctx))?;
                    self.reject_float_join_for_int_slot(*field_ty, &value, &slot, ctx)?;
                    self.reject_out_of_range_literal(*field_ty, &value, &slot)?;
                    self.reject_array_element_mismatch(*field_ty, &value, &slot)?;
                    self.reject_closure_early_return_mismatch(*field_ty, &value, &slot, ctx)?;
                }
                out.push(value);
            } else if let Some(binding) = &spread_binding {
                // Unlisted slot, spread present: copy field `field_index` out
                // of the once-evaluated base. Deliberately ABOVE the declared
                // `= default` arm — `..base` means "the rest comes from base".
                let field_ty = spread_field_types.get(field_index).copied().unwrap_or(TypeId::ANY);
                out.push(HirExpr {
                    kind: HirExprKind::FieldAccess {
                        receiver: Box::new(HirExpr {
                            kind: HirExprKind::Local(binding.local_idx),
                            ty: struct_ty,
                        }),
                        field_index,
                    },
                    ty: field_ty,
                });
            } else if let Some(default_expr) = declared_default {
                // ROOT FIX (JIT omitted-field-default, 2026-08-17): a declared
                // `= default` fills its own slot. Previously EVERY unwritten
                // slot got the `Nil` placeholder below, which MIR lowers to the
                // raw nil tag `3`; read back through an `i64` field that
                // surfaced as the literal `3`, so `D()` on
                // `class D: var n: i64 = 0; var m: i64 = 7` printed `n=3 m=3`
                // under the JIT against `n=0 m=7` in the interpreter.
                // A field with NO declared default still gets `Nil`, unchanged.
                let value = self.lower_field_default(bare_name, &default_expr, ctx)?;
                let field_ty = trusted_field_types.as_ref().and_then(|t| t.get(field_index)).copied();
                out.push(widen_int_default_for_float_field(field_ty, value));
            } else if let Some(default_expr) = global_defaults
                .as_ref()
                .and_then(|m| m.get(field_name.as_str()))
                .filter(|e| is_scope_free_default(e))
            {
                // Lowered in the CONSTRUCTING module's scope, so only defaults
                // that name nothing (literals, `nil`, empty `[]`/`{}`) are
                // borrowed: a `= Inner()` / `= SOME_CONST` default may not be
                // visible here and would fail codegen. Those keep the nil
                // placeholder (open gap, see the bug doc).
                out.push(self.lower_expr(default_expr, ctx)?);
            } else {
                out.push(HirExpr {
                    kind: HirExprKind::Nil,
                    ty: TypeId::NIL,
                });
            }
        }
        Ok((out, spread_binding))
    }

    /// Lower a dictionary literal to HIR: {key: value, ...}
    ///
    /// Creates a dictionary with key-value pairs. A HOMOGENEOUS literal gets a
    /// concrete `Dict { key, value }` type inferred from its entries, exactly
    /// as `lower_array` infers `Array { element }`; a heterogeneous, empty, or
    /// otherwise unresolvable literal stays `TypeId::ANY` (dictionaries are
    /// dynamically typed at runtime, and every dynamic-dict consumer keeps its
    /// current behaviour).
    ///
    /// Why the inference is load-bearing, not a nicety: `d[k]` lowers via
    /// `lower_index_expr`, which recovers the element type from
    /// `HirType::Dict { value, .. }` and only then pairs `rt_index_get` with the
    /// `UnboxInt` that turns the returned RuntimeValue back into a native int.
    /// With `ty: ANY` the receiver is not a Dict in the registry, the recovery
    /// yields ANY, NO `UnboxInt` is emitted, and the raw RuntimeValue leaks into
    /// an i64-typed VReg — `val d = {1: 10, 2: 20}; d[2]` printed
    /// `<value:0x14>` under the Cranelift JIT while the annotated
    /// `val d: {i64: i64} = ...` printed `20`, and the interpreter (which is
    /// tag-aware end to end) printed `20` for both. The same erasure left the
    /// method path dispatching on the unqualified name `get` instead of
    /// `Dict.get`, so `d.get(k)` diverged from the annotated form too.
    pub(super) fn lower_dict(&mut self, pairs: &[(Expr, Expr)], ctx: &mut FunctionContext) -> LowerResult<HirExpr> {
        let saved_target = self.expected_target_type.take();
        let value_slot = saved_target.and_then(|ty| match self.module.types.get(ty) {
            Some(HirType::Dict { value, .. }) if *value != TypeId::ANY && *value != TypeId::VOID => Some(*value),
            _ => None,
        });

        let result = (|| -> LowerResult<HirExpr> {
            let mut hir_pairs = Vec::new();
            for (key, value) in pairs {
                self.expected_target_type = None;
                let key_hir = self.lower_expr(key, ctx)?;
                self.expected_target_type = value_slot;
                let value_hir = self.lower_expr(value, ctx)?;
                let value_hir = match value_slot {
                    Some(slot) => {
                        let value_hir = if self.is_optional_source_type(slot) {
                            self.narrowed_value_for_slot(value_hir, slot, ctx)
                        } else {
                            value_hir
                        };
                        self.coerce_numeric_for_float_slot(value_hir, slot)
                    }
                    None => value_hir,
                };
                hir_pairs.push((key_hir, value_hir));
            }
            self.expected_target_type = None;

            let dict_ty = self.infer_dict_literal_type(&hir_pairs);

            Ok(HirExpr {
                kind: HirExprKind::Dict(hir_pairs),
                ty: dict_ty,
            })
        })();

        self.expected_target_type = saved_target;
        result
    }

    /// Infer `Dict { key, value }` for a homogeneous dict literal, or `ANY`.
    ///
    /// Deliberately conservative — it only commits to a concrete Dict type when
    /// the literal leaves no room for doubt:
    /// - non-empty (`{}` has nothing to infer from and stays ANY, as before),
    /// - every key shares one TypeId and every value shares one TypeId,
    /// - neither of those TypeIds is itself ANY/NIL (an erased entry type would
    ///   register a `Dict { .., value: ANY }` that reads back exactly like ANY
    ///   for unboxing purposes while still flipping method dispatch onto the
    ///   `Dict.*` qualified names — behaviour change with no correctness win),
    /// - no lambda-kind entry, whose `HirExpr::ty` is not the function type
    ///   (`lower_array` reconstructs it specially; a dict of closures has no
    ///   unboxing stake, so it simply stays ANY here).
    ///
    /// Any literal failing these falls through to `TypeId::ANY`, i.e. exactly
    /// the behaviour every dict had before this inference existed.
    fn infer_dict_literal_type(&mut self, hir_pairs: &[(HirExpr, HirExpr)]) -> TypeId {
        let Some((first_key, first_value)) = hir_pairs.first() else {
            return TypeId::ANY;
        };
        let key_ty = first_key.ty;
        let value_ty = first_value.ty;
        if matches!(key_ty, TypeId::ANY | TypeId::NIL) || matches!(value_ty, TypeId::ANY | TypeId::NIL) {
            return TypeId::ANY;
        }
        let uniform = hir_pairs.iter().all(|(k, v)| {
            k.ty == key_ty
                && v.ty == value_ty
                && !matches!(k.kind, HirExprKind::Lambda { .. })
                && !matches!(v.kind, HirExprKind::Lambda { .. })
        });
        if !uniform {
            return TypeId::ANY;
        }
        self.module.types.register(HirType::Dict {
            key: key_ty,
            value: value_ty,
        })
    }

    /// Lower a slice expression to HIR: receiver[start:end:step]
    ///
    /// Converts to a call to rt_slice(collection, start, end, step).
    /// Handles defaults:
    /// - start: 0 if None
    /// - end: collection.len() if None (uses a large value as sentinel)
    /// - step: 1 if None
    pub(super) fn lower_slice(
        &mut self,
        receiver: &Expr,
        start: Option<&Expr>,
        end: Option<&Expr>,
        step: Option<&Expr>,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        // Lower the receiver (the collection being sliced)
        let receiver_hir = self.lower_expr(receiver, ctx)?;
        let receiver_hir = self.guarded_sequence_read(receiver_hir, ctx);
        let receiver_ty = receiver_hir.ty;

        // Lower start (default: 0)
        let start_hir = if let Some(s) = start {
            self.lower_expr(s, ctx)?
        } else {
            HirExpr {
                kind: HirExprKind::Integer(0),
                ty: TypeId::I64,
            }
        };

        // Lower end (default: large sentinel value, runtime will clamp to len)
        // We use i64::MAX as a sentinel for "to the end"
        let end_hir = if let Some(e) = end {
            self.lower_expr(e, ctx)?
        } else {
            HirExpr {
                kind: HirExprKind::Integer(i64::MAX),
                ty: TypeId::I64,
            }
        };

        // Lower step (default: 1)
        let step_hir = if let Some(s) = step {
            self.lower_expr(s, ctx)?
        } else {
            HirExpr {
                kind: HirExprKind::Integer(1),
                ty: TypeId::I64,
            }
        };

        self.require_integer_index_operand(receiver_ty, start_hir.ty)?;
        self.require_integer_index_operand(receiver_ty, end_hir.ty)?;
        self.require_integer_index_operand(receiver_ty, step_hir.ty)?;

        let result_ty = self.slice_result_type(receiver_ty, &start_hir, &end_hir, &step_hir);

        // Generate a builtin call to rt_slice
        Ok(HirExpr {
            kind: HirExprKind::BuiltinCall {
                name: "rt_slice".to_string(),
                args: vec![receiver_hir, start_hir, end_hir, step_hir],
            },
            ty: result_ty,
        })
    }

    fn eval_const_slice_i64(expr: &HirExpr) -> Option<i64> {
        match &expr.kind {
            HirExprKind::Integer(n) => Some(*n),
            HirExprKind::Unary {
                op: UnaryOp::Neg,
                operand,
            } => Self::eval_const_slice_i64(operand).and_then(|n| n.checked_neg()),
            HirExprKind::Binary { op, left, right } => {
                let l = Self::eval_const_slice_i64(left)?;
                let r = Self::eval_const_slice_i64(right)?;
                match op {
                    BinOp::Add => l.checked_add(r),
                    BinOp::Sub => l.checked_sub(r),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn slice_result_type(&mut self, receiver_ty: TypeId, start: &HirExpr, end: &HirExpr, step: &HirExpr) -> TypeId {
        let elem_types: Vec<TypeId> = match self.module.types.get(receiver_ty) {
            Some(HirType::Tuple(elems)) if !elems.is_empty() => elems.clone(),
            Some(HirType::LabeledTuple(fields)) if !fields.is_empty() => {
                fields.iter().map(|(_, ty)| *ty).collect()
            }
            _ => return receiver_ty,
        };
        if let (Some(s), Some(e), Some(st)) = (
            Self::eval_const_slice_i64(start),
            Self::eval_const_slice_i64(end),
            Self::eval_const_slice_i64(step),
        ) {
            if st > 0 {
                let len = elem_types.len() as i64;
                let begin = if s < 0 { (len + s).max(0) } else { s.min(len) };
                let finish = if e < 0 { (len + e).max(0) } else { e.min(len) };
                let mut sliced = Vec::new();
                let mut idx = begin;
                while idx < finish {
                    sliced.push(elem_types[idx as usize]);
                    idx = match idx.checked_add(st) {
                        Some(next) => next,
                        None => break,
                    };
                }
                return self.module.types.register(HirType::Tuple(sliced));
            }
        }
        self.module.types.register(HirType::Tuple(Vec::new()))
    }
}

/// A declared field `= default` of an integer type stored into a float field
/// widens like any int -> float assignment. The raw int word used to be
/// stored as f64 bits: `val B = 2` into `y: f64` read 0 when built in one
/// module. (A float default of an integer field is rejected where it is
/// declared, `reject_unsound_field_defaults`.)
fn widen_int_default_for_float_field(field_ty: Option<TypeId>, value: HirExpr) -> HirExpr {
    match field_ty {
        Some(target @ (TypeId::F32 | TypeId::F64)) if is_integer_type(value.ty) => HirExpr {
            kind: HirExprKind::Cast {
                expr: Box::new(value),
                target,
            },
            ty: target,
        },
        _ => value,
    }
}

fn is_integer_type(ty: TypeId) -> bool {
    matches!(
        ty,
        TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
    )
}

/// A field `= default` that references no name, so it lowers identically in
/// any module: literals (incl. interpolation-free strings), `nil`, unary minus on a numeric literal, and EMPTY
/// array/dict literals (each construction still allocates a fresh container).
fn is_scope_free_default(expr: &Expr) -> bool {
    match expr {
        Expr::Integer(_)
        | Expr::Float(_)
        | Expr::TypedInteger(..)
        | Expr::TypedFloat(..)
        | Expr::String(_)
        | Expr::Bool(_)
        | Expr::Nil => true,
        Expr::FString { parts, .. } => parts.iter().all(|p| matches!(p, simple_parser::ast::FStringPart::Literal(_))),
        Expr::Unary { operand, .. } => matches!(
            operand.as_ref(),
            Expr::Integer(_) | Expr::Float(_) | Expr::TypedInteger(..) | Expr::TypedFloat(..)
        ),
        Expr::Array(items) => items.is_empty(),
        Expr::Dict(entries) => entries.is_empty(),
        _ => false,
    }
}
