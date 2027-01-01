//! Field access and index expression lowering
//!
//! This module contains expression lowering logic for field access
//! (struct fields, thread_group, SIMD swizzle, neighbor access) and indexing.

use simple_parser::Expr;

use crate::hir::lifetime::ReferenceOrigin;
use crate::hir::lower::context::FunctionContext;
use crate::hir::lower::error::{LowerError, LowerResult};
use crate::hir::lower::lowerer::Lowerer;
use crate::hir::types::*;

impl Lowerer {
    fn index_type_must_be_integer(&self, ty: TypeId) -> bool {
        if ty == TypeId::STRING {
            return true;
        }

        match self.module.types.get(ty) {
            Some(
                HirType::Array { .. }
                | HirType::Simd { .. }
                | HirType::Tuple(_)
                | HirType::LabeledTuple(_)
                | HirType::String,
            ) => true,
            Some(HirType::Pointer { inner, .. }) => self.index_type_must_be_integer(*inner),
            _ => false,
        }
    }

    fn is_integer_type(&self, ty: TypeId) -> bool {
        // Dynamic language: allow any type as index — runtime handles coercion.
        true
    }

    pub(super) fn require_integer_index_operand(&self, receiver_ty: TypeId, index_ty: TypeId) -> LowerResult<()> {
        if self.index_type_must_be_integer(receiver_ty) && !self.is_integer_type(index_ty) {
            return Err(LowerError::TypeMismatch {
                expected: TypeId::I64,
                found: index_ty,
            });
        }
        Ok(())
    }

    pub(super) fn try_lower_enum_variant_access(
        &mut self,
        recv_name: &str,
        field: &str,
    ) -> LowerResult<Option<HirExpr>> {
        let Some(type_id) = self.module.types.lookup(recv_name) else {
            return Ok(None);
        };
        let Some(HirType::Enum { name: _, variants, .. }) = self.module.types.get(type_id) else {
            return Ok(None);
        };
        let is_placeholder = variants.is_empty();
        for (variant_name, _variant_fields) in variants {
            if variant_name == field {
                return Ok(Some(HirExpr {
                    kind: HirExprKind::Global(format!("{}::{}", recv_name, field)),
                    ty: type_id,
                }));
            }
        }
        if is_placeholder {
            if let Some(ref defs) = self.global_enum_defs.clone() {
                if let Some(variant_summary) = defs.get(recv_name) {
                    if variant_summary.iter().any(|(vname, _)| vname == field) {
                        let variants = self.resolve_global_enum_variants(variant_summary);
                        let global_type_id = self.module.types.update_named(
                            recv_name.to_string(),
                            HirType::Enum {
                                name: recv_name.to_string(),
                                variants,
                                generic_params: vec![],
                                is_generic_template: false,
                                type_bindings: std::collections::HashMap::new(),
                            },
                        );
                        self.globals.insert(recv_name.to_string(), global_type_id);
                        return Ok(Some(HirExpr {
                            kind: HirExprKind::Global(format!("{}::{}", recv_name, field)),
                            ty: global_type_id,
                        }));
                    }
                }
            }
        }
        if self.lenient_types {
            return Ok(Some(HirExpr {
                kind: HirExprKind::Global(format!("{}::{}", recv_name, field)),
                ty: type_id,
            }));
        }
        Err(LowerError::Unsupported(format!(
            "enum '{}' has no variant named '{}'",
            recv_name, field
        )))
    }

    /// Lower a field access expression to HIR
    ///
    /// Handles:
    /// - thread_group.id and thread_group.size (GPU intrinsics)
    /// - SIMD neighbor access (.left_neighbor, .right_neighbor)
    /// - SIMD swizzle patterns (.xyzw, .rgba, etc.)
    /// - Regular struct field access
    pub(super) fn lower_field_access(
        &mut self,
        receiver: &Expr,
        field: &str,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let receiver_base = match receiver {
            Expr::GenericInst { expr, .. } => expr.as_ref(),
            other => other,
        };
        // Check for thread_group.id and thread_group.size before lowering receiver
        if let Expr::Identifier(recv_name) = receiver_base {
            if recv_name == "thread_group" {
                return self.lower_thread_group_field(field);
            }

            // Flattened (JIT) unit: `ns.CONST` through a whole-module import.
            // The receiver used to lower to an unrelated value and the dynamic
            // field read returned garbage with no diagnostic.
            // doc/08_tracking/bug/jit_module_namespace_member_access_unresolved_2026-11-13.md
            if ctx.lookup(recv_name).is_none() {
                if let Some((symbol, ty)) = self
                    .resolve_flatten_namespace_global(recv_name, field)
                    .and_then(|symbol| Some((symbol.clone(), self.globals.get(&symbol).copied()?)))
                {
                    return Ok(HirExpr {
                        kind: HirExprKind::Global(symbol),
                        ty,
                    });
                }
            }

            // Same-named flattened enum: name the declaration the current
            // owner sees (flatten_struct_owner.rs). `lookup` below is already
            // owner-scoped; the emitted `Enum::Variant` global must carry the
            // same owner-exact name, or MIR resolves the variant against the
            // other module's enum.
            let scoped_recv_name = self.module.types.scoped_name(recv_name).to_string();
            let recv_name = &scoped_recv_name;
            if let Some(enum_expr) = self.try_lower_enum_variant_access(recv_name, field)? {
                return Ok(enum_expr);
            }

            // Class 1 fallback: when the receiver identifier names an enum
            // that was not registered in the local type registry (e.g. the
            // enum reached this file via re-export but `register_global_enums`
            // skipped it or ran too early), check `global_enum_defs` directly
            // and synthesize the variant constructor / unit-variant access.
            if self.module.types.lookup(recv_name).is_none() {
                if let Some(ref defs) = self.global_enum_defs.clone() {
                    if let Some(variant_summary) = defs.get(recv_name) {
                        // The enum exists globally — register it now so
                        // subsequent accesses hit the fast path above.
                        let variants = self.resolve_global_enum_variants(variant_summary);
                        let type_id = self.module.types.register_named(
                            recv_name.to_string(),
                            HirType::Enum {
                                name: recv_name.to_string(),
                                variants: variants.clone(),
                                generic_params: vec![],
                                is_generic_template: false,
                                type_bindings: std::collections::HashMap::new(),
                            },
                        );
                        self.globals.insert(recv_name.to_string(), type_id);
                        // Now try to match the field as a variant name
                        for (vname, vpayload) in &variants {
                            if vname == field {
                                return Ok(HirExpr {
                                    kind: HirExprKind::Global(format!("{}::{}", recv_name, field)),
                                    ty: type_id,
                                });
                            }
                        }
                        // Variant not found in global defs — lenient fallback
                        if self.lenient_types {
                            return Ok(HirExpr {
                                kind: HirExprKind::Global(format!("{}::{}", recv_name, field)),
                                ty: type_id,
                            });
                        }
                    }
                }
            }

            if self.module.types.lookup(recv_name).is_some() {
                if let Some(expr) = self.try_lower_static_member_value_with_sugar(recv_name, field, ctx)? {
                    return Ok(expr);
                }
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
                        if let Some(enum_expr) = self.try_lower_enum_variant_access(&type_name, field)? {
                            return Ok(enum_expr);
                        }
                        if let Some(expr) = self.try_lower_static_member_value_with_sugar(&type_name, field, ctx)? {
                            return Ok(expr);
                        }
                    }
                }
            }
        }

        // `module.Enum.Variant`: the receiver is itself a path segment
        // (`module.Enum`) whose trailing field names an enum. The seed only
        // recognises enum-variant access when the *immediate* receiver
        // identifier names an enum (handled above); module-qualified paths
        // arrive here as nested field accesses whose leading module segment
        // lowers to ANY, so without this the whole chain degrades to a
        // field-access-on-ANY that "cannot infer field type" and stubs out the
        // enclosing function. Resolve it as a qualified enum-variant reference.
        if let Expr::FieldAccess { field: mid, .. } = receiver {
            if let Some(expr) = self.try_lower_qualified_enum_variant(mid, field) {
                return Ok(expr);
            }
        }

        let lowered_receiver = self.lower_expr(receiver, ctx)?;
        let lowered_receiver = Self::narrowed_payload_read(lowered_receiver, ctx);
        let lowered_receiver = if matches!(field, "len" | "length") {
            self.guarded_sequence_read(lowered_receiver, ctx)
        } else {
            lowered_receiver
        };
        let pre_proj_ty = lowered_receiver.ty;
        // The bootstrap parser may erase an annotated Result local to i64
        // before expression lowering.  Recover the payload type from the
        // binding annotation recorded by statement lowering before asking the
        // generic field resolver, which would otherwise diagnose `i64.ok`.
        if let Some(projected) = self.try_lower_annotated_result_projection(receiver, &lowered_receiver, field, ctx) {
            return Ok(projected);
        }
        // `.ok` / `.err` on a typed Result projects the Result itself. It must
        // run before the Ok-payload projection below, which would otherwise
        // look `.ok` up on the payload (`i64.ok` for `Result<i64, text>`).
        if let Some(projected) = self.try_lower_result_projection(&lowered_receiver, field) {
            return Ok(projected);
        }
        // Flow analysis may permit `.0` on Option<Tuple>/Result<Tuple>, but
        // the lowered receiver is still the enum container.  Project the
        // Some/Ok payload before deriving the positional element type and
        // emitting Index, matching force-unwrap and interpreter semantics.
        let payload_ty = self.result_like_payload_type(lowered_receiver.ty);
        let recv_hir = Box::new(if let Some(payload_ty) = payload_ty {
            HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_enum_payload".to_string(),
                    args: vec![lowered_receiver],
                },
                ty: payload_ty,
            }
        } else if let Some(inner) = self.optional_struct_inner_type(lowered_receiver.ty) {
            // `T?` with a struct/class payload, read after a nil check
            // (`val p = opt` ... `p.field`). The value is either the raw
            // payload or a boxed `Some` enum (literal `Some(x)`); a field read
            // straight off the boxed form read the enum object's slots, which
            // under the JIT segfaulted on `parent.session` in
            // Engine2D.create_shared_vulkan_offscreen. `rt_unwrap_or_self`
            // yields the payload of an Option enum and passes anything else
            // through, so the raw form is unchanged. The interpreter already
            // auto-unwraps here.
            HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_unwrap_or_self".to_string(),
                    args: vec![lowered_receiver],
                },
                ty: inner,
            }
        } else {
            lowered_receiver
        });
        if self.should_treat_unresolved_field_as_static_variant(receiver, &recv_hir, field) {
            if let Expr::Identifier(recv_name) = receiver {
                return Ok(HirExpr {
                    kind: HirExprKind::Global(format!("{}::{}", self.module.types.scoped_name(recv_name), field)),
                    ty: TypeId::ANY,
                });
            }
        }

        // Builtin length is a property alias for length(). Reuse the
        // lowered receiver so calls in the receiver execute exactly once.
        // Nominal structs retain their own length field.
        if field == "length"
            && matches!(
                self.module.types.get(recv_hir.ty),
                Some(HirType::String | HirType::Array { .. } | HirType::Dict { .. })
            )
        {
            self.reject_optional_len_method(pre_proj_ty, field)?;
            return self.lower_method_call_on_hir_receiver(*recv_hir, field, &[], &[], None, ctx);
        }

        // Erased record unit: `.value` on the scalar is the identity.
        if field == "value"
            && !self.record_unit_scalars.is_empty()
            && Self::is_scalar_type(self.module.types.get(recv_hir.ty))
        {
            return Ok(*recv_hir);
        }

        // Check for SIMD neighbor access
        if field == "left_neighbor" || field == "right_neighbor" {
            if let Some(result) = self.lower_neighbor_access(&recv_hir, field)? {
                return Ok(result);
            }
        }

        // Check for SIMD swizzle
        if let Some(result) = self.lower_simd_swizzle(&recv_hir, field)? {
            return Ok(result);
        }

        // An erased nested receiver still has syntax-level ownership evidence;
        // use it before the receiver-blind ANY fallback can choose a decoy.
        if recv_hir.ty == TypeId::ANY && self.is_ambiguous_global_field(field) {
            if let Some(receiver_struct) = self.try_resolve_receiver_struct_name_from_expr(receiver, ctx) {
                if let Some(field_index) = self.try_resolve_global_field_index_by_name(&receiver_struct, field) {
                    let field_ty = self
                        .try_resolve_global_field_type_by_name(&receiver_struct, field)
                        .or_else(|| self.try_resolve_field_type_by_name(&receiver_struct, field))
                        .unwrap_or(TypeId::ANY);
                    return Ok(HirExpr {
                        kind: HirExprKind::FieldAccess {
                            receiver: recv_hir,
                            field_index,
                        },
                        ty: field_ty,
                    });
                }
            }
        }

        // Try regular struct field access first
        match self.get_field_info(recv_hir.ty, field) {
            Ok((field_index, field_ty)) => {
                // Track field access lifetime if receiver is a local variable reference
                if let HirExprKind::Local(idx) = &recv_hir.kind {
                    if let Some(local) = ctx.get_local(*idx) {
                        // Get the base origin and create a field origin
                        if let Some(base_origin) = self.lifetime_context.get_variable_origin(&local.name).cloned() {
                            let field_origin = ReferenceOrigin::Field {
                                base: Box::new(base_origin),
                                field: field.to_string(),
                            };
                            // Register field access for tracking (using a synthetic name)
                            let field_name = format!("{}.{}", local.name, field);
                            self.lifetime_context.register_variable(&field_name, field_origin);
                        }
                    }
                }

                Ok(HirExpr {
                    kind: HirExprKind::FieldAccess {
                        receiver: recv_hir,
                        field_index,
                    },
                    ty: field_ty,
                })
            }
            Err(LowerError::CannotInferFieldType { struct_name, .. }) => {
                if let Some(projected) = self.try_lower_result_projection(&recv_hir, field) {
                    return Ok(projected);
                }
                let receiver_is_dynamic =
                    recv_hir.ty == TypeId::ANY || matches!(self.module.types.get(recv_hir.ty), Some(HirType::Any));
                let mut candidate_struct_names = Vec::new();
                if !Self::is_unspecific_field_struct_name(&struct_name) {
                    candidate_struct_names.push(struct_name.clone());
                }
                if let Some(inferred_struct_name) = self.try_resolve_receiver_struct_name_from_expr(receiver, ctx) {
                    if !candidate_struct_names.iter().any(|name| name == &inferred_struct_name) {
                        candidate_struct_names.push(inferred_struct_name);
                    }
                }
                let has_known_method = candidate_struct_names.iter().any(|name| {
                    self.has_known_method_for_struct_name(name, field) || Self::is_builtin_methodful_struct_name(name)
                });
                // Try to resolve field type via struct name lookup before falling back.
                // This preserves the real TypeId for self.field.method() chains — without
                // this, the field node gets ty=ANY which causes MIR to mangle the wrong
                // method name and emit a recursive self-call (phase4 STOP marker).
                for candidate_struct_name in &candidate_struct_names {
                    if let Some(field_ty) = self
                        .try_resolve_field_type_by_name(candidate_struct_name, field)
                        .or_else(|| self.try_resolve_global_field_type_by_name(candidate_struct_name, field))
                    {
                        // Fail closed: an unresolved index used to become 0, so a
                        // struct returned BY VALUE read EVERY field as field 0
                        // (silently wrong results, e.g. CompiledUnit.entry_point
                        // reading a pointer slice). Three resolution attempts, then
                        // a diagnostic naming the struct and field — never a guess.
                        let field_index = match self
                            .get_field_info(recv_hir.ty, field)
                            .ok()
                            .map(|(field_index, _)| field_index)
                            .or_else(|| self.try_resolve_global_field_index_by_name(candidate_struct_name, field))
                            .or_else(|| self.try_resolve_registry_field_index_by_name(candidate_struct_name, field))
                        {
                            Some(field_index) => field_index,
                            None => {
                                if std::env::var_os("SIMPLE_FIELD_INDEX_COUNT_ONLY").is_some() {
                                    eprintln!(
                                        "[field-index-unresolved] struct={} field={}",
                                        candidate_struct_name, field
                                    );
                                    0
                                } else {
                                    return Err(LowerError::CannotInferFieldType {
                                        struct_name: candidate_struct_name.clone(),
                                        field: field.to_string(),
                                        available_fields: self.registry_field_names_for_struct(candidate_struct_name),
                                    });
                                }
                            }
                        };
                        return Ok(HirExpr {
                            kind: HirExprKind::FieldAccess {
                                receiver: recv_hir,
                                field_index,
                            },
                            ty: field_ty,
                        });
                    }
                    if let Some(field_index) = self.try_resolve_global_field_index_by_name(candidate_struct_name, field)
                    {
                        if crate::hir::lower::trace_field_get_enabled() {
                            let fpath = self
                                .current_file
                                .as_ref()
                                .and_then(|p| p.file_name())
                                .and_then(|n| n.to_str())
                                .unwrap_or("unknown");
                            eprintln!("[FT2] CAND-BYNAME/{field} idx={field_index} in {fpath}");
                        }
                        return Ok(HirExpr {
                            kind: HirExprKind::FieldAccess {
                                receiver: recv_hir,
                                field_index,
                            },
                            ty: TypeId::ANY,
                        });
                    }
                }

                // Getter forwarding: `obj.name` with no field `name` reads
                // `obj.get_name()` then `obj.is_name()` — the same order as the
                // interpreter (interpreter/expr/calls.rs). The bare no-paren
                // `obj.name()` case is the has_known_method path below.
                for prefix in ["get_", "is_"].into_iter().filter(|_| !field.starts_with('_')) {
                    let getter = format!("{prefix}{field}");
                    if candidate_struct_names
                        .iter()
                        .any(|name| self.has_known_method_for_struct_name(name, &getter))
                    {
                        // Re-lower as a real `receiver.getter()` call so the
                        // method's declared return type is kept; a hand-built
                        // Dynamic call typed ANY rendered `t.celsius` as a
                        // garbage f64 and `t.hot` as nil in the JIT.
                        let call = Expr::MethodCall {
                            receiver: Box::new(receiver.clone()),
                            method: getter,
                            args: vec![],
                            generic_args: vec![],
                        };
                        return self.lower_expr(&call, ctx);
                    }
                }

                // Class 2 fallback: when the receiver's type is ANY (e.g.
                // from a call expression like `shell(...)` whose return type
                // wasn't propagated) and no candidate struct names could be
                // inferred, accept the field only if every local and imported
                // struct candidate agrees on its slot and type. This is the
                // same proof `get_field_info` uses in its ANY branch.
                if receiver_is_dynamic && candidate_struct_names.is_empty() {
                    if let Some((field_index, field_ty)) =
                        self.resolve_unambiguous_receiver_blind_field_info(field, false)
                    {
                        if crate::hir::lower::trace_field_get_enabled() {
                            let fpath = self
                                .current_file
                                .as_ref()
                                .and_then(|p| p.file_name())
                                .and_then(|n| n.to_str())
                                .unwrap_or("unknown");
                            eprintln!("[FT2] CLASS2-GLOBAL/{field} idx={field_index} in {fpath}");
                        }
                        return Ok(HirExpr {
                            kind: HirExprKind::FieldAccess {
                                receiver: recv_hir,
                                field_index,
                            },
                            ty: field_ty,
                        });
                    }
                }

                if !has_known_method && receiver_is_dynamic {
                    // The dynamic receiver has no nominal layout evidence.
                    // Only the combined local/imported agreement proof may
                    // produce a field load; every other candidate set fails
                    // through to the existing diagnostic or dynamic result
                    // projection paths.
                    if let Some((field_index, field_ty)) =
                        self.resolve_unambiguous_receiver_blind_field_info(field, false)
                    {
                        if crate::hir::lower::trace_field_get_enabled() {
                            let fpath = self
                                .current_file
                                .as_ref()
                                .and_then(|p| p.file_name())
                                .and_then(|n| n.to_str())
                                .unwrap_or("unknown");
                            eprintln!("[FT2] NKM-UNAMBIGUOUS/{field} idx={field_index} in {fpath}");
                        }
                        return Ok(HirExpr {
                            kind: HirExprKind::FieldAccess {
                                receiver: recv_hir,
                                field_index,
                            },
                            ty: field_ty,
                        });
                    }
                    if std::env::var("SIMPLE_DEBUG_FIELD_FAIL").is_ok() {
                        eprintln!(
                            "[FIELD-FAIL] field='{field}' struct='{struct_name}' candidates={candidate_struct_names:?} has_known_method={has_known_method} ambiguous={}",
                            self.is_ambiguous_global_field(field)
                        );
                        for (tid, t) in self.module.types.iter() {
                            if let HirType::Struct { name, fields, .. } = t {
                                if candidate_struct_names.iter().any(|c| c == name) {
                                    eprintln!("[FIELD-FAIL]   module.types[{tid:?}] struct {name} fields={fields:?}");
                                }
                            }
                        }
                        if let Some(defs) = self.global_struct_defs.as_ref() {
                            for c in &candidate_struct_names {
                                eprintln!("[FIELD-FAIL]   global_defs[{c}] = {:?}", defs.get(c.as_str()));
                            }
                        } else {
                            eprintln!("[FIELD-FAIL]   global_struct_defs=None");
                        }
                    }
                    if let Some(projected) = self.try_lower_dynamic_result_projection(&recv_hir, field) {
                        return Ok(projected);
                    }
                    if let Some(func_name) = &self.current_function_name {
                        return Err(LowerError::Unsupported(format!(
                            "cannot infer field type while lowering {func_name}: struct '{struct_name}' field '{field}'"
                        )));
                    }
                    return Err(LowerError::CannotInferFieldType {
                        struct_name,
                        field: field.to_string(),
                        available_fields: Vec::new(),
                    });
                }
                if !has_known_method {
                    // A statically known receiver cannot acquire a field merely
                    // because an unrelated struct uses the same spelling.  The
                    // dynamic fallbacks above are intentionally reserved for
                    // `Any`; nominal receivers fail closed with their own name.
                    return Err(LowerError::CannotInferFieldType {
                        struct_name,
                        field: field.to_string(),
                        available_fields: candidate_struct_names
                            .iter()
                            .flat_map(|name| self.registry_field_names_for_struct(name))
                            .collect(),
                    });
                }
                // Field not found - treat as no-paren method call
                // This handles cases like container.resolve where resolve is a method.
                // Route through `lower_method_call_on_hir_receiver` so method arity,
                // default-arg filling, builtin lowering, and declared return types
                // apply identically to `receiver.method()` (bug
                // jit_method_name_as_callback_gives_wrong_result_2026-12-25).
                self.reject_optional_len_method(pre_proj_ty, field)?;
                if self.module.types.get_type_name(recv_hir.ty).is_none() {
                    if let [owner] = candidate_struct_names.as_slice() {
                        let key = format!("{owner}.{field}");
                        let bare_owner = owner.split('<').next().unwrap_or(owner);
                        let bare_owner = bare_owner.rsplit('.').next().unwrap_or(bare_owner);
                        let bare_key = format!("{bare_owner}.{field}");
                        let params = self
                            .fn_param_defaults
                            .get(&key)
                            .or_else(|| self.global_method_param_defaults.as_ref().and_then(|defs| defs.get(&key)))
                            .or_else(|| self.fn_param_defaults.get(&bare_key))
                            .or_else(|| self.global_method_param_defaults.as_ref().and_then(|defs| defs.get(&bare_key)));
                        let names = self
                            .method_param_names
                            .get(&key)
                            .or_else(|| self.method_param_names.get(&bare_key));
                        if let Some(names) = names.filter(|n| !n.is_empty()) {
                            Self::check_positional_call_arity(
                                &key,
                                names,
                                params.map(Vec::as_slice),
                                0,
                                false,
                            )?;
                        }
                    }
                }
                self.lower_method_call_on_hir_receiver(*recv_hir, field, &[], &[], None, ctx)
            }
            Err(e) => Err(e),
        }
    }

    /// Resolve a qualified enum-variant reference `EnumName.Variant` where
    /// `enum_name` is the trailing path segment of the receiver (e.g. the
    /// `StopReason` in `protocol.StopReason.DataBreakpoint`). Returns the
    /// variant constructor / unit-variant `Global` only on an exact variant
    /// match — never a lenient guess — so it stays side-effect free for
    /// non-enum receivers and cannot hijack ordinary field accesses.
    fn try_lower_qualified_enum_variant(&mut self, enum_name: &str, field: &str) -> Option<HirExpr> {
        let scoped_enum_name = self.module.types.scoped_name(enum_name).to_string();
        let enum_name = scoped_enum_name.as_str();
        // Enum registered in the local type registry.
        if let Some(type_id) = self.module.types.lookup(enum_name) {
            if let Some(HirType::Enum { variants, .. }) = self.module.types.get(type_id) {
                if variants.iter().any(|(vname, _)| vname == field) {
                    return Some(HirExpr {
                        kind: HirExprKind::Global(format!("{}::{}", enum_name, field)),
                        ty: type_id,
                    });
                }
                // Named enum but `field` is not one of its variants — not our case.
                return None;
            }
        }
        // Enum reachable only via `global_enum_defs` (re-export / late registration).
        if let Some(ref defs) = self.global_enum_defs.clone() {
            if let Some(variant_summary) = defs.get(enum_name) {
                if variant_summary.iter().any(|(vname, _)| vname == field) {
                    let variants = self.resolve_global_enum_variants(variant_summary);
                    let type_id = self.module.types.register_named(
                        enum_name.to_string(),
                        HirType::Enum {
                            name: enum_name.to_string(),
                            variants,
                            generic_params: vec![],
                            is_generic_template: false,
                            type_bindings: std::collections::HashMap::new(),
                        },
                    );
                    self.globals.insert(enum_name.to_string(), type_id);
                    return Some(HirExpr {
                        kind: HirExprKind::Global(format!("{}::{}", enum_name, field)),
                        ty: type_id,
                    });
                }
            }
        }
        None
    }

    fn should_treat_unresolved_field_as_static_variant(
        &self,
        receiver: &Expr,
        recv_hir: &HirExpr,
        field: &str,
    ) -> bool {
        self.lenient_types
            && recv_hir.ty == TypeId::ANY
            && matches!(receiver, Expr::Identifier(_))
            && Self::looks_like_type_static_member(field)
    }

    fn looks_like_type_static_member(field: &str) -> bool {
        field.chars().next().map(|ch| ch.is_ascii_uppercase()).unwrap_or(false)
    }

    /// Resolve the TypeId of a named field on a named struct type.
    ///
    /// Used as a fallback in `lower_field_access` when `get_field_info` returns
    /// `CannotInferFieldType` because the receiver's TypeId is ANY (or otherwise
    /// unresolved) but we know the struct name from the error payload.  By looking
    /// up the struct in the type registry by name we can recover the field's real
    /// TypeId and avoid emitting `ty: TypeId::ANY` on the HIR FieldAccess node —
    /// which would cause MIR to mangle the wrong method name downstream.
    fn try_resolve_field_type_by_name(&self, struct_name: &str, field_name: &str) -> Option<TypeId> {
        // Walk the type registry looking for a Struct whose name matches.
        for (_, hir_ty) in self.module.types.iter() {
            if let HirType::Struct { name, fields, .. } = hir_ty {
                if name == struct_name {
                    for (fname, fty) in fields.iter() {
                        if fname == field_name {
                            return Some(*fty);
                        }
                    }
                    // Struct found but field not present — no point searching further.
                    return None;
                }
            }
        }
        None
    }

    /// Third field-index attempt: the HIR type registry (same table
    /// `try_resolve_field_type_by_name` reads). Declaration order there IS the
    /// field index, so a struct whose TYPE resolved by name can always resolve
    /// its INDEX by name too.
    fn try_resolve_registry_field_index_by_name(&self, struct_name: &str, field_name: &str) -> Option<usize> {
        for (_, hir_ty) in self.module.types.iter() {
            if let HirType::Struct { name, fields, .. } = hir_ty {
                if name == struct_name {
                    return fields
                        .iter()
                        .enumerate()
                        .find_map(|(idx, (fname, _))| (fname == field_name).then_some(idx));
                }
            }
        }
        None
    }

    fn registry_field_names_for_struct(&self, struct_name: &str) -> Vec<String> {
        for (_, hir_ty) in self.module.types.iter() {
            if let HirType::Struct { name, fields, .. } = hir_ty {
                if name == struct_name {
                    return fields.iter().map(|(fname, _)| fname.clone()).collect();
                }
            }
        }
        Vec::new()
    }

    fn try_resolve_global_field_type_by_name(&mut self, struct_name: &str, field_name: &str) -> Option<TypeId> {
        let has_nominal_owner = self.global_struct_key_for_name(struct_name).is_some();
        let field_type_name = {
            let fields = self.global_struct_fields_for_name(struct_name);
            if let Some(fields) = fields {
                fields
                    .iter()
                    .find_map(|(fname, ftype)| if fname == field_name { Some(ftype.clone()) } else { None })?
            } else if !has_nominal_owner {
                return self
                    .resolve_duplicate_global_field_variant(struct_name, field_name)
                    .map(|(_, field_ty)| field_ty);
            } else {
                return None;
            }
        };
        self.resolve_type(&field_type_name).ok()
    }

    fn try_resolve_global_field_index_by_name(&self, struct_name: &str, field_name: &str) -> Option<usize> {
        if let Some(fields) = self.global_struct_fields_for_name(struct_name) {
            return fields
                .iter()
                .enumerate()
                .find_map(|(idx, (fname, _))| (fname == field_name).then_some(idx));
        }
        if self.global_struct_key_for_name(struct_name).is_some() {
            return None;
        }
        self.duplicate_global_struct_defs
            .as_ref()
            .and_then(|variants| variants.get(struct_name))
            .and_then(|variants| {
                let mut matches = variants.iter().filter_map(|fields| {
                    fields
                        .iter()
                        .enumerate()
                        .find_map(|(idx, (fname, _))| (fname == field_name).then_some(idx))
                });
                let first = matches.next()?;
                matches.next().is_none().then_some(first)
            })
    }

    fn try_resolve_global_field_type_name_by_name(&self, struct_name: &str, field_name: &str) -> Option<String> {
        let field_type_spec = self
            .global_struct_fields_for_name(struct_name)
            .and_then(|fields| {
                fields
                    .iter()
                    .find_map(|(fname, ftype)| (fname == field_name).then_some(ftype.clone()))
            })
            .or_else(|| {
                self.global_struct_key_for_name(struct_name).is_none().then(|| ())?;
                self.duplicate_global_struct_defs
                    .as_ref()
                    .and_then(|variants| variants.get(struct_name))
                    .and_then(|variants| {
                        let mut matches = variants.iter().filter_map(|fields| {
                            fields
                                .iter()
                                .find_map(|(fname, ftype)| (fname == field_name).then_some(ftype.clone()))
                        });
                        let first = matches.next()?;
                        matches.next().is_none().then_some(first)
                    })
            })?;

        Self::named_struct_name_from_type(&field_type_spec).and_then(|candidate| {
            self.global_struct_key_for_name(&candidate)
                .is_some()
                .then_some(candidate.clone())
                .or_else(|| {
                    self.duplicate_global_struct_defs
                        .as_ref()
                        .is_some_and(|defs| defs.contains_key(&candidate))
                        .then_some(candidate)
                })
        })
    }

    /// Setter forwarding for `receiver.field = value`: when the receiver's
    /// struct has no field `field` but defines `set_<field>`, the assignment
    /// is the call `receiver.set_<field>(value)` (interpreter twin:
    /// interpreter/node_exec.rs `forward_field_setter`). Returns None when the
    /// target is a real field or no setter is known, leaving the normal
    /// store path (and its fail-closed field diagnostics) untouched.
    pub(crate) fn setter_forward_name(&mut self, receiver: &Expr, field: &str, ctx: &FunctionContext) -> Option<String> {
        if field.starts_with('_') {
            return None;
        }
        let struct_name = self.try_resolve_receiver_struct_name_from_expr(receiver, ctx)?;
        if self.try_resolve_field_type_by_name(&struct_name, field).is_some()
            || self.try_resolve_global_field_type_by_name(&struct_name, field).is_some()
        {
            return None;
        }
        let setter = format!("set_{field}");
        self.has_known_method_for_struct_name(&struct_name, &setter)
            .then_some(setter)
    }

    pub(crate) fn try_resolve_receiver_struct_name_from_expr(
        &mut self,
        receiver: &Expr,
        ctx: &FunctionContext,
    ) -> Option<String> {
        match receiver {
            Expr::Identifier(name) => {
                let local = ctx.lookup(name).and_then(|idx| ctx.locals.get(idx));
                let ty = match local {
                    Some(local) => local.ty,
                    None => self.flatten_aware_global_type(name)?,
                };
                if let Some(struct_name) = self.try_named_struct_name_for_type(ty) {
                    return Some(struct_name);
                }
                // The TypeId erased to ANY, but a PARAMETER still carries its
                // AUTHORED type name (`LocalVar::type_name_hint`, set from
                // `param.ty` in module_lowering/function.rs). Using it here is
                // what keeps a declared-type receiver off the receiver-blind
                // "most fields wins" fallback: `CompileContext.create(options:
                // CompileOptions)` was resolving `options.mcdc_owner_bytes`
                // through that fallback to MirLowering's index 26 (0xd0, past
                // the end of the object) instead of CompileOptions' 22 (0xb0).
                // Purely additive -- an unusable hint simply fails the caller's
                // subsequent field lookup and falls back to today's behaviour.
                if let Some(hint) = local.and_then(|local| local.type_name_hint.clone()) {
                    return Some(hint);
                }
                // Last resort: a local with no annotation still has the declared
                // return type NAME of the static call that initialized it,
                // recorded by `stmt_lowering.rs` when the TypeId erased to ANY.
                ctx.static_call_type_hints.get(name).cloned()
            }
            Expr::FieldAccess { receiver: base, field } => {
                let base_struct_name = self.try_resolve_receiver_struct_name_from_expr(base, ctx)?;
                if let Some(field_struct_name) =
                    self.try_resolve_global_field_type_name_by_name(&base_struct_name, field)
                {
                    return Some(field_struct_name);
                }
                let field_ty = self
                    .try_resolve_field_type_by_name(&base_struct_name, field)
                    .or_else(|| self.try_resolve_global_field_type_by_name(&base_struct_name, field))?;
                self.try_named_struct_name_for_type(field_ty)
            }
            _ => self
                .infer_type(receiver, ctx)
                .ok()
                .and_then(|ty| self.try_named_struct_name_for_type(ty)),
        }
    }

    fn try_named_struct_name_for_type(&self, ty: TypeId) -> Option<String> {
        let mut current = ty;
        loop {
            match self.module.types.get(current)? {
                HirType::Struct { name, .. } => return Some(name.clone()),
                HirType::Pointer { inner, .. } => current = *inner,
                _ => return None,
            }
        }
    }

    fn is_unspecific_field_struct_name(struct_name: &str) -> bool {
        matches!(struct_name, "ANY" | "Any" | "wildcard") || struct_name.starts_with("TypeId(")
    }

    /// Builtin receiver types that have NO user-declarable fields: every
    /// `recv.name` on one of them is a paren-less method call (`xs.len`,
    /// `s.trim`, `xs.first`), never a field read.
    ///
    /// Without this, a paren-less builtin method call reached the
    /// `cannot infer field type while lowering ...: struct 'Array' field 'len'`
    /// hard error, because `has_known_method_for_struct_name` only consults
    /// `method_return_types` (user-declared methods) and builtin methods are
    /// never registered there. The interpreter accepts these calls, so native
    /// lowering rejecting them was a native-only divergence — it broke the
    /// coverage wrappers for `no_paren_test.spl`, `exists_check_spec.spl`,
    /// `generics_spec.spl` and friends.
    fn is_builtin_methodful_struct_name(struct_name: &str) -> bool {
        matches!(
            struct_name,
            "Array" | "String" | "Text" | "Dict" | "Map" | "Set" | "List"
        )
    }

    fn named_struct_name_from_type(ty: &simple_parser::Type) -> Option<String> {
        match ty {
            simple_parser::Type::Simple(name) => Some(name.clone()),
            simple_parser::Type::Generic { name, .. } => Some(name.clone()),
            _ => None,
        }
    }

    fn has_known_method_for_struct_name(&self, struct_name: &str, method_name: &str) -> bool {
        self.method_return_types
            .contains_key(&format!("{}.{}", struct_name, method_name))
    }

    fn try_lower_result_projection(&self, recv_hir: &HirExpr, field: &str) -> Option<HirExpr> {
        let variant = match field {
            "ok" => "Ok",
            "err" => "Err",
            _ => return None,
        };
        let payload_ty = self.enum_variant_payload_type(recv_hir.ty, "Result", variant)?;
        Some(self.build_result_projection(recv_hir, variant, payload_ty))
    }

    fn try_lower_annotated_result_projection(
        &self,
        receiver: &Expr,
        recv_hir: &HirExpr,
        field: &str,
        ctx: &FunctionContext,
    ) -> Option<HirExpr> {
        let local_index = match receiver {
            Expr::Identifier(name) => ctx.lookup(name)?,
            _ => return None,
        };
        let (ok_ty, err_ty) = ctx.result_projection_types.get(&local_index)?;
        let (variant, payload_ty) = match field {
            "ok" => ("Ok", *ok_ty),
            "err" => ("Err", *err_ty),
            _ => return None,
        };
        Some(self.build_result_projection(recv_hir, variant, payload_ty))
    }

    /// Last-resort `.ok` / `.err` projection for a receiver whose type never
    /// got propagated (`TypeId::ANY`, e.g. the result of a call whose return
    /// type was erased). Only reachable AFTER every field-resolution attempt
    /// has failed, so it cannot hijack a real struct field named `ok`/`err`;
    /// the payload type is unknown, so it is ANY and dispatch stays dynamic.
    /// The discriminant check itself is a runtime call, identical to the
    /// typed path — this only removes a native-only hard error the
    /// interpreter never raised.
    fn try_lower_dynamic_result_projection(&self, recv_hir: &HirExpr, field: &str) -> Option<HirExpr> {
        if recv_hir.ty != TypeId::ANY {
            return None;
        }
        let variant = match field {
            "ok" => "Ok",
            "err" => "Err",
            _ => return None,
        };
        Some(self.build_result_projection(recv_hir, variant, TypeId::ANY))
    }

    fn build_result_projection(&self, recv_hir: &HirExpr, variant: &str, payload_ty: TypeId) -> HirExpr {
        // `.ok`/`.err` projection: the receiver's own owner, else the builtin
        // Result (#6953).
        let expected_disc = self.owner_variant_discriminant(recv_hir.ty, Some("Result"), variant, "hir result projection");
        let subject_for_check = recv_hir.clone();
        let subject_for_payload = recv_hir.clone();
        HirExpr {
            kind: HirExprKind::If {
                condition: Box::new(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_enum_check_variant".to_string(),
                        args: vec![
                            subject_for_check,
                            HirExpr {
                                kind: HirExprKind::Integer(0),
                                ty: TypeId::I64,
                            },
                            HirExpr {
                                kind: HirExprKind::Integer(expected_disc),
                                ty: TypeId::I64,
                            },
                        ],
                    },
                    ty: TypeId::BOOL,
                }),
                then_branch: Box::new(HirExpr {
                    kind: HirExprKind::BuiltinCall {
                        name: "rt_enum_payload".to_string(),
                        args: vec![subject_for_payload],
                    },
                    ty: payload_ty,
                }),
                else_branch: Some(Box::new(HirExpr {
                    kind: HirExprKind::Nil,
                    ty: TypeId::NIL,
                })),
            },
            ty: payload_ty,
        }
    }

    fn enum_variant_payload_type(&self, ty: TypeId, enum_name: &str, variant_name: &str) -> Option<TypeId> {
        match self.module.types.get(ty) {
            Some(HirType::Enum { name, variants, .. }) if name == enum_name => {
                variants.iter().find_map(|(name, payload)| {
                    if name == variant_name {
                        payload.as_ref().and_then(|fields| fields.first()).copied()
                    } else {
                        None
                    }
                })
            }
            Some(HirType::Pointer { inner, .. }) => self.enum_variant_payload_type(*inner, enum_name, variant_name),
            _ => None,
        }
    }


    /// Lower thread_group field access to GPU intrinsics
    ///
    /// - thread_group.id → GroupId intrinsic
    /// - thread_group.size → LocalSize intrinsic
    fn lower_thread_group_field(&self, field: &str) -> LowerResult<HirExpr> {
        match field {
            "id" => {
                // thread_group.id → GroupId intrinsic
                Ok(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::GroupId,
                        args: vec![],
                    },
                    ty: TypeId::I64,
                })
            }
            "size" => {
                // thread_group.size → LocalSize intrinsic
                Ok(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::LocalSize,
                        args: vec![],
                    },
                    ty: TypeId::I64,
                })
            }
            _ => Err(LowerError::Unsupported(format!(
                "unknown thread_group property: {}",
                field
            ))),
        }
    }

    /// Lower SIMD neighbor access (.left_neighbor, .right_neighbor)
    ///
    /// Returns Some(HirExpr) if the receiver is an array/SIMD type, None otherwise.
    fn lower_neighbor_access(&mut self, recv_hir: &HirExpr, field: &str) -> LowerResult<Option<HirExpr>> {
        if let Some(element_ty) = self.module.types.get_array_element(recv_hir.ty) {
            let direction = if field == "left_neighbor" {
                NeighborDirection::Left
            } else {
                NeighborDirection::Right
            };
            Ok(Some(HirExpr {
                kind: HirExprKind::NeighborAccess {
                    array: Box::new(recv_hir.clone()),
                    direction,
                },
                ty: element_ty,
            }))
        } else {
            Ok(None)
        }
    }

    /// Lower SIMD swizzle patterns (.xyzw, .rgba, etc.)
    ///
    /// Returns Some(HirExpr) if the receiver is a SIMD type and field is a valid swizzle, None otherwise.
    fn lower_simd_swizzle(&mut self, recv_hir: &HirExpr, field: &str) -> LowerResult<Option<HirExpr>> {
        if let Some(HirType::Simd { lanes, element }) = self.module.types.get(recv_hir.ty) {
            let lanes = *lanes;
            let element = *element;
            if let Some(indices) = self.parse_swizzle_pattern(field, lanes) {
                // Create indices array literal
                let indices_hir: Vec<HirExpr> = indices
                    .iter()
                    .map(|&i| HirExpr {
                        kind: HirExprKind::Integer(i as i64),
                        ty: TypeId::I64,
                    })
                    .collect();
                let indices_len = indices_hir.len() as u32;
                let indices_array_ty = self.module.types.register(HirType::Array {
                    element: TypeId::I64,
                    size: Some(indices_len as usize),
                });
                let indices_expr = HirExpr {
                    kind: HirExprKind::Array(indices_hir),
                    ty: indices_array_ty,
                };
                // Result type: same element type, but with number of lanes from swizzle length
                let result_ty = self.module.types.register(HirType::Simd {
                    lanes: indices_len,
                    element,
                });
                return Ok(Some(HirExpr {
                    kind: HirExprKind::GpuIntrinsic {
                        intrinsic: GpuIntrinsicKind::SimdShuffle,
                        args: vec![recv_hir.clone(), indices_expr],
                    },
                    ty: result_ty,
                }));
            }
        }
        Ok(None)
    }

    /// Lower a tuple index expression (`tup.0`, `tup.1`) to HIR
    ///
    /// Converts the numeric field access into an `Index` expression with an
    /// integer literal so that MIR lowering will emit `rt_tuple_get`.
    pub(super) fn lower_tuple_index(
        &mut self,
        receiver: &Expr,
        index: usize,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let lowered_receiver = self.lower_expr(receiver, ctx)?;
        self.reject_uninferred(&lowered_receiver, "a tuple index", ctx)?;
        // `.0`/`.1` on a `(A, B)?` local read after a nil check: the value may
        // be the boxed `Some` enum, so project the payload first (same as the
        // FieldAccess path); raw payloads pass through unchanged.
        let recv_hir = Box::new(if let Some(inner) = self.optional_struct_inner_type(lowered_receiver.ty) {
            HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_unwrap_or_self".to_string(),
                    args: vec![lowered_receiver],
                },
                ty: inner,
            }
        } else {
            lowered_receiver
        });
        // Per-INDEX element type. `get_index_element_type` has no index and
        // returned one type for every position (element 0's type / ANY),
        // which mis-typed every field of a HETEROGENEOUS tuple past index 0:
        // `("x", 7).1` was typed text, so MIR's type-directed unbox tail
        // applied a string cast to a tag-boxed int (read 56 = 7<<3, and
        // statements consuming it were silently dropped downstream), and
        // `(1.5, 2).1` was typed f64 (float-unboxed an int to a denormal).
        // Homogeneous tuples were only accidentally correct. See
        // doc/08_tracking/bug/native_mixed_tuple_field1_statement_drop_2026-07-29.md
        let tuple_elem_ty = |tid: TypeId| -> Option<TypeId> {
            match self.module.types.get(tid) {
                Some(HirType::Tuple(elems)) => Some(elems.get(index).copied().unwrap_or(TypeId::ANY)),
                Some(HirType::LabeledTuple(fields)) => Some(fields.get(index).map(|(_, t)| *t).unwrap_or(TypeId::ANY)),
                _ => None,
            }
        };
        let elem_ty = tuple_elem_ty(recv_hir.ty)
            .or_else(|| match self.module.types.get(recv_hir.ty) {
                Some(HirType::Pointer { inner, .. }) => tuple_elem_ty(*inner),
                _ => None,
            })
            .or_else(|| self.get_index_element_type(recv_hir.ty).ok())
            .unwrap_or(TypeId::ANY);

        let idx_hir = Box::new(HirExpr {
            kind: HirExprKind::Integer(index as i64),
            ty: TypeId::I64,
        });

        Ok(HirExpr {
            kind: HirExprKind::Index {
                receiver: recv_hir,
                index: idx_hir,
            },
            ty: elem_ty,
        })
    }

    /// Lower an index expression to HIR
    ///
    /// For SIMD types, uses SimdExtract intrinsic.
    /// For arrays/vectors, uses regular indexing.
    pub(super) fn lower_index(
        &mut self,
        receiver: &Expr,
        index: &Expr,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        // ROOT FIX (slice_dotdot_index_returns_nil_2026-07-28): `s[a..b]` parses
        // as Index{ index: Expr::Range }, NOT as Expr::Slice. Falling through to
        // the generic index path lowered the range via `rt_range`, which
        // *materializes an integer array* — so `s[a..b]` became
        // `rt_index_get(text, [a, a+1, ...])`, an unhandled receiver/index pair
        // that silently returned nil (`.len()` == -1, and interpolating it
        // swallowed the whole print line). Worse, open-ended `s[a..]` lowered
        // `end` to i64::MAX and tried to allocate a 9-quintillion-element array,
        // aborting the process (SIGABRT). The interpreter always handled this
        // correctly, so the bug was JIT/codegen-only and silently divergent.
        // A range in index position IS slicing (`[a:b]` is the same operation),
        // so delegate to the existing slice lowering.
        if let Expr::Range { start, end, bound } = index {
            let inclusive_end;
            let end_ref: Option<&Expr> = match end {
                Some(e) if matches!(bound, simple_parser::ast::RangeBound::Inclusive) => {
                    // `a..=b` slices through b, i.e. exclusive end is b + 1.
                    inclusive_end = Expr::Binary {
                        op: simple_parser::ast::BinOp::Add,
                        left: e.clone(),
                        right: Box::new(Expr::Integer(1)),
                    };
                    Some(&inclusive_end)
                }
                Some(e) => Some(e.as_ref()),
                None => None,
            };
            return self.lower_slice(receiver, start.as_deref(), end_ref, None, ctx);
        }

        let recv_hir = self.lower_expr(receiver, ctx)?;
        let recv_hir = Box::new(self.guarded_sequence_read(recv_hir, ctx));
        self.reject_uninferred(&recv_hir, "an index expression", ctx)?;
        let idx_hir = Box::new(self.lower_present_operand(index, ctx)?);
        // A float is never an index: the int -> float value join (see
        // `join_value_arms`) must not reach this integer slot silently.
        if self.index_type_must_be_integer(recv_hir.ty) {
            self.reject_float_for_int_slot(TypeId::I64, &idx_hir, "the index")?;
        }
        self.require_integer_index_operand(recv_hir.ty, idx_hir.ty)?;
        let elem_ty = self.get_index_element_type(recv_hir.ty).map_err(|err| match err {
            LowerError::CannotInferIndexType(detail) => {
                let func = self
                    .current_function_name
                    .clone()
                    .unwrap_or_else(|| "<module>".to_string());
                LowerError::CannotInferIndexType(format!(
                    "{detail} while lowering {func}: receiver={receiver:?}, index={index:?}"
                ))
            }
            other => other,
        })?;

        // Check if receiver is SIMD type - use SimdExtract intrinsic
        if let Some(HirType::Simd { .. }) = self.module.types.get(recv_hir.ty) {
            return Ok(HirExpr {
                kind: HirExprKind::GpuIntrinsic {
                    intrinsic: GpuIntrinsicKind::SimdExtract,
                    args: vec![*recv_hir, *idx_hir],
                },
                ty: elem_ty,
            });
        }

        // ROOT FIX (bug #62 companion): `Dict<K, V>` erases to TypeId::ANY in
        // resolve_type, so indexing a dict-typed FIELD lost the declared value
        // type V — `val scope = self.scopes[id]` (scopes: Dict<i64, Scope>)
        // came out as Any. Downstream, the receiver-type-blind global
        // field-name heuristic then guessed the wrong owner for
        // `scope.symbols` (both wrong field index AND wrong type), which
        // mis-qualified erased dict method calls onto same-named user methods
        // and segfaulted the stage4 binary. Recover V from the receiver's
        // DECLARED field type: when the receiver is `base.field` with a named
        // base struct, look up the field's AST type in the global struct defs
        // and, when it is Dict<K, V>, resolve V as the element type.
        let mut elem_ty = elem_ty;
        if elem_ty == TypeId::ANY {
            if let Expr::FieldAccess { field, .. } = receiver {
                if let HirExprKind::FieldAccess { receiver: base_hir, .. } = &recv_hir.kind {
                    let base_name = self.module.types.get_type_name(base_hir.ty).map(|s| s.to_string());
                    if let Some(base_name) = base_name {
                        let dict_value_ast = self.global_struct_defs.as_ref().and_then(|defs| {
                            defs.get(&base_name)?.iter().find(|(fname, _)| fname == field).and_then(
                                |(_, fty)| match fty {
                                    simple_parser::Type::Generic { name, args }
                                        if name == "Dict" && args.len() == 2 =>
                                    {
                                        Some(args[1].clone())
                                    }
                                    _ => None,
                                },
                            )
                        });
                        if let Some(value_ast) = dict_value_ast {
                            if let Ok(vty) = self.resolve_type(&value_ast) {
                                elem_ty = vty;
                            }
                        }
                    }
                }
            }
        }

        // Per-index element type for tuple receivers with a constant index
        // (`m[1]` over `(text, i64)`), mirroring lower_tuple_index's fix:
        // the index-blind element type is element 0's type, which mis-types
        // every heterogeneous element past index 0 and mis-directs MIR's
        // type-directed unbox. See
        // doc/08_tracking/bug/native_mixed_tuple_field1_statement_drop_2026-07-29.md
        let mut elem_ty = elem_ty;
        if let HirExprKind::Integer(n) = idx_hir.kind {
            if n >= 0 {
                let idx = n as usize;
                let per_index = match self.module.types.get(recv_hir.ty) {
                    Some(HirType::Tuple(elems)) => elems.get(idx).copied(),
                    Some(HirType::LabeledTuple(fields)) => fields.get(idx).map(|(_, t)| *t),
                    Some(HirType::Pointer { inner, .. }) => match self.module.types.get(*inner) {
                        Some(HirType::Tuple(elems)) => elems.get(idx).copied(),
                        Some(HirType::LabeledTuple(fields)) => fields.get(idx).map(|(_, t)| *t),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(t) = per_index {
                    elem_ty = t;
                }
            }
        }

        Ok(HirExpr {
            kind: HirExprKind::Index {
                receiver: recv_hir,
                index: idx_hir,
            },
            ty: elem_ty,
        })
    }
}
