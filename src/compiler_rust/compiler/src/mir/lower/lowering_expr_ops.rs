//! Operator expression lowering: Binary, Unary, Cast.

use super::lowering_core::{MirLowerResult, MirLowerer};
use crate::hir::{BinOp, HirExpr, HirExprKind, HirType, TypeId, UnaryOp};
use crate::mir::blocks::Terminator;
use crate::mir::effects::LocalKind;
use crate::mir::function::MirLocal;
use crate::mir::instructions::{MirInst, VReg};

impl<'a> MirLowerer<'a> {
    pub(super) fn lower_binary_expr(&mut self, op: BinOp, left: &HirExpr, right: &HirExpr) -> MirLowerResult<VReg> {
        // For compound boolean expressions (And, Or), lower via short-circuit CFG
        // and emit condition/decision probes when coverage is enabled (#674).
        if matches!(op, BinOp::And | BinOp::Or) {
            // Short-circuit evaluation. `AndSuspend`/`OrSuspend` (the `and~`/`or~`
            // await-forms) intentionally fall through to the eager path below —
            // only the plain short-circuit operators are handled here.
            //
            // Previously non-coverage fell into the generic eager path and coverage
            // bypassed short-circuiting completely (both operands evaluated
            // unconditionally), breaking bounds-guarded checks such as
            // `i < args.len() and args[i] == ...` under `SIMPLE_COVERAGE=1`.
            self.lower_short_circuit_logical(op, left, right)
        } else if matches!(op, BinOp::Eq | BinOp::Is | BinOp::NotEq)
            && ((matches!(right.kind, HirExprKind::Nil)
                && (self.is_tagged_optional_slot(left.ty) || left.ty == TypeId::ANY))
                || (matches!(left.kind, HirExprKind::Nil)
                    && (self.is_tagged_optional_slot(right.ty) || right.ty == TypeId::ANY)))
        {
            // OPTIONAL-VS-NIL COMPARISON. A tagged `T?` slot may hold either the
            // nil sentinel or a canonical `Option::None` (typed `Dict.get` builds
            // a real Option since 9d21958ee39). A word compare against the
            // sentinel only saw the former, so `d.get(k) == nil` and
            // `d.get(k) is nil` were false and `!= nil` true on a miss -- the
            // pure-Simple HIR SymbolTable then returned a garbage id for every
            // fresh struct name ("own struct has a stale declaration"). Use the
            // same presence predicate as `??` (Decision 53: `is nil` matches
            // `== nil` across every lane).
            let value_expr = if matches!(right.kind, HirExprKind::Nil) { left } else { right };
            let value_reg = self.lower_expr(value_expr)?;
            let predicate = if matches!(op, BinOp::Eq | BinOp::Is) { "rt_is_none" } else { "rt_is_some" };
            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::effects::CallTarget::from_name(predicate),
                    args: vec![value_reg],
                });
                dest
            })
        } else if matches!(op, BinOp::Eq | BinOp::Is | BinOp::NotEq)
            && ((matches!(right.kind, HirExprKind::Nil)
                && self.exists_check_value_struct_subject(left).is_some())
                || (matches!(left.kind, HirExprKind::Nil)
                    && self.exists_check_value_struct_subject(right).is_some()))
        {
            // EXISTENCE-CHECK-VS-NIL ON A VALUE STRUCT.
            // HIR lowers `x.?` in value position to
            //   LetIn(s, x, If(rt_is_present(s), rt_unwrap_or_self(s), Nil))
            // whose result type is the value struct `T` itself. Comparing that
            // directly with `None`/`nil` (`cmd.? == None`, `cmds[k].? == None`)
            // fell past the optional-vs-nil fast path above and entered
            // `lower_if_expr`'s `copy_mixed_shared_branch`, deep-copying `T` and
            // its nested structs only to compare the fresh pointer against `3`
            // (seed_struct_argument_copied_when_optional_field_read_2026-12-24).
            // `rt_is_present` already unwraps `Some` and rejects `nil`/`None`
            // without copying, so `x.? == None` / `is None` is `!rt_is_present(x)`
            // and `x.? != None` is `rt_is_present(x)`.
            let exists_expr = if matches!(right.kind, HirExprKind::Nil) { left } else { right };
            let subject_expr = self
                .exists_check_value_struct_subject(exists_expr)
                .expect("checked above");
            let subject_reg = self.lower_expr(subject_expr)?;
            let is_negated = matches!(op, BinOp::Eq | BinOp::Is);
            self.with_func(|func, current_block| {
                let present = func.new_vreg();
                let dest = is_negated.then(|| func.new_vreg());
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(present),
                    target: crate::mir::effects::CallTarget::from_name("rt_is_present"),
                    args: vec![subject_reg],
                });
                if let Some(dest) = dest {
                    block.instructions.push(MirInst::UnaryOp {
                        dest,
                        op: UnaryOp::Not,
                        operand: present,
                    });
                    dest
                } else {
                    present
                }
            })
        } else if matches!(op, BinOp::Eq | BinOp::Is | BinOp::NotEq)
            && ((matches!(right.kind, HirExprKind::Nil) && matches!(left.ty, TypeId::F32 | TypeId::F64))
                || (matches!(left.kind, HirExprKind::Nil) && matches!(right.ty, TypeId::F32 | TypeId::F64)))
        {
            // FLOAT-VS-NIL COMPARISON. `Nil` lowers to the integer nil word 3
            // (lowering_expr_literal.rs `lower_nil_expr`), and codegen's binary
            // arm coerces a mixed int/float pair to float — so `x == nil` on an
            // f64 became `fcmp x, 3.0`, and a legitimately stored 3.0 in a
            // `Dict<_, f64>` reported itself as nil while a genuine miss (which
            // decoded to 0.0) reported itself as present.
            //
            // The float representation of "absent" is the f64 whose BITS are the
            // nil word (see codegen/instr/mod.rs `MirInst::UnboxFloat`); compare
            // against exactly that constant instead of against the numeric 3.
            // Bug: doc/08_tracking/bug/native_dict_f64_get_nil_sentinel_collides_with_stored_3_2026-08-17.md
            let (value_expr, _) = if matches!(right.kind, HirExprKind::Nil) {
                (left, right)
            } else {
                (right, left)
            };
            let value_reg = self.lower_expr(value_expr)?;
            let sentinel_reg = self.lower_float_expr(f64::from_bits(3))?;
            let float_op = if op == BinOp::Is { BinOp::Eq } else { op };
            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::BinOp {
                    dest,
                    op: float_op,
                    left: value_reg,
                    right: sentinel_reg,
                });
                dest
            })
        } else if matches!(op, BinOp::Eq | BinOp::Is | BinOp::NotEq)
            && ((matches!(right.kind, HirExprKind::Nil) && self.is_unboxed_non_optional_scalar(left.ty))
                || (matches!(left.kind, HirExprKind::Nil) && self.is_unboxed_non_optional_scalar(right.ty)))
        {
            // RAW-SCALAR-VS-NIL COMPARISON. `Nil` lowers to the tagged nil word 3
            // (`lowering_expr_literal.rs`), so comparing an unboxed non-optional
            // scalar (`i64`, `bool`, `char`, etc.) against `nil` emitted `icmp == 3`
            // and evaluated `(3 == nil) == true` (for instance an atomic handle #3
            // read as nil). A non-optional scalar is never nil; evaluate the value
            // side for side effects, then return constant false (`==`) or true (`!=`).
            // Bug: doc/08_tracking/bug/seed_jit_raw_i64_eq_nil_compiles_as_eq_3_2026-12-19.md
            let value_expr = if matches!(right.kind, HirExprKind::Nil) { left } else { right };
            let _ = self.lower_expr(value_expr)?;
            self.lower_bool_expr(op == BinOp::NotEq)
        } else {
            // `is` against a qualified enum variant (e.g. `a is E.A` or `a is E::A`):
            // The RHS is either Global("E::A") (bare field access, no args) or
            // Call{Global("E::A"), []} (called with no args). In both cases the HIR
            // type is HirType::Enum. Plain pointer equality (icmp) always fails because
            // LHS and RHS are distinct heap allocations. Emit a typed pattern test
            // that checks both the enum runtime ID and the variant discriminant. We
            // check this BEFORE lowering the RHS
            // to avoid emitting the dead rt_enum_new constructor call.
            // `is` and `==` against a bare enum variant both reduce to a
            // discriminant test. `==` MUST use it too: for two same-typed enum
            // operands (neither ANY) the fall-through emits a native `icmp` that
            // compares the two enum HEAP POINTERS — a freshly built RHS variant
            // is a different allocation than the LHS, so `p == Policy.Suggested`
            // is ALWAYS false on the freestanding/dynload lane (E=0). Routing a
            // bare-variant `==` through the same typed pattern test fixes it.
            // Restricted to a bare
            // `Global` variant for `==`/`!=`: a payload-carrying constructor
            // (`Some(x)`) is a pure discriminant test only for `is` — `==` there
            // must also compare the payload, so that form stays on the general
            // path. See doc/08_tracking/bug/native_enum_eq_always_false_freestanding_2026-07-19.md.
            if matches!(op, BinOp::Is | BinOp::Eq) {
                let rhs_global_name: Option<&str> = match &right.kind {
                    HirExprKind::Global(name) => Some(name.as_str()),
                    HirExprKind::Call { func, .. } if op == BinOp::Is => {
                        if let HirExprKind::Global(name) = &func.kind {
                            Some(name.as_str())
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(gname) = rhs_global_name {
                    let enum_variant = gname.rsplit_once("::").or_else(|| gname.rsplit_once('.'));
                    let is_enum_rhs = enum_variant.is_some()
                        && self
                            .type_registry
                            .and_then(|tr| tr.get(right.ty))
                            .is_some_and(|ty| matches!(ty, HirType::Enum { .. }));
                    if let (true, Some((enum_name, variant_name))) = (is_enum_rhs, enum_variant) {
                        let discriminant = self.owned_variant_discriminant(enum_name, variant_name, right.ty);
                        let runtime_enum_name = self.canonical_enum_runtime_name(enum_name);
                        let left_reg = self.lower_expr(left)?;
                        return self.with_func(|func, current_block| {
                            let dest = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::PatternTest {
                                dest,
                                subject: left_reg,
                                pattern: crate::mir::MirPattern::Variant {
                                    enum_name: runtime_enum_name,
                                    variant_name: variant_name.to_string(),
                                    discriminant,
                                    payload: None,
                                },
                            });
                            dest
                        });
                    }
                }
            }

            // Non-coverage path or non-boolean operations
            let mut left_reg = self.lower_expr(left)?;
            let mut right_reg = self.lower_expr(right)?;

            if matches!(op, BinOp::Eq | BinOp::NotEq) {
                if let Some(result) = self.lower_struct_field_equality(op, left.ty, right.ty, left_reg, right_reg)? {
                    return Ok(result);
                }
            }

            // Mixed ANY/concrete arithmetic operand: an ANY-typed operand
            // (e.g. an element read off a `list`-typed parameter — its
            // element type is genuinely unresolvable at `lower_index_expr`'s
            // call site, so that site cannot emit UnboxInt/UnboxFloat itself)
            // still carries the raw tag-boxed RuntimeValue bit pattern
            // (`v << 3` for small ints). `compile_binop`'s native
            // `iadd`/`isub`/`imul`/`idiv` assume both operands are already
            // untagged, so `100 - data[3]` silently computed on the shifted
            // tagged bits instead of the decoded value (no diagnostic, wrong
            // result). Unbox the ANY side to match the concrete side before
            // the native op is emitted. The ANY+ANY case is handled above
            // (rt_any_add) and Eq/Is/NotEq above that; this covers the
            // remaining arithmetic ops with exactly one ANY operand.
            if matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Mod
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
                    | BinOp::ShiftLeft
                    | BinOp::ShiftRight
                    | BinOp::Lt
                    | BinOp::Gt
                    | BinOp::LtEq
                    | BinOp::GtEq
            ) {
                let left_is_any = left.ty == TypeId::ANY;
                let right_is_any = right.ty == TypeId::ANY;
                // ANY+ANY Add stays on the rt_any_add runtime-dispatch path
                // below (it must handle string concat too).
                let any_involved = (left_is_any || right_is_any) && !(op == BinOp::Add && left_is_any && right_is_any);
                if any_involved {
                    // ANY+ANY float-possible ops (Sub/Mul/Div/Mod and ordered
                    // comparisons) cannot pick UnboxInt vs UnboxFloat
                    // statically — a float-valued any operand hit UnboxInt on
                    // a float box and computed on raw bits
                    // (seed_mir_any_binop_result_unboxed_2026-08-15.md, TODO
                    // closed 2026-08-15). Dispatch to rt_any_* helpers that
                    // tag-check at runtime, mirroring rt_any_add. Comparisons
                    // return raw i64 0/1; arithmetic returns a tag-boxed
                    // ANY result. Bit/shift ops stay on the UnboxInt path
                    // below (float bit ops are not meaningful).
                    if left_is_any && right_is_any {
                        let helper = match op {
                            BinOp::Sub => Some("rt_any_sub"),
                            BinOp::Mul => Some("rt_any_mul"),
                            BinOp::Div => Some("rt_any_div"),
                            BinOp::Mod => Some("rt_any_mod"),
                            BinOp::Lt => Some("rt_any_lt"),
                            BinOp::Gt => Some("rt_any_gt"),
                            BinOp::LtEq => Some("rt_any_le"),
                            BinOp::GtEq => Some("rt_any_ge"),
                            _ => None,
                        };
                        if let Some(helper) = helper {
                            return self.emit_any_helper_releasing(helper, left, right, left_reg, right_reg, None);
                        }
                    }
                    // Exactly one `ANY` side in a float-capable op: the any
                    // operand may be an int OR a float at run time, so no
                    // static decode is right for it. Decoding by the concrete
                    // side's type read a tagged int as a float (`v + 0.5` with
                    // `v = 2` answered 0.5) and a tagged float as an int. Box
                    // the concrete numeric side and dispatch on the tags, as
                    // ANY+ANY does.
                    if left_is_any != right_is_any
                        && !Self::is_raw_literal_typed_any(left)
                        && !Self::is_raw_literal_typed_any(right)
                    {
                        let concrete = if left_is_any { right } else { left };
                        let numeric = matches!(
                            concrete.ty,
                            TypeId::I8
                                | TypeId::I16
                                | TypeId::I32
                                | TypeId::I64
                                | TypeId::U8
                                | TypeId::U16
                                | TypeId::U32
                                | TypeId::F32
                                | TypeId::F64
                        );
                        let helper = match op {
                            BinOp::Add => Some("rt_any_add"),
                            BinOp::Sub => Some("rt_any_sub"),
                            BinOp::Mul => Some("rt_any_mul"),
                            BinOp::Div => Some("rt_any_div"),
                            BinOp::Mod => Some("rt_any_mod"),
                            BinOp::Lt => Some("rt_any_lt"),
                            BinOp::Gt => Some("rt_any_gt"),
                            BinOp::LtEq => Some("rt_any_le"),
                            BinOp::GtEq => Some("rt_any_ge"),
                            _ => None,
                        };
                        if let (true, Some(helper)) = (numeric, helper) {
                            let boxed = if left_is_any {
                                right_reg = self.box_arg_for_any_param(right_reg, right)?;
                                right_reg
                            } else {
                                left_reg = self.box_arg_for_any_param(left_reg, left)?;
                                left_reg
                            };
                            // Todo 1124: a float side was boxed (`BoxFloat`)
                            // solely for this helper: free it right after.
                            let boxed = matches!(concrete.ty, TypeId::F32 | TypeId::F64).then_some(boxed);
                            return self.emit_any_helper_releasing(helper, left, right, left_reg, right_reg, boxed);
                        }
                    }
                    // Float-ness comes from a concrete side when there is one;
                    // ANY+ANY reaching here is bit/shift only (integer lane).
                    let concrete_ty = if !left_is_any {
                        Some(left.ty)
                    } else if !right_is_any {
                        Some(right.ty)
                    } else {
                        None
                    };
                    let is_float_concrete = matches!(concrete_ty, Some(TypeId::F32 | TypeId::F64));
                    let is_int_concrete = concrete_ty.map_or(true, |t| {
                        matches!(
                            t,
                            TypeId::I8
                                | TypeId::I16
                                | TypeId::I32
                                | TypeId::I64
                                | TypeId::U8
                                | TypeId::U16
                                | TypeId::U32
                                | TypeId::U64
                        )
                    });
                    if is_int_concrete || is_float_concrete {
                        let mut unbox = |lowerer: &mut Self, any_reg: VReg| {
                            lowerer.with_func(|func, current_block| {
                                let dest = func.new_vreg();
                                let block = func.block_mut(current_block).unwrap();
                                if is_float_concrete {
                                    block.instructions.push(MirInst::UnboxFloat { dest, value: any_reg });
                                } else {
                                    block.instructions.push(MirInst::UnboxInt { dest, value: any_reg });
                                }
                                dest
                            })
                        };
                        if left_is_any {
                            left_reg = unbox(self, left_reg)?;
                        }
                        if right_is_any {
                            right_reg = unbox(self, right_reg)?;
                        }
                        // Comparisons yield a raw bool (i64 0/1) like every
                        // other comparison; arithmetic/bit ops on an ANY
                        // operand have an ANY-typed RESULT, so the raw native
                        // result must be re-boxed — a consumer of an ANY value
                        // always decodes the tag-boxed representation. Leaving
                        // it raw made `(d >> 24) & 0xFF` on an any element
                        // decode as garbage (seed_mir_any_binop_result_unboxed
                        // _2026-08-15.md).
                        let is_compare = matches!(op, BinOp::Lt | BinOp::Gt | BinOp::LtEq | BinOp::GtEq);
                        let raw = self.with_func(|func, current_block| {
                            let dest = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            block.instructions.push(MirInst::BinOp {
                                dest,
                                op,
                                left: left_reg,
                                right: right_reg,
                            });
                            dest
                        })?;
                        if is_compare {
                            return Ok(raw);
                        }
                        return self.with_func(|func, current_block| {
                            let dest = func.new_vreg();
                            let block = func.block_mut(current_block).unwrap();
                            if is_float_concrete {
                                block.instructions.push(MirInst::BoxFloat { dest, value: raw });
                            } else {
                                block.instructions.push(MirInst::BoxInt { dest, value: raw });
                            }
                            dest
                        });
                    }
                }
            }

            // Equality involving ANY needs runtime dispatch because native/source
            // paths can carry mixed boxed/raw RuntimeValue-like representations
            // across extern boundaries (for example channel receive).
            if matches!(op, BinOp::Eq | BinOp::Is | BinOp::NotEq) && (left.ty == TypeId::ANY || right.ty == TypeId::ANY)
            {
                let boxed_left = if left.ty == TypeId::ANY && right.ty != TypeId::ANY {
                    left_reg
                } else {
                    self.box_arg_for_any_param(left_reg, left)?
                };
                let boxed_right = if right.ty == TypeId::ANY && left.ty != TypeId::ANY {
                    right_reg
                } else {
                    self.box_arg_for_any_param(right_reg, right)?
                };
                let target = match op {
                    BinOp::Eq | BinOp::Is => "rt_native_eq",
                    BinOp::NotEq => "rt_native_neq",
                    _ => unreachable!(),
                };
                return self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: crate::mir::CallTarget::from_name(target),
                        args: vec![boxed_left, boxed_right],
                    });
                    dest
                });
            }

            // Statically typed text can arrive either as a tagged runtime
            // string (for example, a literal) or as a raw C string from an
            // extern such as stdin_read_line. Compare through the runtime's
            // representation-aware helper only when both operands are known
            // text. Keep identity (`is`), ANY dispatch, and all other types on
            // their existing paths.
            if matches!(op, BinOp::Eq | BinOp::NotEq)
                && matches!(left.ty, TypeId::STRING | TypeId::CHAR)
                && matches!(right.ty, TypeId::STRING | TypeId::CHAR)
            {
                // Todo 1125: an operand only this comparison holds (a fresh
                // string or fresh-text call result) dies here; the result is
                // a bool, so nothing can alias it. JIT release lane only.
                let fresh_operands: Vec<VReg> = if self.block_array_release {
                    [(left, left_reg), (right, right_reg)]
                        .into_iter()
                        .filter_map(|(e, r)| self.is_owned_fresh_text(e, r).then_some(r))
                        .collect()
                } else {
                    Vec::new()
                };
                return self.with_func(|func, current_block| {
                    let equal = func.new_vreg();
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                        dest: Some(equal),
                        target: crate::mir::CallTarget::from_name("rt_text_eq_any"),
                        args: vec![left_reg, right_reg],
                    });
                    for reg in fresh_operands {
                        func.block_mut(current_block).unwrap().instructions.push(MirInst::Drop {
                            value: reg,
                            ty: TypeId::STRING,
                        });
                    }
                    if op == BinOp::Eq {
                        return equal;
                    }
                    let one = func.new_vreg();
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::ConstInt { dest: one, value: 1 });
                    let dest = func.new_vreg();
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::BinOp {
                        dest,
                        op: BinOp::BitXor,
                        left: equal,
                        right: one,
                    });
                    dest
                });
            }

            // When both operands are ANY-typed (untyped fn params), dispatch
            // to rt_any_add which does a runtime tag check: string operands
            // go through rt_string_concat, integers use arithmetic addition.
            // This matches the interpreter's BinOp::Add runtime dispatch on Value.
            if op == BinOp::Add && left.ty == TypeId::ANY && right.ty == TypeId::ANY {
                return self.emit_any_helper_releasing("rt_any_add", left, right, left_reg, right_reg, None);
            }

            // `text * int` / `int * text` is repetition (interpreter BinOp::Mul).
            // It used to fall through to a native `imul` on the string pointer,
            // so `"x" * 4000` was not a string at all (len -1, and it blanked any
            // interpolation it appeared in) under the JIT.
            let is_raw_int = |t: TypeId| {
                matches!(
                    t,
                    TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
                )
            };
            let repeat_operands = if op == BinOp::Mul && left.ty == TypeId::STRING && is_raw_int(right.ty) {
                Some((left_reg, right_reg, right.ty))
            } else if op == BinOp::Mul && is_raw_int(left.ty) && right.ty == TypeId::STRING {
                Some((right_reg, left_reg, left.ty))
            } else {
                None
            };
            if let Some((text_reg, count_reg, count_ty)) = repeat_operands {
                return self.with_func(|func, current_block| {
                    let count = if count_ty == TypeId::I64 {
                        count_reg
                    } else {
                        let widened = func.new_vreg();
                        func.block_mut(current_block).unwrap().instructions.push(MirInst::Cast {
                            dest: widened,
                            source: count_reg,
                            from_ty: count_ty,
                            to_ty: TypeId::I64,
                        });
                        widened
                    };
                    let dest = func.new_vreg();
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: crate::mir::CallTarget::from_name("rt_string_repeat"),
                        args: vec![text_reg, count],
                    });
                    dest
                });
            }

            // Only use string concat when at least one operand is known STRING.
            // ANY-typed operands (untyped fn params) do not reach here for Add —
            // they are handled above. Sub/Mul always emit BinOp.
            let is_string_add = op == BinOp::Add
                && (matches!(left.ty, TypeId::STRING | TypeId::CHAR)
                    || matches!(right.ty, TypeId::STRING | TypeId::CHAR));
            let left_is_array = self
                .type_registry
                .and_then(|tr| tr.get(left.ty))
                .is_some_and(|ty| matches!(ty, HirType::Array { .. }));
            let right_is_array = self
                .type_registry
                .and_then(|tr| tr.get(right.ty))
                .is_some_and(|ty| matches!(ty, HirType::Array { .. }));
            let is_array_add = op == BinOp::Add && left_is_array && right_is_array;
            let is_mixed_any_array_add = op == BinOp::Add
                && ((left_is_array && right.ty == TypeId::ANY) || (left.ty == TypeId::ANY && right_is_array));
            if is_string_add {
                // Convert non-string side to string. Native scalars must be
                // boxed first (BoxInt/BoxFloat/rt_value_bool) — passing a raw
                // i64/f64 to rt_to_string prints "<value:0xN>" (#66).
                let left_needs_conv = left.ty != TypeId::STRING && left.ty != TypeId::ANY;
                let left_fresh = left_needs_conv || self.is_owned_fresh_text(left, left_reg);
                let left_str = if left_needs_conv {
                    self.emit_to_string(left_reg, left.ty)?
                } else {
                    left_reg
                };
                let right_needs_conv = right.ty != TypeId::STRING && right.ty != TypeId::ANY;
                let right_fresh = right_needs_conv || self.is_owned_fresh_text(right, right_reg);
                let right_str = if right_needs_conv {
                    self.emit_to_string(right_reg, right.ty)?
                } else {
                    right_reg
                };
                self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: crate::mir::CallTarget::from_name("rt_string_concat"),
                        args: vec![left_str, right_str],
                    });
                    if left_fresh {
                        block.instructions.push(MirInst::Drop {
                            value: left_str,
                            ty: TypeId::STRING,
                        });
                    }
                    if right_fresh {
                        block.instructions.push(MirInst::Drop {
                            value: right_str,
                            ty: TypeId::STRING,
                        });
                    }
                    dest
                })
            } else if is_array_add {
                let left_elem = self.type_registry.and_then(|tr| tr.get_array_element(left.ty));
                let right_elem = self.type_registry.and_then(|tr| tr.get_array_element(right.ty));
                if let Some(elem_ty) = left_elem.filter(|&et| Self::is_narrow_int_array_element(et) && right_elem != Some(et)) {
                    if !self.array_push_returns_header {
                        let dest = if elem_ty == TypeId::U8 {
                            self.with_func(|func, current_block| {
                                let cap = func.new_vreg();
                                let dest = func.new_vreg();
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::ConstInt { dest: cap, value: 4 });
                                block.instructions.push(MirInst::Call {
                                    dest: Some(dest),
                                    target: crate::mir::CallTarget::from_name("rt_byte_array_new"),
                                    args: vec![cap],
                                });
                                dest
                            })?
                        } else {
                            self.with_func(|func, current_block| {
                                let cap = func.new_vreg();
                                let dest = func.new_vreg();
                                let block = func.block_mut(current_block).unwrap();
                                block.instructions.push(MirInst::ConstInt { dest: cap, value: 4 });
                                block.instructions.push(MirInst::Call {
                                    dest: Some(dest),
                                    target: crate::mir::CallTarget::from_name("rt_array_new"),
                                    args: vec![cap],
                                });
                                dest
                            })?
                        };
                        self.emit_narrow_int_array_extend(dest, left_reg, elem_ty)?;
                        self.emit_narrow_int_array_extend(dest, right_reg, elem_ty)?;
                        return Ok(dest);
                    }
                }
                self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::Call {
                        dest: Some(dest),
                        target: crate::mir::CallTarget::from_name("rt_array_concat"),
                        args: vec![left_reg, right_reg],
                    });
                    dest
                })
            } else if is_mixed_any_array_add {
                self.emit_any_helper_releasing("rt_any_add", left, right, left_reg, right_reg, None)
            } else {
                self.with_func(|func, current_block| {
                    let dest = func.new_vreg();
                    let block = func.block_mut(current_block).unwrap();
                    block.instructions.push(MirInst::BinOp {
                        dest,
                        op,
                        left: left_reg,
                        right: right_reg,
                    });
                    dest
                })
            }
        }
    }

    /// Lower `left and right` / `left or right` with true short-circuit control
    /// flow: `right` is only evaluated when its value can affect the result.
    /// Mirrors the interpreter's `BinOp::And`/`BinOp::Or` handling
    /// (interpreter/expr/ops.rs) and the block/temp-local merge pattern used
    /// for `HirStmt::If` (lowering_stmt.rs).
    fn lower_short_circuit_logical(&mut self, op: BinOp, left: &HirExpr, right: &HirExpr) -> MirLowerResult<VReg> {
        let coverage_info = if self.coverage_enabled {
            let decision_id = self.next_decision_id();
            let (line, column) = self.current_decision_span.unwrap_or((0, 0));
            Some((decision_id, line, column))
        } else {
            None
        };

        let left_reg = self.lower_condition_expr(left)?;
        if let Some((decision_id, line, column)) = coverage_info {
            self.emit_condition_probe(decision_id, left_reg, line, column)?;
        }

        // Temp local to carry the boolean result across the two branches into
        // the merge block (VRegs don't survive block boundaries without a
        // phi/local, same constraint the If-statement lowering works around).
        // Uses TypeId::I64 (not BOOL) to match the proven HirStmt::If merge
        // local exactly: booleans flow as i64 0/1 everywhere else in this
        // codegen (every comparison widens via `ensure_i64` immediately after
        // the icmp), and a BOOL-typed local risks codegen declaring it at i8
        // width while ConstBool/comparisons feed it i64-shaped values.
        let temp_local_index = self.with_func(|func, _| {
            let index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("__logical_{}", index),
                ty: TypeId::I64,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            index
        })?;

        let (eval_rhs_block, short_block, merge_block) = self.with_func(|func, current_block| {
            let eval_rhs_block = func.new_block();
            let short_block = func.new_block();
            let merge_block = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.terminator = if op == BinOp::And {
                // left is truthy -> must evaluate right; left is falsy -> short-circuit false
                Terminator::Branch {
                    cond: left_reg,
                    then_block: eval_rhs_block,
                    else_block: short_block,
                }
            } else {
                // Or: left is truthy -> short-circuit true; left is falsy -> must evaluate right
                Terminator::Branch {
                    cond: left_reg,
                    then_block: short_block,
                    else_block: eval_rhs_block,
                }
            };
            (eval_rhs_block, short_block, merge_block)
        })?;

        // short_block: result is fully determined by `left` alone.
        self.set_current_block(short_block)?;
        let short_value = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::ConstInt {
                dest,
                value: if op == BinOp::Or { 1 } else { 0 },
            });
            dest
        })?;
        self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: temp_local_index,
            });
            block.instructions.push(MirInst::Store {
                addr,
                value: short_value,
                ty: TypeId::I64,
            });
        })?;
        self.finalize_block_jump(merge_block)?;

        // eval_rhs_block: result is `right`'s truthiness (right is only ever
        // lowered here, never on the short-circuit path).
        self.set_current_block(eval_rhs_block)?;
        let right_reg = self.lower_condition_expr(right)?;
        if let Some((decision_id, line, column)) = coverage_info {
            self.emit_condition_probe(decision_id, right_reg, line, column)?;
        }
        self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: temp_local_index,
            });
            block.instructions.push(MirInst::Store {
                addr,
                value: right_reg,
                ty: TypeId::I64,
            });
        })?;
        self.finalize_block_jump(merge_block)?;

        // merge_block: load the merged result.
        self.set_current_block(merge_block)?;
        let result = self.with_func(|func, current_block| {
            let addr = func.new_vreg();
            let value = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: addr,
                local_index: temp_local_index,
            });
            block.instructions.push(MirInst::Load {
                dest: value,
                addr,
                ty: TypeId::I64,
            });
            value
        })?;
        if let Some((_, line, column)) = coverage_info {
            self.emit_decision_probe(result, line, column)?;
        }
        Ok(result)
    }

    pub(super) fn lower_unary_expr(&mut self, op: UnaryOp, operand: &HirExpr) -> MirLowerResult<VReg> {
        let operand_reg = if op == UnaryOp::Not {
            self.lower_condition_expr(operand)?
        } else {
            self.lower_expr(operand)?
        };

        // `-v` on a tagged `ANY` word: a raw negate is right for a tagged int
        // only by coincidence and wrong for a float box (`-anyf(2.5)` printed
        // `<value:0x...>`). Lower it as the run-time dispatched `0 - v`.
        if op == UnaryOp::Neg && operand.ty == TypeId::ANY && !Self::is_raw_literal_typed_any(operand) {
            return self.with_func(|func, current_block| {
                let zero = func.new_vreg();
                let boxed_zero = func.new_vreg();
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
                block.instructions.push(MirInst::BoxInt {
                    dest: boxed_zero,
                    value: zero,
                });
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::CallTarget::from_name("rt_any_sub"),
                    args: vec![boxed_zero, operand_reg],
                });
                dest
            });
        }

        self.with_func(|func, current_block| {
            let block = func.block_mut(current_block).unwrap();
            let typed_operand = if op == UnaryOp::BitNot
                && matches!(
                    operand.ty,
                    TypeId::U8
                        | TypeId::U16
                        | TypeId::U32
                        | TypeId::U64
                        | TypeId::I8
                        | TypeId::I16
                        | TypeId::I32
                )
            {
                let typed = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Cast {
                    dest: typed,
                    source: operand_reg,
                    from_ty: operand.ty,
                    to_ty: operand.ty,
                });
                typed
            } else {
                operand_reg
            };
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::UnaryOp {
                dest,
                op,
                operand: typed_operand,
            });
            dest
        })
    }

    pub(super) fn lower_cast_expr(&mut self, inner: &HirExpr, target: TypeId) -> MirLowerResult<VReg> {
        let source_reg = self.lower_expr(inner)?;

        // str(x)/text(x) on a native scalar: MirInst::Cast is a plain value
        // copy in codegen, so a raw int/float would masquerade as a STRING
        // pointer — rt_string_concat then sees len=-1 and returns NIL,
        // dropping the whole concat to empty (#66). Convert for real.
        if target == TypeId::STRING && (Self::is_native_scalar(inner.ty) || inner.ty == TypeId::ANY) {
            return self.emit_to_string(source_reg, inner.ty);
        }

        // `T? as <numeric>` (only admitted inside `unsafe:`, see the HIR
        // gate in hir/lower/expr/operators.rs): the source register holds the
        // boxed `Option.Some` carrier (or a flat-nullable payload), and a
        // plain MirInst::Cast bit-copies that heap word — `r as u64` printed
        // 6219716837105 for Some(4275044352). Unwrap the payload through the
        // checked helper (None traps, like `.unwrap()`), decode it to its
        // native payload type, and only then apply the numeric conversion.
        // Bug: doc/08_tracking/bug/jit_unsafe_optional_as_cast_garbage_2026_11_09.md
        let (source_reg, from_ty) = if Self::is_native_scalar(target) && target != TypeId::BOOL && target != TypeId::CHAR
        {
            match self.optional_payload_type(inner.ty) {
                Some(payload_ty) => {
                    let payload = self.with_func(|func, current_block| {
                        let dest = func.new_vreg();
                        func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                            dest: Some(dest),
                            target: crate::mir::CallTarget::from_name("rt_unwrap_or_trap"),
                            args: vec![source_reg],
                        });
                        dest
                    })?;
                    let decoded = self.unbox_scalar_for_raw_slot(payload_ty, TypeId::ANY, payload)?;
                    (decoded, payload_ty)
                }
                None => (source_reg, inner.ty),
            }
        } else {
            (source_reg, inner.ty)
        };

        // `n as char` on the seed JIT lane: construct the same 1-character
        // UTF-8 heap string that character literals and `s[i]` carry while
        // SIMPLE_CHAR_LITERAL_LEXER is off, so `print (66 as char)` and
        // `(67 as char) == 'C'` agree with the interpreter.
        // Bug: doc/08_tracking/bug/db/seed_jit_char_result_and_conversions_wrong_2026-12-25.sdn
        if target == TypeId::CHAR
            && self.signed_word_lane
            && matches!(
                inner.ty,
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
            let temp_local_index = self.with_func(|func, _| {
                let index = func.params.len() + func.locals.len();
                func.locals.push(MirLocal {
                    name: format!("__int_char_cast_{}", index),
                    ty: TypeId::I64,
                    kind: LocalKind::Local,
                    is_ghost: false,
                });
                index
            })?;
            let (check_high_block, call_block, merge_block) = self.with_func(|func, current_block| {
                let code = if inner.ty == TypeId::I64 {
                    source_reg
                } else {
                    let widened = func.new_vreg();
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::Cast {
                        dest: widened,
                        source: source_reg,
                        from_ty: inner.ty,
                        to_ty: TypeId::I64,
                    });
                    widened
                };
                let store_addr = func.new_vreg();
                let zero = func.new_vreg();
                let is_non_neg = func.new_vreg();
                let check_high_block = func.new_block();
                let call_block = func.new_block();
                let merge_block = func.new_block();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::LocalAddr {
                    dest: store_addr,
                    local_index: temp_local_index,
                });
                block.instructions.push(MirInst::Store {
                    addr: store_addr,
                    value: code,
                    ty: TypeId::I64,
                });
                block.instructions.push(MirInst::ConstInt { dest: zero, value: 0 });
                block.instructions.push(MirInst::BinOp {
                    dest: is_non_neg,
                    op: BinOp::GtEq,
                    left: code,
                    right: zero,
                });
                block.terminator = Terminator::Branch {
                    cond: is_non_neg,
                    then_block: check_high_block,
                    else_block: merge_block,
                };
                (check_high_block, call_block, merge_block)
            })?;
            self.set_current_block(check_high_block)?;
            self.with_func(|func, current_block| {
                let load_addr = func.new_vreg();
                let code = func.new_vreg();
                let max_cp = func.new_vreg();
                let in_range = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::LocalAddr {
                    dest: load_addr,
                    local_index: temp_local_index,
                });
                block.instructions.push(MirInst::Load {
                    dest: code,
                    addr: load_addr,
                    ty: TypeId::I64,
                });
                block.instructions.push(MirInst::ConstInt {
                    dest: max_cp,
                    value: 0x10FFFF,
                });
                block.instructions.push(MirInst::BinOp {
                    dest: in_range,
                    op: BinOp::LtEq,
                    left: code,
                    right: max_cp,
                });
                block.terminator = Terminator::Branch {
                    cond: in_range,
                    then_block: call_block,
                    else_block: merge_block,
                };
            })?;
            self.set_current_block(call_block)?;
            self.with_func(|func, current_block| {
                let load_addr = func.new_vreg();
                let code = func.new_vreg();
                let char_str = func.new_vreg();
                let store_addr = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::LocalAddr {
                    dest: load_addr,
                    local_index: temp_local_index,
                });
                block.instructions.push(MirInst::Load {
                    dest: code,
                    addr: load_addr,
                    ty: TypeId::I64,
                });
                block.instructions.push(MirInst::Call {
                    dest: Some(char_str),
                    target: crate::mir::CallTarget::from_name("rt_char_from_code"),
                    args: vec![code],
                });
                block.instructions.push(MirInst::LocalAddr {
                    dest: store_addr,
                    local_index: temp_local_index,
                });
                block.instructions.push(MirInst::Store {
                    addr: store_addr,
                    value: char_str,
                    ty: TypeId::I64,
                });
                block.terminator = Terminator::Jump(merge_block);
            })?;
            self.set_current_block(merge_block)?;
            return self.with_func(|func, current_block| {
                let load_addr = func.new_vreg();
                let result = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::LocalAddr {
                    dest: load_addr,
                    local_index: temp_local_index,
                });
                block.instructions.push(MirInst::Load {
                    dest: result,
                    addr: load_addr,
                    ty: TypeId::I64,
                });
                result
            });
        }

        // Text that is not exactly one character is no integer, and `nil` is
        // never an integer. The checked entry stops with the interpreter's
        // report; `char` shares it because character literals carry 1-char
        // strings on the seed lane (and `rt_any_cast_int_checked` also accepts
        // ADR-005 `TAG_SPECIAL` char boxes).
        // Bug: doc/08_tracking/bug/db/text_cast_to_int_differs_by_lane_2026-12-25.sdn
        // Bug: doc/08_tracking/bug/db/nil_as_int_does_not_stop_in_compiled_lanes_2026-12-25.sdn
        // Bug: doc/08_tracking/bug/db/seed_jit_char_as_int_gives_address_2026-12-25.sdn
        let checked_target = Self::int_cast_target_code(target).filter(|_| {
            self.signed_word_lane
                && (from_ty == TypeId::STRING || from_ty == TypeId::ANY && !Self::is_raw_literal_typed_any(inner))
        });
        let (source_reg, from_ty) = if let Some(code) = checked_target {
            let decoded = self.with_func(|func, current_block| {
                let code_reg = func.new_vreg();
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt {
                    dest: code_reg,
                    value: code,
                });
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::CallTarget::from_name("rt_any_cast_int_checked"),
                    args: vec![source_reg, code_reg],
                });
                dest
            })?;
            (decoded, TypeId::I64)
        } else if self.signed_word_lane && from_ty == TypeId::CHAR {
            if let Some(code) = Self::int_cast_target_code(target) {
                let decoded = self.lower_char_to_int_cast(source_reg, code)?;
                (decoded, TypeId::I64)
            } else {
                (source_reg, from_ty)
            }
        } else {
            (source_reg, from_ty)
        };

        // `v as f64`/`f32` where `v` is `any`, `text`, or `char`: route
        // through `rt_any_cast_float_checked` so ints, floats, and bools
        // (1.0/0.0) convert cleanly while text and nil stop with the
        // interpreter's type error (instead of multiplying by 1.0 or reading
        // the first byte).
        // Bug: doc/08_tracking/bug/db/seed_any_cast_to_f64_accepts_text_and_nil_2026-12-25.sdn
        // Bug: doc/08_tracking/bug/db/text_cast_to_int_differs_by_lane_2026-12-25.sdn
        let checked_float_bits = if from_ty == TypeId::STRING
            || from_ty == TypeId::CHAR
            || (from_ty == TypeId::ANY && !Self::is_raw_literal_typed_any(inner))
        {
            match target {
                TypeId::F32 => Some(32i64),
                TypeId::F64 => Some(64i64),
                _ => None,
            }
        } else {
            None
        };
        let (source_reg, from_ty) = if let Some(bits) = checked_float_bits {
            let decoded = self.with_func(|func, current_block| {
                let bits_reg = func.new_vreg();
                let boxed = func.new_vreg();
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt {
                    dest: bits_reg,
                    value: bits,
                });
                block.instructions.push(MirInst::Call {
                    dest: Some(boxed),
                    target: crate::mir::CallTarget::from_name("rt_any_cast_float_checked"),
                    args: vec![source_reg, bits_reg],
                });
                block.instructions.push(MirInst::UnboxFloat {
                    dest,
                    value: boxed,
                });
                dest
            })?;
            (decoded, TypeId::F64)
        } else {
            (source_reg, from_ty)
        };

        // `v as <integer>` with `v: any`: the source is a tagged word, and
        // `MirInst::Cast` converts raw bits. Decode through `rt_any_cast_int`.
        let (source_reg, from_ty) = if from_ty == TypeId::ANY
            && !Self::is_raw_literal_typed_any(inner)
            && Self::is_native_scalar(target)
            && target != TypeId::BOOL
            && target != TypeId::CHAR
            && !matches!(target, TypeId::F32 | TypeId::F64)
        {
            // Integer target: decode through `rt_any_cast_int`, not
            // `UnboxInt`. `rt_value_unbox_int` passes a heap value through
            // verbatim, so an `any` holding a heap-boxed FLOAT cast to the
            // box address (`41.75 as i64` == 4244870612817). `rt_any_cast_int`
            // truncates a float and is otherwise the same tag-aware decode
            // (tagged int, true/false -> 1/0, wide int).
            // doc/08_tracking/bug/jit_any_float_cast_to_int_reads_heap_word_2026-11-13.md
            // Text takes the CAST contract (one code point -> that code
            // point), NOT `rt_any_to_int`'s `.to_i64()` parse: `char_at`
            // is ANY-typed, so `s.char_at(i) as i64` parsed "6" to 6.
            // doc/08_tracking/bug/char_at_as_i64_parses_digit_jit_ppm_header_2026-11-23.md
            let decoded = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::CallTarget::from_name("rt_any_cast_int"),
                    args: vec![source_reg],
                });
                dest
            })?;
            (decoded, TypeId::I64)
        } else {
            (source_reg, from_ty)
        };

        let (source_reg, from_ty) = if Self::int_cast_target_code(target).is_some() {
            if let Some(mapped) = self.try_lower_enum_to_int_cast(source_reg, from_ty)? {
                (mapped, TypeId::I64)
            } else {
                (source_reg, from_ty)
            }
        } else {
            (source_reg, from_ty)
        };

        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Cast {
                dest,
                source: source_reg,
                from_ty,
                to_ty: target,
            });
            dest
        })
    }

    /// Lower `enum_val as <int>` by reading `rt_enum_discriminant` and mapping
    /// each variant's runtime discriminant to its declared integer value
    /// (defaulting to declaration order `0, 1, 2, ...`).
    /// Bug: doc/08_tracking/bug/db/seed_enum_as_int_wrong_in_both_lanes_2026-12-25.sdn
    fn try_lower_enum_to_int_cast(&mut self, source_reg: VReg, from_ty: TypeId) -> MirLowerResult<Option<VReg>> {
        let Some(tr) = self.type_registry else {
            return Ok(None);
        };
        let Some(HirType::Enum { name, variants, .. }) = tr.get(from_ty) else {
            return Ok(None);
        };
        if name == "Option" {
            return Ok(None);
        }
        let mapping: Vec<(i64, i64)> = variants
            .iter()
            .enumerate()
            .map(|(idx, (vname, _))| {
                let runtime_disc = tr
                    .owned_or_unique_variant_discriminant(from_ty, Some(name), vname)
                    .unwrap_or_else(|| simple_runtime::value::hash_variant_discriminant(vname) as i64);
                let int_val = tr.enum_variant_int_value(from_ty, vname).unwrap_or(idx as i64);
                (runtime_disc, int_val)
            })
            .collect();

        let disc_reg = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: Some(dest),
                target: crate::mir::CallTarget::from_name("rt_enum_discriminant"),
                args: vec![source_reg],
            });
            dest
        })?;

        if mapping.is_empty() {
            return Ok(Some(disc_reg));
        }

        let temp_local_index = self.with_func(|func, _| {
            let index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("__enum_int_cast_{}", index),
                ty: TypeId::I64,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            index
        })?;
        let disc_local_index = self.with_func(|func, _| {
            let index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("__enum_disc_{}", index),
                ty: TypeId::I64,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            index
        })?;
        let merge_block = self.with_func(|func, current_block| {
            let merge_block = func.new_block();
            let a1 = func.new_vreg();
            let a2 = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: a1,
                local_index: temp_local_index,
            });
            block.instructions.push(MirInst::Store {
                addr: a1,
                value: disc_reg,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: a2,
                local_index: disc_local_index,
            });
            block.instructions.push(MirInst::Store {
                addr: a2,
                value: disc_reg,
                ty: TypeId::I64,
            });
            merge_block
        })?;

        for (runtime_disc, int_val) in mapping {
            let (hit_block, next_block) = self.with_func(|func, current_block| {
                let da = func.new_vreg();
                let dv = func.new_vreg();
                let expected = func.new_vreg();
                let is_eq = func.new_vreg();
                let hit_block = func.new_block();
                let next_block = func.new_block();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::LocalAddr {
                    dest: da,
                    local_index: disc_local_index,
                });
                block.instructions.push(MirInst::Load {
                    dest: dv,
                    addr: da,
                    ty: TypeId::I64,
                });
                block.instructions.push(MirInst::ConstInt {
                    dest: expected,
                    value: runtime_disc,
                });
                block.instructions.push(MirInst::BinOp {
                    dest: is_eq,
                    op: BinOp::Eq,
                    left: dv,
                    right: expected,
                });
                block.terminator = Terminator::Branch {
                    cond: is_eq,
                    then_block: hit_block,
                    else_block: next_block,
                };
                (hit_block, next_block)
            })?;
            self.set_current_block(hit_block)?;
            self.with_func(|func, current_block| {
                let val_reg = func.new_vreg();
                let store_addr = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt {
                    dest: val_reg,
                    value: int_val,
                });
                block.instructions.push(MirInst::LocalAddr {
                    dest: store_addr,
                    local_index: temp_local_index,
                });
                block.instructions.push(MirInst::Store {
                    addr: store_addr,
                    value: val_reg,
                    ty: TypeId::I64,
                });
            })?;
            self.finalize_block_jump(merge_block)?;
            self.set_current_block(next_block)?;
        }
        self.finalize_block_jump(merge_block)?;
        self.set_current_block(merge_block)?;
        let result = self.with_func(|func, current_block| {
            let load_addr = func.new_vreg();
            let result = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: load_addr,
                local_index: temp_local_index,
            });
            block.instructions.push(MirInst::Load {
                dest: result,
                addr: load_addr,
                ty: TypeId::I64,
            });
            result
        })?;
        Ok(Some(result))
    }

    /// Payload type of an optional source in either HIR spelling: the
    /// registry optional id (`T?`) or the builtin `Option<T>` enum (its `T`
    /// binding, or ANY when unbound). None for every non-optional type.
    fn optional_payload_type(&self, ty: TypeId) -> Option<TypeId> {
        let tr = self.type_registry?;
        if let Some(inner) = tr.optional_inner(ty) {
            return Some(inner);
        }
        match tr.get(ty) {
            Some(HirType::Enum { name, type_bindings, .. }) if name == "Option" => {
                Some(type_bindings.get("T").copied().unwrap_or(TypeId::ANY))
            }
            _ => None,
        }
    }

    /// Decode a `char` register to an `i64` Unicode scalar value.
    ///
    /// In the seed, a `char` slot holds either a raw Unicode scalar code point
    /// (`65 as char`, `0..=0x10FFFF`) or a heap-allocated one-character
    /// `RuntimeValue` string (`'A'`, pointer word `> 0x10FFFF`). Raw code
    /// points such as `65` (`0x41`) carry `TAG_HEAP` in their low bits, so
    /// calling `rt_any_cast_int_checked` unconditionally would dereference an
    /// invalid address; passing the slot straight to `MirInst::Cast` would
    /// return the string's heap address. Keep values `<= 0x10FFFF` untouched
    /// and decode only words `> 0x10FFFF` through `rt_any_cast_int_checked`.
    /// Bug: doc/08_tracking/bug/db/seed_jit_char_as_int_gives_address_2026-12-25.sdn
    fn lower_char_to_int_cast(&mut self, source_reg: VReg, target_code: i64) -> MirLowerResult<VReg> {
        let temp_local_index = self.with_func(|func, _| {
            let index = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("__char_int_cast_{}", index),
                ty: TypeId::I64,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            index
        })?;

        let (decode_block, merge_block) = self.with_func(|func, current_block| {
            let wide_reg = func.new_vreg();
            let store_addr = func.new_vreg();
            let max_scalar = func.new_vreg();
            let is_boxed = func.new_vreg();
            let decode_block = func.new_block();
            let merge_block = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Cast {
                dest: wide_reg,
                source: source_reg,
                from_ty: TypeId::CHAR,
                to_ty: TypeId::I64,
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: store_addr,
                local_index: temp_local_index,
            });
            block.instructions.push(MirInst::Store {
                addr: store_addr,
                value: wide_reg,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::ConstInt {
                dest: max_scalar,
                value: 0x10FFFF,
            });
            block.instructions.push(MirInst::BinOp {
                dest: is_boxed,
                op: BinOp::Gt,
                left: wide_reg,
                right: max_scalar,
            });
            block.terminator = Terminator::Branch {
                cond: is_boxed,
                then_block: decode_block,
                else_block: merge_block,
            };
            (decode_block, merge_block)
        })?;

        self.set_current_block(decode_block)?;
        self.with_func(|func, current_block| {
            let load_addr = func.new_vreg();
            let boxed_val = func.new_vreg();
            let code_reg = func.new_vreg();
            let decoded = func.new_vreg();
            let store_addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: load_addr,
                local_index: temp_local_index,
            });
            block.instructions.push(MirInst::Load {
                dest: boxed_val,
                addr: load_addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::ConstInt {
                dest: code_reg,
                value: target_code,
            });
            block.instructions.push(MirInst::Call {
                dest: Some(decoded),
                target: crate::mir::CallTarget::from_name("rt_any_cast_int_checked"),
                args: vec![boxed_val, code_reg],
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: store_addr,
                local_index: temp_local_index,
            });
            block.instructions.push(MirInst::Store {
                addr: store_addr,
                value: decoded,
                ty: TypeId::I64,
            });
        })?;
        self.finalize_block_jump(merge_block)?;

        self.set_current_block(merge_block)?;
        self.with_func(|func, current_block| {
            let load_addr = func.new_vreg();
            let result = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: load_addr,
                local_index: temp_local_index,
            });
            block.instructions.push(MirInst::Load {
                dest: result,
                addr: load_addr,
                ty: TypeId::I64,
            });
            result
        })
    }

    /// Target argument of `rt_any_cast_int_checked`: the width, negative for
    /// an unsigned type. None for every type that is no integer.
    fn int_cast_target_code(ty: TypeId) -> Option<i64> {
        Some(match ty {
            TypeId::I8 => 8,
            TypeId::I16 => 16,
            TypeId::I32 => 32,
            TypeId::I64 => 64,
            TypeId::U8 => -8,
            TypeId::U16 => -16,
            TypeId::U32 => -32,
            TypeId::U64 => -64,
            _ => return None,
        })
    }

    /// True for types whose runtime representation is a raw machine scalar
    /// (not a tagged RuntimeValue).
    fn is_native_scalar(ty: TypeId) -> bool {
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
                | TypeId::BOOL
                | TypeId::CHAR
        )
    }

    /// Emit a to-string conversion for `reg` of type `ty`, boxing native
    /// scalars into RuntimeValues first (mirrors the rt_value_to_string
    /// builtin lowering in lowering_expr_builtin.rs).
    pub(super) fn emit_to_string(&mut self, reg: VReg, ty: TypeId) -> MirLowerResult<VReg> {
        // `char` is a raw Unicode scalar (i32), not a tagged RuntimeValue.
        // Sending it through rt_value_to_string makes the code point's low
        // bits masquerade as a runtime tag (`123 as char` became
        // `<special:15>`). Build the one-code-point UTF-8 string directly;
        // the runtime helper also rejects invalid Unicode scalar values.
        if ty == TypeId::CHAR {
            let helper = if self.signed_word_lane {
                "rt_char_to_string"
            } else {
                "rt_char_from_code"
            };
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::CallTarget::from_name(helper),
                    args: vec![reg],
                });
                dest
            });
        }

        // A flat struct/class value is a raw `rt_alloc` block with no runtime
        // type header, so `rt_value_to_string` cannot render it (it printed
        // `<invalid-heap:0x..>`). Render `Name(f: v, ...)` like the
        // interpreter, field by field.
        // doc/08_tracking/bug/jit_class_equality_false_and_invalid_heap_print_2026-11-06.md
        if let Some(rendered) = self.emit_struct_to_string(reg, ty)? {
            return Ok(rendered);
        }

        // U64 must not go through BoxInt (sign issues); use the raw helper.
        // F32 uses `rt_raw_f32_to_string` so it renders shortest f32 digits
        // rather than the f64-widened double's digits.
        //
        // I64 must not either, for the SAME reason and via the signed
        // counterpart: BoxInt packs the payload as `(value << 3) | TAG_INT`,
        // so only a signed 61-bit magnitude round-trips. i64::MAX boxes to
        // -1, 2^62 boxes to 0. The direct-`print` path already routes I64
        // through rt_raw_i64_to_string (see the STRESS-F02 comment in
        // lowering_expr_builtin.rs) but string INTERPOLATION reaches the
        // runtime through this helper instead, so it kept the lossy BoxInt
        // path and `"{i64_max}"` still rendered as "-1" under the JIT while
        // the tree-walking interpreter (native Rust `Value` enum, no tagging)
        // printed it correctly. Narrower int types (i8..i32, u8..u32) cannot
        // exceed the 61-bit payload and stay on the BoxInt path.
        // See doc/08_tracking/bug/stress_f02_i64_boxing_truncation_2026-07-17.md
        // and doc/08_tracking/bug/stage3_numeric_interpolation_slot_corruption_2026-08-13.md.
        if matches!(ty, TypeId::U64 | TypeId::I64 | TypeId::F32) {
            let raw_fn = match ty {
                TypeId::U64 => "rt_raw_u64_to_string",
                TypeId::F32 => "rt_raw_f32_to_string",
                _ => "rt_raw_i64_to_string",
            };
            return self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::CallTarget::from_name(raw_fn),
                    args: vec![reg],
                });
                dest
            });
        }

        self.with_func(|func, current_block| {
            let boxed = match ty {
                TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 => {
                    let boxed = func.new_vreg();
                    func.block_mut(current_block)
                        .unwrap()
                        .instructions
                        .push(MirInst::BoxInt {
                            dest: boxed,
                            value: reg,
                        });
                    boxed
                }
                TypeId::F64 => {
                    let boxed = func.new_vreg();
                    func.block_mut(current_block)
                        .unwrap()
                        .instructions
                        .push(MirInst::BoxFloat {
                            dest: boxed,
                            value: reg,
                        });
                    boxed
                }
                TypeId::BOOL => {
                    let boxed = func.new_vreg();
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                        dest: Some(boxed),
                        target: crate::mir::CallTarget::from_name("rt_value_bool"),
                        args: vec![reg],
                    });
                    boxed
                }
                // Heap values (structs, arrays, ...) are already RuntimeValues.
                _ => reg,
            };
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: Some(dest),
                target: crate::mir::CallTarget::from_name("rt_value_to_string"),
                args: vec![boxed],
            });
            dest
        })
    }
}

impl<'a> MirLowerer<'a> {
    /// A tagged `T?` slot (same test as the `??` presence check in
    /// hir/lower/expr): a shared/unique/weak/handle pointer type.
    pub(super) fn is_tagged_optional_slot(&self, ty: TypeId) -> bool {
        self.type_registry.is_some_and(|tr| {
            matches!(
                tr.get(ty),
                Some(HirType::Pointer {
                    kind: crate::hir::PointerKind::Shared
                        | crate::hir::PointerKind::Unique
                        | crate::hir::PointerKind::Weak
                        | crate::hir::PointerKind::Handle,
                    ..
                })
            )
        })
    }

    pub(super) fn is_unboxed_non_optional_scalar(&self, ty: TypeId) -> bool {
        matches!(
            ty,
            TypeId::BOOL
                | TypeId::I8
                | TypeId::I16
                | TypeId::I32
                | TypeId::I64
                | TypeId::U8
                | TypeId::U16
                | TypeId::U32
                | TypeId::U64
                | TypeId::CHAR
        ) && !self.is_tagged_optional_slot(ty)
    }
}

impl<'a> MirLowerer<'a> {
    fn has_binary_dunder_method(&self, fn_name: &str) -> bool {
        if let Some(func) = self.hir_functions_by_name.get(fn_name) {
            return func.params.first().is_some_and(|p| p.name == "self") && func.params.len() == 2;
        }
        (self.available_functions.contains(fn_name) || self.function_param_types.contains_key(fn_name))
            && self.function_param_types.get(fn_name).map_or(true, |p| p.len() == 1)
    }

    fn optional_inner_type(&self, ty: TypeId) -> Option<TypeId> {
        let tr = self.type_registry?;
        if let Some(inner) = tr.optional_inner(ty) {
            return Some(inner);
        }
        match tr.get(ty) {
            Some(HirType::Enum {
                name,
                type_bindings,
                variants,
                ..
            }) if name == "Option" => type_bindings.get("T").copied().or_else(|| {
                variants
                    .iter()
                    .find(|(variant, _)| variant == "Some")
                    .and_then(|(_, fields)| fields.as_deref()?.first().copied())
            }),
            _ => None,
        }
    }

    fn user_eq_dunder_for_struct(&self, ty: TypeId, op: BinOp) -> Option<(String, bool)> {
        let registry = self.type_registry?;
        let HirType::Struct { name, .. } = registry.get(ty)? else {
            return None;
        };
        let ne_fn = format!("{name}.__ne__");
        if op == BinOp::NotEq && self.has_binary_dunder_method(&ne_fn) {
            return Some((ne_fn, false));
        }
        let eq_fn = format!("{name}.__eq__");
        if self.has_binary_dunder_method(&eq_fn) {
            return Some((eq_fn, op == BinOp::NotEq));
        }
        None
    }

    pub(super) fn has_user_eq_method(&self, ty: TypeId) -> bool {
        let inner = self.optional_inner_type(ty).unwrap_or(ty);
        self.user_eq_dunder_for_struct(inner, BinOp::Eq).is_some()
    }

    fn emit_user_eq_call(
        &mut self,
        fn_name: &str,
        negate: bool,
        left_reg: VReg,
        right_reg: VReg,
    ) -> MirLowerResult<VReg> {
        let raw_res = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: Some(dest),
                target: crate::mir::CallTarget::from_name(fn_name),
                args: vec![left_reg, right_reg],
            });
            dest
        })?;
        // Normalize `__eq__`/`__ne__` return value to a raw 0/1 bool.
        // A method without an explicit `-> bool` annotation (or returning
        // `any`) returns a tagged `RuntimeValue` where `FALSE` is `19`
        // (non-zero!) and `NIL` is `3`.
        let eq_res = if let Some(return_ty) = self.hir_functions_by_name.get(fn_name).map(|f| f.return_type) {
            self.unbox_scalar_for_raw_slot(TypeId::BOOL, return_ty, raw_res)?
        } else {
            self.with_func(|func, current_block| {
                let c_zero = func.new_vreg();
                let c_false = func.new_vreg();
                let c_nil = func.new_vreg();
                let ne_zero = func.new_vreg();
                let ne_false = func.new_vreg();
                let ne_nil = func.new_vreg();
                let t1 = func.new_vreg();
                let normalized = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt { dest: c_zero, value: 0 });
                block.instructions.push(MirInst::ConstInt { dest: c_false, value: 19 });
                block.instructions.push(MirInst::ConstInt { dest: c_nil, value: 3 });
                block.instructions.push(MirInst::BinOp {
                    dest: ne_zero,
                    op: BinOp::NotEq,
                    left: raw_res,
                    right: c_zero,
                });
                block.instructions.push(MirInst::BinOp {
                    dest: ne_false,
                    op: BinOp::NotEq,
                    left: raw_res,
                    right: c_false,
                });
                block.instructions.push(MirInst::BinOp {
                    dest: ne_nil,
                    op: BinOp::NotEq,
                    left: raw_res,
                    right: c_nil,
                });
                block.instructions.push(MirInst::BinOp {
                    dest: t1,
                    op: BinOp::BitAnd,
                    left: ne_zero,
                    right: ne_false,
                });
                block.instructions.push(MirInst::BinOp {
                    dest: normalized,
                    op: BinOp::BitAnd,
                    left: t1,
                    right: ne_nil,
                });
                normalized
            })?
        };
        if !negate {
            return Ok(eq_res);
        }
        let zero = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block)
                .unwrap()
                .instructions
                .push(MirInst::ConstInt { dest, value: 0 });
            dest
        })?;
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::BinOp {
                dest,
                op: BinOp::Eq,
                left: eq_res,
                right: zero,
            });
            dest
        })
    }

    fn lower_optional_user_eq(
        &mut self,
        op: BinOp,
        left_is_opt: bool,
        right_is_opt: bool,
        fn_name: &str,
        negate: bool,
        left_reg: VReg,
        right_reg: VReg,
    ) -> MirLowerResult<VReg> {
        let (result_local, left_local, right_local) = self.with_func(|func, _| {
            let base = func.params.len() + func.locals.len();
            func.locals.push(MirLocal {
                name: format!("__opt_eq_res_{}", base),
                ty: TypeId::I64,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            func.locals.push(MirLocal {
                name: format!("__opt_eq_lhs_{}", base + 1),
                ty: TypeId::I64,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            func.locals.push(MirLocal {
                name: format!("__opt_eq_rhs_{}", base + 2),
                ty: TypeId::I64,
                kind: LocalKind::Local,
                is_ghost: false,
            });
            (base, base + 1, base + 2)
        })?;

        let left_none = if left_is_opt {
            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::CallTarget::from_name("rt_is_none"),
                    args: vec![left_reg],
                });
                dest
            })?
        } else {
            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block)
                    .unwrap()
                    .instructions
                    .push(MirInst::ConstInt { dest, value: 0 });
                dest
            })?
        };
        let right_none = if right_is_opt {
            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::CallTarget::from_name("rt_is_none"),
                    args: vec![right_reg],
                });
                dest
            })?
        } else {
            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block)
                    .unwrap()
                    .instructions
                    .push(MirInst::ConstInt { dest, value: 0 });
                dest
            })?
        };

        let (both_some_block, merge_block) = self.with_func(|func, current_block| {
            let either_none = func.new_vreg();
            let both_none = func.new_vreg();
            let res_addr = func.new_vreg();
            let lhs_addr = func.new_vreg();
            let rhs_addr = func.new_vreg();
            let both_some_block = func.new_block();
            let merge_block = func.new_block();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::BinOp {
                dest: either_none,
                op: BinOp::BitOr,
                left: left_none,
                right: right_none,
            });
            block.instructions.push(MirInst::BinOp {
                dest: both_none,
                op: BinOp::Eq,
                left: left_none,
                right: right_none,
            });
            let default_res = if op == BinOp::NotEq {
                let one = func.new_vreg();
                let flipped = func.new_vreg();
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::ConstInt { dest: one, value: 1 });
                block.instructions.push(MirInst::BinOp {
                    dest: flipped,
                    op: BinOp::BitXor,
                    left: both_none,
                    right: one,
                });
                flipped
            } else {
                both_none
            };
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: res_addr,
                local_index: result_local,
            });
            block.instructions.push(MirInst::Store {
                addr: res_addr,
                value: default_res,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: lhs_addr,
                local_index: left_local,
            });
            block.instructions.push(MirInst::Store {
                addr: lhs_addr,
                value: left_reg,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: rhs_addr,
                local_index: right_local,
            });
            block.instructions.push(MirInst::Store {
                addr: rhs_addr,
                value: right_reg,
                ty: TypeId::I64,
            });
            block.terminator = Terminator::Branch {
                cond: either_none,
                then_block: merge_block,
                else_block: both_some_block,
            };
            (both_some_block, merge_block)
        })?;

        self.set_current_block(both_some_block)?;
        let (l_val, r_val) = self.with_func(|func, current_block| {
            let lhs_addr = func.new_vreg();
            let rhs_addr = func.new_vreg();
            let l_loaded = func.new_vreg();
            let r_loaded = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: lhs_addr,
                local_index: left_local,
            });
            block.instructions.push(MirInst::Load {
                dest: l_loaded,
                addr: lhs_addr,
                ty: TypeId::I64,
            });
            block.instructions.push(MirInst::LocalAddr {
                dest: rhs_addr,
                local_index: right_local,
            });
            block.instructions.push(MirInst::Load {
                dest: r_loaded,
                addr: rhs_addr,
                ty: TypeId::I64,
            });
            (l_loaded, r_loaded)
        })?;
        let l_unwrapped = if left_is_opt {
            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::CallTarget::from_name("rt_unwrap_or_self"),
                    args: vec![l_val],
                });
                dest
            })?
        } else {
            l_val
        };
        let r_unwrapped = if right_is_opt {
            self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                    dest: Some(dest),
                    target: crate::mir::CallTarget::from_name("rt_unwrap_or_self"),
                    args: vec![r_val],
                });
                dest
            })?
        } else {
            r_val
        };
        let user_res = self.emit_user_eq_call(fn_name, negate, l_unwrapped, r_unwrapped)?;
        self.with_func(|func, current_block| {
            let res_addr = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: res_addr,
                local_index: result_local,
            });
            block.instructions.push(MirInst::Store {
                addr: res_addr,
                value: user_res,
                ty: TypeId::I64,
            });
        })?;
        self.finalize_block_jump(merge_block)?;

        self.set_current_block(merge_block)?;
        self.with_func(|func, current_block| {
            let res_addr = func.new_vreg();
            let result = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::LocalAddr {
                dest: res_addr,
                local_index: result_local,
            });
            block.instructions.push(MirInst::Load {
                dest: result,
                addr: res_addr,
                ty: TypeId::I64,
            });
            result
        })
    }

    /// Structural `==` / `!=` for two operands of the same flat value struct
    /// type whose fields are all scalar or text, plus user-defined `__eq__` /
    /// `__ne__` dispatch (including Option-wrapped operands) on classes/structs.
    ///
    /// Decision 38: reference `class` instances without custom `__eq__` compare
    /// by identity (pointer equality) rather than field-by-field.
    /// doc/08_tracking/bug/jit_class_equality_false_and_invalid_heap_print_2026-11-06.md
    pub(super) fn lower_struct_field_equality(
        &mut self,
        op: BinOp,
        left_ty: TypeId,
        right_ty: TypeId,
        left_reg: VReg,
        right_reg: VReg,
    ) -> MirLowerResult<Option<VReg>> {
        let left_opt = self.optional_inner_type(left_ty);
        let right_opt = self.optional_inner_type(right_ty);
        if left_opt.is_some() || right_opt.is_some() {
            let l_inner = left_opt.unwrap_or(left_ty);
            let r_inner = right_opt.unwrap_or(right_ty);
            if l_inner == r_inner {
                if let Some((fn_name, negate)) = self.user_eq_dunder_for_struct(l_inner, op) {
                    let result = self.lower_optional_user_eq(
                        op,
                        left_opt.is_some(),
                        right_opt.is_some(),
                        &fn_name,
                        negate,
                        left_reg,
                        right_reg,
                    )?;
                    return Ok(Some(result));
                }
            }
            return Ok(None);
        }
        if left_ty != right_ty {
            return Ok(None);
        }
        // Dispatch user-defined `__ne__` / `__eq__` on classes and structs
        // before falling back to field-wise struct equality or class identity.
        if let Some((fn_name, negate)) = self.user_eq_dunder_for_struct(left_ty, op) {
            let result = self.emit_user_eq_call(&fn_name, negate, left_reg, right_reg)?;
            return Ok(Some(result));
        }
        let Some(registry) = self.type_registry else {
            return Ok(None);
        };
        let Some(HirType::Struct {
            name,
            fields,
            is_generic_template,
            ..
        }) = registry.get(left_ty)
        else {
            return Ok(None);
        };
        let name = name.clone();
        // Decision 38: only value `struct`s compare field-by-field; reference
        // `class` instances compare by identity (pointer equality) unless they
        // define their own `__eq__`.
        if self.type_value_kinds.get(name.as_str()) != Some(&true) {
            return Ok(None);
        }
        let scalar = |t: TypeId| {
            matches!(
                t,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
                    | TypeId::BOOL
                    | TypeId::STRING
            )
        };
        if *is_generic_template || fields.is_empty() || !fields.iter().all(|(_, t)| scalar(*t)) {
            return Ok(None);
        }
        let field_types: Vec<TypeId> = fields.iter().map(|(_, t)| *t).collect();
        let mut acc = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block)
                .unwrap()
                .instructions
                .push(MirInst::ConstInt { dest, value: 1 });
            dest
        })?;
        for (index, field_ty) in field_types.into_iter().enumerate() {
            acc = self.with_func(|func, current_block| {
                let byte_offset = (index as u32) * 8;
                let l = func.new_vreg();
                let r = func.new_vreg();
                let eq = func.new_vreg();
                let both = func.new_vreg();
                for (dest, object) in [(l, left_reg), (r, right_reg)] {
                    func.block_mut(current_block).unwrap().instructions.push(MirInst::FieldGet {
                        dest,
                        object,
                        owner_name: Some(name.clone()),
                        owner_has_vtable: None,
                        byte_offset,
                        field_type: field_ty,
                    });
                }
                let block = func.block_mut(current_block).unwrap();
                block.instructions.push(MirInst::BinOp {
                    dest: eq,
                    op: BinOp::Eq,
                    left: l,
                    right: r,
                });
                block.instructions.push(MirInst::BinOp {
                    dest: both,
                    op: BinOp::BitAnd,
                    left: acc,
                    right: eq,
                });
                both
            })?;
        }
        if op == BinOp::Eq {
            return Ok(Some(acc));
        }
        let zero = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block)
                .unwrap()
                .instructions
                .push(MirInst::ConstInt { dest, value: 0 });
            dest
        })?;
        let dest = self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::BinOp {
                dest,
                op: BinOp::Eq,
                left: acc,
                right: zero,
            });
            dest
        })?;
        Ok(Some(dest))
    }
}

impl<'a> MirLowerer<'a> {
    pub(super) fn emit_struct_to_string(&mut self, reg: VReg, ty: TypeId) -> MirLowerResult<Option<VReg>> {
        let Some(registry) = self.type_registry else {
            return Ok(None);
        };
        let Some(HirType::Struct {
            name,
            fields,
            is_generic_template,
            ..
        }) = registry.get(ty)
        else {
            return Ok(None);
        };
        let scalar = |t: TypeId| {
            matches!(
                t,
                TypeId::I8
                    | TypeId::I16
                    | TypeId::I32
                    | TypeId::I64
                    | TypeId::U8
                    | TypeId::U16
                    | TypeId::U32
                    | TypeId::U64
                    | TypeId::BOOL
                    | TypeId::STRING
            )
        };
        if *is_generic_template || !fields.iter().all(|(_, t)| scalar(*t)) {
            return Ok(None);
        }
        // An owner-exact flatten symbol displays under its source name; field
        // reads keep the real owner symbol (vtable layout lookup).
        let name = name.clone();
        let display_name = crate::interpreter::flatten_owner_source_name(&name).to_string();
        let fields: Vec<(String, TypeId)> = fields.clone();
        let mut acc = self.emit_const_string(format!("{display_name}("))?;
        for (index, (field_name, field_ty)) in fields.into_iter().enumerate() {
            let label = if index == 0 {
                format!("{field_name}: ")
            } else {
                format!(", {field_name}: ")
            };
            let label_reg = self.emit_const_string(label)?;
            acc = self.emit_string_concat(acc, label_reg)?;
            let value = self.with_func(|func, current_block| {
                let dest = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.push(MirInst::FieldGet {
                    dest,
                    object: reg,
                    owner_name: Some(name.clone()),
                    owner_has_vtable: None,
                    byte_offset: (index as u32) * 8,
                    field_type: field_ty,
                });
                dest
            })?;
            let text = self.emit_to_string(value, field_ty)?;
            acc = self.emit_string_concat(acc, text)?;
        }
        let close = self.emit_const_string(")".to_string())?;
        Ok(Some(self.emit_string_concat(acc, close)?))
    }

    fn emit_const_string(&mut self, value: String) -> MirLowerResult<VReg> {
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block)
                .unwrap()
                .instructions
                .push(MirInst::ConstString { dest, value });
            dest
        })
    }

    fn emit_string_concat(&mut self, a: VReg, b: VReg) -> MirLowerResult<VReg> {
        self.with_func(|func, current_block| {
            let dest = func.new_vreg();
            func.block_mut(current_block).unwrap().instructions.push(MirInst::Call {
                dest: Some(dest),
                target: crate::mir::CallTarget::from_name("rt_string_concat"),
                args: vec![a, b],
            });
            dest
        })
    }
}

impl<'a> MirLowerer<'a> {
    /// `rt_any_*(left, right)` (none of them keeps an operand), then -- todo
    /// 1124 -- `rt_float_release_fresh` of each box made solely for it: the
    /// `BoxFloat` of a concrete f64 side (`boxed`), and an `any` operand that
    /// is itself `+ - * / %` arithmetic whose `rt_any_*` result was just
    /// emitted in this block (`(x * 0.5) + 1.0`: the inner product). The
    /// runtime refuses anything but an unshared `HeapFloat`, so an int or text
    /// result passes through untouched.
    pub(super) fn emit_any_helper_releasing(
        &mut self,
        helper: &str,
        left: &HirExpr,
        right: &HirExpr,
        left_reg: VReg,
        right_reg: VReg,
        boxed: Option<VReg>,
    ) -> MirLowerResult<VReg> {
        let release = self.struct_releases && self.borrow_summary.erased_operators_unshadowed();
        let fresh_operand = |expr: &HirExpr| {
            expr.ty == TypeId::ANY
                && matches!(
                    &expr.kind,
                    HirExprKind::Binary {
                        op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod,
                        ..
                    }
                )
        };
        let operand_candidates: Vec<VReg> = [(left, left_reg), (right, right_reg)]
            .into_iter()
            .filter(|(expr, _)| release && fresh_operand(expr))
            .map(|(_, reg)| reg)
            .collect();
        self.with_func(|func, current_block| {
            // Take ownership evidence at the defining instruction. Evaluation
            // of the other operand may call arbitrary user code before this
            // helper runs.
            let instructions = &func.block_mut(current_block).unwrap().instructions;
            let mut producers = Vec::new();
            for reg in operand_candidates {
                if producers.iter().any(|&(_, previous)| previous == reg) {
                    continue;
                }
                if let Some(index) = instructions.iter().rposition(|inst| matches!(inst,
                    MirInst::Call { dest: Some(dest), target, .. } if *dest == reg
                        && matches!(target.name(), "rt_any_add" | "rt_any_sub" | "rt_any_mul" | "rt_any_div" | "rt_any_mod")
                )) {
                    producers.push((index, reg));
                }
            }
            if let Some(reg) = boxed.filter(|_| release) {
                if let Some(index) = instructions.iter().rposition(|inst| matches!(inst,
                    MirInst::BoxFloat { dest, .. } if *dest == reg
                )) {
                    producers.push((index, reg));
                }
            }
            // Descending insertion leaves the remaining producer indices valid.
            producers.sort_unstable_by_key(|(index, _)| std::cmp::Reverse(*index));
            let mut tokens = Vec::with_capacity(producers.len());
            for (index, reg) in producers {
                let token = func.new_vreg();
                func.block_mut(current_block).unwrap().instructions.insert(index + 1, MirInst::Call {
                    dest: Some(token),
                    target: crate::mir::CallTarget::from_name("rt_float_unscoped_token"),
                    args: vec![reg],
                });
                tokens.push(token);
            }
            let dest = func.new_vreg();
            let block = func.block_mut(current_block).unwrap();
            block.instructions.push(MirInst::Call {
                dest: Some(dest),
                target: crate::mir::CallTarget::from_name(helper),
                args: vec![left_reg, right_reg],
            });
            for token in tokens {
                block.instructions.push(MirInst::Call {
                    dest: None,
                    target: crate::mir::CallTarget::from_name("rt_float_release_fresh"),
                    args: vec![token],
                });
            }
            dest
        })
    }
}

#[cfg(test)]
mod raw_scalar_nil_tests {
    use crate::hir::{self, BinOp};
    use crate::mir::{lower_to_mir, MirInst};
    use simple_parser::Parser;

    fn lower_source(source: &str) -> crate::mir::MirModule {
        let mut parser = Parser::new(source);
        let ast = parser.parse().expect("parse failed");
        let hir_module = hir::lower(&ast).expect("hir lower failed");
        lower_to_mir(&hir_module).expect("mir lower failed")
    }

    #[test]
    fn raw_i64_eq_and_neq_nil_lower_to_const_bool_without_nil_sentinel_compare() {
        let mir = lower_source(
            "fn bump(x: i64) -> i64:\n    x + 1\n\nfn eq_nil(x: i64) -> bool:\n    bump(x) == nil\n\nfn nil_neq(x: i64) -> bool:\n    nil != bump(x)\n",
        );

        let eq_fn = mir.functions.iter().find(|f| f.name == "eq_nil").expect("eq_nil");
        let eq_insts: Vec<&MirInst> = eq_fn.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
        assert!(
            eq_insts.iter().any(|i| matches!(i, MirInst::Call { target, .. } if target.name() == "bump")),
            "value-side call must still be lowered for side effects: {eq_insts:?}"
        );
        assert!(
            eq_insts.iter().any(|i| matches!(i, MirInst::ConstBool { value: false, .. })),
            "i64 == nil must lower to ConstBool(false): {eq_insts:?}"
        );
        assert!(
            !eq_insts.iter().any(|i| matches!(i, MirInst::BinOp { op: BinOp::Eq, .. })),
            "i64 == nil must not compare against nil sentinel 3: {eq_insts:?}"
        );

        let neq_fn = mir.functions.iter().find(|f| f.name == "nil_neq").expect("nil_neq");
        let neq_insts: Vec<&MirInst> = neq_fn.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
        assert!(
            neq_insts.iter().any(|i| matches!(i, MirInst::Call { target, .. } if target.name() == "bump")),
            "value-side call must still be lowered for side effects: {neq_insts:?}"
        );
        assert!(
            neq_insts.iter().any(|i| matches!(i, MirInst::ConstBool { value: true, .. })),
            "nil != i64 must lower to ConstBool(true): {neq_insts:?}"
        );
        assert!(
            !neq_insts.iter().any(|i| matches!(i, MirInst::BinOp { op: BinOp::NotEq, .. })),
            "nil != i64 must not compare against nil sentinel 3: {neq_insts:?}"
        );
    }

    #[test]
    fn tagged_optional_and_any_vs_nil_keep_runtime_presence_checks() {
        let mir = lower_source(
            "fn opt_nil(x: i64?) -> bool:\n    x == nil\n\nfn any_nil(x: any) -> bool:\n    x == nil\n",
        );

        let opt_fn = mir.functions.iter().find(|f| f.name == "opt_nil").expect("opt_nil");
        let opt_insts: Vec<&MirInst> = opt_fn.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
        assert!(
            opt_insts.iter().any(|i| matches!(i, MirInst::Call { target, .. } if target.name() == "rt_is_none")),
            "i64? == nil must keep rt_is_none: {opt_insts:?}"
        );

        let any_fn = mir.functions.iter().find(|f| f.name == "any_nil").expect("any_nil");
        let any_insts: Vec<&MirInst> = any_fn.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
        assert!(
            any_insts.iter().any(|i| matches!(i, MirInst::Call { target, .. } if target.name() == "rt_native_eq")),
            "any == nil must keep rt_native_eq: {any_insts:?}"
        );
    }
}
