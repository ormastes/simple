//! Binary and unary operator lowering
//!
//! This module contains expression lowering logic for binary operations
//! (arithmetic, comparison, logical) and unary operations (negation, not, ref, deref).

use simple_parser::{self as ast, ast::ReferenceCapability, Expr};

use crate::hir::lower::context::FunctionContext;
use crate::hir::lower::error::{LowerError, LowerResult};
use crate::hir::lower::lowerer::Lowerer;
use crate::hir::types::*;

impl Lowerer {
    /// Lower a binary operation to HIR
    ///
    /// Handles arithmetic, comparison, logical, and other binary operations.
    /// For SIMD vectors, comparison operations return SIMD bool vectors.
    fn is_float_scalar(ty: TypeId) -> bool {
        matches!(ty, TypeId::F32 | TypeId::F64)
    }

    /// A numeric scalar LEFT operand with an `any` RIGHT operand: the MIR
    /// computes the op tag-dispatched (or re-boxes the raw result), so the
    /// expression's value is TAGGED and its type is `any` (see the `_` arm of
    /// `lower_binary`). Shared with the `x op= v` desugar, whose combined
    /// `x op v` must carry the same type so the store into the raw slot
    /// decodes it.
    pub(crate) fn numeric_op_any_right_is_any(left: TypeId, right: TypeId) -> bool {
        left != TypeId::ANY
            && right == TypeId::ANY
            && matches!(
                left,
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

    /// `Some(x)` as lowered by the short enum-constructor grammar
    /// (`Call { func: Global("Some"), args: [x] }`, hir/lower/expr/calls.rs).
    fn is_some_constructor(e: &HirExpr) -> bool {
        matches!(
            &e.kind,
            HirExprKind::Call { func, args }
                if args.len() == 1 && matches!(&func.kind, HirExprKind::Global(name) if name == "Some")
        )
    }

    fn is_int_scalar(ty: TypeId) -> bool {
        matches!(
            ty,
            TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64 | TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64
        )
    }

    /// The `Function` type of a function value, if `e` is statically one: a
    /// lambda (typed `fn(params) -> body` since todo 1110), a local, slot or
    /// arm holding one, a composition block, a named function, a fn-typed
    /// param or local.
    pub(crate) fn function_value_type(&mut self, e: &HirExpr, _ctx: &FunctionContext) -> Option<TypeId> {
        matches!(self.module.types.get(e.ty), Some(HirType::Function { .. })).then_some(e.ty)
    }

    fn is_function_valued(&mut self, e: &HirExpr, ctx: &FunctionContext) -> bool {
        self.function_value_type(e, ctx).is_some()
    }

    /// `f >> g` → `{ val $f = f; val $g = g; \x..: $g($f(x..)) }`, and the
    /// backward form `f << g` → `{ val $f = f; val $g = g; \x..: $f($g(x..)) }`.
    /// Both operands are evaluated once, left to right, when the composition
    /// is built (as the interpreter does), and held in fresh temps so the
    /// closure never captures a user local that is written later
    /// (`f = f >> g`). The composition takes what its INNER function takes
    /// (the left operand of `>>`, the right one of `<<`), so
    /// `(add >> dbl)(a, b)` = `dbl(add(a, b))` (todo 1126).
    fn lower_compose(
        &mut self,
        left: HirExpr,
        right: HirExpr,
        backward: bool,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let n = ctx.locals.len();
        let left_fn_ty = self.function_value_type(&left, ctx);
        let right_fn_ty = self.function_value_type(&right, ctx);
        let inner_params: Option<Vec<TypeId>> = match (if backward { right_fn_ty } else { left_fn_ty })
            .and_then(|t| self.module.types.get(t))
        {
            Some(HirType::Function { params, .. }) => Some(params.clone()),
            _ => None,
        };
        let arity = inner_params.as_ref().map_or(1, |p| p.len().max(1));
        // A composition written into a function-typed slot (`f = a >> b`,
        // `val f: fn(i64) -> i64 = a >> b`) takes the slot's parameter types,
        // as a lambda does (todo 1110): the slot keeps ONE signature, and the
        // arguments are handed on to the inner function through its own
        // declared boundary.
        let expected_params: Option<Vec<TypeId>> = match self.expected_target_type.and_then(|t| self.module.types.get(t)) {
            Some(HirType::Function { params, .. }) if params.len() == arity => Some(params.clone()),
            _ => None,
        };
        let mut stmts = Vec::with_capacity(3);
        // A temp holding a function value is typed with its `fn(..)` type, so
        // the calls in the closure body go through a DECLARED signature (an
        // undeclared `ANY` boundary is refused by the JIT closure ABI).
        let mut bind = |name: String, value: HirExpr, fn_ty: Option<TypeId>, ctx: &mut FunctionContext| {
            let ty = fn_ty.unwrap_or(value.ty);
            let idx = ctx.add_local(name, ty, ast::Mutability::Immutable);
            stmts.push(HirStmt::Let {
                local_index: idx,
                ty,
                value: Some(value),
            });
        };
        let f_name = format!("$compose_f{n}");
        let g_name = format!("$compose_g{n}");
        bind(f_name.clone(), left, left_fn_ty, ctx);
        bind(g_name.clone(), right, right_fn_ty, ctx);

        let call = |callee: &str, args: Vec<Expr>| Expr::Call {
            callee: Box::new(Expr::Identifier(callee.to_string())),
            args: args.into_iter().map(|a| ast::Argument::new(None, a)).collect(),
        };
        let x_names: Vec<String> = (0..arity).map(|i| format!("$compose_x{n}_{i}")).collect();
        let xs: Vec<Expr> = x_names.iter().map(|x| Expr::Identifier(x.clone())).collect();
        let (inner, outer) = if backward { (&g_name, &f_name) } else { (&f_name, &g_name) };
        let body = call(outer, vec![call(inner, xs)]);
        let params: Vec<ast::LambdaParam> = x_names
            .into_iter()
            .map(|name| ast::LambdaParam { name, ty: None })
            .collect();
        // Otherwise the composed closure takes what the inner function takes,
        // when known.
        let param_types: Vec<TypeId> = expected_params.or(inner_params).unwrap_or_default();
        let lambda = if param_types.is_empty() {
            self.lower_lambda(&params, &body, false, ctx)?
        } else {
            self.lower_lambda_with_param_types(&params, &body, false, ctx, &param_types)?
        };
        // The composition is typed `fn(..)` for the same reason: a call
        // through the composed value is a declared boundary.
        let ty = lambda.ty;
        stmts.push(HirStmt::Expr(lambda));
        Ok(HirExpr {
            kind: HirExprKind::Block(stmts),
            ty,
        })
    }

    pub(super) fn lower_binary(
        &mut self,
        op: &ast::BinOp,
        left: &Expr,
        right: &Expr,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        self.check_unit_binary(op, left, right, ctx)?;
        let left_hir = Box::new(self.lower_expr(left, ctx)?);
        let right_hir = Box::new(self.lower_expr(right, ctx)?);
        // `>>` / `<<` are function composition when an operand is statically a
        // function value (`f >> g` = `\x: g(f(x))`, `f << g` = `\x: f(g(x))`,
        // the interpreter's rule); the parser always emits ShiftRight /
        // ShiftLeft, so this is the one place the two meanings are told apart.
        // Integer shifts never reach the desugar. An operand whose type is
        // unknown here (an unannotated parameter in the lenient run lane) is
        // NOT guessed to be a function: it stays a shift and is reported as an
        // uninferred use below (an error under SIMPLE_STRICT_ANY) — todo 1126.
        if matches!(op, ast::BinOp::ShiftRight | ast::BinOp::ShiftLeft | ast::BinOp::Compose)
            && (self.is_function_valued(&left_hir, ctx) || self.is_function_valued(&right_hir, ctx))
        {
            let backward = matches!(op, ast::BinOp::ShiftLeft);
            return self.lower_compose(*left_hir, *right_hir, backward, ctx);
        }
        self.reject_uninferred_operands(op, &left_hir, &right_hir, ctx)?;

        // Arithmetic / bitwise / ordered comparison on an UNNARROWED optional
        // scalar is rejected statically. There is no flow-sensitive narrowing
        // yet (`doc/05_design/language/type_system/flow_sensitive_narrowing_design.md`
        // is a PROPOSAL), so `v: i64?` stays optional inside `if v != nil:` —
        // the interpreter lane already fails such arithmetic closed at runtime
        // ("type mismatch: cannot convert enum to int"), while the JIT lane
        // silently computed on the tagged bit pattern (`42 << 3` printed 2688
        // == (42<<3)<<3). Failing the compile keeps the two lanes agreeing and
        // names the working idioms. Eq/NotEq/Is stay allowed: nil checks must
        // work on optionals.
        // Bug: doc/08_tracking/bug/optional_i64_return_payload_corruption_2026-08-31.md
        if matches!(
            op,
            ast::BinOp::Add
                | ast::BinOp::Sub
                | ast::BinOp::Mul
                | ast::BinOp::Div
                | ast::BinOp::Mod
                | ast::BinOp::Pow
                | ast::BinOp::BitAnd
                | ast::BinOp::BitOr
                | ast::BinOp::BitXor
                | ast::BinOp::ShiftLeft
                | ast::BinOp::ShiftRight
                | ast::BinOp::Lt
                | ast::BinOp::Gt
                | ast::BinOp::LtEq
                | ast::BinOp::GtEq
        ) && (self.optional_boxint_scalar_inner(left_hir.ty).is_some()
            || self.optional_boxint_scalar_inner(right_hir.ty).is_some())
        {
            return Err(LowerError::Unsupported(format!(
                "cannot apply `{:?}` to an optional value that has not been unwrapped; \
                 `if x != nil:` does not narrow `T?` to `T` — unwrap with `x ?? default`, \
                 `x.unwrap()`, or `if val v = x:` first",
                op
            )));
        }

        // `x == Some(y)` / `x != Some(y)` where exactly one side is a
        // payload-carrying `Some(...)` constructor. `Some(y)` builds a boxed
        // Option enum, but a `T?` produced by returning the bare value is the
        // FLAT tagged payload, so rt_native_eq compared a string (or int)
        // against an enum and answered false under the JIT while the
        // interpreter answered true. That made storage_roots/path_policy
        // validate_storage_containment (`_canonical_lexical(r) != Some(v)`)
        // report SymlinkEscape for every real root, failing every MCP caret_*
        // tool. Normalize both operands with `rt_unwrap_or_self` (payload for
        // the reserved Option enum id, identity otherwise) and compare as ANY,
        // so both sides take the same tagged rt_native_eq path. A RAW scalar
        // operand (`n == Some(5)` with `n: i64`) is boxed first so the
        // comparison sees two tagged words.
        //
        // An ABSENT subject (nil, or a boxed `None`) is never equal to any
        // `Some(...)`, whatever the payload: unwrapping both sides alone made
        // `none_text() == Some(nil)` compare nil with nil and answer true
        // (interpreter: false), so the subject is tested with `rt_is_none`
        // first. Both operands are bound to temps in source order, so each is
        // evaluated exactly once and `Some(f()) == g()` keeps f-before-g.
        if matches!(op, ast::BinOp::Eq | ast::BinOp::NotEq)
            && Self::is_some_constructor(&left_hir) != Self::is_some_constructor(&right_hir)
        {
            let normalize = |e: HirExpr| HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_unwrap_or_self".to_string(),
                    args: vec![e],
                },
                ty: TypeId::ANY,
            };
            let subject_is_left = Self::is_some_constructor(&right_hir);
            let left_tagged = self.box_scalar_into_tagged_result(TypeId::ANY, *left_hir);
            let right_tagged = self.box_scalar_into_tagged_result(TypeId::ANY, *right_hir);
            let left_idx = ctx.locals.len();
            ctx.add_local("$some_eq_left".to_string(), TypeId::ANY, ast::Mutability::Immutable);
            let right_idx = ctx.locals.len();
            ctx.add_local("$some_eq_right".to_string(), TypeId::ANY, ast::Mutability::Immutable);
            let local = |idx: usize| HirExpr {
                kind: HirExprKind::Local(idx),
                ty: TypeId::ANY,
            };
            let subject_idx = if subject_is_left { left_idx } else { right_idx };
            let is_none = HirExpr {
                kind: HirExprKind::BuiltinCall {
                    name: "rt_is_none".to_string(),
                    args: vec![local(subject_idx)],
                },
                ty: TypeId::BOOL,
            };
            let compare = HirExpr {
                kind: HirExprKind::Binary {
                    op: (*op).into(),
                    left: Box::new(normalize(local(left_idx))),
                    right: Box::new(normalize(local(right_idx))),
                },
                ty: TypeId::BOOL,
            };
            let body = HirExpr {
                kind: HirExprKind::If {
                    condition: Box::new(is_none),
                    then_branch: Box::new(HirExpr {
                        kind: HirExprKind::Bool(matches!(op, ast::BinOp::NotEq)),
                        ty: TypeId::BOOL,
                    }),
                    else_branch: Some(Box::new(compare)),
                },
                ty: TypeId::BOOL,
            };
            return Ok(HirExpr {
                kind: HirExprKind::LetIn {
                    local_idx: left_idx,
                    value: Box::new(left_tagged),
                    body: Box::new(HirExpr {
                        kind: HirExprKind::LetIn {
                            local_idx: right_idx,
                            value: Box::new(right_tagged),
                            body: Box::new(body),
                        },
                        ty: TypeId::BOOL,
                    }),
                },
                ty: TypeId::BOOL,
            });
        }

        // `opt == scalar` / `opt != scalar` where one side is an optional
        // scalar (`bool?`/`i64?`, a tagged `Pointer<T>` slot, also what `.?`
        // yields in value position) and the other a RAW scalar of the same
        // width class. Comparing the tagged word against the raw one made
        // `bool_false().? == false` and `ki() == 5` answer false under the JIT
        // while the interpreter answers true (it bridges `Some(x)` vs `x`).
        // Box the raw side into the tagged form and compare both as ANY via the
        // runtime's tagged equality: absent (None) never equals a boxed
        // scalar, so `None == false` stays false and `None != true` stays true.
        // Bug: doc/08_tracking/bug/seed_optional_query_comparison_divergence_2026-08-16.md
        if matches!(op, ast::BinOp::Eq | ast::BinOp::NotEq) {
            let left_opt = self.optional_tagged_scalar_inner(left_hir.ty).is_some();
            let right_opt = self.optional_tagged_scalar_inner(right_hir.ty).is_some();
            if left_opt != right_opt {
                let raw_ty = if left_opt {
                    right_hir.ty
                } else {
                    left_hir.ty
                };
                if raw_ty == TypeId::BOOL || Self::is_int_scalar(raw_ty) {
                    let normalize = |e: HirExpr| HirExpr {
                        kind: HirExprKind::BuiltinCall {
                            name: "rt_unwrap_or_self".to_string(),
                            args: vec![e],
                        },
                        ty: TypeId::ANY,
                    };
                    let left_tagged = self.box_scalar_into_tagged_result(TypeId::ANY, *left_hir);
                    let right_tagged = self.box_scalar_into_tagged_result(TypeId::ANY, *right_hir);
                    return Ok(HirExpr {
                        kind: HirExprKind::Binary {
                            op: (*op).into(),
                            left: Box::new(normalize(left_tagged)),
                            right: Box::new(normalize(right_tagged)),
                        },
                        ty: TypeId::BOOL,
                    });
                }
            }
        }

        // Type is determined by operands
        // For SIMD vectors, comparison returns a SIMD bool vector
        let ty = match op {
            ast::BinOp::Eq
            | ast::BinOp::NotEq
            | ast::BinOp::Lt
            | ast::BinOp::Gt
            | ast::BinOp::LtEq
            | ast::BinOp::GtEq => {
                // For SIMD vectors, return a SIMD bool vector
                if let Some(HirType::Simd { lanes, .. }) = self.module.types.get(left_hir.ty) {
                    let lanes = *lanes;
                    self.module.types.register(HirType::Simd {
                        lanes,
                        element: TypeId::BOOL,
                    })
                } else {
                    TypeId::BOOL
                }
            }
            // `NotIn` belongs here with `In`: leaving it out fell through to
            // `left_hir.ty`, so `"zzz" not in hay` was typed TEXT and printing
            // it decoded the raw 0/1 as a heap handle ("nil"/"0"). Branching
            // still worked, which is why this hid behind `if x not in y`.
            ast::BinOp::And | ast::BinOp::Or | ast::BinOp::Is | ast::BinOp::In | ast::BinOp::NotIn => TypeId::BOOL,
            // `x |> f` is `f(x)`: its type is f's result, not the operand's
            // (`3 |> mk` where `mk` returns a closure is function-typed, so a
            // local bound to it stays callable -- todo 1110).
            ast::BinOp::PipeForward => match self.module.types.get(right_hir.ty) {
                Some(HirType::Function { ret, .. }) => *ret,
                _ => left_hir.ty,
            },
            // `u8 << n` / `u16 << n` promote to a 64-bit int (as the
            // interpreter does); typing it as the narrow LHS truncated `b0 << 8` to 0.
            ast::BinOp::ShiftLeft if matches!(left_hir.ty, TypeId::U8 | TypeId::U16) => TypeId::I64,
            // `int * text` is repetition (MIR -> rt_string_repeat), so it is
            // TEXT; falling through to `left_hir.ty` typed `3 * "ab"` as i64.
            // (`text * int` already gets TEXT from the left operand.)
            ast::BinOp::Mul
                if right_hir.ty == TypeId::STRING
                    && matches!(
                        left_hir.ty,
                        TypeId::I8
                            | TypeId::I16
                            | TypeId::I32
                            | TypeId::I64
                            | TypeId::U8
                            | TypeId::U16
                            | TypeId::U32
                            | TypeId::U64
                    ) =>
            {
                TypeId::STRING
            }
            // An arithmetic/bit op with an ANY operand has an ANY RESULT, because
            // `mir/lower/lowering_expr_ops.rs` deliberately RE-BOXES that result
            // (a consumer of an ANY value always decodes the tag-boxed form; see
            // seed_mir_any_binop_result_unboxed_2026-08-15.md). Typing the
            // expression from `left_hir.ty` alone lost that whenever the ANY
            // operand was on the RIGHT: `unbox_scalar_for_raw_slot` gates on this
            // very TypeId, so `return 1 + a.get(0)` in a `-> i64` fn saw `i64`,
            // skipped the unbox, and returned `v << 3`. Measured 2026-08-17:
            // `a.get(0)+1` -> 11 correct but `1+a.get(0)` -> 88 == 11<<3, and
            // likewise 100-a.get(0) -> 720, 2*a.get(0) -> 160, 100/a.get(0) -> 80.
            // ANY-on-the-left and ANY-on-both already yielded ANY here and were
            // correct, which is exactly the asymmetry this closes.
            //
            // Mirrors the MIR guard precisely: that band-aid only unboxes/re-boxes
            // when the concrete side is a numeric scalar, so `"s" + any_value`
            // (string concat) is NOT covered there and must NOT be retyped here.
            _ if Self::numeric_op_any_right_is_any(left_hir.ty, right_hir.ty) => TypeId::ANY,
            // NUMERIC PROMOTION. Falling through to `left_hir.ty` typed
            // `x * 1.5` as I64 whenever `x` was an integer — including every
            // untyped lambda parameter, which `lower_lambda` defaults to I64.
            // Codegen's binary arm already coerces a mixed int/float pair to
            // FLOAT (see the float-vs-nil note in
            // `mir/lower/lowering_expr_ops.rs`), so the HIR type was a plain
            // lie about the machine value: the expression computes an f64 and
            // claimed i64. That lie is what made the JIT closure ABI
            // unimplementable — no value encoding at an indirect-call boundary
            // can be correct when the declared result type disagrees with the
            // register class actually produced. See
            // `doc/08_tracking/bug/seed_jit_coverage_self_hosted_compiler_2026-08-21.md`.
            //
            // Scoped deliberately: only when BOTH sides are numeric scalars and
            // exactly one is a float, so string concat (`"s" + n`), ANY operands
            // (handled above) and non-scalar operands are untouched.
            _ if Self::is_float_scalar(right_hir.ty) && Self::is_int_scalar(left_hir.ty) => right_hir.ty,
            _ if Self::is_float_scalar(left_hir.ty) && Self::is_int_scalar(right_hir.ty) => left_hir.ty,
            _ => left_hir.ty,
        };

        let mut lowered = HirExpr {
            kind: HirExprKind::Binary {
                op: (*op).into(),
                left: left_hir,
                right: right_hir,
            },
            ty,
        };
        // VALUE-POSITION `and`/`or` FIX (JIT short-circuit, 2026-11-28).
        //
        // `and`/`or` return a bool and decide purely on each operand's
        // presence/truthiness (the interpreter's `BinOp::And`/`BinOp::Or`
        // always yield `Value::Bool`). An operand written `x.?` is therefore a
        // condition here exactly as in an `if` test, but `lower_condition`
        // never sees this subtree — it is VALUE position (`val c = a.? and b`),
        // so `lower_exists_check` yields the `T?` word whose absent arm is the
        // canonical nil sentinel `3` (non-zero, `lower_nil_expr`). The MIR
        // short-circuit lowering (`mir/lower/lowering_expr_ops.rs
        // lower_short_circuit_logical`) branches on that raw word with a
        // `!= 0` test, so an ABSENT `x.?` read as TRUTHY: the RHS was
        // evaluated regardless (`config.profile.? and config.profile.unwrap()`
        // crashed fail-closed on `unwrap` for a warning-free lint target on
        // the forced-JIT lane; any side-effecting RHS would also have run).
        // Coerce each `.?` operand to the same `rt_is_present` bool predicate
        // condition position gets (`coerce_exists_value_to_bool_in_place`
        // recurses only through and/or/not/if/block shapes, so a `.?` used as
        // a VALUE deeper inside an operand — `a and b.? + 1 > 2` — keeps its
        // payload form). Mirrors the existing `not x.?` fix in `lower_unary`.
        if matches!(op, ast::BinOp::And | ast::BinOp::Or) {
            Self::coerce_exists_value_to_bool_in_place(&mut lowered);
        }
        Ok(lowered)
    }

    /// Lower a unary operation to HIR
    ///
    /// Handles negation, not, reference, and dereference operations.
    /// References create pointer types with appropriate capabilities.
    pub(super) fn lower_unary(
        &mut self,
        op: &ast::UnaryOp,
        operand: &Expr,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        // `not x.?` negates PRESENCE, as the interpreter does; negating the
        // value-position payload made `not Some(0).?` true on the JIT
        // (seed_jit_dotq_coalesce_parity_2026-11-06).
        let operand_hir = if matches!(op, ast::UnaryOp::Not) && matches!(operand, Expr::ExistsCheck(_)) {
            Box::new(self.lower_condition(operand, ctx)?)
        } else {
            Box::new(self.lower_expr(operand, ctx)?)
        };
        let ty = match op {
            ast::UnaryOp::Not => TypeId::BOOL,
            ast::UnaryOp::Ref | ast::UnaryOp::RefMut => {
                let kind = if *op == ast::UnaryOp::RefMut {
                    PointerKind::BorrowMut
                } else {
                    PointerKind::Borrow
                };
                // RefMut (&mut) requires Exclusive capability, Ref (&) uses Shared
                let capability = if *op == ast::UnaryOp::RefMut {
                    ReferenceCapability::Exclusive
                } else {
                    ReferenceCapability::Shared
                };
                let ptr_type = HirType::Pointer {
                    kind,
                    capability,
                    inner: operand_hir.ty,
                };
                self.module.types.register(ptr_type)
            }
            ast::UnaryOp::Deref => {
                // Look up inner type from pointer type
                self.get_deref_type(operand_hir.ty)?
            }
            ast::UnaryOp::Move => {
                // Move operator preserves the operand's type
                operand_hir.ty
            }
            _ => operand_hir.ty,
        };

        match op {
            ast::UnaryOp::Ref | ast::UnaryOp::RefMut => {
                // Check aliasing rules for exclusive/isolated capabilities
                if *op == ast::UnaryOp::RefMut {
                    if let Some(id) = self.get_expr_ref_id(&operand_hir) {
                        // Check if we can acquire exclusive capability
                        self.capability_env.can_acquire(id, ReferenceCapability::Exclusive)?;
                        // Acquire the capability to track it
                        self.capability_env.acquire(id, ReferenceCapability::Exclusive);
                    }
                }
                Ok(HirExpr {
                    kind: HirExprKind::Ref(operand_hir),
                    ty,
                })
            }
            ast::UnaryOp::Deref => Ok(HirExpr {
                kind: HirExprKind::Deref(operand_hir),
                ty,
            }),
            ast::UnaryOp::Move => {
                // Move is a semantic marker - just return the operand
                // The semantic check happens in stmt_lowering
                Ok(*operand_hir)
            }
            _ => Ok(HirExpr {
                kind: HirExprKind::Unary {
                    op: (*op).into(),
                    operand: operand_hir,
                },
                ty,
            }),
        }
    }

    /// Lower a cast expression to HIR
    ///
    /// Handles type cast expressions like `expr as i64`.
    /// Supports casting between numeric types (int/float).
    pub(super) fn lower_cast(
        &mut self,
        expr: &Expr,
        target_type: &ast::Type,
        ctx: &mut FunctionContext,
    ) -> LowerResult<HirExpr> {
        let expr_hir = Box::new(self.lower_expr(expr, ctx)?);
        let target = self.resolve_type(target_type)?;

        // `T? as <numeric>` outside `unsafe` is a type error, never a value.
        // Both engines produced a silent wrong number for it: the interpreter
        // cast the boxed `Option.Some` payload to its variant ORDINAL (0) and
        // the JIT reinterpreted the heap word. Per nil-only-in-unsafe
        // (ERR-01) an optional must be narrowed with `?? default`, `if val`,
        // or `match` before it is used as `T`. The message carries the
        // `SIMPLE_JIT_STRICT:` marker so the driver's JIT catch site cannot
        // launder it into an interpreter fallback (exec_core.rs
        // `jit_failure_must_propagate`).
        // Bug: optional_as_cast_yields_zero_2026_11_09.
        if ctx.unsafe_depth == 0 && Self::is_numeric_type_id(target) && self.is_optional_source_type(expr_hir.ty) {
            return Err(LowerError::OptionalCast {
                target: self.type_display_name(target),
            });
        }

        Ok(HirExpr {
            kind: HirExprKind::Cast { expr: expr_hir, target },
            ty: target,
        })
    }

    /// Primitive int / float target of an `as` cast.
    pub(crate) fn is_numeric_type_id(ty: TypeId) -> bool {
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

    /// `T?` in either of its two HIR spellings: the registry's optional id
    /// (`register_optional`, from `T?`) or the builtin `Option<T>` enum.
    pub(super) fn is_optional_source_type(&self, ty: TypeId) -> bool {
        if self.module.types.optional_inner(ty).is_some() {
            return true;
        }
        matches!(self.module.types.get(ty), Some(HirType::Enum { name, .. }) if name == "Option")
    }

    fn type_display_name(&self, ty: TypeId) -> String {
        match self.module.types.get(ty) {
            Some(HirType::Int { bits, signedness }) => {
                format!("{}{bits}", if matches!(signedness, Signedness::Signed) { "i" } else { "u" })
            }
            Some(HirType::Float { bits }) => format!("f{bits}"),
            Some(other) => format!("{other:?}"),
            None => format!("{ty:?}"),
        }
    }
}
