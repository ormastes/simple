/// LLVM instruction compilation - binary ops, unary ops, terminators, coverage
use super::LlvmBackend;
use crate::error::{codes, CompileError, ErrorContext};

#[cfg(feature = "llvm")]
use inkwell::builder::Builder;
#[cfg(feature = "llvm")]
use inkwell::module::Module;
#[cfg(feature = "llvm")]
use inkwell::IntPredicate;

impl LlvmBackend {
    #[cfg(feature = "llvm")]
    fn tagged_bool_const(&self, value: bool) -> inkwell::values::IntValue<'static> {
        let bits = if value { 11u64 } else { 19u64 };
        self.runtime_int_type().const_int(bits, false)
    }

    #[cfg(feature = "llvm")]
    fn scalar_bool_from_i1(
        &self,
        cond: inkwell::values::IntValue<'static>,
        builder: &Builder<'static>,
    ) -> Result<inkwell::values::IntValue<'static>, CompileError> {
        // Native MIR booleans use raw 0/1. Tag only at explicit runtime
        // boxing boundaries, consistently with constants and payload unboxing.
        builder
            .build_int_z_extend(cond, self.runtime_int_type(), "scalar_bool")
            .map_err(|e| crate::error::factory::llvm_build_failed("bool zero extend", &e))
    }

    #[cfg(feature = "llvm")]
    fn runtime_int_truthy_i1(
        &self,
        value: inkwell::values::IntValue<'static>,
        builder: &Builder<'static>,
    ) -> Result<inkwell::values::IntValue<'static>, CompileError> {
        let rv_type = self.runtime_int_type();
        let value = if value.get_type().get_bit_width() < rv_type.get_bit_width() {
            builder
                .build_int_z_extend(value, rv_type, "truthy_zext")
                .map_err(|e| crate::error::factory::llvm_build_failed("zext", &e))?
        } else if value.get_type().get_bit_width() > rv_type.get_bit_width() {
            builder
                .build_int_truncate(value, rv_type, "truthy_trunc")
                .map_err(|e| crate::error::factory::llvm_build_failed("trunc", &e))?
        } else {
            value
        };
        let zero = rv_type.const_zero();
        let false_val = self.tagged_bool_const(false);
        let nil_val = rv_type.const_int(3, false);
        let is_zero = builder
            .build_int_compare(IntPredicate::EQ, value, zero, "is_zero")
            .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?;
        let is_false = builder
            .build_int_compare(IntPredicate::EQ, value, false_val, "is_false")
            .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?;
        let is_nil = builder
            .build_int_compare(IntPredicate::EQ, value, nil_val, "is_nil")
            .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?;
        let zero_or_false = builder
            .build_or(is_zero, is_false, "zero_or_false")
            .map_err(|e| crate::error::factory::llvm_build_failed("build_or", &e))?;
        builder
            .build_or(zero_or_false, is_nil, "falsy")
            .map_err(|e| crate::error::factory::llvm_build_failed("build_or", &e))
            .and_then(|falsy| {
                builder
                    .build_not(falsy, "truthy")
                    .map_err(|e| crate::error::factory::llvm_build_failed("build_not", &e))
            })
    }

    #[cfg(feature = "llvm")]
    fn scalar_bool_from_runtime_truthiness(
        &self,
        value: inkwell::values::IntValue<'static>,
        builder: &Builder<'static>,
    ) -> Result<inkwell::values::IntValue<'static>, CompileError> {
        let truthy = self.runtime_int_truthy_i1(value, builder)?;
        self.scalar_bool_from_i1(truthy, builder)
    }

    #[cfg(feature = "llvm")]
    fn normalize_integer_width(
        &self,
        value: inkwell::values::IntValue<'static>,
        bits: u32,
        signed: bool,
        builder: &Builder<'static>,
    ) -> Result<inkwell::values::IntValue<'static>, CompileError> {
        let rv_type = self.runtime_int_type();
        let rv_width = rv_type.get_bit_width();
        if bits >= rv_width {
            return Ok(value);
        }

        if signed {
            let narrow_type = match bits {
                8 => self.context_ref().i8_type(),
                16 => self.context_ref().i16_type(),
                32 => self.context_ref().i32_type(),
                _ => return Ok(value),
            };
            let narrowed = builder
                .build_int_truncate(value, narrow_type, "narrow_signed")
                .map_err(|e| crate::error::factory::llvm_build_failed("narrow signed", &e))?;
            builder
                .build_int_s_extend(narrowed, rv_type, "sext_narrow")
                .map_err(|e| crate::error::factory::llvm_build_failed("sext narrow", &e))
        } else {
            let mask = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
            builder
                .build_and(value, rv_type.const_int(mask, false), "mask_unsigned")
                .map_err(|e| crate::error::factory::llvm_build_failed("mask unsigned", &e))
        }
    }

    /// Ordering compares go through the dynamic, tag-aware `rt_native_cmp`
    /// only when a side is statically ANY and neither side is proven numeric.
    /// An UNTYPED operand (`None`) is not ANY: in this backend ints are raw
    /// i64, and many int-producing MIR values carry no vreg type (e.g. a
    /// `Call rt_array_len` dest). Routing `None` to rt_native_cmp compared raw
    /// 1 and 2 as tagged values, so `while i < raw.len()` stopped early. The
    /// stage-2 CLI then dropped its whole argv and fell into the REPL
    /// (bootstrap41, 2026-09-25).
    #[cfg(feature = "llvm")]
    fn ordering_needs_dynamic_cmp(lhs: Option<crate::hir::TypeId>, rhs: Option<crate::hir::TypeId>) -> bool {
        use crate::hir::TypeId;
        let numeric = |t: Option<TypeId>| t.is_some_and(Self::is_native_scalar_equality_type);
        (lhs == Some(TypeId::ANY) || rhs == Some(TypeId::ANY)) && !numeric(lhs) && !numeric(rhs)
    }

    #[cfg(feature = "llvm")]
    fn is_native_scalar_equality_type(ty: crate::hir::TypeId) -> bool {
        use crate::hir::TypeId;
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
                | TypeId::NIL
        )
    }

    /// Compile a binary operation
    ///
    /// `lhs_signed` indicates whether the left operand has a signed type.
    /// When `None`, defaults to signed (`true`) for `ShiftRight` since signed
    /// integers are far more common in practice.
    #[cfg(feature = "llvm")]
    pub(super) fn compile_binop(
        &self,
        op: crate::hir::BinOp,
        left: inkwell::values::BasicValueEnum<'static>,
        right: inkwell::values::BasicValueEnum<'static>,
        builder: &Builder<'static>,
        module: &Module<'static>,
        lhs_signed: Option<bool>,
        lhs_type: Option<crate::hir::TypeId>,
        rhs_type: Option<crate::hir::TypeId>,
    ) -> Result<inkwell::values::BasicValueEnum<'static>, CompileError> {
        use crate::hir::{BinOp, TypeId};

        // Both operands must be the same type
        match (left, right) {
            (inkwell::values::BasicValueEnum::IntValue(l), inkwell::values::BasicValueEnum::IntValue(r)) => {
                // Ensure both operands have the same bit width as RuntimeValue
                let rv_type = self.runtime_int_type();
                let i64_type = rv_type; // alias for compatibility (i32 on freestanding 32-bit targets, i64 otherwise)
                let rv_width = rv_type.get_bit_width();
                let use_sext_l = (matches!(op, BinOp::ShiftRight) && lhs_signed.unwrap_or(true))
                    || (matches!(op, BinOp::Div | BinOp::Mod) && lhs_signed == Some(true));
                let use_sext_r = matches!(op, BinOp::Div | BinOp::Mod)
                    && matches!(rhs_type, Some(TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64));
                let l = if l.get_type().get_bit_width() < rv_width {
                    if use_sext_l {
                        builder
                            .build_int_s_extend(l, rv_type, "sext_l")
                            .map_err(|e| crate::error::factory::llvm_build_failed("sext", &e))?
                    } else {
                        builder
                            .build_int_z_extend(l, rv_type, "zext_l")
                            .map_err(|e| crate::error::factory::llvm_build_failed("zext", &e))?
                    }
                } else if l.get_type().get_bit_width() > rv_width {
                    builder
                        .build_int_truncate(l, rv_type, "trunc_l")
                        .map_err(|e| crate::error::factory::llvm_build_failed("trunc", &e))?
                } else {
                    l
                };
                let r = if r.get_type().get_bit_width() < rv_width {
                    if use_sext_r {
                        builder
                            .build_int_s_extend(r, rv_type, "sext_r")
                            .map_err(|e| crate::error::factory::llvm_build_failed("sext", &e))?
                    } else {
                        builder
                            .build_int_z_extend(r, rv_type, "zext_r")
                            .map_err(|e| crate::error::factory::llvm_build_failed("zext", &e))?
                    }
                } else if r.get_type().get_bit_width() > rv_width {
                    builder
                        .build_int_truncate(r, rv_type, "trunc_r")
                        .map_err(|e| crate::error::factory::llvm_build_failed("trunc", &e))?
                } else {
                    r
                };

                // One unsigned operand makes ordering unsigned; division and
                // remainder are unsigned only when either side is `u64` or both
                // sides are unsigned (narrow u8/u16/u32 beside signed widen by
                // value to signed 64-bit, matching Cranelift and interpreter).
                let is_unsigned = |ty| matches!(ty, Some(TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64));
                let is_signed = |ty| matches!(ty, Some(TypeId::I8 | TypeId::I16 | TypeId::I32 | TypeId::I64));
                let either_unsigned = is_unsigned(lhs_type) || is_unsigned(rhs_type);
                let unsigned_div_mod = lhs_type == Some(TypeId::U64)
                    || rhs_type == Some(TypeId::U64)
                    || (is_unsigned(lhs_type) && is_unsigned(rhs_type));
                // A negative signed operand is below every unsigned value and
                // equal to none, so a mixed comparison has a fixed answer then.
                let fix_mixed_sign = |cmp: inkwell::values::IntValue<'static>| -> Result<inkwell::values::IntValue<'static>, CompileError> {
                    let (signed_side, answer) = if is_signed(lhs_type) && is_unsigned(rhs_type) {
                        (l, matches!(op, BinOp::Lt | BinOp::LtEq | BinOp::NotEq))
                    } else if is_unsigned(lhs_type) && is_signed(rhs_type) {
                        (r, matches!(op, BinOp::Gt | BinOp::GtEq | BinOp::NotEq))
                    } else {
                        return Ok(cmp);
                    };
                    let negative = builder
                        .build_int_compare(IntPredicate::SLT, signed_side, i64_type.const_zero(), "neg")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?;
                    let answer = self.context_ref().bool_type().const_int(answer as u64, false);
                    builder
                        .build_select(negative, answer, cmp, "mixed_sign")
                        .map(|v| v.into_int_value())
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_select", &e))
                };
                let native_scalar_eq = lhs_type.zip(rhs_type).is_some_and(|(lhs, rhs)| {
                    Self::is_native_scalar_equality_type(lhs) && Self::is_native_scalar_equality_type(rhs)
                });
                let result = match op {
                    BinOp::Add => builder
                        .build_int_add(l, r, "add")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_int_add", &e))?,
                    BinOp::Sub => builder
                        .build_int_sub(l, r, "sub")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_int_sub", &e))?,
                    BinOp::Mul => builder
                        .build_int_mul(l, r, "mul")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_int_mul", &e))?,
                    BinOp::Div if unsigned_div_mod => builder
                        .build_int_unsigned_div(l, r, "udiv")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_int_unsigned_div", &e))?,
                    BinOp::Div => builder
                        .build_int_signed_div(l, r, "div")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_int_signed_div", &e))?,
                    BinOp::Eq => {
                        let cmp = if native_scalar_eq {
                            let cmp = builder
                                .build_int_compare(IntPredicate::EQ, l, r, "eq")
                                .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?;
                            fix_mixed_sign(cmp)?
                        } else {
                            // Use rt_native_eq for safe equality (handles mixed raw int / tagged string)
                            let rt_func = module.get_function("rt_native_eq").unwrap_or_else(|| {
                                let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
                                module.add_function("rt_native_eq", fn_type, None)
                            });
                            let call_site = builder
                                .build_call(rt_func, &[l.into(), r.into()], "eq")
                                .map_err(|e| crate::error::factory::llvm_build_failed("rt_native_eq", &e))?;
                            let raw = call_site
                                .try_as_basic_value()
                                .basic()
                                .unwrap_or_else(|| i64_type.const_int(0, false).into())
                                .into_int_value();
                            builder
                                .build_int_compare(IntPredicate::NE, raw, i64_type.const_zero(), "eq_bool")
                                .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?
                        };
                        self.scalar_bool_from_i1(cmp, builder)?
                    }
                    BinOp::NotEq => {
                        let cmp = if native_scalar_eq {
                            let cmp = builder
                                .build_int_compare(IntPredicate::NE, l, r, "neq")
                                .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?;
                            fix_mixed_sign(cmp)?
                        } else {
                            // Use rt_native_neq for safe inequality
                            let rt_func = module.get_function("rt_native_neq").unwrap_or_else(|| {
                                let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
                                module.add_function("rt_native_neq", fn_type, None)
                            });
                            let call_site = builder
                                .build_call(rt_func, &[l.into(), r.into()], "neq")
                                .map_err(|e| crate::error::factory::llvm_build_failed("rt_native_neq", &e))?;
                            let raw = call_site
                                .try_as_basic_value()
                                .basic()
                                .unwrap_or_else(|| i64_type.const_int(0, false).into())
                                .into_int_value();
                            builder
                                .build_int_compare(IntPredicate::NE, raw, i64_type.const_zero(), "neq_bool")
                                .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?
                        };
                        self.scalar_bool_from_i1(cmp, builder)?
                    }
                    BinOp::Is => {
                        let cmp = builder
                            .build_int_compare(IntPredicate::EQ, l, r, "is")
                            .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?;
                        self.scalar_bool_from_i1(cmp, builder)?
                    }
                    BinOp::Lt | BinOp::LtEq | BinOp::Gt | BinOp::GtEq => {
                        // P0 fix (2026-09-25, Package B): mirror the cranelift
                        // backend's `instr/core.rs:395-457` guard order, which
                        // this LLVM backend never had. Previously this arm
                        // always emitted a raw `icmp` on the two tagged i64
                        // operands regardless of static type -- correct for
                        // proven-numeric operands (tagged ints/bools/chars
                        // compare correctly as raw integers) but WRONG for
                        // text or unknown/ANY operands, where it compared
                        // string handle/pointer values (address order) or
                        // arbitrary tag bits instead of content. See
                        // doc/08_tracking/bug/ (native_defect_systemic_plan
                        // class 1: `codegen/llvm/instructions.rs:271-290`).
                        let is_text = matches!(lhs_type, Some(TypeId::STRING)) || matches!(rhs_type, Some(TypeId::STRING));
                        let cmp = if is_text {
                            // Text-typed (statically known on at least one
                            // side, mirrors `vreg_is_text` in cranelift):
                            // strcmp-style ordering via rt_text_cmp_any,
                            // never a raw pointer/handle compare.
                            let rt_func = module.get_function("rt_text_cmp_any").unwrap_or_else(|| {
                                let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
                                module.add_function("rt_text_cmp_any", fn_type, None)
                            });
                            let call_site = builder
                                .build_call(rt_func, &[l.into(), r.into()], "text_cmp")
                                .map_err(|e| crate::error::factory::llvm_build_failed("rt_text_cmp_any", &e))?;
                            let raw = call_site
                                .try_as_basic_value()
                                .basic()
                                .unwrap_or_else(|| i64_type.const_int(0, false).into())
                                .into_int_value();
                            let zero = i64_type.const_zero();
                            let pred = match op {
                                BinOp::Lt => IntPredicate::SLT,
                                BinOp::LtEq => IntPredicate::SLE,
                                BinOp::Gt => IntPredicate::SGT,
                                BinOp::GtEq => IntPredicate::SGE,
                                _ => unreachable!(),
                            };
                            builder
                                .build_int_compare(pred, raw, zero, "text_cmp_bool")
                                .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?
                        } else if Self::ordering_needs_dynamic_cmp(lhs_type, rhs_type) {
                            // Neither operand is PROVEN numeric (int/bool/
                            // char) by static type -- could be ANY, an
                            // untyped placeholder, a runtime-produced text
                            // value whose vreg type wasn't threaded, etc.
                            // Fall back to the dynamic, tag-aware
                            // rt_native_cmp (the ordering counterpart of
                            // rt_native_eq/rt_native_neq, which this exact
                            // arm already uses for Eq/NotEq above), rather
                            // than assuming raw-integer semantics.
                            let rt_func = module.get_function("rt_native_cmp").unwrap_or_else(|| {
                                let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
                                module.add_function("rt_native_cmp", fn_type, None)
                            });
                            let call_site = builder
                                .build_call(rt_func, &[l.into(), r.into()], "native_cmp")
                                .map_err(|e| crate::error::factory::llvm_build_failed("rt_native_cmp", &e))?;
                            let raw = call_site
                                .try_as_basic_value()
                                .basic()
                                .unwrap_or_else(|| i64_type.const_int(0, false).into())
                                .into_int_value();
                            let zero = i64_type.const_zero();
                            let pred = match op {
                                BinOp::Lt => IntPredicate::SLT,
                                BinOp::LtEq => IntPredicate::SLE,
                                BinOp::Gt => IntPredicate::SGT,
                                BinOp::GtEq => IntPredicate::SGE,
                                _ => unreachable!(),
                            };
                            builder
                                .build_int_compare(pred, raw, zero, "native_cmp_bool")
                                .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?
                        } else if either_unsigned {
                            let pred = match op {
                                BinOp::Lt => IntPredicate::ULT,
                                BinOp::LtEq => IntPredicate::ULE,
                                BinOp::Gt => IntPredicate::UGT,
                                BinOp::GtEq => IntPredicate::UGE,
                                _ => unreachable!(),
                            };
                            let unsigned = builder
                                .build_int_compare(pred, l, r, "ucmp")
                                .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?;
                            fix_mixed_sign(unsigned)?
                        } else {
                            // Fast path unchanged: both operands PROVEN
                            // numeric by static type -- raw icmp on the
                            // tagged i64 representation, no runtime call, no
                            // perf regression vs. before this fix.
                            let pred = match op {
                                BinOp::Lt => IntPredicate::SLT,
                                BinOp::LtEq => IntPredicate::SLE,
                                BinOp::Gt => IntPredicate::SGT,
                                BinOp::GtEq => IntPredicate::SGE,
                                _ => unreachable!(),
                            };
                            builder
                                .build_int_compare(pred, l, r, "cmp")
                                .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?
                        };
                        self.scalar_bool_from_i1(cmp, builder)?
                    }
                    BinOp::Mod if unsigned_div_mod => builder
                        .build_int_unsigned_rem(l, r, "umod")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_int_unsigned_rem", &e))?,
                    BinOp::Mod => builder
                        .build_int_signed_rem(l, r, "mod")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_int_signed_rem", &e))?,
                    BinOp::And => {
                        let l_truth = self.runtime_int_truthy_i1(l, builder)?;
                        let r_truth = self.runtime_int_truthy_i1(r, builder)?;
                        let both = builder
                            .build_and(l_truth, r_truth, "and")
                            .map_err(|e| crate::error::factory::llvm_build_failed("build_and", &e))?;
                        self.scalar_bool_from_i1(both, builder)?
                    }
                    BinOp::Or => {
                        let l_truth = self.runtime_int_truthy_i1(l, builder)?;
                        let r_truth = self.runtime_int_truthy_i1(r, builder)?;
                        let either = builder
                            .build_or(l_truth, r_truth, "or")
                            .map_err(|e| crate::error::factory::llvm_build_failed("build_or", &e))?;
                        self.scalar_bool_from_i1(either, builder)?
                    }
                    BinOp::BitAnd => builder
                        .build_and(l, r, "bitand")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_and", &e))?,
                    BinOp::BitOr => builder
                        .build_or(l, r, "bitor")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_or", &e))?,
                    BinOp::BitXor => builder
                        .build_xor(l, r, "bitxor")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_xor", &e))?,
                    BinOp::ShiftLeft => builder
                        .build_left_shift(l, r, "shl")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_left_shift", &e))?,
                    BinOp::ShiftRight => {
                        let use_signed = lhs_signed.unwrap_or(true);
                        builder
                            .build_right_shift(l, r, use_signed, "shr")
                            .map_err(|e| crate::error::factory::llvm_build_failed("build_right_shift", &e))?
                    }
                    BinOp::Compose => builder
                        .build_right_shift(l, r, false, "shr")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_right_shift", &e))?,
                    BinOp::Pow => self.build_int_pow(l, r, !is_unsigned(rhs_type), builder, module)?,
                    // Operators that require runtime support — return first operand as fallback.
                    // MIR `In`/`NotIn` never reach here: the MirInst::BinOp dispatch in
                    // functions.rs lowers them via `build_membership_binop` (rt_contains).
                    // Returning `l` for them was seed_llvm_in_operator_result_is_wrong_bool_2026-12-24.
                    BinOp::In | BinOp::NotIn | BinOp::MatMul | BinOp::Parallel => l,
                    _ => return Err(crate::error::factory::unsupported_operation("integer binop", &op)),
                };
                let result = match op {
                    BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Mod
                    | BinOp::Pow
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
                    | BinOp::ShiftLeft
                    | BinOp::ShiftRight
                    | BinOp::Compose => {
                        let mixed_narrow_signed_div = matches!(op, BinOp::Div | BinOp::Mod)
                            && ((matches!(lhs_type, Some(TypeId::U8 | TypeId::U16 | TypeId::U32))
                                && is_signed(rhs_type))
                                || (matches!(lhs_type, Some(TypeId::I8 | TypeId::I16 | TypeId::I32))
                                    && matches!(rhs_type, Some(TypeId::U8 | TypeId::U16 | TypeId::U32))));
                        if mixed_narrow_signed_div {
                            result
                        } else {
                            match lhs_type {
                                Some(TypeId::I8) => self.normalize_integer_width(result, 8, true, builder)?,
                                Some(TypeId::I16) => self.normalize_integer_width(result, 16, true, builder)?,
                                Some(TypeId::I32) | Some(TypeId::CHAR) => {
                                    self.normalize_integer_width(result, 32, true, builder)?
                                }
                                // HIR types `u8 << n` and `u16 << n` as i64.
                                Some(TypeId::U8 | TypeId::U16) if matches!(op, BinOp::ShiftLeft) => result,
                                Some(TypeId::U8) => self.normalize_integer_width(result, 8, false, builder)?,
                                Some(TypeId::U16) => self.normalize_integer_width(result, 16, false, builder)?,
                                Some(TypeId::U32) => self.normalize_integer_width(result, 32, false, builder)?,
                                _ => result,
                            }
                        }
                    }
                    _ => result,
                };
                Ok(result.into())
            }
            (inkwell::values::BasicValueEnum::FloatValue(l), inkwell::values::BasicValueEnum::FloatValue(r)) => {
                use inkwell::FloatPredicate;
                // Class 1 fix (2026-09-07): `inkwell::values::BasicValueEnum` only
                // distinguishes IntValue vs FloatValue, not f32 vs f64 — this arm
                // matches for BOTH widths, so l and r can legitimately disagree
                // (e.g. an f32 field feeding an f64 accumulator). LLVM's verifier
                // rejects mismatched-width float ops outright: "Both operands to
                // FCmp/[fadd|fsub|fmul|fdiv] instruction are not of the same
                // type!" — measured on dom_color.spl / color.spl /
                // helpers_text.spl once 9c67bd56fa4 started emitting real
                // FloatValue types for f64 locals instead of raw tagged i64.
                // Fix: widen the narrower (f32) side to f64 via build_float_ext.
                // Never truncate f64 -> f32 here — that would silently drop
                // precision to paper over a type mismatch.
                let f64_type = self.context_ref().f64_type();
                let (l, r) = if l.get_type() != r.get_type() {
                    let l = if l.get_type() == f64_type {
                        l
                    } else {
                        builder
                            .build_float_ext(l, f64_type, "fmix_ext_l")
                            .map_err(|e| crate::error::factory::llvm_build_failed("build_float_ext", &e))?
                    };
                    let r = if r.get_type() == f64_type {
                        r
                    } else {
                        builder
                            .build_float_ext(r, f64_type, "fmix_ext_r")
                            .map_err(|e| crate::error::factory::llvm_build_failed("build_float_ext", &e))?
                    };
                    (l, r)
                } else {
                    (l, r)
                };
                match op {
                    BinOp::Add => Ok(builder
                        .build_float_add(l, r, "fadd")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_float_add", &e))?
                        .into()),
                    BinOp::Sub => Ok(builder
                        .build_float_sub(l, r, "fsub")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_float_sub", &e))?
                        .into()),
                    BinOp::Mul => Ok(builder
                        .build_float_mul(l, r, "fmul")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_float_mul", &e))?
                        .into()),
                    BinOp::Div => Ok(builder
                        .build_float_div(l, r, "fdiv")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_float_div", &e))?
                        .into()),
                    // Float `%` is truncated (C fmod, sign of the dividend), matching
                    // the seed interpreter (interpreter/expr/ops.rs, BinOp::Mod, Rust `%`
                    // on f64/f32) and both `rt_any_mod` runtime twins
                    // (runtime/src/value/collections.rs, src/runtime/runtime_any_ops.c).
                    // The cranelift backend is floored instead; that divergence and the
                    // r == 0 behaviour (interpreter error vs NaN here) are an open owner
                    // decision, see doc/08_tracking/bug/
                    // seed_llvm_float_mod_unsupported_blocks_simple_core_archive_2026-11-22.md.
                    // Without this arm `src/runtime/simple_core/core_any_ops.spl:94` failed
                    // with `Unsupported float binop: Mod`.
                    BinOp::Mod => Ok(builder
                        .build_float_rem(l, r, "frem")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_float_rem", &e))?
                        .into()),
                    BinOp::Eq | BinOp::NotEq | BinOp::Is | BinOp::Lt | BinOp::Gt | BinOp::LtEq | BinOp::GtEq => {
                        let pred = match op {
                            BinOp::Eq => FloatPredicate::OEQ,
                            BinOp::NotEq => FloatPredicate::ONE,
                            BinOp::Is => FloatPredicate::OEQ,
                            BinOp::Lt => FloatPredicate::OLT,
                            BinOp::Gt => FloatPredicate::OGT,
                            BinOp::LtEq => FloatPredicate::OLE,
                            BinOp::GtEq => FloatPredicate::OGE,
                            _ => unreachable!(),
                        };
                        let cmp = builder
                            .build_float_compare(pred, l, r, "fcmp")
                            .map_err(|e| crate::error::factory::llvm_build_failed("fcmp", &e))?;
                        Ok(self.scalar_bool_from_i1(cmp, builder)?.into())
                    }
                    BinOp::Pow => {
                        // Class 2 fix (2026-09-07): float Pow was never
                        // implemented in this backend and hit the
                        // `unsupported_operation("float binop", Pow)` fallback
                        // below — measured as `Unsupported float binop: Pow` in
                        // mir_instruction_graph.spl. Mirror the cranelift
                        // backend's existing convention for the same op
                        // (codegen/instr/core.rs, BinOp::Pow, is_float branch):
                        // call the runtime's real f64-ABI `rt_math_pow`
                        // (declared in src/runtime/runtime.h:767, defined
                        // runtime/src/value/sffi/math.rs), promoting f32
                        // operands to f64 first since rt_math_pow only takes/
                        // returns f64, then narrowing the RESULT back to f32
                        // only when both operands were already f32 above. This
                        // is a final-value narrowing to the expression's own
                        // declared type, not the operand-mismatch truncation
                        // the class-1 fix above forbids.
                        let common_ty = l.get_type();
                        let (pl, pr) = if common_ty == f64_type {
                            (l, r)
                        } else {
                            let pl = builder
                                .build_float_ext(l, f64_type, "pow_ext_l")
                                .map_err(|e| crate::error::factory::llvm_build_failed("build_float_ext", &e))?;
                            let pr = builder
                                .build_float_ext(r, f64_type, "pow_ext_r")
                                .map_err(|e| crate::error::factory::llvm_build_failed("build_float_ext", &e))?;
                            (pl, pr)
                        };
                        let rt_func = module.get_function("rt_math_pow").unwrap_or_else(|| {
                            let fn_type = f64_type.fn_type(&[f64_type.into(), f64_type.into()], false);
                            module.add_function("rt_math_pow", fn_type, None)
                        });
                        let call_site = builder
                            .build_call(rt_func, &[pl.into(), pr.into()], "pow")
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt_math_pow", &e))?;
                        let pow_result = call_site
                            .try_as_basic_value()
                            .basic()
                            .unwrap_or_else(|| f64_type.const_zero().into())
                            .into_float_value();
                        let result = if common_ty == f64_type {
                            pow_result
                        } else {
                            builder
                                .build_float_trunc(pow_result, common_ty, "pow_trunc")
                                .map_err(|e| crate::error::factory::llvm_build_failed("build_float_trunc", &e))?
                        };
                        Ok(result.into())
                    }
                    _ => Err(crate::error::factory::unsupported_operation("float binop", &op)),
                }
            }
            (inkwell::values::BasicValueEnum::PointerValue(l), inkwell::values::BasicValueEnum::PointerValue(r)) => {
                // Pointer comparisons: cast to i64 and compare
                let i64_type = self.runtime_int_type();
                let l_int = builder
                    .build_ptr_to_int(l, i64_type, "ptrtoint_l")
                    .map_err(|e| crate::error::factory::llvm_build_failed("build_ptr_to_int", &e))?;
                let r_int = builder
                    .build_ptr_to_int(r, i64_type, "ptrtoint_r")
                    .map_err(|e| crate::error::factory::llvm_build_failed("build_ptr_to_int", &e))?;
                let result = match op {
                    BinOp::Eq | BinOp::Is => {
                        let rt_func = module.get_function("rt_native_eq").unwrap_or_else(|| {
                            let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
                            module.add_function("rt_native_eq", fn_type, None)
                        });
                        let call_site = builder
                            .build_call(rt_func, &[l_int.into(), r_int.into()], "eq")
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt_native_eq", &e))?;
                        let raw = call_site
                            .try_as_basic_value()
                            .basic()
                            .unwrap_or_else(|| i64_type.const_int(0, false).into())
                            .into_int_value();
                        let cmp = builder
                            .build_int_compare(
                                IntPredicate::NE,
                                raw,
                                i64_type.const_zero(),
                                "ptr_eq_bool",
                            )
                            .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?;
                        self.scalar_bool_from_i1(cmp, builder)?
                    }
                    BinOp::NotEq => {
                        let rt_func = module.get_function("rt_native_neq").unwrap_or_else(|| {
                            let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
                            module.add_function("rt_native_neq", fn_type, None)
                        });
                        let call_site = builder
                            .build_call(rt_func, &[l_int.into(), r_int.into()], "neq")
                            .map_err(|e| crate::error::factory::llvm_build_failed("rt_native_neq", &e))?;
                        let raw = call_site
                            .try_as_basic_value()
                            .basic()
                            .unwrap_or_else(|| i64_type.const_int(0, false).into())
                            .into_int_value();
                        let cmp = builder
                            .build_int_compare(
                                IntPredicate::NE,
                                raw,
                                i64_type.const_zero(),
                                "ptr_neq_bool",
                            )
                            .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?;
                        self.scalar_bool_from_i1(cmp, builder)?
                    }
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                        // Arithmetic on pointers (runtime representation): operate on integer form
                        match op {
                            BinOp::Add => builder
                                .build_int_add(l_int, r_int, "ptr_add")
                                .map_err(|e| crate::error::factory::llvm_build_failed("build_int_add", &e))?,
                            BinOp::Sub => builder
                                .build_int_sub(l_int, r_int, "ptr_sub")
                                .map_err(|e| crate::error::factory::llvm_build_failed("build_int_sub", &e))?,
                            BinOp::Mul => builder
                                .build_int_mul(l_int, r_int, "ptr_mul")
                                .map_err(|e| crate::error::factory::llvm_build_failed("build_int_mul", &e))?,
                            BinOp::Div => builder
                                .build_int_signed_div(l_int, r_int, "ptr_div")
                                .map_err(|e| crate::error::factory::llvm_build_failed("build_int_signed_div", &e))?,
                            _ => unreachable!(),
                        }
                    }
                    _ => return Err(crate::error::factory::unsupported_operation("pointer binop", &op)),
                };
                Ok(result.into())
            }
            (inkwell::values::BasicValueEnum::IntValue(_), inkwell::values::BasicValueEnum::FloatValue(_))
            | (inkwell::values::BasicValueEnum::FloatValue(_), inkwell::values::BasicValueEnum::IntValue(_))
                if matches!(
                    op,
                    BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::Div
                        | BinOp::Mod
                        | BinOp::Pow
                        | BinOp::Lt
                        | BinOp::LtEq
                        | BinOp::Gt
                        | BinOp::GtEq
                ) =>
            {
                // Mixed int/float arithmetic or comparison (`n + 0.5`,
                // `5 * 2.5`, `n < 2.5`): promote the integer side to float
                // and operate in float, like the interpreter and Cranelift
                // (`coerce_binop_operands`). The arm below used to fptosi the
                // float and do INTEGER math (`5 * 2.5` = 10), then the f64
                // result slot bitcast that integer word into a denormal.
                // `==` / `!=` stay on `rt_native_eq` below: the interpreter answers
                // `5 == 5.0` false (no numeric promotion for equality).
                // The integer side's MIR type decides how it becomes a float:
                // an integer type converts (sitofp, uitofp when unsigned), an
                // f32/f64 type is that float's ABI bits (bitcast back).
                // doc/08_tracking/bug/llvm_f64_to_int_returns_ieee_bits_2026-12-09.md
                let (left, right) = match (left, right) {
                    (inkwell::values::BasicValueEnum::IntValue(l), inkwell::values::BasicValueEnum::FloatValue(r)) => {
                        (self.mixed_int_operand_to_float(l, lhs_type, r.get_type(), builder)?.into(), right)
                    }
                    (inkwell::values::BasicValueEnum::FloatValue(l), inkwell::values::BasicValueEnum::IntValue(r)) => {
                        (left, self.mixed_int_operand_to_float(r, rhs_type, l.get_type(), builder)?.into())
                    }
                    _ => unreachable!("guarded by the mixed int/float pattern"),
                };
                let float_ty = |ty: Option<TypeId>| match ty {
                    Some(TypeId::F32) => Some(TypeId::F32),
                    _ => Some(TypeId::F64),
                };
                self.compile_binop(op, left, right, builder, module, None, float_ty(lhs_type), float_ty(rhs_type))
            }
            _ => {
                // Mixed types: cast both to i64 and operate as integers
                let i64_type = self.runtime_int_type();
                let l_int = self.coerce_to_int(left, i64_type, builder, "coerce_l")?;
                let r_int = self.coerce_to_int(right, i64_type, builder, "coerce_r")?;

                // Eq/NotEq use rt_native_eq/neq for safe mixed-representation equality
                if matches!(op, BinOp::Eq | BinOp::Is) {
                    let rt_func = module.get_function("rt_native_eq").unwrap_or_else(|| {
                        let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
                        module.add_function("rt_native_eq", fn_type, None)
                    });
                    let call_site = builder
                        .build_call(rt_func, &[l_int.into(), r_int.into()], "eq")
                        .map_err(|e| crate::error::factory::llvm_build_failed("rt_native_eq", &e))?;
                    let eq_val = call_site
                        .try_as_basic_value()
                        .basic()
                        .unwrap_or_else(|| i64_type.const_int(0, false).into())
                        .into_int_value();
                    let cmp = builder
                        .build_int_compare(IntPredicate::NE, eq_val, i64_type.const_zero(), "mixed_eq_bool")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?;
                    return Ok(self.scalar_bool_from_i1(cmp, builder)?.into());
                }
                if matches!(op, BinOp::NotEq) {
                    let rt_func = module.get_function("rt_native_neq").unwrap_or_else(|| {
                        let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
                        module.add_function("rt_native_neq", fn_type, None)
                    });
                    let call_site = builder
                        .build_call(rt_func, &[l_int.into(), r_int.into()], "neq")
                        .map_err(|e| crate::error::factory::llvm_build_failed("rt_native_neq", &e))?;
                    let neq_val = call_site
                        .try_as_basic_value()
                        .basic()
                        .unwrap_or_else(|| i64_type.const_int(0, false).into())
                        .into_int_value();
                    let cmp = builder
                        .build_int_compare(IntPredicate::NE, neq_val, i64_type.const_zero(), "mixed_neq_bool")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?;
                    return Ok(self.scalar_bool_from_i1(cmp, builder)?.into());
                }

                // P0 fix (2026-09-25, Package B): the mixed-representation
                // arm (operands are not both IntValue/FloatValue/PointerValue
                // -- e.g. a tagged-string pointer vs. a raw int, an ANY
                // placeholder vs. a scalar) NEVER has proven-numeric operands
                // on both sides by construction: same-typed numeric operands
                // take the IntValue x IntValue arm above. So, unlike that
                // arm, there is no numeric fast path to preserve here --
                // ordering compares in this arm always go through the
                // dynamic runtime path, exactly like Eq/NotEq just above
                // (rt_native_eq/neq), instead of a raw icmp on coerced
                // pointer/tag bits.
                if matches!(op, BinOp::Lt | BinOp::LtEq | BinOp::Gt | BinOp::GtEq) {
                    let is_text = matches!(lhs_type, Some(TypeId::STRING)) || matches!(rhs_type, Some(TypeId::STRING));
                    if is_text || Self::ordering_needs_dynamic_cmp(lhs_type, rhs_type) {
                    let fn_name = if is_text { "rt_text_cmp_any" } else { "rt_native_cmp" };
                    let rt_func = module.get_function(fn_name).unwrap_or_else(|| {
                        let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
                        module.add_function(fn_name, fn_type, None)
                    });
                    let call_site = builder
                        .build_call(rt_func, &[l_int.into(), r_int.into()], "mixed_cmp")
                        .map_err(|e| crate::error::factory::llvm_build_failed(fn_name, &e))?;
                    let raw = call_site
                        .try_as_basic_value()
                        .basic()
                        .unwrap_or_else(|| i64_type.const_int(0, false).into())
                        .into_int_value();
                    let zero = i64_type.const_zero();
                    let pred = match op {
                        BinOp::Lt => IntPredicate::SLT,
                        BinOp::LtEq => IntPredicate::SLE,
                        BinOp::Gt => IntPredicate::SGT,
                        BinOp::GtEq => IntPredicate::SGE,
                        _ => unreachable!(),
                    };
                    let cmp = builder
                        .build_int_compare(pred, raw, zero, "mixed_cmp_bool")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?;
                    return Ok(self.scalar_bool_from_i1(cmp, builder)?.into());
                    }
                    let pred = match op {
                        BinOp::Lt => IntPredicate::SLT,
                        BinOp::LtEq => IntPredicate::SLE,
                        BinOp::Gt => IntPredicate::SGT,
                        BinOp::GtEq => IntPredicate::SGE,
                        _ => unreachable!(),
                    };
                    let cmp = builder
                        .build_int_compare(pred, l_int, r_int, "mixed_ord")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_int_compare", &e))?;
                    return Ok(self.scalar_bool_from_i1(cmp, builder)?.into());
                }

                let result = match op {
                    BinOp::Add => builder.build_int_add(l_int, r_int, "mixed_add"),
                    BinOp::Sub => builder.build_int_sub(l_int, r_int, "mixed_sub"),
                    BinOp::Mul => builder.build_int_mul(l_int, r_int, "mixed_mul"),
                    BinOp::Div => builder.build_int_signed_div(l_int, r_int, "mixed_div"),
                    BinOp::Mod => builder.build_int_signed_rem(l_int, r_int, "mixed_mod"),
                    BinOp::And => {
                        let l_truth = self.runtime_int_truthy_i1(l_int, builder)?;
                        let r_truth = self.runtime_int_truthy_i1(r_int, builder)?;
                        let both = builder
                            .build_and(l_truth, r_truth, "mixed_and")
                            .map_err(|e| crate::error::factory::llvm_build_failed("build_and", &e))?;
                        return Ok(self.scalar_bool_from_i1(both, builder)?.into());
                    }
                    BinOp::Or => {
                        let l_truth = self.runtime_int_truthy_i1(l_int, builder)?;
                        let r_truth = self.runtime_int_truthy_i1(r_int, builder)?;
                        let either = builder
                            .build_or(l_truth, r_truth, "mixed_or")
                            .map_err(|e| crate::error::factory::llvm_build_failed("build_or", &e))?;
                        return Ok(self.scalar_bool_from_i1(either, builder)?.into());
                    }
                    BinOp::BitAnd => builder.build_and(l_int, r_int, "mixed_bitand"),
                    BinOp::BitOr => builder.build_or(l_int, r_int, "mixed_bitor"),
                    BinOp::BitXor => builder.build_xor(l_int, r_int, "mixed_bitxor"),
                    BinOp::ShiftLeft => builder.build_left_shift(l_int, r_int, "mixed_shl"),
                    BinOp::ShiftRight => {
                        let use_signed = lhs_signed.unwrap_or(true);
                        builder.build_right_shift(l_int, r_int, use_signed, "mixed_shr")
                    }
                    _ => Ok(l_int), // Fallback for operators like In, NotIn, Pow, etc.
                }
                .map_err(|e| crate::error::factory::llvm_build_failed("mixed_binop", &e))?;
                // Lt/LtEq/Gt/GtEq always `return` above, so `result` here is
                // never an ordering compare.
                Ok(result.into())
            }
        }
    }

    /// The integer operand of a mixed int/float binop, as a float of
    /// `float_type`'s width. `ty` is the operand's MIR type: a float type means
    /// the word is that float's ABI bits; otherwise it is an integer value
    /// (signed unless the type says unsigned; an i1 is a bool, 0 or 1).
    #[cfg(feature = "llvm")]
    fn mixed_int_operand_to_float(
        &self,
        value: inkwell::values::IntValue<'static>,
        ty: Option<crate::hir::TypeId>,
        float_type: inkwell::types::FloatType<'static>,
        builder: &Builder<'static>,
    ) -> Result<inkwell::values::FloatValue<'static>, CompileError> {
        use crate::hir::TypeId;
        let width = value.get_type().get_bit_width();
        let context = self.context_ref();
        if matches!(ty, Some(TypeId::F32 | TypeId::F64)) && (width == 32 || width == 64) {
            let carrier = if width == 32 { context.f32_type() } else { context.f64_type() };
            let float = builder
                .build_bit_cast(value, carrier, "mixed_float_bits")
                .map_err(|e| crate::error::factory::llvm_build_failed("mixed float bits", &e))?
                .into_float_value();
            if float.get_type() == float_type {
                return Ok(float);
            }
            return if carrier == context.f32_type() {
                builder.build_float_ext(float, float_type, "mixed_fpext")
            } else {
                builder.build_float_trunc(float, float_type, "mixed_fptrunc")
            }
            .map_err(|e| crate::error::factory::llvm_build_failed("mixed float width", &e));
        }
        let unsigned = width == 1 || matches!(ty, Some(TypeId::U8 | TypeId::U16 | TypeId::U32 | TypeId::U64 | TypeId::BOOL));
        if unsigned {
            builder.build_unsigned_int_to_float(value, float_type, "mixed_uitofp")
        } else {
            builder.build_signed_int_to_float(value, float_type, "mixed_sitofp")
        }
        .map_err(|e| crate::error::factory::llvm_build_failed("mixed int to float", &e))
    }

    /// Coerce a value to an integer type for mixed-type operations
    #[cfg(feature = "llvm")]
    fn coerce_to_int(
        &self,
        val: inkwell::values::BasicValueEnum<'static>,
        int_type: inkwell::types::IntType<'static>,
        builder: &Builder<'static>,
        name: &str,
    ) -> Result<inkwell::values::IntValue<'static>, CompileError> {
        match val {
            inkwell::values::BasicValueEnum::IntValue(v) => {
                // Already integer, bitcast/extend/truncate to target width
                if v.get_type().get_bit_width() == int_type.get_bit_width() {
                    Ok(v)
                } else if v.get_type().get_bit_width() < int_type.get_bit_width() {
                    builder
                        .build_int_s_extend(v, int_type, name)
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_int_s_extend", &e))
                } else {
                    builder
                        .build_int_truncate(v, int_type, name)
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_int_truncate", &e))
                }
            }
            inkwell::values::BasicValueEnum::PointerValue(v) => builder
                .build_ptr_to_int(v, int_type, name)
                .map_err(|e| crate::error::factory::llvm_build_failed("build_ptr_to_int", &e)),
            inkwell::values::BasicValueEnum::FloatValue(v) => builder
                .build_float_to_signed_int(v, int_type, name)
                .map_err(|e| crate::error::factory::llvm_build_failed("build_float_to_signed_int", &e)),
            _ => Err(CompileError::semantic(format!("Cannot coerce {:?} to integer", val))),
        }
    }

    /// Compile a unary operation
    #[cfg(feature = "llvm")]
    pub(super) fn compile_unaryop(
        &self,
        op: crate::hir::UnaryOp,
        operand: inkwell::values::BasicValueEnum<'static>,
        operand_ty: Option<crate::hir::TypeId>,
        builder: &Builder<'static>,
    ) -> Result<inkwell::values::BasicValueEnum<'static>, CompileError> {
        use crate::hir::UnaryOp;

        match operand {
            inkwell::values::BasicValueEnum::IntValue(val) => {
                let result = match op {
                    UnaryOp::Neg => builder
                        .build_int_neg(val, "neg")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_int_neg", &e))?,
                    UnaryOp::Not => {
                        let truthy = self.runtime_int_truthy_i1(val, builder)?;
                        let negated = builder
                            .build_not(truthy, "not_bool")
                            .map_err(|e| crate::error::factory::llvm_build_failed("build_not", &e))?;
                        self.scalar_bool_from_i1(negated, builder)?
                    }
                    UnaryOp::BitNot => {
                        let inverted = builder
                            .build_not(val, "bitnot")
                            .map_err(|e| crate::error::factory::llvm_build_failed("build_not", &e))?;
                        let narrow = match operand_ty {
                            Some(crate::hir::TypeId::U8) => Some((8, false)),
                            Some(crate::hir::TypeId::U16) => Some((16, false)),
                            Some(crate::hir::TypeId::U32) => Some((32, false)),
                            Some(crate::hir::TypeId::I8) => Some((8, true)),
                            Some(crate::hir::TypeId::I16) => Some((16, true)),
                            Some(crate::hir::TypeId::I32) => Some((32, true)),
                            _ => None,
                        };
                        let carrier = inverted.get_type();
                        if let Some((bits, signed)) = narrow {
                            if carrier.get_bit_width() > bits {
                                let narrow_ty = match bits {
                                    8 => self.context_ref().i8_type(),
                                    16 => self.context_ref().i16_type(),
                                    _ => self.context_ref().i32_type(),
                                };
                                let trunc = builder
                                    .build_int_truncate(inverted, narrow_ty, "bitnot_narrow")
                                    .map_err(|e| crate::error::factory::llvm_build_failed("build_int_truncate", &e))?;
                                if signed {
                                    builder.build_int_s_extend(trunc, carrier, "bitnot_sext")
                                } else {
                                    builder.build_int_z_extend(trunc, carrier, "bitnot_zext")
                                }
                                .map_err(|e| crate::error::factory::llvm_build_failed("bitnot_extend", &e))?
                            } else {
                                inverted
                            }
                        } else {
                            inverted
                        }
                    }
                    _ => return Err(crate::error::factory::unsupported_operation("integer unary op", &op)),
                };
                Ok(result.into())
            }
            inkwell::values::BasicValueEnum::FloatValue(val) => {
                let result: inkwell::values::BasicValueEnum<'static> = match op {
                    UnaryOp::Neg => builder
                        .build_float_neg(val, "fneg")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_float_neg", &e))?
                        .into(),
                    UnaryOp::Not => {
                        // Class 2 fix (2026-09-07): unary Not on a float was
                        // never implemented in this backend — measured as
                        // `Unsupported float unary op: Not` in font_sffi.spl.
                        // Semantics verified against the interpreter's own
                        // truthiness rule (value_impl.rs Value::truthy:
                        // `Value::Float(f) => *f != 0.0`, combined with
                        // interpreter/expr/ops.rs's `UnaryOp::Not =>
                        // Value::Bool(!is_condition_present(...))`): `!x` is
                        // true exactly when `x == 0.0`. Use an ordered
                        // float-equal compare against the operand's own zero
                        // (handles both f32 and f64 without a cross-width
                        // promote) and widen the i1 into the native scalar ABI,
                        // matching every other comparison in this file.
                        use inkwell::FloatPredicate;
                        let zero = val.get_type().const_zero();
                        let cmp = builder
                            .build_float_compare(FloatPredicate::OEQ, val, zero, "fnot_eq_zero")
                            .map_err(|e| crate::error::factory::llvm_build_failed("build_float_compare", &e))?;
                        self.scalar_bool_from_i1(cmp, builder)?.into()
                    }
                    _ => return Err(crate::error::factory::unsupported_operation("float unary op", &op)),
                };
                Ok(result)
            }
            _ => {
                let ctx = ErrorContext::new()
                    .with_code(codes::INVALID_OPERATION)
                    .with_help("unary operations are only supported for integers and floats");
                Err(CompileError::semantic_with_context(
                    "Invalid operand type for unary operation".to_string(),
                    ctx,
                ))
            }
        }
    }

    /// Compile a terminator instruction
    #[cfg(feature = "llvm")]
    pub(super) fn compile_terminator(
        &self,
        term: &crate::mir::Terminator,
        return_type: crate::hir::TypeId,
        llvm_blocks: &std::collections::HashMap<crate::mir::BlockId, inkwell::basic_block::BasicBlock>,
        vreg_map: &std::collections::HashMap<crate::mir::VReg, inkwell::values::BasicValueEnum<'static>>,
        builder: &Builder<'static>,
    ) -> Result<(), CompileError> {
        use crate::mir::Terminator;

        match term {
            Terminator::Return(Some(vreg)) => {
                if let Some(val) = vreg_map.get(vreg) {
                    // Coerce return value to i64 (function return type)
                    let i64_type = self.runtime_int_type();
                    let coerced = if return_type == crate::hir::TypeId::BOOL {
                        let int_val = self
                            .coerce_value_to_type(*val, Some(i64_type.into()), builder)?
                            .into_int_value();
                        self.scalar_bool_from_runtime_truthiness(int_val, builder)?.into()
                    } else {
                        self.coerce_value_to_type(*val, Some(i64_type.into()), builder)?
                    };
                    builder
                        .build_return(Some(&coerced))
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_return", &e))?;
                } else {
                    // Missing vreg — return 0 as fallback
                    let zero = self.runtime_int_type().const_int(0, false);
                    builder
                        .build_return(Some(&zero))
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_return", &e))?;
                }
            }
            Terminator::Return(None) => {
                // All functions return i64 in the tagged-value ABI; void returns become 0
                let zero = self.runtime_int_type().const_int(0, false);
                builder
                    .build_return(Some(&zero))
                    .map_err(|e| crate::error::factory::llvm_build_failed("build_return", &e))?;
            }
            Terminator::Jump(block_id) => {
                let target_bb = llvm_blocks
                    .get(block_id)
                    .ok_or_else(|| crate::error::factory::undefined_reference("block", &block_id))?;
                builder
                    .build_unconditional_branch(*target_bb)
                    .map_err(|e| crate::error::factory::llvm_build_failed("build_unconditional_branch", &e))?;
            }
            Terminator::Branch {
                cond,
                then_block,
                else_block,
            } => {
                let cond_val = vreg_map
                    .get(cond)
                    .ok_or_else(|| crate::error::factory::undefined_reference("condition", &cond))?;

                let then_bb = llvm_blocks
                    .get(then_block)
                    .ok_or_else(|| crate::error::factory::undefined_reference("block", &then_block))?;
                let else_bb = llvm_blocks
                    .get(else_block)
                    .ok_or_else(|| crate::error::factory::undefined_reference("block", &else_block))?;

                // Coerce condition to i1 using RuntimeValue truthiness for int-typed values.
                let cond_i1 = match cond_val {
                    inkwell::values::BasicValueEnum::IntValue(iv) => {
                        let bit_width = iv.get_type().get_bit_width();
                        if bit_width == 1 {
                            *iv
                        } else {
                            self.runtime_int_truthy_i1(*iv, builder)?
                        }
                    }
                    inkwell::values::BasicValueEnum::PointerValue(pv) => {
                        let null = pv.get_type().const_null();
                        builder
                            .build_int_compare(
                                inkwell::IntPredicate::NE,
                                builder
                                    .build_ptr_to_int(*pv, self.runtime_int_type(), "ptoi")
                                    .map_err(|e| crate::error::factory::llvm_build_failed("ptr_to_int", &e))?,
                                builder
                                    .build_ptr_to_int(null, self.runtime_int_type(), "nulltoi")
                                    .map_err(|e| crate::error::factory::llvm_build_failed("ptr_to_int", &e))?,
                                "tobool",
                            )
                            .map_err(|e| crate::error::factory::llvm_build_failed("int_compare", &e))?
                    }
                    _ => {
                        // Fallback: create a true constant
                        self.context_ref().bool_type().const_int(1, false)
                    }
                };

                builder
                    .build_conditional_branch(cond_i1, *then_bb, *else_bb)
                    .map_err(|e| crate::error::factory::llvm_build_failed("build_conditional_branch", &e))?;
            }
            Terminator::Switch {
                discriminant,
                cases,
                default,
            } => {
                let discriminant_val = vreg_map
                    .get(discriminant)
                    .ok_or_else(|| crate::error::factory::undefined_reference("discriminant", &discriminant))?;
                let default_bb = llvm_blocks
                    .get(default)
                    .ok_or_else(|| crate::error::factory::undefined_reference("block", &default))?;

                let disc_i64 = self
                    .coerce_value_to_type(*discriminant_val, Some(self.runtime_int_type().into()), builder)?
                    .into_int_value();

                let llvm_cases: Vec<_> = cases
                    .iter()
                    .map(|(case_value, block_id)| {
                        let target_bb = llvm_blocks
                            .get(block_id)
                            .ok_or_else(|| crate::error::factory::undefined_reference("block", block_id))?;
                        Ok((self.runtime_int_type().const_int(*case_value as u64, true), *target_bb))
                    })
                    .collect::<Result<Vec<_>, CompileError>>()?;

                builder
                    .build_switch(disc_i64, *default_bb, &llvm_cases)
                    .map_err(|e| crate::error::factory::llvm_build_failed("build_switch", &e))?;
            }
            Terminator::Unreachable => {
                builder
                    .build_unreachable()
                    .map_err(|e| crate::error::factory::llvm_build_failed("build_unreachable", &e))?;
            }
        }

        Ok(())
    }

    /// Emit a coverage counter increment for a basic block
    #[cfg(feature = "llvm")]
    pub(super) fn emit_coverage_counter(
        &self,
        module: &Module,
        builder: &Builder,
        func_name: &str,
        block_id: u32,
    ) -> Result<(), CompileError> {
        // Get next counter id
        let counter_id = {
            let mut counter = self.coverage_counter.borrow_mut();
            let id = *counter;
            *counter += 1;
            id
        };

        // Create global counter variable name
        let counter_name = format!("__simple_cov_{}_{}", func_name, block_id);

        // Check if counter already exists, if not create it
        let counter_global = if let Some(global) = module.get_global(&counter_name) {
            global
        } else {
            let i64_type = self.runtime_int_type();
            let global = module.add_global(i64_type, None, &counter_name);
            global.set_initializer(&i64_type.const_zero());
            global.set_linkage(inkwell::module::Linkage::Internal);
            global
        };

        // Load current value
        let i64_type = self.runtime_int_type();
        let current = builder
            .build_load(i64_type, counter_global.as_pointer_value(), "cov_load")
            .map_err(|e| crate::error::factory::llvm_build_failed("load coverage counter", &e))?;

        // Increment
        if let inkwell::values::BasicValueEnum::IntValue(current_int) = current {
            let one = i64_type.const_int(1, false);
            let incremented = builder
                .build_int_add(current_int, one, "cov_inc")
                .map_err(|e| crate::error::factory::llvm_build_failed("increment coverage counter", &e))?;

            // Store back
            builder
                .build_store(counter_global.as_pointer_value(), incremented)
                .map_err(|e| crate::error::factory::llvm_build_failed("store coverage counter", &e))?;
        }

        // Track counter for later retrieval
        let _ = counter_id; // Will be used in coverage mapping later

        Ok(())
    }

    /// Coerce a value to match an expected LLVM type.
    ///
    /// Handles ptr→i64 (ptrtoint), i64→ptr (inttoptr), i1→i64 (zext),
    /// i64→i1 (trunc), and float→int / int→float conversions.
    #[cfg(feature = "llvm")]
    pub(super) fn coerce_value_to_type(
        &self,
        val: inkwell::values::BasicValueEnum<'static>,
        expected: Option<inkwell::types::BasicTypeEnum<'static>>,
        builder: &Builder<'static>,
    ) -> Result<inkwell::values::BasicValueEnum<'static>, CompileError> {
        let expected = match expected {
            Some(t) => t,
            None => return Ok(val), // No expected type, pass through
        };

        use inkwell::types::BasicTypeEnum;
        use inkwell::values::BasicValueEnum;

        match (val, expected) {
            // ptr → i64
            (BasicValueEnum::PointerValue(pv), BasicTypeEnum::IntType(it)) => {
                let cast = builder
                    .build_ptr_to_int(pv, it, "ptrtoint")
                    .map_err(|e| crate::error::factory::llvm_build_failed("ptr_to_int", &e))?;
                Ok(cast.into())
            }
            // i64 → ptr
            (BasicValueEnum::IntValue(iv), BasicTypeEnum::PointerType(pt)) => {
                let cast = builder
                    .build_int_to_ptr(iv, pt, "inttoptr")
                    .map_err(|e| crate::error::factory::llvm_build_failed("int_to_ptr", &e))?;
                Ok(cast.into())
            }
            // i1 -> raw native scalar boolean when widening into the ABI int type
            (BasicValueEnum::IntValue(iv), BasicTypeEnum::IntType(it))
                if iv.get_type().get_bit_width() == 1
                    && it.get_bit_width() == self.runtime_int_type().get_bit_width() =>
            {
                Ok(self.scalar_bool_from_i1(iv, builder)?.into())
            }
            // narrow int -> wider int
            (BasicValueEnum::IntValue(iv), BasicTypeEnum::IntType(it))
                if iv.get_type().get_bit_width() < it.get_bit_width() =>
            {
                let cast = builder
                    .build_int_z_extend(iv, it, "zext")
                    .map_err(|e| crate::error::factory::llvm_build_failed("zext", &e))?;
                Ok(cast.into())
            }
            // i64 → i1 (truncate)
            (BasicValueEnum::IntValue(iv), BasicTypeEnum::IntType(it))
                if iv.get_type().get_bit_width() > it.get_bit_width() =>
            {
                let cast = builder
                    .build_int_truncate(iv, it, "trunc")
                    .map_err(|e| crate::error::factory::llvm_build_failed("trunc", &e))?;
                Ok(cast.into())
            }
            // f64 → i64 (bitcast to preserve tagged-value ABI bit patterns)
            (BasicValueEnum::FloatValue(fv), BasicTypeEnum::IntType(it))
                if it.get_bit_width() == 64 && fv.get_type() == self.context_ref().f64_type() =>
            {
                let cast = builder
                    .build_bit_cast(fv, it, "f2i")
                    .map_err(|e| crate::error::factory::llvm_build_failed("bitcast_f2i", &e))?;
                Ok(cast.into())
            }
            // f32 → i64 word: the word carries the f64-widened value's bits,
            // the encoding the f64 arm above, `mixed_int_operand_to_float`
            // and the closure-boundary helpers already use. `fptosi` here
            // passed an f32 argument / return value as a truncated integer
            // (`take32(2.5)` arrived as 2's bit pattern and read back 0.0).
            // Decoding is `f32_word_to_float`, keyed on the MIR type.
            // doc/08_tracking/bug/llvm_f32_param_field_garbage_2026-12-09.md
            (BasicValueEnum::FloatValue(fv), BasicTypeEnum::IntType(it))
                if it.get_bit_width() == 64 && fv.get_type() == self.context_ref().f32_type() =>
            {
                let wide = builder
                    .build_float_ext(fv, self.context_ref().f64_type(), "f32_word_ext")
                    .map_err(|e| crate::error::factory::llvm_build_failed("build_float_ext", &e))?;
                let cast = builder
                    .build_bit_cast(wide, it, "f32_word")
                    .map_err(|e| crate::error::factory::llvm_build_failed("bitcast_f2i", &e))?;
                Ok(cast)
            }
            // float → int (different widths, fall back to fptosi)
            (BasicValueEnum::FloatValue(fv), BasicTypeEnum::IntType(it)) => {
                let cast = builder
                    .build_float_to_signed_int(fv, it, "fptosi")
                    .map_err(|e| crate::error::factory::llvm_build_failed("float_to_int", &e))?;
                Ok(cast.into())
            }
            // i64 → f64 (bitcast to preserve tagged-value ABI bit patterns)
            (BasicValueEnum::IntValue(iv), BasicTypeEnum::FloatType(ft))
                if iv.get_type().get_bit_width() == 64 && ft == self.context_ref().f64_type() =>
            {
                let cast = builder
                    .build_bit_cast(iv, ft, "i2f")
                    .map_err(|e| crate::error::factory::llvm_build_failed("bitcast_i2f", &e))?;
                Ok(cast.into())
            }
            // int → float (different widths, fall back to sitofp)
            (BasicValueEnum::IntValue(iv), BasicTypeEnum::FloatType(ft)) => {
                let cast = builder
                    .build_signed_int_to_float(iv, ft, "sitofp")
                    .map_err(|e| crate::error::factory::llvm_build_failed("int_to_float", &e))?;
                Ok(cast.into())
            }
            // f32 <-> f64 when the value's actual width disagrees with the
            // TARGET type this call was asked to coerce into (e.g. Store of
            // an f64-typed literal `1.5` into a declared `let a: f32` local's
            // f32 alloca, via memory_element_type in functions/memory.rs).
            // Before this arm, this fell through to the untyped `_ => Ok(val)`
            // catch-all below, which returns the value with NO cast at all —
            // `build_store` then wrote an f64 value through an f32-typed
            // pointer, corrupting the slot (measured 2026-09-07:
            // `let a: f32 = 1.5; print(a)` printed `0.0` natively, `1.5` in
            // the interpreter). This is a distinct case from the Class-1
            // mixed-BINOP-operand fix in compile_binop (instructions.rs
            // FloatValue/FloatValue arm), which harmonizes two operands
            // toward f64 and never narrows — narrowing there would silently
            // drop precision on an operand. Here the TARGET type is the
            // authority (it is the declared slot type), so narrowing f64 ->
            // f32 is the correct, intentional coercion, exactly like the
            // existing int-narrowing arms above.
            (BasicValueEnum::FloatValue(fv), BasicTypeEnum::FloatType(ft)) if fv.get_type() != ft => {
                let f64_type = self.context_ref().f64_type();
                let cast = if ft == f64_type {
                    builder
                        .build_float_ext(fv, ft, "fext")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_float_ext", &e))?
                } else {
                    builder
                        .build_float_trunc(fv, ft, "ftrunc")
                        .map_err(|e| crate::error::factory::llvm_build_failed("build_float_trunc", &e))?
                };
                Ok(cast.into())
            }
            // Types already match or close enough
            _ => Ok(val),
        }
    }

    /// Integer `base ** exp` by squaring, wrapping on overflow: the
    /// interpreter's `wrapping_pow` and Cranelift's repeated `imul` give the
    /// same value modulo 2^N, and the caller narrows the result to the
    /// operands' declared width. A negative exponent reports the interpreter's
    /// runtime error through `rt_trap_negative_exponent`.
    /// doc/08_tracking/bug/llvm_integer_pow_returns_base_2026-12-09.md
    /// doc/08_tracking/bug/int_pow_negative_exponent_lanes_differ_2026-12-09.md
    #[cfg(feature = "llvm")]
    fn build_int_pow(
        &self,
        base: inkwell::values::IntValue<'static>,
        exp: inkwell::values::IntValue<'static>,
        exp_is_signed: bool,
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<inkwell::values::IntValue<'static>, CompileError> {
        let failed = |what: &str, e: &dyn std::fmt::Display| crate::error::factory::llvm_build_failed(what, e);
        let ty = base.get_type();
        let entry = builder
            .get_insert_block()
            .ok_or_else(|| failed("int pow", &"builder has no insert block"))?;
        let function = entry
            .get_parent()
            .ok_or_else(|| failed("int pow", &"insert block has no function"))?;
        let context = self.context_ref();
        let header = context.append_basic_block(function, "ipow_header");
        let body = context.append_basic_block(function, "ipow_body");
        let done = context.append_basic_block(function, "ipow_done");
        let one = ty.const_int(1, false);
        let zero = ty.const_zero();
        if exp_is_signed {
            let neg_exp = context.append_basic_block(function, "ipow_neg_exp");
            let is_neg = builder
                .build_int_compare(IntPredicate::SLT, exp, zero, "ipow_is_neg")
                .map_err(|e| failed("icmp", &e))?;
            builder
                .build_conditional_branch(is_neg, neg_exp, header)
                .map_err(|e| failed("br", &e))?;

            builder.position_at_end(neg_exp);
            let trap_func = module.get_function("rt_trap_negative_exponent").unwrap_or_else(|| {
                let fn_type = context.void_type().fn_type(&[], false);
                module.add_function("rt_trap_negative_exponent", fn_type, None)
            });
            builder
                .build_call(trap_func, &[], "ipow_trap")
                .map_err(|e| failed("rt_trap_negative_exponent", &e))?;
            builder.build_unreachable().map_err(|e| failed("unreachable", &e))?;
        } else {
            builder.build_unconditional_branch(header).map_err(|e| failed("br", &e))?;
        }

        builder.position_at_end(header);
        let acc = builder.build_phi(ty, "ipow_acc").map_err(|e| failed("phi", &e))?;
        let cur = builder.build_phi(ty, "ipow_base").map_err(|e| failed("phi", &e))?;
        let left = builder.build_phi(ty, "ipow_exp").map_err(|e| failed("phi", &e))?;
        let acc_v = acc.as_basic_value().into_int_value();
        let cur_v = cur.as_basic_value().into_int_value();
        let left_v = left.as_basic_value().into_int_value();
        let more_pred = if exp_is_signed {
            IntPredicate::SGT
        } else {
            IntPredicate::NE
        };
        let more = builder
            .build_int_compare(more_pred, left_v, zero, "ipow_more")
            .map_err(|e| failed("icmp", &e))?;
        builder
            .build_conditional_branch(more, body, done)
            .map_err(|e| failed("br", &e))?;

        builder.position_at_end(body);
        let odd_bit = builder.build_and(left_v, one, "ipow_bit").map_err(|e| failed("and", &e))?;
        let odd = builder
            .build_int_compare(IntPredicate::NE, odd_bit, zero, "ipow_odd")
            .map_err(|e| failed("icmp", &e))?;
        let times = builder.build_int_mul(acc_v, cur_v, "ipow_mul").map_err(|e| failed("mul", &e))?;
        let next_acc = builder
            .build_select(odd, times, acc_v, "ipow_next_acc")
            .map_err(|e| failed("select", &e))?
            .into_int_value();
        let next_base = builder.build_int_mul(cur_v, cur_v, "ipow_sq").map_err(|e| failed("mul", &e))?;
        let next_left = builder
            .build_right_shift(left_v, one, false, "ipow_half")
            .map_err(|e| failed("lshr", &e))?;
        builder.build_unconditional_branch(header).map_err(|e| failed("br", &e))?;

        acc.add_incoming(&[(&one, entry), (&next_acc, body)]);
        cur.add_incoming(&[(&base, entry), (&next_base, body)]);
        left.add_incoming(&[(&exp, entry), (&next_left, body)]);

        builder.position_at_end(done);
        Ok(acc_v)
    }

    /// Decode a 64-bit runtime word whose MIR type is `f32` (a parameter or a
    /// call result) into the f32 value: the word holds the f64-widened bits
    /// (see the f32 → i64 arm of `coerce_value_to_type`). Any other value
    /// passes through `coerce_value_to_type` to `f32`.
    #[cfg(feature = "llvm")]
    pub(super) fn f32_word_to_float(
        &self,
        val: inkwell::values::BasicValueEnum<'static>,
        builder: &Builder<'static>,
    ) -> Result<inkwell::values::BasicValueEnum<'static>, CompileError> {
        let f32_type = self.context_ref().f32_type();
        match val {
            inkwell::values::BasicValueEnum::IntValue(iv) if iv.get_type().get_bit_width() == 64 => {
                let wide = builder
                    .build_bit_cast(iv, self.context_ref().f64_type(), "f32_word_bits")
                    .map_err(|e| crate::error::factory::llvm_build_failed("bitcast_i2f", &e))?
                    .into_float_value();
                Ok(builder
                    .build_float_trunc(wide, f32_type, "f32_word_val")
                    .map_err(|e| crate::error::factory::llvm_build_failed("build_float_trunc", &e))?
                    .into())
            }
            _ => self.coerce_value_to_type(val, Some(f32_type.into()), builder),
        }
    }
}

#[cfg(all(test, feature = "llvm"))]
mod tests {
    use super::*;
    use crate::mir::{BlockId, Terminator, VReg};
    use simple_common::target::{Target, TargetArch, TargetOS};
    use std::collections::HashMap;

    #[test]
    fn native_boolean_returns_and_not_use_raw_scalar_bits() {
        let backend = LlvmBackend::new(Target::new(TargetArch::X86_64, TargetOS::Linux)).unwrap();
        backend.create_module("scalar_boolean_contract").unwrap();
        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let ty = backend.runtime_int_type();
            for (name, input, expected) in [
                ("raw_false", 0, 0), ("raw_true", 1, 1),
                ("runtime_false", 19, 0), ("runtime_true", 11, 1),
            ] {
                let function = module.add_function(name, ty.fn_type(&[], false), None);
                builder.position_at_end(backend.context_ref().append_basic_block(function, "entry"));
                let value = ty.const_int(input, false);
                let scalar = backend.scalar_bool_from_runtime_truthiness(value, builder).unwrap();
                assert_eq!(scalar.get_zero_extended_constant(), Some(expected));
                let negated = backend.compile_unaryop(
                    crate::hir::UnaryOp::Not, value.into(), None, builder,
                ).unwrap().into_int_value();
                assert_eq!(negated.get_zero_extended_constant(), Some(1 - expected));
                let mut values = HashMap::new();
                values.insert(VReg(0), value.into());
                backend.compile_terminator(
                    &Terminator::Return(Some(VReg(0))), crate::hir::TypeId::BOOL,
                    &HashMap::new(), &values, builder,
                ).unwrap();
            }
        }
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("ret i64 0"), "{ir}");
        assert!(ir.contains("ret i64 1"), "{ir}");
        assert!(!ir.contains("ret i64 19"), "{ir}");
        assert!(!ir.contains("ret i64 11"), "{ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn compile_switch_terminator_emits_llvm_switch() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("switch_terminator_test").unwrap();

        let module_ref = backend.module.borrow();
        let module = module_ref.as_ref().unwrap();
        let function = module.add_function("switch_test", backend.runtime_int_type().fn_type(&[], false), None);

        let entry = backend.context_ref().append_basic_block(function, "entry");
        let case_one = backend.context_ref().append_basic_block(function, "case_one");
        let case_two = backend.context_ref().append_basic_block(function, "case_two");
        let default = backend.context_ref().append_basic_block(function, "default");

        let mut blocks = HashMap::new();
        blocks.insert(BlockId(0), entry);
        blocks.insert(BlockId(1), case_one);
        blocks.insert(BlockId(2), case_two);
        blocks.insert(BlockId(3), default);

        let builder_ref = backend.builder.borrow();
        let builder = builder_ref.as_ref().unwrap();
        builder.position_at_end(entry);

        let mut vreg_map = HashMap::new();
        vreg_map.insert(VReg(0), backend.runtime_int_type().const_int(2, false).into());

        backend
            .compile_terminator(
                &Terminator::Switch {
                    discriminant: VReg(0),
                    cases: vec![(1, BlockId(1)), (2, BlockId(2))],
                    default: BlockId(3),
                },
                crate::hir::TypeId::VOID,
                &blocks,
                &vreg_map,
                builder,
            )
            .unwrap();

        builder.position_at_end(case_one);
        builder
            .build_return(Some(&backend.runtime_int_type().const_int(11, false)))
            .unwrap();
        builder.position_at_end(case_two);
        builder
            .build_return(Some(&backend.runtime_int_type().const_int(22, false)))
            .unwrap();
        builder.position_at_end(default);
        builder
            .build_return(Some(&backend.runtime_int_type().const_int(33, false)))
            .unwrap();

        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("switch i64 2"));
        assert!(ir.contains("i64 1, label %case_one"));
        assert!(ir.contains("i64 2, label %case_two"));
        assert!(ir.contains("label %default"));

        backend.verify().unwrap();
    }

    #[test]
    fn rv32_scalar_eq_neq_use_native_compare() {
        let target = Target::new(TargetArch::Riscv32, TargetOS::SimpleOS);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("rv32_scalar_eq_neq").unwrap();

        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let rv_type = backend.runtime_int_type();
            let fn_type = rv_type.fn_type(&[rv_type.into(), rv_type.into()], false);

            for (name, op) in [
                ("eq_scalar", crate::hir::BinOp::Eq),
                ("neq_scalar", crate::hir::BinOp::NotEq),
            ] {
                let function = module.add_function(name, fn_type, None);
                let entry = backend.context_ref().append_basic_block(function, "entry");
                builder.position_at_end(entry);
                let left = function.get_nth_param(0).unwrap();
                let right = function.get_nth_param(1).unwrap();
                let result = backend
                    .compile_binop(
                        op,
                        left,
                        right,
                        builder,
                        module,
                        None,
                        Some(crate::hir::TypeId::I64),
                        Some(crate::hir::TypeId::I64),
                    )
                    .unwrap()
                    .into_int_value();
                builder.build_return(Some(&result)).unwrap();
            }
        }

        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("icmp eq i32"));
        assert!(ir.contains("icmp ne i32"));
        assert!(!ir.contains("rt_native_eq"));
        assert!(!ir.contains("rt_native_neq"));
        backend.verify().unwrap();
    }

    /// P0 fix (2026-09-25, Package B): proven-numeric operands (both
    /// statically I64) must keep the raw `icmp` fast path for Lt/LtEq/Gt/GtEq
    /// -- no runtime call, no perf regression from this change.
    #[test]
    fn scalar_ordering_compares_use_raw_icmp() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("scalar_ordering_test").unwrap();

        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let rv_type = backend.runtime_int_type();
            let fn_type = rv_type.fn_type(&[rv_type.into(), rv_type.into()], false);

            for (name, op) in [
                ("lt_scalar", crate::hir::BinOp::Lt),
                ("le_scalar", crate::hir::BinOp::LtEq),
                ("gt_scalar", crate::hir::BinOp::Gt),
                ("ge_scalar", crate::hir::BinOp::GtEq),
            ] {
                let function = module.add_function(name, fn_type, None);
                let entry = backend.context_ref().append_basic_block(function, "entry");
                builder.position_at_end(entry);
                let left = function.get_nth_param(0).unwrap();
                let right = function.get_nth_param(1).unwrap();
                let result = backend
                    .compile_binop(
                        op,
                        left,
                        right,
                        builder,
                        module,
                        None,
                        Some(crate::hir::TypeId::I64),
                        Some(crate::hir::TypeId::I64),
                    )
                    .unwrap()
                    .into_int_value();
                builder.build_return(Some(&result)).unwrap();
            }
        }

        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("icmp slt i64"));
        assert!(ir.contains("icmp sle i64"));
        assert!(ir.contains("icmp sgt i64"));
        assert!(ir.contains("icmp sge i64"));
        assert!(!ir.contains("rt_native_cmp"));
        assert!(!ir.contains("rt_text_cmp_any"));
        backend.verify().unwrap();
    }

    /// P0 fix (2026-09-25, Package B): text-typed operands must route
    /// ordering compares through `rt_text_cmp_any` (content compare), never
    /// a raw `icmp` on the tagged pointer/handle value.
    #[test]
    fn text_ordering_compares_use_rt_text_cmp_any() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("text_ordering_test").unwrap();

        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let rv_type = backend.runtime_int_type();
            let fn_type = rv_type.fn_type(&[rv_type.into(), rv_type.into()], false);

            let function = module.add_function("lt_text", fn_type, None);
            let entry = backend.context_ref().append_basic_block(function, "entry");
            builder.position_at_end(entry);
            let left = function.get_nth_param(0).unwrap();
            let right = function.get_nth_param(1).unwrap();
            let result = backend
                .compile_binop(
                    crate::hir::BinOp::Lt,
                    left,
                    right,
                    builder,
                    module,
                    None,
                    Some(crate::hir::TypeId::STRING),
                    Some(crate::hir::TypeId::STRING),
                )
                .unwrap()
                .into_int_value();
            builder.build_return(Some(&result)).unwrap();
        }

        let ir = backend.get_ir().unwrap();
        // The call happens; the only `icmp slt` left is against the
        // call's own zero-compare result, never a direct compare of the
        // two raw incoming params (which would mean a skipped call).
        assert!(ir.contains("call i64 @rt_text_cmp_any"));
        assert!(!ir.contains("icmp slt i64 %0, %1"));
        backend.verify().unwrap();
    }

    /// P0 fix (2026-09-25, Package B): when neither operand is proven
    /// numeric or text (e.g. ANY / untyped), ordering compares must route
    /// through the dynamic `rt_native_cmp`, never assume raw-integer
    /// semantics (this was the class-1 defect: `"foo" < "bar"` compiled to
    /// an address-dependent tagged-pointer `icmp`).
    #[test]
    fn any_ordering_compares_use_rt_native_cmp() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("any_ordering_test").unwrap();

        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let rv_type = backend.runtime_int_type();
            let fn_type = rv_type.fn_type(&[rv_type.into(), rv_type.into()], false);

            let function = module.add_function("gt_any", fn_type, None);
            let entry = backend.context_ref().append_basic_block(function, "entry");
            builder.position_at_end(entry);
            let left = function.get_nth_param(0).unwrap();
            let right = function.get_nth_param(1).unwrap();
            // Statically ANY on both sides: dynamic compare.
            let any = Some(crate::hir::TypeId::ANY);
            let result = backend
                .compile_binop(crate::hir::BinOp::Gt, left, right, builder, module, None, any, any)
                .unwrap()
                .into_int_value();
            builder.build_return(Some(&result)).unwrap();
        }

        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("call i64 @rt_native_cmp"));
        assert!(!ir.contains("icmp sgt i64 %0, %1"));
        backend.verify().unwrap();
    }

    /// An UNTYPED operand is not ANY: raw ints from untyped vregs
    /// (`Call rt_array_len`) must keep the raw icmp. Routing them to
    /// rt_native_cmp made `while i < raw.len()` exit early and cost the
    /// stage-2 CLI its argv (bootstrap41).
    #[test]
    fn untyped_ordering_compares_keep_raw_icmp() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("untyped_ordering_test").unwrap();

        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let rv_type = backend.runtime_int_type();
            let fn_type = rv_type.fn_type(&[rv_type.into(), rv_type.into()], false);

            let function = module.add_function("lt_untyped", fn_type, None);
            let entry = backend.context_ref().append_basic_block(function, "entry");
            builder.position_at_end(entry);
            let left = function.get_nth_param(0).unwrap();
            let right = function.get_nth_param(1).unwrap();
            let result = backend
                .compile_binop(crate::hir::BinOp::Lt, left, right, builder, module,
                    None, Some(crate::hir::TypeId::I64), None)
                .unwrap()
                .into_int_value();
            builder.build_return(Some(&result)).unwrap();
        }

        let ir = backend.get_ir().unwrap();
        assert!(!ir.contains("rt_native_cmp"), "{ir}");
        assert!(ir.contains("icmp slt i64"), "{ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn rv32_pointer_eq_and_neq_use_runtime_int_width() {
        let target = Target::new(TargetArch::Riscv32, TargetOS::SimpleOS);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("rv32_ptr_eq_neq").unwrap();

        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let rv_type = backend.runtime_int_type();
            let ptr_type = backend.context_ref().ptr_type(inkwell::AddressSpace::default());
            let fn_type = rv_type.fn_type(&[ptr_type.into(), ptr_type.into()], false);

            let function = module.add_function("ptr_cmp", fn_type, None);
            let entry = backend.context_ref().append_basic_block(function, "entry");
            builder.position_at_end(entry);
            let left = function.get_nth_param(0).unwrap();
            let right = function.get_nth_param(1).unwrap();
            let eq = backend
                .compile_binop(crate::hir::BinOp::Eq, left, right, builder, module, None, None, None)
                .unwrap()
                .into_int_value();
            let neq = backend
                .compile_binop(crate::hir::BinOp::NotEq, left, right, builder, module, None, None, None)
                .unwrap()
                .into_int_value();
            let sum = builder.build_int_add(eq, neq, "sum").unwrap();
            builder.build_return(Some(&sum)).unwrap();
        }

        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("call i32 @rt_native_eq(i32"), "{ir}");
        assert!(ir.contains("call i32 @rt_native_neq(i32"), "{ir}");
        assert!(ir.contains("icmp ne i32 %eq, 0"), "{ir}");
        assert!(ir.contains("icmp ne i32 %neq, 0"), "{ir}");
        assert!(!ir.contains("declare i64 @rt_native_eq"), "{ir}");
        assert!(!ir.contains("declare i64 @rt_native_neq"), "{ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn unsigned_ordering_compares_use_unsigned_icmp() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("unsigned_ordering_test").unwrap();

        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let rv_type = backend.runtime_int_type();
            let fn_type = rv_type.fn_type(&[rv_type.into(), rv_type.into()], false);

            for (ty_label, ty_id) in [
                ("u8", crate::hir::TypeId::U8),
                ("u16", crate::hir::TypeId::U16),
                ("u32", crate::hir::TypeId::U32),
                ("u64", crate::hir::TypeId::U64),
            ] {
                for (op_label, op) in [
                    ("lt", crate::hir::BinOp::Lt),
                    ("le", crate::hir::BinOp::LtEq),
                    ("gt", crate::hir::BinOp::Gt),
                    ("ge", crate::hir::BinOp::GtEq),
                ] {
                    let fn_name = format!("{op_label}_{ty_label}");
                    let function = module.add_function(&fn_name, fn_type, None);
                    let entry = backend.context_ref().append_basic_block(function, "entry");
                    builder.position_at_end(entry);
                    let left = function.get_nth_param(0).unwrap();
                    let right = function.get_nth_param(1).unwrap();
                    let result = backend
                        .compile_binop(op, left, right, builder, module, None, Some(ty_id), Some(ty_id))
                        .unwrap()
                        .into_int_value();
                    builder.build_return(Some(&result)).unwrap();
                }
            }
        }

        let ir = backend.get_ir().unwrap();
        assert_eq!(ir.matches("icmp ult i64").count(), 4, "{ir}");
        assert_eq!(ir.matches("icmp ule i64").count(), 4, "{ir}");
        assert_eq!(ir.matches("icmp ugt i64").count(), 4, "{ir}");
        assert_eq!(ir.matches("icmp uge i64").count(), 4, "{ir}");
        assert!(!ir.contains("icmp slt"), "{ir}");
        assert!(!ir.contains("icmp sle"), "{ir}");
        assert!(!ir.contains("icmp sgt"), "{ir}");
        assert!(!ir.contains("icmp sge"), "{ir}");
        assert!(!ir.contains("rt_native_cmp"), "{ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn mixed_sign_ordering_compares_guard_negative_signed() {
        let target = Target::new(TargetArch::X86_64, TargetOS::Linux);
        let backend = LlvmBackend::new(target).unwrap();
        backend.create_module("mixed_sign_ordering_test").unwrap();

        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let rv_type = backend.runtime_int_type();
            let fn_type = rv_type.fn_type(&[rv_type.into(), rv_type.into()], false);

            for (name, op, lhs_ty, rhs_ty) in [
                ("i64_lt_u64", crate::hir::BinOp::Lt, crate::hir::TypeId::I64, crate::hir::TypeId::U64),
                ("i64_le_u64", crate::hir::BinOp::LtEq, crate::hir::TypeId::I64, crate::hir::TypeId::U64),
                ("u64_gt_i64", crate::hir::BinOp::Gt, crate::hir::TypeId::U64, crate::hir::TypeId::I64),
                ("u64_ge_i64", crate::hir::BinOp::GtEq, crate::hir::TypeId::U64, crate::hir::TypeId::I64),
                ("i64_eq_u64", crate::hir::BinOp::Eq, crate::hir::TypeId::I64, crate::hir::TypeId::U64),
                ("i64_ne_u64", crate::hir::BinOp::NotEq, crate::hir::TypeId::I64, crate::hir::TypeId::U64),
            ] {
                let function = module.add_function(name, fn_type, None);
                let entry = backend.context_ref().append_basic_block(function, "entry");
                builder.position_at_end(entry);
                let left = function.get_nth_param(0).unwrap();
                let right = function.get_nth_param(1).unwrap();
                let result = backend
                    .compile_binop(op, left, right, builder, module, None, Some(lhs_ty), Some(rhs_ty))
                    .unwrap()
                    .into_int_value();
                builder.build_return(Some(&result)).unwrap();
            }
        }

        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("icmp ult i64"), "{ir}");
        assert!(ir.contains("icmp ule i64"), "{ir}");
        assert!(ir.contains("icmp ugt i64"), "{ir}");
        assert!(ir.contains("icmp uge i64"), "{ir}");
        assert!(ir.contains("icmp slt i64 %0, 0"), "{ir}");
        assert!(ir.contains("icmp slt i64 %1, 0"), "{ir}");
        assert_eq!(ir.matches("select i1 %neg").count(), 6, "{ir}");
        backend.verify().unwrap();
    }
}
