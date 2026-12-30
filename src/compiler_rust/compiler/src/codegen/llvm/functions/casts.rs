use super::LlvmBackend;
use crate::error::CompileError;

#[cfg(feature = "llvm")]
use inkwell::builder::Builder;
#[cfg(feature = "llvm")]
use inkwell::module::Module;
#[cfg(feature = "llvm")]
use inkwell::types::BasicTypeEnum;

fn runtime_integer_cast_requires_decode(from_type: crate::hir::TypeId, to_type: crate::hir::TypeId) -> bool {
    matches!(from_type, crate::hir::TypeId::ANY | crate::hir::TypeId::STRING)
        && matches!(
            to_type,
            crate::hir::TypeId::I8
                | crate::hir::TypeId::I16
                | crate::hir::TypeId::I32
                | crate::hir::TypeId::I64
                | crate::hir::TypeId::U8
                | crate::hir::TypeId::U16
                | crate::hir::TypeId::U32
                | crate::hir::TypeId::U64
        )
}

// An explicit semantic integer -> f64/f32 cast is numeric conversion, not the
// representation-only bitcast used when moving an existing f64 through the
// RuntimeValue ABI. Do not classify ANY/text/nominal runtime words as integers
// merely because their physical LLVM value happens to be an IntValue.
fn explicit_integer_to_float_source(
    from_type: crate::hir::TypeId,
    to_type: crate::hir::TypeId,
) -> Option<(u32, bool)> {
    use crate::hir::TypeId as T;
    if to_type != T::F64 && to_type != T::F32 {
        return None;
    }
    match from_type {
        T::I8 => Some((8, true)),
        T::I16 => Some((16, true)),
        T::I32 => Some((32, true)),
        T::I64 => Some((64, true)),
        T::U8 => Some((8, false)),
        T::U16 => Some((16, false)),
        T::U32 => Some((32, false)),
        T::U64 => Some((64, false)),
        // `true as f32` is 1.0: a bool is a 1-bit unsigned integer here. It
        // used to fall through, so the cast returned the word 1 and the f32
        // spill decoded it as f64 bits (0.0); `as f64` read a denormal.
        T::BOOL => Some((1, false)),
        _ => None,
    }
}

/// Width and signedness of an explicit float -> integer conversion target
/// (`x as u8`, `x.to_i32()`). `None` for every non-primitive-integer target.
pub(in crate::codegen::llvm) fn float_to_int_target(to_type: crate::hir::TypeId) -> Option<(u32, bool)> {
    use crate::hir::TypeId as T;
    match to_type {
        T::I8 => Some((8, true)),
        T::I16 => Some((16, true)),
        T::I32 => Some((32, true)),
        T::I64 => Some((64, true)),
        T::U8 => Some((8, false)),
        T::U16 => Some((16, false)),
        T::U32 => Some((32, false)),
        T::U64 => Some((64, false)),
        _ => None,
    }
}

/// The integer target type named by a numeric cast method leaf
/// (`to_int`/`to_i64`/`to_i32`/`to_u8`/...).
pub(in crate::codegen::llvm) fn int_cast_method_target(method: &str) -> Option<crate::hir::TypeId> {
    use crate::hir::TypeId as T;
    match method {
        "to_i8" => Some(T::I8),
        "to_i16" => Some(T::I16),
        "to_i32" => Some(T::I32),
        "to_i64" | "to_int" => Some(T::I64),
        "to_u8" => Some(T::U8),
        "to_u16" => Some(T::U16),
        "to_u32" => Some(T::U32),
        "to_u64" => Some(T::U64),
        _ => None,
    }
}

/// The float receiver type MIR lowering recorded in a numeric cast method
/// name. MIR qualifies the method with the receiver's HIR type
/// (`f64.to_int`, `f32.to_i32`, or the sanitized `f64_dot_to_int`), so this
/// is a HIR fact carried by the instruction, not a backend vreg guess.
pub(in crate::codegen::llvm) fn float_receiver_owner(func_name: &str) -> Option<crate::hir::TypeId> {
    let dotted = func_name.replace("_dot_", ".");
    let (owner, _method) = dotted.rsplit_once('.')?;
    match owner {
        "f64" => Some(crate::hir::TypeId::F64),
        "f32" => Some(crate::hir::TypeId::F32),
        _ => None,
    }
}

impl LlvmBackend {
    /// Explicit float -> integer conversion with the interpreter's semantics
    /// (`semantics::cast_float_to_numeric`, Rust `as`): truncate toward zero,
    /// saturate to the target range, NaN -> 0. Cranelift lowers the same
    /// conversion through `float_to_int_saturating` (`instr/helpers.rs`).
    /// `llvm.fpto{s,u}i.sat` is used because plain `fptosi` is poison on NaN
    /// and out-of-range input (aarch64 `fcvtzs` happens to saturate, x86_64
    /// `cvttsd2si` does not).
    ///
    /// `from_type` is the HIR float type (MIR `Cast.from_ty`, or the `f64.`/
    /// `f32.` owner of a cast method). An integer carrier of such a value is
    /// ASSUMED to hold the float's IEEE bits (`coerce_value_to_type`'s
    /// f64 <-> i64 bitcast arms) and is reinterpreted, not value-converted.
    /// That holds only when every producer of an F32/F64 vreg yields a float
    /// or its bits; a producer that leaves an integer VALUE in a float-typed
    /// vreg makes this read a denormal (mixed int/float binops did, fixed in
    /// `compile_binop`). Fix such a producer; do not guess here.
    ///
    /// The result is widened back to the runtime integer width (sign-extended
    /// for signed targets, zero-extended for unsigned) so a narrow result
    /// reads as the same number wherever it flows, like a narrowing `Cast`.
    /// doc/08_tracking/bug/llvm_f64_to_int_returns_ieee_bits_2026-12-09.md
    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn compile_float_to_int(
        &self,
        source_val: inkwell::values::BasicValueEnum<'static>,
        from_type: crate::hir::TypeId,
        to_type: crate::hir::TypeId,
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<inkwell::values::BasicValueEnum<'static>, CompileError> {
        use inkwell::values::BasicValueEnum;
        let (bits, signed) = float_to_int_target(to_type).ok_or_else(|| {
            CompileError::semantic(format!("float-to-int cast to non-integer type {:?}", to_type))
        })?;
        let context = self.context_ref();
        let float = match source_val {
            BasicValueEnum::FloatValue(value) => value,
            BasicValueEnum::IntValue(word) => {
                let width = word.get_type().get_bit_width();
                let carrier = match width {
                    32 => context.f32_type(),
                    64 => context.f64_type(),
                    _ => {
                        return Err(CompileError::semantic(format!(
                            "float-to-int cast of {:?}: {}-bit integer carrier is not a float encoding",
                            from_type, width
                        )))
                    }
                };
                builder
                    .build_bit_cast(word, carrier, "float_carrier")
                    .map_err(|e| crate::error::factory::llvm_build_failed("float carrier bitcast", &e))?
                    .into_float_value()
            }
            other => {
                return Err(CompileError::semantic(format!(
                    "float-to-int cast of {:?} requires a float or float-bits source, got {:?}",
                    from_type, other
                )))
            }
        };
        let float_type = float.get_type();
        let float_bits = if float_type == context.f32_type() { 32 } else { 64 };
        let int_type = match bits {
            8 => context.i8_type(),
            16 => context.i16_type(),
            32 => context.i32_type(),
            _ => context.i64_type(),
        };
        let intrinsic = format!(
            "llvm.fpto{}i.sat.i{}.f{}",
            if signed { "s" } else { "u" },
            bits,
            float_bits
        );
        let function = module
            .get_function(&intrinsic)
            .unwrap_or_else(|| module.add_function(&intrinsic, int_type.fn_type(&[float_type.into()], false), None));
        let converted = builder
            .build_call(function, &[float.into()], "float_to_int_sat")
            .map_err(|e| crate::error::factory::llvm_build_failed(&intrinsic, &e))?
            .try_as_basic_value()
            .basic()
            .ok_or_else(|| CompileError::semantic(format!("{intrinsic} returned no value")))?
            .into_int_value();
        let runtime = self.runtime_int_type();
        if bits >= runtime.get_bit_width() {
            return Ok(converted.into());
        }
        let widened = if signed {
            builder.build_int_s_extend(converted, runtime, "float_to_int_sext")
        } else {
            builder.build_int_z_extend(converted, runtime, "float_to_int_zext")
        }
        .map_err(|e| crate::error::factory::llvm_build_failed("float-to-int widen", &e))?;
        Ok(widened.into())
    }

    // ============================================================================
    // Cast Instructions
    // ============================================================================

    #[cfg(feature = "llvm")]
    pub(in crate::codegen::llvm) fn compile_cast(
        &self,
        source_val: inkwell::values::BasicValueEnum<'static>,
        from_type: &crate::hir::TypeId,
        to_type: &crate::hir::TypeId,
        builder: &Builder<'static>,
        module: &Module<'static>,
    ) -> Result<inkwell::values::BasicValueEnum<'static>, CompileError> {
        // Explicit float -> integer conversion (`x as i64`, `x as u8`). This
        // used to fall through to the representation-only tail below and
        // return the float unchanged, so the first i64 consumer bitcast it and
        // `8.7 as i64` read 4621087282649523814. The HIR source type decides;
        // a FloatValue source is a real float too (MIR may annotate a float
        // result with an integer `from_ty`, see Cranelift's `compile_cast`).
        if float_to_int_target(*to_type).is_some() {
            let float_from = match (*from_type, source_val) {
                (crate::hir::TypeId::F32 | crate::hir::TypeId::F64, _) => Some(*from_type),
                (crate::hir::TypeId::ANY | crate::hir::TypeId::STRING, _) => None,
                (_, inkwell::values::BasicValueEnum::FloatValue(value)) => {
                    Some(if value.get_type() == self.context_ref().f32_type() {
                        crate::hir::TypeId::F32
                    } else {
                        crate::hir::TypeId::F64
                    })
                }
                _ => None,
            };
            if let Some(float_from) = float_from {
                return self.compile_float_to_int(source_val, float_from, *to_type, builder, module);
            }
        }

        if let Some((bits, signed)) = explicit_integer_to_float_source(*from_type, *to_type) {
            let mut integer = match source_val {
                inkwell::values::BasicValueEnum::IntValue(value) => value,
                _ => {
                    return Err(CompileError::semantic(
                        "explicit integer-to-f64 cast requires an integer SSA source".to_string(),
                    ));
                }
            };
            // The native ABI may carry a narrow scalar in a runtime-width
            // register. Restore its semantic width before signed/unsigned
            // conversion; do not reinterpret those integer bits as a double.
            let source_width = integer.get_type().get_bit_width();
            let semantic_type = match bits {
                1 => self.context_ref().bool_type(),
                8 => self.context_ref().i8_type(),
                16 => self.context_ref().i16_type(),
                32 => self.context_ref().i32_type(),
                64 => self.context_ref().i64_type(),
                _ => unreachable!("primitive integer cast width"),
            };
            if bits == 1 && source_width > 1 {
                // Any non-zero bool word is true; do not keep only its low bit.
                integer = builder
                    .build_int_compare(
                        inkwell::IntPredicate::NE,
                        integer,
                        integer.get_type().const_zero(),
                        "numeric_cast_bool",
                    )
                    .map_err(|e| crate::error::factory::llvm_build_failed("numeric cast bool", &e))?;
            } else if source_width > bits {
                integer = builder
                    .build_int_truncate(integer, semantic_type, "numeric_cast_narrow")
                    .map_err(|e| crate::error::factory::llvm_build_failed("numeric cast narrow", &e))?;
            } else if source_width < bits {
                integer = if signed {
                    builder.build_int_s_extend(integer, semantic_type, "numeric_cast_sext")
                } else {
                    builder.build_int_z_extend(integer, semantic_type, "numeric_cast_zext")
                }
                .map_err(|e| crate::error::factory::llvm_build_failed("numeric cast extend", &e))?;
            }
            // One rounding straight to the target width, like the interpreter's
            // `value as f32` (`semantics::cast_rules`). The f32 result is a
            // FloatValue, so the F32 vreg spill stores it as a float; returning
            // the integer word let that spill decode it as f64 bits (0.0 / NaN).
            let float_type = if *to_type == crate::hir::TypeId::F32 {
                self.context_ref().f32_type()
            } else {
                self.context_ref().f64_type()
            };
            let converted = if signed {
                builder.build_signed_int_to_float(integer, float_type, "numeric_sitofp")
            } else {
                builder.build_unsigned_int_to_float(integer, float_type, "numeric_uitofp")
            }
            .map_err(|e| crate::error::factory::llvm_build_failed("numeric integer-to-float cast", &e))?;
            return Ok(converted.into());
        }

        if runtime_integer_cast_requires_decode(*from_type, *to_type) {
            match *to_type {
                crate::hir::TypeId::I8
                | crate::hir::TypeId::I16
                | crate::hir::TypeId::I32
                | crate::hir::TypeId::I64
                | crate::hir::TypeId::U8
                | crate::hir::TypeId::U16
                | crate::hir::TypeId::U32
                | crate::hir::TypeId::U64 => {
                    let rv_type = self.runtime_int_type();
                    let src_int = self
                        .coerce_value_to_type(source_val, Some(rv_type.into()), builder)?
                        .into_int_value();
                    let fn_type = rv_type.fn_type(&[rv_type.into()], false);
                    let unwrap_name = if *to_type == crate::hir::TypeId::U64 && *from_type == crate::hir::TypeId::ANY {
                        "rt_value_as_u64"
                    } else {
                        "rt_value_as_int"
                    };
                    let func = module
                        .get_function(unwrap_name)
                        .unwrap_or_else(|| module.add_function(unwrap_name, fn_type, None));
                    let call = builder
                        .build_call(func, &[src_int.into()], unwrap_name)
                        .map_err(|e| crate::error::factory::llvm_build_failed("call rt_value_as_int", &e))?;
                    let raw_i64 = call
                        .try_as_basic_value()
                        .basic()
                        .ok_or_else(|| CompileError::semantic(format!("{unwrap_name} returned no value")))?
                        .into_int_value();
                    let narrowed = match *to_type {
                        crate::hir::TypeId::I8 | crate::hir::TypeId::U8 => builder
                            .build_int_truncate(raw_i64, self.context_ref().i8_type(), "any_to_i8")
                            .map_err(|e| crate::error::factory::llvm_build_failed("trunc any->i8", &e))?
                            .into(),
                        crate::hir::TypeId::I16 | crate::hir::TypeId::U16 => builder
                            .build_int_truncate(raw_i64, self.context_ref().i16_type(), "any_to_i16")
                            .map_err(|e| crate::error::factory::llvm_build_failed("trunc any->i16", &e))?
                            .into(),
                        crate::hir::TypeId::I32 | crate::hir::TypeId::U32 => {
                            if raw_i64.get_type().get_bit_width() > 32 {
                                builder
                                    .build_int_truncate(raw_i64, self.context_ref().i32_type(), "any_to_i32")
                                    .map_err(|e| crate::error::factory::llvm_build_failed("trunc any->i32", &e))?
                                    .into()
                            } else {
                                raw_i64.into()
                            }
                        }
                        _ => raw_i64.into(),
                    };
                    return Ok(narrowed);
                }
                _ => {}
            }
        }

        // Explicit narrowing (`300 as u8`): keep the low bits and extend them
        // back to the carrier width with the target's signedness, as the
        // interpreter and Cranelift do. This returned the wide value unchanged.
        // doc/08_tracking/bug/seed_llvm_int_narrowing_cast_is_noop_2026-12-22.md
        if let (Some(_), Some((bits, signed)), inkwell::values::BasicValueEnum::IntValue(value)) = (
            explicit_integer_to_float_source(*from_type, crate::hir::TypeId::F64),
            float_to_int_target(*to_type),
            source_val,
        ) {
            let carrier = value.get_type();
            if carrier.get_bit_width() > bits {
                let failed = |e| crate::error::factory::llvm_build_failed("integer narrowing cast", &e);
                let narrow_type = match bits {
                    8 => self.context_ref().i8_type(),
                    16 => self.context_ref().i16_type(),
                    _ => self.context_ref().i32_type(),
                };
                let narrow = builder
                    .build_int_truncate(value, narrow_type, "int_cast_narrow")
                    .map_err(failed)?;
                let extended = if signed {
                    builder.build_int_s_extend(narrow, carrier, "int_cast_sext")
                } else {
                    builder.build_int_z_extend(narrow, carrier, "int_cast_zext")
                };
                return Ok(extended.map_err(failed)?.into());
            }
        }

        // Preserve the existing representation-only handling for other cast
        // categories. Numeric integer-to-f64 conversion is handled above;
        // generic ABI reconciliation still preserves an existing float's bits.
        Ok(source_val)
    }
}

#[cfg(test)]
mod tests {
    use super::{explicit_integer_to_float_source, runtime_integer_cast_requires_decode};
    use crate::hir::TypeId;

    #[test]
    fn tagged_any_and_text_integer_casts_require_runtime_decode() {
        assert!(runtime_integer_cast_requires_decode(TypeId::ANY, TypeId::I64));
        assert!(runtime_integer_cast_requires_decode(TypeId::STRING, TypeId::I64));
        assert!(runtime_integer_cast_requires_decode(TypeId::STRING, TypeId::U8));
        assert!(!runtime_integer_cast_requires_decode(TypeId::I64, TypeId::I64));
        assert!(!runtime_integer_cast_requires_decode(TypeId::STRING, TypeId::F64));
    }

    #[test]
    fn explicit_integer_to_f64_is_gated_by_semantic_type() {
        assert_eq!(explicit_integer_to_float_source(TypeId::I64, TypeId::F64), Some((64, true)));
        assert_eq!(explicit_integer_to_float_source(TypeId::U64, TypeId::F64), Some((64, false)));
        for from in [TypeId::ANY, TypeId::STRING, TypeId::F32, TypeId::F64] {
            assert_eq!(explicit_integer_to_float_source(from, TypeId::F64), None);
        }
        assert_eq!(explicit_integer_to_float_source(TypeId::I64, TypeId::I64), None);
        assert_eq!(explicit_integer_to_float_source(TypeId::I64, TypeId::F32), Some((64, true)));
        assert_eq!(explicit_integer_to_float_source(TypeId::U8, TypeId::F32), Some((8, false)));
        assert_eq!(explicit_integer_to_float_source(TypeId::ANY, TypeId::F32), None);
        assert_eq!(explicit_integer_to_float_source(TypeId::BOOL, TypeId::F32), Some((1, false)));
        assert_eq!(explicit_integer_to_float_source(TypeId::BOOL, TypeId::F64), Some((1, false)));
    }

    #[cfg(feature = "llvm")]
    fn verify_numeric_f64_module_and_object(arch: simple_common::target::TargetArch, machine: [u8; 2]) {
        use super::LlvmBackend;
        use simple_common::target::{Target, TargetOS};

        let backend = LlvmBackend::new(Target::new(arch, TargetOS::Windows)).unwrap();
        backend.create_module("explicit_numeric_f64_cast").unwrap();
        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let double = backend.context_ref().f64_type();
            for (name, source) in [
                ("cast_i8", TypeId::I8), ("cast_u8", TypeId::U8),
                ("cast_i16", TypeId::I16), ("cast_u16", TypeId::U16),
                ("cast_i32", TypeId::I32), ("cast_u32", TypeId::U32),
                ("cast_i64", TypeId::I64), ("cast_u64", TypeId::U64),
            ] {
                let input = backend.runtime_int_type();
                let function = module.add_function(name, double.fn_type(&[input.into()], false), None);
                builder.position_at_end(backend.context_ref().append_basic_block(function, "entry"));
                let converted = backend.compile_cast(
                    function.get_first_param().unwrap(), &source, &TypeId::F64, builder, module,
                ).unwrap();
                // The baseline's no-op becomes an ABI bitcast here, making
                // the missing numeric conversion observable in real LLVM IR.
                let returned = backend.coerce_value_to_type(converted, Some(double.into()), builder).unwrap();
                builder.build_return(Some(&returned)).unwrap();
            }
            // Keep the separate ABI-only bitcast behavior unchanged.
            let word = backend.context_ref().i64_type();
            let function = module.add_function("abi_float_bits", double.fn_type(&[word.into()], false), None);
            builder.position_at_end(backend.context_ref().append_basic_block(function, "entry"));
            let returned = backend.coerce_value_to_type(
                function.get_first_param().unwrap(), Some(double.into()), builder,
            ).unwrap();
            builder.build_return(Some(&returned)).unwrap();
        }
        let ir = backend.get_ir().unwrap();
        for width in [8, 16, 32, 64] {
            for (prefix, instruction) in [("i", "sitofp"), ("u", "uitofp")] {
                let name = format!("@cast_{prefix}{width}(");
                let start = ir.find(&name).unwrap_or_else(|| panic!("missing function {name}: {ir}"));
                let tail = &ir[start..];
                let end = tail.find("\n}").expect("numeric cast function body");
                let body = &tail[..end];
                assert!(body.contains(&format!("{instruction} i{width}")),
                    "{name} must retain its own signedness and width: {body}");
            }
        }
        assert!(ir.contains("trunc i"), "runtime-width inputs must restore narrow semantics: {ir}");
        if backend.runtime_int_type().get_bit_width() == 32 {
            assert!(ir.contains("sext i32") && ir.contains("zext i32"), "32-bit carriers must widen signed/unsigned i64 distinctly: {ir}");
        }
        assert!(ir.contains("bitcast i64") && ir.contains("to double"), "ABI bitcast disappeared: {ir}");
        assert!(!ir.contains("@rt_value_as_float"), "raw integers must not enter tagged-float decoding: {ir}");
        backend.verify().unwrap();
        let object = backend.emit_object(&crate::mir::MirModule::new()).unwrap();
        assert!(object.len() > 20, "no COFF sections emitted");
        assert_eq!(&object[..2], &machine, "wrong COFF target machine");
    }

    #[cfg(feature = "llvm")]
    #[test]
    fn explicit_numeric_f64_casts_emit_verified_x64_ir_and_coff() {
        verify_numeric_f64_module_and_object(simple_common::target::TargetArch::X86_64, [0x64, 0x86]);
    }

    #[cfg(feature = "llvm")]
    #[test]
    fn explicit_numeric_f64_casts_emit_verified_x86_ir_and_coff() {
        verify_numeric_f64_module_and_object(simple_common::target::TargetArch::X86, [0x4c, 0x01]);
    }

    #[cfg(feature = "llvm")]
    #[test]
    fn rv32_any_to_i32_and_u32_cast_skips_same_width_trunc() {
        use crate::codegen::llvm::LlvmBackend;
        use simple_common::target::{Target, TargetArch, TargetOS};

        let backend = LlvmBackend::new(Target::new(TargetArch::Riscv32, TargetOS::SimpleOS)).unwrap();
        backend.create_module("rv32_any_to_i32").unwrap();
        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let i32_ty = backend.context_ref().i32_type();
            let func = module.add_function("decode_i32", i32_ty.fn_type(&[i32_ty.into()], false), None);
            let entry = backend.context_ref().append_basic_block(func, "entry");
            builder.position_at_end(entry);
            let param = func.get_first_param().unwrap();
            let s32 = backend
                .compile_cast(param, &TypeId::ANY, &TypeId::I32, builder, module)
                .unwrap()
                .into_int_value();
            let u32_val = backend
                .compile_cast(param, &TypeId::ANY, &TypeId::U32, builder, module)
                .unwrap()
                .into_int_value();
            let sum = builder.build_int_add(s32, u32_val, "sum").unwrap();
            builder.build_return(Some(&sum)).unwrap();
        }
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("call i32 @rt_value_as_int(i32"), "{ir}");
        assert!(!ir.contains("trunc i32"), "must not emit invalid trunc i32 to i32:\n{ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn float_to_int_targets_and_owners_are_read_from_mir_names() {
        use super::{float_receiver_owner, float_to_int_target, int_cast_method_target};
        assert_eq!(float_to_int_target(TypeId::I64), Some((64, true)));
        assert_eq!(float_to_int_target(TypeId::I32), Some((32, true)));
        assert_eq!(float_to_int_target(TypeId::U8), Some((8, false)));
        assert_eq!(float_to_int_target(TypeId::F64), None);
        assert_eq!(float_to_int_target(TypeId::ANY), None);
        assert_eq!(int_cast_method_target("to_int"), Some(TypeId::I64));
        assert_eq!(int_cast_method_target("to_i32"), Some(TypeId::I32));
        assert_eq!(int_cast_method_target("to_u8"), Some(TypeId::U8));
        assert_eq!(int_cast_method_target("to_f64"), None);
        assert_eq!(float_receiver_owner("f64.to_int"), Some(TypeId::F64));
        assert_eq!(float_receiver_owner("f64_dot_to_i32"), Some(TypeId::F64));
        assert_eq!(float_receiver_owner("f32.to_i64"), Some(TypeId::F32));
        for name in ["to_int", "i64.to_int", "text.to_int", "Holder.to_int", "app__f64.to_int"] {
            assert_eq!(float_receiver_owner(name), None, "{name}");
        }
    }

    /// Every explicit f64 -> integer conversion form, compiled through the real
    /// MIR entry points (`MirInst::Cast` and `MirInst::MethodCallStatic
    /// f64.to_*`), JIT-executed on the host and compared with Rust `as`
    /// (the interpreter's `cast_float_to_numeric`): truncate toward zero,
    /// saturate, NaN -> 0. Before the fix every 64-bit form returned the IEEE
    /// bits (`8.7` -> 4621087282649523814) and `as i32`/`as u8` did too.
    /// doc/08_tracking/bug/llvm_f64_to_int_returns_ieee_bits_2026-12-09.md
    #[cfg(feature = "llvm")]
    #[test]
    fn llvm_f64_to_int_cast_and_methods_convert_the_value() {
        use crate::codegen::llvm::LlvmBackend;
        use crate::mir::{MirFunction, MirInst, MirLocal, LocalKind, Terminator, VReg};
        use simple_common::target::Target;

        #[derive(Clone, Copy)]
        enum Form {
            Method(&'static str),
            Cast(TypeId),
        }
        let forms: [(&str, Form, fn(f64) -> i64); 9] = [
            ("m_to_int", Form::Method("f64.to_int"), |x| x as i64),
            ("m_to_i64", Form::Method("f64.to_i64"), |x| x as i64),
            ("m_to_i32", Form::Method("f64.to_i32"), |x| x as i32 as i64),
            ("m_to_u8", Form::Method("f64.to_u8"), |x| x as u8 as i64),
            ("m_to_u64", Form::Method("f64.to_u64"), |x| x as u64 as i64),
            ("c_i64", Form::Cast(TypeId::I64), |x| x as i64),
            ("c_i32", Form::Cast(TypeId::I32), |x| x as i32 as i64),
            ("c_u8", Form::Cast(TypeId::U8), |x| x as u8 as i64),
            ("c_i16", Form::Cast(TypeId::I16), |x| x as i16 as i64),
        ];
        let inputs = [
            8.7, -8.7, 0.5, -0.5, 300.7, 3_000_000_000.5, 1.0e20, -1.0e20, f64::NAN, f64::INFINITY,
            f64::NEG_INFINITY,
        ];
        let backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module("f64_to_int_matrix").unwrap();
        for (name, form, _) in forms {
            // Param form: the f64 arrives as a function parameter.
            let mut func = MirFunction::new(name.to_string(), TypeId::I64, simple_parser::ast::Visibility::Public);
            func.params.push(MirLocal {
                name: "x".to_string(),
                ty: TypeId::F64,
                kind: LocalKind::Parameter,
                is_ghost: false,
            });
            func.blocks[0].instructions.push(match form {
                Form::Method(func_name) => MirInst::MethodCallStatic {
                    dest: Some(VReg(1)),
                    receiver: VReg(0),
                    func_name: func_name.to_string(),
                    args: vec![],
                },
                Form::Cast(to_ty) => MirInst::Cast { dest: VReg(1), source: VReg(0), from_ty: TypeId::F64, to_ty },
            });
            func.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
            backend.compile_function(&func).unwrap();
        }
        // Const form: `val fl = 8.7; fl.to_int()` -- the bug record's repro.
        let mut func = MirFunction::new("const_to_int".to_string(), TypeId::I64, simple_parser::ast::Visibility::Public);
        func.blocks[0].instructions.push(MirInst::ConstFloat { dest: VReg(0), value: 8.7 });
        func.blocks[0].instructions.push(MirInst::MethodCallStatic {
            dest: Some(VReg(1)),
            receiver: VReg(0),
            func_name: "f64.to_int".to_string(),
            args: vec![],
        });
        func.blocks[0].instructions.push(MirInst::Cast { dest: VReg(2), source: VReg(0), from_ty: TypeId::F64, to_ty: TypeId::I64 });
        func.blocks[0].instructions.push(MirInst::BinOp {
            dest: VReg(3),
            op: crate::hir::BinOp::Add,
            left: VReg(1),
            right: VReg(2),
        });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(3)));
        backend.compile_function(&func).unwrap();

        let ir = backend.get_ir().unwrap();
        for intrinsic in ["llvm.fptosi.sat.i64.f64", "llvm.fptosi.sat.i32.f64", "llvm.fptoui.sat.i8.f64", "llvm.fptoui.sat.i64.f64", "llvm.fptosi.sat.i16.f64"] {
            assert!(ir.contains(intrinsic), "missing {intrinsic}:\n{ir}");
        }
        assert!(!ir.contains("rt_to_int_dynamic"), "a float receiver must not take the integer identity path:\n{ir}");
        backend.verify().unwrap();

        let module = backend.take_module().unwrap();
        let engine = module.create_jit_execution_engine(inkwell::OptimizationLevel::None).unwrap();
        let param_is_double = module
            .get_function("m_to_int")
            .unwrap()
            .get_type()
            .get_param_types()
            .first()
            .is_some_and(|ty| ty.is_float_type());
        let mut wrong = Vec::new();
        for (name, _, expect) in forms {
            let addr = engine.get_function_address(name).unwrap();
            for x in inputs {
                let got = if param_is_double {
                    let f: unsafe extern "C" fn(f64) -> i64 = unsafe { std::mem::transmute(addr) };
                    unsafe { f(x) }
                } else {
                    let f: unsafe extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(addr) };
                    unsafe { f(x.to_bits() as i64) }
                };
                if got != expect(x) {
                    wrong.push(format!("{name}({x}) = {got}, want {}", expect(x)));
                }
            }
        }
        let addr = engine.get_function_address("const_to_int").unwrap();
        let f: unsafe extern "C" fn() -> i64 = unsafe { std::mem::transmute(addr) };
        let got = unsafe { f() };
        if got != 16 {
            wrong.push(format!("const 8.7.to_int() + (8.7 as i64) = {got}, want 16"));
        }
        assert!(wrong.is_empty(), "{} wrong:\n{}", wrong.len(), wrong.join("\n"));
    }

    /// `x as u8` and friends must drop the high bits, like the interpreter and
    /// Cranelift. JIT-executed on the host and compared with Rust `as`.
    /// doc/08_tracking/bug/seed_llvm_int_narrowing_cast_is_noop_2026-12-22.md
    #[cfg(feature = "llvm")]
    #[test]
    fn llvm_int_narrowing_cast_drops_the_high_bits() {
        use crate::codegen::llvm::LlvmBackend;
        use crate::mir::{LocalKind, MirFunction, MirInst, MirLocal, Terminator, VReg};
        use simple_common::target::Target;

        let forms: [(&str, TypeId, fn(i64) -> i64); 7] = [
            ("n_i8", TypeId::I8, |x| x as i8 as i64),
            ("n_i16", TypeId::I16, |x| x as i16 as i64),
            ("n_i32", TypeId::I32, |x| x as i32 as i64),
            ("n_u8", TypeId::U8, |x| x as u8 as i64),
            ("n_u16", TypeId::U16, |x| x as u16 as i64),
            ("n_u32", TypeId::U32, |x| x as u32 as i64),
            ("n_i64", TypeId::I64, |x| x),
        ];
        let backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module("int_narrowing").unwrap();
        for (name, to_ty, _) in forms {
            let mut func = MirFunction::new(name.to_string(), TypeId::I64, simple_parser::ast::Visibility::Public);
            func.params.push(MirLocal {
                name: "x".to_string(),
                ty: TypeId::I64,
                kind: LocalKind::Parameter,
                is_ghost: false,
            });
            func.blocks[0].instructions.push(MirInst::Cast { dest: VReg(1), source: VReg(0), from_ty: TypeId::I64, to_ty });
            func.blocks[0].terminator = Terminator::Return(Some(VReg(1)));
            backend.compile_function(&func).unwrap();
        }
        backend.verify().unwrap();
        let module = backend.take_module().unwrap();
        let engine = module.create_jit_execution_engine(inkwell::OptimizationLevel::None).unwrap();
        let mut wrong = Vec::new();
        for (name, _, expect) in forms {
            let addr = engine.get_function_address(name).unwrap();
            let f: unsafe extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(addr) };
            for x in [0, 1, -1, 200, 300, 40_000, 4_294_967_295, i64::MIN, i64::MAX] {
                let got = unsafe { f(x) };
                if got != expect(x) {
                    wrong.push(format!("{name}({x}) = {got}, want {}", expect(x)));
                }
            }
        }
        assert!(wrong.is_empty(), "{} wrong:\n{}", wrong.len(), wrong.join("\n"));
    }

    /// A float that crossed the i64 tagged-value ABI is its IEEE bits; the
    /// cast must reinterpret it, never convert the integer word.
    #[cfg(feature = "llvm")]
    #[test]
    fn llvm_f64_bits_carrier_cast_reinterprets_before_converting() {
        use crate::codegen::llvm::LlvmBackend;
        use simple_common::target::Target;

        let backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module("f64_carrier_cast").unwrap();
        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let word = backend.context_ref().i64_type();
            let function = module.add_function("carrier_to_i32", word.fn_type(&[word.into()], false), None);
            builder.position_at_end(backend.context_ref().append_basic_block(function, "entry"));
            let converted = backend
                .compile_cast(function.get_first_param().unwrap(), &TypeId::F64, &TypeId::I32, builder, module)
                .unwrap();
            builder.build_return(Some(&converted)).unwrap();
        }
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("bitcast i64") && ir.contains("llvm.fptosi.sat.i32.f64"), "{ir}");
        backend.verify().unwrap();
        let module = backend.take_module().unwrap();
        let engine = module.create_jit_execution_engine(inkwell::OptimizationLevel::None).unwrap();
        let addr = engine.get_function_address("carrier_to_i32").unwrap();
        let f: unsafe extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(addr) };
        for x in [-8.7f64, 8.7, 3.0e9, f64::NAN] {
            assert_eq!(unsafe { f(x.to_bits() as i64) }, x as i32 as i64, "{x}");
        }
    }

    /// Mixed int/float arithmetic promotes the integer side to float, so the
    /// following conversion sees the real product. Before, `compile_binop`'s
    /// mixed arm did integer math (`5 * 2.5` = 10) and the f64 slot bitcast
    /// that integer into a denormal, so `.to_int()` answered 0.
    #[cfg(feature = "llvm")]
    #[test]
    fn llvm_mixed_int_float_binop_promotes_before_conversion() {
        use crate::codegen::llvm::LlvmBackend;
        use crate::hir::BinOp;
        use crate::mir::{MirFunction, MirInst, MirLocal, LocalKind, Terminator, VReg};
        use simple_common::target::Target;

        let cases: [(&str, BinOp, f64, bool, fn(i64) -> i64); 5] = [
            ("mix_add", BinOp::Add, 0.5, false, |n| (n as f64 + 0.5) as i64),
            ("mix_mul", BinOp::Mul, 2.5, false, |n| (n as f64 * 2.5) as i64),
            ("mix_sub", BinOp::Sub, 0.25, false, |n| (n as f64 - 0.25) as i64),
            ("mix_div", BinOp::Div, 2.0, false, |n| (n as f64 / 2.0) as i64),
            ("mix_rsub", BinOp::Sub, 2.5, true, |n| (2.5 - n as f64) as i64),
        ];
        let backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module("mixed_int_float").unwrap();
        for (name, op, constant, float_left, _) in cases {
            let mut func = MirFunction::new(name.to_string(), TypeId::I64, simple_parser::ast::Visibility::Public);
            func.params.push(MirLocal {
                name: "n".to_string(),
                ty: TypeId::I64,
                kind: LocalKind::Parameter,
                is_ghost: false,
            });
            let block = &mut func.blocks[0].instructions;
            block.push(MirInst::ConstFloat { dest: VReg(1), value: constant });
            let (left, right) = if float_left { (VReg(1), VReg(0)) } else { (VReg(0), VReg(1)) };
            block.push(MirInst::BinOp { dest: VReg(2), op, left, right });
            block.push(MirInst::MethodCallStatic {
                dest: Some(VReg(3)),
                receiver: VReg(2),
                func_name: "f64.to_int".to_string(),
                args: vec![],
            });
            func.blocks[0].terminator = Terminator::Return(Some(VReg(3)));
            backend.compile_function(&func).unwrap();
        }
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("sitofp i64"), "the integer operand must be value-converted:\n{ir}");
        backend.verify().unwrap();
        let module = backend.take_module().unwrap();
        let engine = module.create_jit_execution_engine(inkwell::OptimizationLevel::None).unwrap();
        let mut wrong = Vec::new();
        for (name, _, _, _, expect) in cases {
            let addr = engine.get_function_address(name).unwrap();
            let f: unsafe extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(addr) };
            for n in [5i64, -3, 0, 7] {
                let got = unsafe { f(n) };
                if got != expect(n) {
                    wrong.push(format!("{name}({n}) = {got}, want {}", expect(n)));
                }
            }
        }
        assert!(wrong.is_empty(), "{} wrong:\n{}", wrong.len(), wrong.join("\n"));
    }

    /// Kept from the parallel fix e9065b77679 (gemini-neon lane): an
    /// explicit float -> integer `Cast` must value-convert, at the target's
    /// signedness, and never bitcast the double. It asserted plain
    /// `fptosi`/`fptoui`; the conversion is now the saturating intrinsic
    /// (`compile_float_to_int`), which is what the interpreter and Cranelift
    /// compute for NaN and out-of-range input.
    #[cfg(feature = "llvm")]
    #[test]
    fn explicit_float_to_int_casts_emit_saturating_fptosi_and_fptoui() {
        use crate::codegen::llvm::LlvmBackend;
        use simple_common::target::{Target, TargetArch, TargetOS};

        let backend = LlvmBackend::new(Target::new(TargetArch::Aarch64, TargetOS::Linux)).unwrap();
        backend.create_module("explicit_float_to_int").unwrap();
        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let f64_ty = backend.context_ref().f64_type();
            let i64_ty = backend.context_ref().i64_type();
            for (name, to) in [("f64_to_i64", TypeId::I64), ("f64_to_u8", TypeId::U8)] {
                let function = module.add_function(name, i64_ty.fn_type(&[f64_ty.into()], false), None);
                builder.position_at_end(backend.context_ref().append_basic_block(function, "entry"));
                let res = backend
                    .compile_cast(function.get_first_param().unwrap(), &TypeId::F64, &to, builder, module)
                    .unwrap();
                builder.build_return(Some(&res)).unwrap();
            }
        }
        let ir = backend.get_ir().unwrap();
        assert!(ir.contains("llvm.fptosi.sat.i64.f64"), "expected signed conversion in IR:\n{ir}");
        assert!(ir.contains("llvm.fptoui.sat.i8.f64"), "expected unsigned conversion in IR:\n{ir}");
        assert!(!ir.contains("bitcast double"), "must not bitcast double to int:\n{ir}");
        backend.verify().unwrap();
    }

    #[test]
    fn explicit_float_to_int_targets_cover_every_primitive_integer() {
        use super::float_to_int_target;
        assert_eq!(float_to_int_target(TypeId::U8), Some((8, false)));
        assert_eq!(float_to_int_target(TypeId::I32), Some((32, true)));
        assert_eq!(float_to_int_target(TypeId::U64), Some((64, false)));
        for to in [TypeId::F64, TypeId::F32, TypeId::STRING, TypeId::BOOL, TypeId::ANY] {
            assert_eq!(float_to_int_target(to), None, "{to:?}");
        }
    }

    /// Restores the source gating `explicit_float_to_int_is_gated_by_semantic_type`
    /// (e9065b77679) pinned: an ANY or text source never takes the float -> int
    /// conversion, even when its carrier is a FloatValue; it keeps the runtime
    /// decode. Only F32/F64 sources (or a non-erased FloatValue) convert.
    #[cfg(feature = "llvm")]
    #[test]
    fn explicit_float_to_int_is_gated_by_semantic_source_type() {
        use crate::codegen::llvm::LlvmBackend;
        use simple_common::target::Target;

        let backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module("float_to_int_gate").unwrap();
        {
            let module_ref = backend.module.borrow();
            let module = module_ref.as_ref().unwrap();
            let builder_ref = backend.builder.borrow();
            let builder = builder_ref.as_ref().unwrap();
            let word = backend.context_ref().i64_type();
            let double = backend.context_ref().f64_type();
            for (name, from, param_is_double) in [
                ("any_word", TypeId::ANY, false),
                ("text_word", TypeId::STRING, false),
                ("any_double", TypeId::ANY, true),
                ("text_double", TypeId::STRING, true),
            ] {
                let param = if param_is_double { double.into() } else { word.into() };
                let function = module.add_function(name, word.fn_type(&[param], false), None);
                builder.position_at_end(backend.context_ref().append_basic_block(function, "entry"));
                let converted = backend
                    .compile_cast(function.get_first_param().unwrap(), &from, &TypeId::I64, builder, module)
                    .unwrap();
                let returned = backend.coerce_value_to_type(converted, Some(word.into()), builder).unwrap();
                builder.build_return(Some(&returned)).unwrap();
            }
        }
        let ir = backend.get_ir().unwrap();
        assert!(!ir.contains("fptosi") && !ir.contains("fptoui"), "ANY/text sources must not float-convert:\n{ir}");
        assert!(ir.contains("@rt_value_as_int"), "ANY/text sources keep the runtime decode:\n{ir}");
        backend.verify().unwrap();
    }

    /// `w * s + 1.0` with `w: i64`: the int-left mixed product must be typed
    /// as its float result, or its slot is i64 and the next op `sitofp`s the
    /// stored IEEE bits. Pins `binop_result_type` through `compile_function`.
    #[cfg(feature = "llvm")]
    #[test]
    fn llvm_int_left_mixed_binop_result_feeds_the_next_float_op() {
        use crate::codegen::llvm::LlvmBackend;
        use crate::hir::BinOp;
        use crate::mir::{MirFunction, MirInst, MirLocal, LocalKind, Terminator, VReg};
        use simple_common::target::Target;

        let backend = LlvmBackend::new(Target::host()).unwrap();
        backend.create_module("int_left_mixed_chain").unwrap();
        let mut func = MirFunction::new("area".to_string(), TypeId::I64, simple_parser::ast::Visibility::Public);
        func.params.push(MirLocal { name: "w".to_string(), ty: TypeId::I64, kind: LocalKind::Parameter, is_ghost: false });
        func.params.push(MirLocal { name: "s".to_string(), ty: TypeId::F64, kind: LocalKind::Parameter, is_ghost: false });
        let block = &mut func.blocks[0].instructions;
        block.push(MirInst::BinOp { dest: VReg(2), op: BinOp::Mul, left: VReg(0), right: VReg(1) });
        block.push(MirInst::ConstFloat { dest: VReg(3), value: 1.0 });
        block.push(MirInst::BinOp { dest: VReg(4), op: BinOp::Add, left: VReg(2), right: VReg(3) });
        block.push(MirInst::ConstFloat { dest: VReg(5), value: 4.0 });
        block.push(MirInst::BinOp { dest: VReg(6), op: BinOp::Mul, left: VReg(4), right: VReg(5) });
        block.push(MirInst::Cast { dest: VReg(7), source: VReg(6), from_ty: TypeId::F64, to_ty: TypeId::I64 });
        func.blocks[0].terminator = Terminator::Return(Some(VReg(7)));
        backend.compile_function(&func).unwrap();
        backend.verify().unwrap();
        let module = backend.take_module().unwrap();
        let engine = module.create_jit_execution_engine(inkwell::OptimizationLevel::None).unwrap();
        let addr = engine.get_function_address("area").unwrap();
        let param_is_double = module.get_function("area").unwrap().get_type().get_param_types()[1].is_float_type();
        for (w, s) in [(3i64, 0.5f64), (-3, 0.5), (7, 0.25)] {
            let want = ((w as f64 * s + 1.0) * 4.0) as i64;
            let got = if param_is_double {
                let f: unsafe extern "C" fn(i64, f64) -> i64 = unsafe { std::mem::transmute(addr) };
                unsafe { f(w, s) }
            } else {
                let f: unsafe extern "C" fn(i64, i64) -> i64 = unsafe { std::mem::transmute(addr) };
                unsafe { f(w, s.to_bits() as i64) }
            };
            assert_eq!(got, want, "(({w} * {s}) + 1.0) * 4.0");
        }
    }
}
