// HIR types module - split from monolithic types.rs

use std::collections::HashMap;

// Module declarations
pub mod aop;
pub mod code_layout;
pub mod contracts;
pub mod expressions;
pub mod functions;
pub mod layout;
pub mod layout_config;
pub mod module;
pub mod statements;
pub mod type_system;
pub mod verification;

// GPU intrinsics
/// GPU intrinsic function kind for kernel-side operations
include!("../gpu_intrinsics.rs");

// Type registry
include!("../type_registry.rs");

// Re-export all public types
pub use aop::*;
pub use code_layout::*;
pub use contracts::*;
pub use expressions::*;
pub use functions::*;
pub use layout::*;
pub use layout_config::*;
pub use module::*;
pub use statements::*;
pub use type_system::*;
pub use verification::*;

/// Evaluate a constant integer enum discriminant expression (`A = 5`, `B = -2`,
/// `C = 1 << 3`, etc.). Returns `None` for non-constant expressions.
pub fn eval_enum_discriminant_expr(expr: &simple_parser::ast::Expr) -> Option<i64> {
    use simple_parser::ast::{BinOp, Expr, UnaryOp};
    match expr {
        Expr::Integer(n) => Some(*n),
        Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        } => eval_enum_discriminant_expr(operand).map(i64::wrapping_neg),
        Expr::Unary {
            op: UnaryOp::BitNot,
            operand,
        } => eval_enum_discriminant_expr(operand).map(|v| !v),
        Expr::Binary { op, left, right } => {
            let l = eval_enum_discriminant_expr(left)?;
            let r = eval_enum_discriminant_expr(right)?;
            match op {
                BinOp::Add => Some(l.wrapping_add(r)),
                BinOp::Sub => Some(l.wrapping_sub(r)),
                BinOp::Mul => Some(l.wrapping_mul(r)),
                BinOp::BitOr => Some(l | r),
                BinOp::BitAnd => Some(l & r),
                BinOp::BitXor => Some(l ^ r),
                BinOp::ShiftLeft => Some(l.wrapping_shl(r as u32)),
                BinOp::ShiftRight => Some(l.wrapping_shr(r as u32)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Compute each enum variant's declared integer value, matching C/Rust/Simple
/// semantics: start at `0`, explicit `= expr` sets the current value, and
/// subsequent variants increment by `1`.
pub fn compute_enum_variant_int_values(variants: &[simple_parser::ast::EnumVariant]) -> HashMap<String, i64> {
    let mut values = HashMap::with_capacity(variants.len());
    let mut next_val: i64 = 0;
    for v in variants {
        let cur = if let Some(expr) = &v.discriminant {
            eval_enum_discriminant_expr(expr).unwrap_or(next_val)
        } else {
            next_val
        };
        values.insert(v.name.clone(), cur);
        next_val = cur.wrapping_add(1);
    }
    values
}

#[cfg(test)]
mod tests {
    use super::*;
    use simple_parser::ast::{Mutability, Visibility};

    #[test]
    fn test_type_registry_builtins() {
        let registry = TypeRegistry::new();

        assert_eq!(registry.get(TypeId::VOID), Some(&HirType::Void));
        assert_eq!(registry.get(TypeId::BOOL), Some(&HirType::Bool));
        assert_eq!(registry.get(TypeId::I64), Some(&HirType::signed_int(64)));
        assert_eq!(registry.get(TypeId::F64), Some(&HirType::Float { bits: 64 }));
        assert_eq!(registry.get(TypeId::STRING), Some(&HirType::String));
    }

    #[test]
    fn test_type_registry_lookup() {
        let registry = TypeRegistry::new();

        // Primary type names with bit-width
        assert_eq!(registry.lookup("i64"), Some(TypeId::I64));
        assert_eq!(registry.lookup("i32"), Some(TypeId::I32));
        assert_eq!(registry.lookup("f64"), Some(TypeId::F64));
        assert_eq!(registry.lookup("f32"), Some(TypeId::F32));
        assert_eq!(registry.lookup("float"), Some(TypeId::F64));
        assert_eq!(registry.lookup("Float"), Some(TypeId::F64));
        assert_eq!(registry.lookup("bool"), Some(TypeId::BOOL));
        assert_eq!(registry.lookup("str"), Some(TypeId::STRING));
        assert_eq!(registry.lookup("Str"), Some(TypeId::STRING));
        assert_eq!(registry.lookup("int"), Some(TypeId::I64));
        assert_eq!(registry.lookup("Int"), Some(TypeId::I64));
        assert_eq!(registry.lookup("Bool"), Some(TypeId::BOOL));
        assert_eq!(registry.lookup("String"), Some(TypeId::STRING));
        assert_eq!(registry.lookup("Nil"), Some(TypeId::NIL));
        assert_eq!(registry.lookup("Void"), Some(TypeId::VOID));
        assert_eq!(registry.lookup("any"), Some(TypeId::ANY));
        assert_eq!(registry.lookup("Any"), Some(TypeId::ANY));
        assert_eq!(registry.lookup("Nonexistent"), None);
    }

    #[test]
    fn test_all_numeric_types() {
        let registry = TypeRegistry::new();

        // Signed integers
        assert_eq!(registry.lookup("i8"), Some(TypeId::I8));
        assert_eq!(registry.lookup("i16"), Some(TypeId::I16));
        assert_eq!(registry.lookup("i32"), Some(TypeId::I32));
        assert_eq!(registry.lookup("i64"), Some(TypeId::I64));

        // Unsigned integers
        assert_eq!(registry.lookup("u8"), Some(TypeId::U8));
        assert_eq!(registry.lookup("u16"), Some(TypeId::U16));
        assert_eq!(registry.lookup("u32"), Some(TypeId::U32));
        assert_eq!(registry.lookup("u64"), Some(TypeId::U64));

        // Floats
        assert_eq!(registry.lookup("f32"), Some(TypeId::F32));
        assert_eq!(registry.lookup("f64"), Some(TypeId::F64));
    }

    #[test]
    fn test_type_registry_register() {
        let mut registry = TypeRegistry::new();

        let struct_type = HirType::Struct {
            name: "Point".to_string(),
            fields: vec![("x".to_string(), TypeId::F64), ("y".to_string(), TypeId::F64)],
            has_snapshot: false,
            generic_params: vec![],
            is_generic_template: false,
            type_bindings: std::collections::HashMap::new(),
        };

        let id = registry.register_named("Point".to_string(), struct_type.clone());
        assert_eq!(registry.get(id), Some(&struct_type));
        assert_eq!(registry.lookup("Point"), Some(id));
    }

    /// Imported `unit Length: i64` aliases `Length` onto I64; a later
    /// `struct Length` must get its own id, never rewrite I64 itself (that made
    /// every i64 a self-referential struct and overflowed MIR to_string).
    #[test]
    fn update_named_over_builtin_alias_does_not_rewrite_builtin() {
        let mut registry = TypeRegistry::new();
        let builtin_before = registry.get(TypeId::I64).cloned();
        registry.register_alias("Length".to_string(), TypeId::I64);

        let struct_type = HirType::Struct {
            name: "Length".to_string(),
            fields: vec![("value".to_string(), TypeId::F64), ("unit".to_string(), TypeId::STRING)],
            has_snapshot: false,
            generic_params: vec![],
            is_generic_template: false,
            type_bindings: std::collections::HashMap::new(),
        };
        let id = registry.update_named("Length".to_string(), struct_type.clone());

        assert_ne!(id, TypeId::I64);
        assert_eq!(registry.get(TypeId::I64).cloned(), builtin_before);
        assert_eq!(registry.get(id), Some(&struct_type));
        assert_eq!(registry.lookup("Length"), Some(id));
    }

    /// `use m.{Shared as Core}` binds "Core" to Shared's id; a later `class Core`
    /// must get its own id instead of overwriting Shared.
    #[test]
    fn update_named_over_import_alias_does_not_rewrite_the_aliased_class() {
        let class = |name: &str, field: &str| HirType::Struct {
            name: name.to_string(),
            fields: vec![(field.to_string(), TypeId::I64)],
            has_snapshot: false,
            generic_params: vec![],
            is_generic_template: false,
            type_bindings: std::collections::HashMap::new(),
        };
        let mut registry = TypeRegistry::new();
        let shared = registry.update_named("Shared".to_string(), class("Shared", "next"));
        registry.register_alias("Core".to_string(), shared);

        let core = registry.update_named("Core".to_string(), class("Core", "blocks"));

        assert_ne!(core, shared);
        assert_eq!(registry.get(shared), Some(&class("Shared", "next")));
        assert_eq!(registry.lookup("Shared"), Some(shared));
        assert_eq!(registry.lookup("Core"), Some(core));
        // A repeated declaration of the same class still updates in place.
        assert_eq!(registry.update_named("Core".to_string(), class("Core", "blocks")), core);
    }

    #[test]
    fn optional_provenance_survives_clone_and_alias_but_not_replacement() {
        let mut registry = TypeRegistry::new();
        let optional = registry.register_optional(TypeId::STRING);
        registry.register_alias("MaybeText".to_string(), optional);

        let cloned = registry.clone();
        assert_eq!(cloned.lookup("MaybeText"), Some(optional));
        assert_eq!(cloned.optional_inner(optional), Some(TypeId::STRING));

        registry.update_named(
            "MaybeText".to_string(),
            HirType::Pointer {
                kind: PointerKind::Shared,
                capability: simple_parser::ast::ReferenceCapability::Shared,
                inner: TypeId::STRING,
            },
        );
        assert_eq!(registry.optional_inner(optional), None);
    }

    #[test]
    fn raw_shared_pointer_does_not_gain_optional_provenance() {
        let mut registry = TypeRegistry::new();
        let raw_pointer = registry.register(HirType::Pointer {
            kind: PointerKind::Shared,
            capability: simple_parser::ast::ReferenceCapability::Shared,
            inner: TypeId::STRING,
        });
        assert_eq!(registry.optional_inner(raw_pointer), None);
    }

    #[test]
    fn test_hir_expr_integer() {
        let expr = HirExpr {
            kind: HirExprKind::Integer(42),
            ty: TypeId::I64,
        };

        assert_eq!(expr.ty, TypeId::I64);
        if let HirExprKind::Integer(n) = expr.kind {
            assert_eq!(n, 42);
        } else {
            panic!("Expected Integer");
        }
    }

    #[test]
    fn test_hir_expr_binary() {
        let left = Box::new(HirExpr {
            kind: HirExprKind::Integer(1),
            ty: TypeId::I64,
        });
        let right = Box::new(HirExpr {
            kind: HirExprKind::Integer(2),
            ty: TypeId::I64,
        });

        let expr = HirExpr {
            kind: HirExprKind::Binary {
                op: BinOp::Add,
                left,
                right,
            },
            ty: TypeId::I64,
        };

        assert_eq!(expr.ty, TypeId::I64);
    }

    #[test]
    fn test_hir_function() {
        let func = HirFunction {
            name: "add".to_string(),
            span: None,
            params: vec![
                LocalVar {
                    name: "a".to_string(),
                    ty: TypeId::I64,
                    type_name_hint: Some("i64".to_string()),
                    trait_dispatch_owner: None,
                    mutability: Mutability::Immutable,
                    borrowed_mut: false,
                    inject: false,
                    is_ghost: false,
                },
                LocalVar {
                    name: "b".to_string(),
                    ty: TypeId::I64,
                    type_name_hint: Some("i64".to_string()),
                    trait_dispatch_owner: None,
                    mutability: Mutability::Immutable,
                    borrowed_mut: false,
                    inject: false,
                    is_ghost: false,
                },
            ],
            locals: vec![],
            return_type: TypeId::I64,
            body: vec![HirStmt::Return(Some(HirExpr {
                kind: HirExprKind::Binary {
                    op: BinOp::Add,
                    left: Box::new(HirExpr {
                        kind: HirExprKind::Local(0),
                        ty: TypeId::I64,
                    }),
                    right: Box::new(HirExpr {
                        kind: HirExprKind::Local(1),
                        ty: TypeId::I64,
                    }),
                },
                ty: TypeId::I64,
            }))],
            visibility: Visibility::Public,
            contract: None,
            is_pure: false,
            inject: false,
            concurrency_mode: ConcurrencyMode::Actor,
            module_path: String::new(),
            attributes: vec![],
            effects: vec![],
            layout_hint: None,
            verification_mode: VerificationMode::default(),
            is_ghost: false,
            is_sync: false,
            has_suspension: false,
            generic_params: vec![],
            generic_bounds: vec![],
        };

        assert_eq!(func.name, "add");
        assert_eq!(func.params.len(), 2);
        assert_eq!(func.return_type, TypeId::I64);
        assert!(func.is_public());
        assert!(!func.params[0].is_mutable());
        // Default layout phase is Steady
        assert_eq!(func.layout_phase(), LayoutPhase::Steady);
        assert!(!func.is_event_loop_anchor());
        // Default verification mode is Unverified
        assert!(!func.is_verified());
    }

    #[test]
    fn test_hir_module() {
        let module = HirModule::new();

        assert!(module.name.is_none());
        assert!(module.functions.is_empty());
        assert!(module.globals.is_empty());
        // Verify builtin types are registered with lowercase names
        assert!(module.types.lookup("i64").is_some());
        assert!(module.types.lookup("bool").is_some());
        assert!(module.types.lookup("str").is_some());
    }

    #[test]
    fn builtin_text_names_survive_colliding_nominal_registration() {
        let mut types = TypeRegistry::new();
        let nominal = types.register_named(
            "text".to_string(),
            HirType::Struct {
                name: "text".to_string(),
                fields: vec![("data".to_string(), TypeId::I64)],
                has_snapshot: false,
                generic_params: vec![],
                is_generic_template: false,
                type_bindings: HashMap::new(),
            },
        );

        assert_ne!(nominal, TypeId::STRING);
        assert_eq!(types.lookup("text"), Some(TypeId::STRING));
        assert!(matches!(types.get(TypeId::STRING), Some(HirType::String)));
        assert!(matches!(types.get(nominal), Some(HirType::Struct { name, .. }) if name == "text"));
    }

    #[test]
    fn builtin_string_name_survives_colliding_nominal_update() {
        let mut types = TypeRegistry::new();
        let nominal = types.update_named(
            "String".to_string(),
            HirType::Struct {
                name: "String".to_string(),
                fields: vec![("data".to_string(), TypeId::I64)],
                has_snapshot: false,
                generic_params: vec![],
                is_generic_template: false,
                type_bindings: HashMap::new(),
            },
        );

        assert_ne!(nominal, TypeId::STRING);
        assert_eq!(types.lookup("String"), Some(TypeId::STRING));
        assert!(matches!(types.get(TypeId::STRING), Some(HirType::String)));
        assert!(matches!(types.get(nominal), Some(HirType::Struct { name, .. }) if name == "String"));
    }
}
