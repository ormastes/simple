//! `opt ?? T.empty()` must be `T` even when lowering registered `T` twice.
//!
//! In a large import closure the field annotation `T?` and the constructor
//! return type `T` can carry different ids for one declaration. Comparing ids
//! kept the result optional, and passing it on was refused with E-OPTION-ARG:
//! the self-hosted Stage 2 build stopped on driver_aot_native_output.spl. Bug:
//! seed_coalesce_static_default_stays_optional_2026-12-23

use crate::hir::lower::context::FunctionContext;
use crate::hir::lower::Lowerer;
use crate::hir::{HirType, TypeId};
use simple_parser::ast::{Expr, Mutability};

fn struct_type(name: &str, fields: &[(&str, TypeId)]) -> HirType {
    HirType::Struct {
        name: name.to_string(),
        fields: fields.iter().map(|(n, t)| (n.to_string(), *t)).collect(),
        has_snapshot: false,
        generic_params: vec![],
        is_generic_template: false,
        type_bindings: std::collections::HashMap::new(),
    }
}

/// Type of `o ?? d` with `o: declared?` and `d: fallback`, and `declared`'s id.
fn coalesce(declared: HirType, fallback: HirType, fallback_optional: bool) -> (TypeId, TypeId) {
    let mut lowerer = Lowerer::new();
    let inner = lowerer.module.types.register_named("T".to_string(), declared);
    let optional = lowerer.module.types.register_optional(inner);
    let mut default_ty = lowerer.module.types.register(fallback);
    if fallback_optional {
        default_ty = lowerer.module.types.register_optional(default_ty);
    }
    let mut ctx = FunctionContext::new(TypeId::VOID);
    ctx.add_local("o".to_string(), optional, Mutability::Immutable);
    ctx.add_local("d".to_string(), default_ty, Mutability::Immutable);
    let expr = Expr::Coalesce {
        expr: Box::new(Expr::Identifier("o".to_string())),
        default: Box::new(Expr::Identifier("d".to_string())),
    };
    (lowerer.lower_expr(&expr, &mut ctx).expect("`o ?? d` must lower").ty, inner)
}

const FIELDS: &[(&str, TypeId)] = &[("generation", TypeId::I64), ("name", TypeId::STRING)];

#[test]
fn struct_registered_twice_coalesces_to_the_plain_struct() {
    let (ty, inner) = coalesce(struct_type("T", FIELDS), struct_type("T", FIELDS), false);
    assert_eq!(ty, inner, "`T? ?? T` must be `T`, not stay optional");
}

#[test]
fn other_struct_and_optional_fallbacks_keep_the_wrapper() {
    let (ty, inner) = coalesce(struct_type("T", FIELDS), struct_type("U", FIELDS), false);
    assert_ne!(ty, inner, "a different declaration is not the same type");
    let (ty, inner) = coalesce(struct_type("T", FIELDS), struct_type("T", &FIELDS[..1]), false);
    assert_ne!(ty, inner, "a type that only shares the name is not the same type");
    let (ty, inner) = coalesce(struct_type("T", FIELDS), struct_type("T", FIELDS), true);
    assert_ne!(ty, inner, "an optional fallback can still be absent");
}

#[test]
fn enum_registered_twice_coalesces_to_the_plain_enum() {
    let make = |last: &str| HirType::Enum {
        name: "K".to_string(),
        variants: vec![("A".to_string(), None), (last.to_string(), None)],
        generic_params: vec![],
        is_generic_template: false,
        type_bindings: std::collections::HashMap::new(),
    };
    let (ty, inner) = coalesce(make("B"), make("B"), false);
    assert_eq!(ty, inner);
    let (ty, inner) = coalesce(make("B"), make("C"), false);
    assert_ne!(ty, inner);
}
