use super::parse_and_lower;
use crate::hir::{HirExprKind, HirStmt, TypeId};

#[test]
fn callable_assert_true_and_false_use_assertion_owner() {
    for literal in ["true", "false"] {
        let module = parse_and_lower(&format!("fn probe():\n    assert({literal})\n")).unwrap();
        let body = &module.functions.iter().find(|f| f.name == "probe").unwrap().body;
        assert!(matches!(body.first(), Some(HirStmt::Assert { .. })));
    }
}

#[test]
fn declared_assert_callable_keeps_its_owner() {
    let module = parse_and_lower("fn assert(value: bool):\n    pass\nfn probe():\n    assert(true)\n").unwrap();
    let body = &module.functions.iter().find(|f| f.name == "probe").unwrap().body;
    assert!(matches!(body.first(), Some(HirStmt::Expr(_))));
}

#[test]
fn declared_spawn_callable_shadows_language_builtin() {
    let module = parse_and_lower("fn spawn(arg: i64) -> text:\n    \"ok\"\nfn probe():\n    spawn(1)\n").unwrap();
    let body = &module.functions.iter().find(|f| f.name == "probe").unwrap().body;
    match body.first() {
        Some(HirStmt::Expr(expr)) => {
            assert!(matches!(expr.kind, HirExprKind::Call { .. }));
            assert_eq!(expr.ty, TypeId::STRING);
        }
        other => panic!("expected HirStmt::Expr(Call), got {other:?}"),
    }
}

#[test]
fn unshadowed_spawn_call_lowers_to_actor_spawn_builtin() {
    let module = parse_and_lower("fn probe():\n    spawn(1)\n").unwrap();
    let body = &module.functions.iter().find(|f| f.name == "probe").unwrap().body;
    match body.first() {
        Some(HirStmt::Expr(expr)) => {
            assert!(matches!(expr.kind, HirExprKind::ActorSpawn { .. }));
            assert_eq!(expr.ty, TypeId::I64);
        }
        other => panic!("expected HirStmt::Expr(ActorSpawn), got {other:?}"),
    }
}
