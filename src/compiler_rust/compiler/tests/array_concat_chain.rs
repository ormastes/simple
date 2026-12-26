//! Chained and intermediate `array.concat(...)` calls must preserve the array
//! result type (without any fixed size) so subsequent `.concat(...)` calls
//! lower to `rt_array_concat` instead of the text path.
//! Regression: doc/08_tracking/bug/db/seed_jit_second_concat_on_a_list_gives_no_list_2026-12-25.sdn
use simple_compiler::hir::HirType;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn lower_hir(source: &str) -> hir::HirModule {
    let ast = Parser::new(source).parse().expect("fixture grammar");
    hir::lower(&ast).expect("fixture HIR")
}

fn lower_mir(source: &str) -> mir::MirModule {
    let hir = lower_hir(source);
    mir::lower_to_mir(&hir).expect("fixture MIR")
}

fn call_count(function: &mir::MirFunction, callee: &str) -> usize {
    function
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|instruction| matches!(instruction, mir::MirInst::Call { target, .. } if target.name() == callee))
        .count()
}

#[test]
fn chained_and_named_array_concat_lower_to_rt_array_concat() {
    let source = r#"
fn chain_i64(x: [i64]) -> [i64]:
    x.concat(x).concat(x)
fn named_i64(x: [i64]) -> [i64]:
    val p = x.concat(x)
    p.concat(x)
fn chain_text(t: [text]) -> [text]:
    t.concat(t).concat(t)
fn chain_u8(b: [u8]) -> [u8]:
    b.concat(b).concat(b)
fn chain_f64(f: [f64]) -> [f64]:
    f.concat(f).concat(f)
fn chain_fixed(a: [i64; 2]) -> [i64]:
    a.concat(a).concat(a)
"#;
    let hir = lower_hir(source);
    for name in ["chain_i64", "named_i64", "chain_text", "chain_u8", "chain_f64", "chain_fixed"] {
        let func = hir.functions.iter().find(|f| f.name == name).unwrap();
        let ret_ty = hir.types.get(func.return_type);
        assert!(
            matches!(ret_ty, Some(HirType::Array { size: None, .. })),
            "{name}: expected unsized array return type, got {ret_ty:?}"
        );
    }

    let mir = lower_mir(source);
    for name in ["chain_i64", "named_i64", "chain_text", "chain_u8", "chain_f64", "chain_fixed"] {
        let func = mir.functions.iter().find(|f| f.name == name).unwrap();
        let array_concat = call_count(func, "rt_array_concat");
        let checked_concat = call_count(func, "rt_array_concat_checked");
        assert_eq!(
            array_concat + checked_concat,
            2,
            "{name}: expected 2 array concat calls in MIR, got rt_array_concat={array_concat} rt_array_concat_checked={checked_concat}:\n{func:?}"
        );
        assert_eq!(
            call_count(func, "rt_string_concat"),
            0,
            "{name}: must not route array concat to rt_string_concat:\n{func:?}"
        );
    }
}

#[test]
fn fixed_size_concat_strips_size_in_hir() {
    use simple_compiler::hir::HirStmt;

    let source = r#"
fn once(a: [i64; 2]) -> [i64]:
    a.concat(a)
fn twice_named(a: [i64; 2]) -> [i64]:
    val p = a.concat(a)
    p.concat(a)
"#;
    let hir = lower_hir(source);
    for name in ["once", "twice_named"] {
        let func = hir.functions.iter().find(|f| f.name == name).unwrap();
        let last_ty = match func.body.last().expect("non-empty body") {
            HirStmt::Return(Some(expr)) | HirStmt::Expr(expr) => expr.ty,
            other => panic!("{name}: unexpected trailing stmt {other:?}"),
        };
        let body_ty = hir.types.get(last_ty);
        assert!(
            matches!(
                body_ty,
                Some(HirType::Array {
                    element: simple_compiler::hir::TypeId::I64,
                    size: None
                })
            ),
            "{name}: expected HirType::Array {{ element: I64, size: None }}, got {body_ty:?}"
        );
    }
    let twice = hir.functions.iter().find(|f| f.name == "twice_named").unwrap();
    let local_ty = match &twice.body[0] {
        HirStmt::Let { ty, .. } => hir.types.get(*ty),
        other => panic!("twice_named: expected Let for `val p`, got {other:?}"),
    };
    assert!(
        matches!(
            local_ty,
            Some(HirType::Array {
                element: simple_compiler::hir::TypeId::I64,
                size: None
            })
        ),
        "twice_named: expected `val p` to have unsized [i64], got {local_ty:?}"
    );
}

#[test]
fn concat_of_concat_executes_in_jit() {
    use simple_compiler::codegen::JitCompiler;

    let source = r#"
fn main() -> i64:
    val x: [i64] = [5, 6]
    val a = x.concat(x).concat(x)
    if a.len() != 6:
        return 1
    if a[4] != 5:
        return 2
    val p = x.concat(x)
    val q = p.concat(x)
    if q.len() != 6:
        return 3
    if q[5] != 6:
        return 4
    val r: [i64] = x.concat(x)
    val s: [i64] = r.concat(x)
    if s.len() != 6:
        return 5
    val t = ["a"]
    val tc = t.concat(t).concat(t)
    if tc.len() != 3:
        return 6
    val u: [u8] = [1u8, 2u8]
    val uc = u.concat(u).concat(u)
    if uc.len() != 6:
        return 7
    val f: [f64] = [1.5, 2.5]
    val fc = f.concat(f).concat(f)
    if fc.len() != 6:
        return 8
    0
"#;
    let module = lower_mir(source);
    let mut jit = JitCompiler::new_static().expect("bootstrap Cranelift JIT");
    jit.compile_module(&module).expect("fixture code generation");
    let result = unsafe { jit.call_i64_void("main").expect("fixture execution") };
    assert_eq!(result, 0, "concat_of_concat JIT check failed at case {result}");
}
