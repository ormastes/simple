//! Todo 1121: function-wide inference for unannotated lambda locals.
//!
//! A top-level `var f = \x: x` (or `var f = \x: x - k`) whose same-function
//! writes, calls, and typed uses agree on one concrete `fn(..) -> ..` is
//! lowered with that signature from the start. Conflicting, unknown, or
//! escaping uses leave the local open so the existing E1003 plus annotation
//! hint still fires.

use super::parse_and_lower;
use crate::hir::types::{HirExpr, HirExprKind, HirStmt, HirType, TypeId};

const PRELUDE: &str = "struct H:\n    cb: fn(i64) -> i64\n    half_cb: fn(f64) -> f64\n\nfn dbl(x: i64) -> i64:\n    x * 2\n\nfn half(x: f64) -> f64:\n    x * 0.5\n\nfn apply(g: fn(i64) -> i64, v: i64) -> i64:\n    g(v)\n\n";

fn lambda_local_sig(module: &crate::hir::HirModule, func: &crate::hir::HirFunction, local_name: &str) -> Option<(Vec<TypeId>, TypeId)> {
    func.body.iter().find_map(|stmt| match stmt {
        HirStmt::Let { local_index, ty, value: Some(HirExpr { kind: HirExprKind::Lambda { .. }, .. }) }
            if func.locals.get(local_index.saturating_sub(func.params.len())).map(|l| l.name.as_str()) == Some(local_name) =>
        {
            match module.types.get(*ty) {
                Some(HirType::Function { params, ret }) => Some((params.clone(), *ret)),
                _ => None,
            }
        }
        _ => None,
    })
}

fn assert_inferred_sig(source: &str, fn_name: &str, local_name: &str, expected_params: Vec<TypeId>, expected_ret: TypeId) {
    let module = parse_and_lower(source).expect("source must lower");
    let func = module.functions.iter().find(|f| f.name == fn_name).expect("function exists");
    let sig = lambda_local_sig(&module, func, local_name)
        .unwrap_or_else(|| panic!("function has a lambda local named {local_name}"));
    assert_eq!(sig, (expected_params, expected_ret), "inferred signature mismatch in:\n{source}");
}

fn assert_e1003_with_hint(source: &str) {
    let err = parse_and_lower(source)
        .expect_err("conflicting or escaping open lambda local must fail closed")
        .to_string();
    assert!(err.contains("E1003"), "expected E1003, got: {err}");
    assert!(
        err.contains("give the local its function type")
            || err.contains("a function value keeps one signature")
            || err.contains("a function-valued local keeps one signature"),
        "expected the annotation hint, got: {err}"
    );
}

#[test]
fn field_assignment_and_call_infer_one_concrete_signature() {
    let src = format!("{PRELUDE}fn main(h: H) -> i64:\n    var f = \\x: x\n    f = h.cb\n    f(3)\n");
    assert_inferred_sig(&src, "main", "f", vec![TypeId::I64], TypeId::I64);

    let src_local = format!("{PRELUDE}fn main() -> i64:\n    val h = H(cb: dbl, half_cb: half)\n    var f = \\x: x\n    f = h.cb\n    val r = f(3)\n    r\n");
    assert_inferred_sig(&src_local, "main", "f", vec![TypeId::I64], TypeId::I64);
}

#[test]
fn named_fn_assignment_and_declared_return_infer() {
    let direct = format!("{PRELUDE}fn main() -> i64:\n    var f = \\x: x\n    f = dbl\n    f(3)\n");
    assert_inferred_sig(&direct, "main", "f", vec![TypeId::I64], TypeId::I64);

    let ret = format!("{PRELUDE}fn make(h: H) -> fn(i64) -> i64:\n    val f = \\x: x\n    f\n\nfn main() -> i64:\n    0\n");
    assert_inferred_sig(&ret, "make", "f", vec![TypeId::I64], TypeId::I64);
}

#[test]
fn passing_lambda_as_call_argument_stays_accepted_via_call_arg_unification() {
    let arg = format!("{PRELUDE}fn main() -> i64:\n    val f = \\x: x\n    apply(f, 3)\n");
    assert_inferred_sig(&arg, "main", "f", vec![TypeId::ANY], TypeId::ANY);
}

#[test]
fn open_f64_accumulator_loop_infers_both_lambdas() {
    let src = "fn bench(c: bool) -> f64:\n    val k = 0.1\n    var f = \\x: x - k\n    if c:\n        f = \\x: x + k\n    var acc = 0.0\n    var i = 0\n    while i < 100:\n        acc = f(acc)\n        i = i + 1\n    acc\n\nfn main() -> i64:\n    0\n";
    assert_inferred_sig(src, "bench", "f", vec![TypeId::F64], TypeId::F64);
}

#[test]
fn linked_lambda_locals_share_one_inferred_signature() {
    let src = format!("{PRELUDE}fn main() -> i64:\n    val g = \\y: y\n    var f = \\x: x\n    f = g\n    f(3) + g(4)\n");
    assert_inferred_sig(&src, "main", "f", vec![TypeId::I64], TypeId::I64);
    assert_inferred_sig(&src, "main", "g", vec![TypeId::I64], TypeId::I64);
}

#[test]
fn identity_lambda_called_with_int_infers_from_call_and_body() {
    let src = format!("{PRELUDE}fn main() -> i64:\n    var f = \\x: x\n    val r = f(3)\n    r\n");
    assert_inferred_sig(&src, "main", "f", vec![TypeId::I64], TypeId::I64);
}

#[test]
fn conflicting_assignments_fail_closed_with_hint() {
    let src = format!("{PRELUDE}fn main(h: H) -> i64:\n    var f = \\x: x\n    f = h.cb\n    f = h.half_cb\n    0\n");
    assert_e1003_with_hint(&src);
}

#[test]
fn conflicting_call_argument_fails_closed_with_hint() {
    let src = format!("{PRELUDE}fn main(h: H) -> i64:\n    var f = \\x: x\n    f = h.cb\n    f(2.5) as i64\n");
    assert_e1003_with_hint(&src);
}

#[test]
fn alias_and_array_escapes_stay_open_and_fail_closed() {
    let alias = format!("{PRELUDE}fn main() -> i64:\n    var f = \\x: x\n    f = half\n    val g = f\n    var h = dbl\n    h = g\n    h(3)\n");
    assert_e1003_with_hint(&alias);

    let elem = format!("{PRELUDE}fn main() -> i64:\n    var f = \\x: x\n    f = half\n    var h = dbl\n    h = [f][0]\n    h(3)\n");
    assert_e1003_with_hint(&elem);
}

#[test]
fn unknown_write_and_untyped_escape_block_inference() {
    let unknown_write = format!("{PRELUDE}fn main(h: H, x: any) -> i64:\n    var f = \\x: x\n    f = x\n    f = h.cb\n    0\n");
    assert_e1003_with_hint(&unknown_write);

    let untyped_escape = format!("{PRELUDE}fn main(h: H) -> i64:\n    var f = \\x: x\n    print(f)\n    f = h.cb\n    0\n");
    assert_e1003_with_hint(&untyped_escape);
}

#[test]
fn open_ret_only_lambda_without_concrete_param_stays_open() {
    let src = format!("{PRELUDE}fn main() -> i64:\n    var f = \\x: x + 1\n    f = \\x: 5\n    0\n");
    assert_e1003_with_hint(&src);
}

#[test]
fn mixed_comparison_and_explicit_cast_do_not_over_constrain_result() {
    let cmp = format!("{PRELUDE}fn main() -> i64:\n    var f = \\x: x\n    if f(3) == 3.0:\n        return 1\n    0\n");
    let module = parse_and_lower(&cmp).expect("mixed comparison lowers");
    let func = module.functions.iter().find(|f| f.name == "main").expect("main exists");
    assert_eq!(
        lambda_local_sig(&module, func, "f"),
        Some((vec![TypeId::I64], TypeId::I64)),
        "identity link still gives fn(i64) -> i64 without forcing f64 from 3.0"
    );

    let cast = format!("{PRELUDE}fn main() -> i64:\n    var f = \\x: x + 0.5\n    f(3) as i64\n");
    let module = parse_and_lower(&cast).expect("explicit cast of f64 result to i64 lowers");
    let func = module.functions.iter().find(|f| f.name == "main").expect("main exists");
    assert_eq!(lambda_local_sig(&module, func, "f"), Some((vec![TypeId::I64], TypeId::F64)));
}

#[test]
fn mutable_local_read_as_value_keeps_strict_equality() {
    let src = format!("{PRELUDE}fn main() -> i64:\n    var t = \\x: x\n    var f = dbl\n    f = t\n    0\n");
    assert_e1003_with_hint(&src);
}

#[test]
fn bool_parameter_lambda_is_not_specialized_past_jit_closure_abi() {
    let src = format!("{PRELUDE}fn main() -> i64:\n    val f = \\b: if b: 1 else: 2\n    f(true) * 10 + f(false)\n");
    let module = parse_and_lower(&src).expect("bool-param open lambda lowers");
    let func = module.functions.iter().find(|f| f.name == "main").expect("main exists");
    let params = lambda_local_sig(&module, func, "f").expect("lambda local f");
    assert_eq!(params.0, vec![TypeId::ANY], "bool param stays ANY for the boxed JIT closure door");
    assert_eq!(params.1, TypeId::I64);
}

#[test]
fn shadowed_name_in_nested_lambda_does_not_conflict_with_outer_local() {
    let src = format!("{PRELUDE}fn main(h: H) -> i64:\n    var f = \\x: x\n    val g = \\f: f + 0.5\n    f = h.cb\n    val r: f64 = g(1.0)\n    r as i64 + f(3)\n");
    let module = parse_and_lower(&src).expect("shadowed inner param must not conflict with outer f");
    let func = module.functions.iter().find(|f| f.name == "main").expect("main exists");
    assert_eq!(
        lambda_local_sig(&module, func, "f"),
        Some((vec![TypeId::I64], TypeId::I64)),
        "inner param f shadows lexically and does not block outer f"
    );
    assert_eq!(
        lambda_local_sig(&module, func, "g"),
        Some((vec![TypeId::F64], TypeId::F64)),
        "the nested lambda's own param still infers f64"
    );
}

#[test]
fn overloaded_callee_does_not_force_call_result_type() {
    let src = format!("{PRELUDE}fn check(v: bool) -> i64:\n    if v: 1 else: 0\n\nfn check(v: any) -> i64:\n    1\n\nfn main(h: H) -> i64:\n    var f = \\x: x\n    f = h.cb\n    check(f(3))\n");
    assert_inferred_sig(&src, "main", "f", vec![TypeId::I64], TypeId::I64);
}

#[test]
fn repeated_lambda_local_names_in_one_function_infer_independently() {
    let src = format!("{PRELUDE}fn main(h: H) -> i64:\n    var f = \\x: x\n    f = h.cb\n    val a = f(3)\n    var f = \\x: x\n    f = \\x: x + 1\n    a + f(4)\n");
    let module = parse_and_lower(&src).expect("two same-named lambda locals lower");
    let func = module.functions.iter().find(|f| f.name == "main").expect("main exists");
    let sigs: Vec<_> = func
        .body
        .iter()
        .filter_map(|stmt| match stmt {
            HirStmt::Let { local_index, ty, value: Some(HirExpr { kind: HirExprKind::Lambda { .. }, .. }) }
                if func.locals.get(local_index.saturating_sub(func.params.len())).map(|l| l.name.as_str()) == Some("f") =>
            {
                match module.types.get(*ty) {
                    Some(HirType::Function { params, ret }) => Some((params.clone(), *ret)),
                    _ => None,
                }
            }
            _ => None,
        })
        .collect();
    assert_eq!(sigs, vec![(vec![TypeId::I64], TypeId::I64), (vec![TypeId::I64], TypeId::I64)]);
}
