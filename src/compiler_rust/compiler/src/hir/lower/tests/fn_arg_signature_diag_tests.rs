//! E1003 on a function argument must name the position that differs.
//! Stage 2 blocker (2026-12-11): `native_build_worker_entry.spl` passed a
//! lambda whose failure arm returned `(rc, [], "...")`; the untyped `[]`
//! defaulted to `[i32]`, and the seed reported the mismatch as
//! "declared `fn(_, _) -> _` but is passed a function `fn(_, _) -> _`".

use super::parse_and_lower;

const LIB: &str = "struct Task:
    paths: [text]

fn run_loop(f: fn(Task) -> (i64, [text], text)) -> i64:
    val r = f(Task(paths: []))
    r.0
";

#[test]
fn fn_arg_mismatch_names_the_differing_result_position() {
    let empty_ok = format!(
        "{LIB}
fn main() -> i64:
    val runner: fn(Task) -> (i64, [text], text) = \\t:
        if t.paths.len() > 0:
            (1, [], \"failed\")
        else:
            (0, t.paths, \"\")
    run_loop(runner)
"
    );
    if let Err(e) = parse_and_lower(&empty_ok) {
        panic!("tail-only untyped [] in tuple arm must satisfy declared [text]: {e}");
    }

    let mismatch = format!(
        "{LIB}
fn main() -> i64:
    val runner: fn(Task) -> (i64, [text], text) = \\t:
        if t.paths.len() > 0:
            (1, [1i32], \"failed\")
        else:
            (0, [2i32], \"\")
    run_loop(runner)
"
    );
    let err = parse_and_lower(&mismatch)
        .expect_err("tuple arm returning [i32] must fail against declared [text]")
        .to_string();
    assert!(err.contains("E1003"), "{err}");
    assert!(!err.contains("fn(_) -> _"), "signature printed opaquely: {err}");
    assert!(err.contains("result differs"), "no differing position named: {err}");
    assert!(err.contains("[text]") && err.contains("i32"), "{err}");
}

#[test]
fn fn_arg_with_typed_empty_array_is_accepted() {
    let source = format!(
        "{LIB}
fn main() -> i64:
    val runner: fn(Task) -> (i64, [text], text) = \\t:
        if t.paths.len() > 0:
            val none: [text] = []
            (1, none, \"failed\")
        else:
            (0, t.paths, \"\")
    run_loop(runner)
"
    );
    if let Err(e) = parse_and_lower(&source) {
        panic!("typed empty array must satisfy the declared signature: {e}");
    }
}

// Todo 1140: an array literal's inferred type carries `size: Some(n)`, so a
// lambda answering `[x, x]` was typed `fn(f64) -> [f64; 2]` and rejected
// against a declared `fn(f64) -> [f64]`, printed as two identical
// signatures. The size is not part of an array's identity (one runtime
// handle; `val a: [f64; 3] = [1.0, 2.0]` is accepted); the element still is.

const APPLY: &str = "fn apply(g: fn(f64) -> [f64], x: f64) -> f64:
    g(x)[0]
";

#[test]
fn array_literal_result_fits_unsized_array_slot() {
    let lambda = format!("{APPLY}\nfn main() -> i64:\n    val r = apply(\\x: [x, x], 2.0)\n    0\n");
    if let Err(e) = parse_and_lower(&lambda) {
        panic!("lambda answering [x, x] must fit fn(f64) -> [f64]: {e}");
    }
    let named =
        format!("{APPLY}\nfn mk(x: f64):\n    [x, x]\n\nfn main() -> i64:\n    val r = apply(mk, 2.0)\n    0\n");
    if let Err(e) = parse_and_lower(&named) {
        panic!("unannotated fn answering [x, x] must fit fn(f64) -> [f64]: {e}");
    }
    let defined_later =
        format!("{APPLY}\nfn main() -> i64:\n    val r = apply(mk, 2.0)\n    0\n\nfn mk(x: f64):\n    [x, x]\n");
    if let Err(e) = parse_and_lower(&defined_later) {
        panic!("unannotated fn defined after its caller must fit fn(f64) -> [f64]: {e}");
    }
    let reassigned = "fn main() -> i64:\n    var g: fn(f64) -> [f64] = \\x: [x]\n    g = \\x: [x, x]\n    0\n";
    if let Err(e) = parse_and_lower(reassigned) {
        panic!("[x, x] lambda must be assignable to a fn(f64) -> [f64] local holding [x]: {e}");
    }
}

#[test]
fn array_result_with_other_element_is_still_rejected() {
    let lambda = format!("{APPLY}\nfn main() -> i64:\n    val r = apply(\\x: [\"a\", \"b\"], 2.0)\n    0\n");
    let err = parse_and_lower(&lambda)
        .err()
        .map(|e| e.to_string())
        .unwrap_or_default();
    assert!(
        err.contains("E1003"),
        "[text] result must not fit fn(f64) -> [f64]: {err:?}"
    );
    let named =
        format!("{APPLY}\nfn mk(x: f64):\n    [\"a\"]\n\nfn main() -> i64:\n    val r = apply(mk, 2.0)\n    0\n");
    let err = parse_and_lower(&named).err().map(|e| e.to_string()).unwrap_or_default();
    assert!(
        err.contains("E1003"),
        "unannotated fn answering [text] must not fit: {err:?}"
    );
    let nested = "fn apply2(g: fn(f64) -> [[f64]], x: f64) -> i64:\n    g(x).len()\n\nfn main() -> i64:\n    val r = apply2(\\x: [[\"a\"]], 2.0)\n    0\n";
    let err = parse_and_lower(nested).err().map(|e| e.to_string()).unwrap_or_default();
    assert!(
        err.contains("E1003"),
        "[[text]] result must not fit fn(f64) -> [[f64]]: {err:?}"
    );
    let reassigned = "fn main() -> i64:\n    var g: fn(f64) -> [f64] = \\x: [x]\n    g = \\x: [\"a\"]\n    0\n";
    let err = parse_and_lower(reassigned)
        .err()
        .map(|e| e.to_string())
        .unwrap_or_default();
    assert!(
        err.contains("E1003"),
        "[text] lambda must not be assignable to fn(f64) -> [f64]: {err:?}"
    );
}

/// Both sizes given: they must be equal. A declared `[f64; 3]` result is
/// read at index 2 (and binds a const-generic size), so a lambda answering
/// two elements must not fit it; three elements do.
#[test]
fn sized_array_result_needs_the_same_size() {
    let apply3 = "fn apply(g: fn(f64) -> [f64; 3], x: f64) -> f64:\n    g(x)[2]\n";
    let short = format!("{apply3}\nfn main() -> i64:\n    val r = apply(\\x: [x, x], 2.0)\n    0\n");
    let err = parse_and_lower(&short).err().map(|e| e.to_string()).unwrap_or_default();
    assert!(err.contains("E1003"), "[f64; 2] result must not fit fn(f64) -> [f64; 3]: {err:?}");
    let exact = format!("{apply3}\nfn main() -> i64:\n    val r = apply(\\x: [x, x, x], 2.0)\n    0\n");
    if let Err(e) = parse_and_lower(&exact) {
        panic!("[f64; 3] result must fit fn(f64) -> [f64; 3]: {e}");
    }
}

const EARLY_RET_LIB: &str = "struct Holder:
    cb: fn(i64) -> [text]

fn takes_fn(f: fn(i64) -> [text]) -> i64:
    f(1)[0].len()

fn ok_fn(x: i64) -> [text]:
    [\"ok\"]
";

fn assert_e1003(source: &str) {
    let err = parse_and_lower(source)
        .expect_err("incompatible lambda early return must fail HIR lowering")
        .to_string();
    assert!(
        err.contains("E1003") && err.contains("type mismatch"),
        "expected E1003 type mismatch, got: {err}"
    );
}

#[test]
fn lambda_early_return_mismatch_is_e1003_on_every_fn_slot() {
    // Bug: seed_lambda_early_return_not_judged_against_fn_slot_2026-12-10
    for body in [
        // 1. Immutable local passed as call argument (#1123)
        "    val names: [text] = [\"abc\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    takes_fn(t)\n",
        // 2. Immutable alias passed as call argument
        "    val names: [text] = [\"abc\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    val g = t\n    takes_fn(g)\n",
        // 3. Mutable local passed as call argument
        "    val names: [text] = [\"abc\"]\n    var t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    takes_fn(t)\n",
        // 4. Inline lambda passed as call argument
        "    val names: [text] = [\"abc\"]\n    takes_fn(\\x:\n        if x > 0:\n            return [1, 2]\n        names)\n",
        // 5. Written to annotated fn-typed binding (#1110 let)
        "    val names: [text] = [\"abc\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    val s: fn(i64) -> [text] = t\n    takes_fn(s)\n",
        // 6. Contextual annotated fn-typed binding with inline lambda
        "    val names: [text] = [\"abc\"]\n    val s: fn(i64) -> [text] = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    takes_fn(s)\n",
        // 7. Reassigned to fn-typed local (#1110 assign)
        "    val names: [text] = [\"abc\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    var s: fn(i64) -> [text] = ok_fn\n    s = t\n    takes_fn(s)\n",
        // 8. Reassigned inline lambda into fn-typed local
        "    val names: [text] = [\"abc\"]\n    var s: fn(i64) -> [text] = ok_fn\n    s = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    takes_fn(s)\n",
        // 9. Struct field initialization
        "    val names: [text] = [\"abc\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    val h = Holder(cb: t)\n    takes_fn(h.cb)\n",
        // 10. Struct field assignment
        "    val names: [text] = [\"abc\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    var h = Holder(cb: ok_fn)\n    h.cb = t\n    takes_fn(h.cb)\n",
        // 11. Joined in an `if` arm with a concrete fn
        "    val names: [text] = [\"abc\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        names\n    val c = false\n    val f = if c: ok_fn else: t\n    takes_fn(f)\n",
        // 12. All-return branches with heterogeneous types
        "    val names: [text] = [\"abc\"]\n    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        else:\n            return names\n    takes_fn(t)\n",
        // 13. Open tail `ANY` with incompatible concrete early return
        "    val t = \\x:\n        if x > 0:\n            return [1, 2]\n        x\n    takes_fn(t)\n",
        // 14. Bare `return` (nil) in a non-void/non-optional fn slot
        "    val names: [text] = [\"abc\"]\n    val t = \\x:\n        if x > 0:\n            return\n        names\n    takes_fn(t)\n",
    ] {
        assert_e1003(&format!("{EARLY_RET_LIB}\nfn main() -> i64:\n{body}"));
    }

    // 15. Returned from a function declared `-> fn(i64) -> [text]` (explicit & implicit)
    assert_e1003(&format!(
        "{EARLY_RET_LIB}
fn mk_explicit() -> fn(i64) -> [text]:
    val names: [text] = [\"abc\"]
    val t = \\x:
        if x > 0:
            return [1, 2]
        names
    return t

fn main() -> i64:
    takes_fn(mk_explicit())
"
    ));
    assert_e1003(&format!(
        "{EARLY_RET_LIB}
fn mk_implicit() -> fn(i64) -> [text]:
    val names: [text] = [\"abc\"]
    val t = \\x:
        if x > 0:
            return [1, 2]
        names
    t

fn main() -> i64:
    takes_fn(mk_implicit())
"
    ));
}

#[test]
fn matching_lambda_early_returns_and_nested_lambdas_still_lower() {
    for body in [
        // Matching non-empty array literal early return
        "    val names: [text] = [\"abc\"]\n    val t = \\x:\n        if x > 0:\n            return [\"hi\"]\n        names\n    val s: fn(i64) -> [text] = t\n    takes_fn(t) + takes_fn(s)\n",
        // Empty array literal early return against `[text]`
        "    val names: [text] = [\"abc\"]\n    val t = \\x:\n        if x > 0:\n            return []\n        names\n    val s: fn(i64) -> [text] = t\n    takes_fn(t) + takes_fn(s)\n",
        // Contextual inline lambda with matching `return ["hi"]` and `return []`
        "    val names: [text] = [\"abc\"]\n    val s: fn(i64) -> [text] = \\x:\n        if x > 10:\n            return [\"hi\"]\n        if x > 0:\n            return []\n        names\n    takes_fn(s)\n",
        // Matching early return with `[]` tail
        "    val t = \\x:\n        if x > 0:\n            return [\"hi\"]\n        []\n    takes_fn(t)\n",
        // Nested lambda's own `return [1, 2]` must NOT leak into outer lambda
        "    val names: [text] = [\"abc\"]\n    val t = \\x:\n        val inner = \\y:\n            if y > 0:\n                return [1, 2]\n            [3, 4]\n        val _ = inner(x)\n        names\n    val s: fn(i64) -> [text] = t\n    takes_fn(t) + takes_fn(s)\n",
        // Nested lambda inside a contextual `val s: fn(i64) -> [text] = \x: ...`
        "    val names: [text] = [\"abc\"]\n    val s: fn(i64) -> [text] = \\x:\n        val inner = \\y:\n            if y > 0:\n                return 42\n            y\n        val _ = inner(x)\n        names\n    takes_fn(s)\n",
    ] {
        let source = format!("{EARLY_RET_LIB}\nfn main() -> i64:\n{body}");
        if let Err(e) = parse_and_lower(&source) {
            panic!("valid early-return lambda must lower:\n{source}\nerror: {e}");
        }
    }
}

fn lower_err(source: &str) -> String {
    parse_and_lower(source).err().map(|e| e.to_string()).unwrap_or_default()
}

// Todo 1145: a named fn with no annotated result is judged by its body's
// result when written into a typed function-valued local, as it already is
// when passed to a fn-typed parameter (`check_fn_value_call_args`).
#[test]
fn unannotated_named_fn_assigns_to_typed_fn_local() {
    let before = "fn mk(x: f64):\n    x * 2.0\n\nfn main() -> i64:\n    var g: fn(f64) -> f64 = \\x: x + 1.0\n    g = mk\n    0\n";
    if let Err(e) = parse_and_lower(before) {
        panic!("unannotated fn answering f64 must be assignable to fn(f64) -> f64: {e}");
    }
    let later = "fn main() -> i64:\n    var g: fn(f64) -> f64 = \\x: x + 1.0\n    g = mk\n    0\n\nfn mk(x: f64):\n    x * 2.0\n";
    if let Err(e) = parse_and_lower(later) {
        panic!("unannotated fn defined after the assignment must be assignable: {e}");
    }
    let array = "fn mk(x: f64):\n    [x, x]\n\nfn main() -> i64:\n    var g: fn(f64) -> [f64] = \\x: [x]\n    g = mk\n    0\n";
    if let Err(e) = parse_and_lower(array) {
        panic!("unannotated fn answering [x, x] must be assignable to fn(f64) -> [f64]: {e}");
    }
}

#[test]
fn unannotated_named_fn_of_another_signature_is_still_rejected() {
    for (what, source) in [
        (
            "i64 result",
            "fn mk(x: f64):\n    val n: i64 = 3\n    n\n\nfn main() -> i64:\n    var g: fn(f64) -> f64 = \\x: x + 1.0\n    g = mk\n    0\n",
        ),
        (
            "i64 result, defined later",
            "fn main() -> i64:\n    var g: fn(f64) -> f64 = \\x: x + 1.0\n    g = mk\n    0\n\nfn mk(x: f64):\n    val n: i64 = 3\n    n\n",
        ),
        (
            "text result",
            "fn mk(x: f64):\n    \"a\"\n\nfn main() -> i64:\n    var g: fn(f64) -> f64 = \\x: x + 1.0\n    g = mk\n    0\n",
        ),
        (
            "i64 parameter",
            "fn mk(x: i64):\n    2.0\n\nfn main() -> i64:\n    var g: fn(f64) -> f64 = \\x: x + 1.0\n    g = mk\n    0\n",
        ),
        (
            "annotated i64 result",
            "fn mk(x: f64) -> i64:\n    3\n\nfn main() -> i64:\n    var g: fn(f64) -> f64 = \\x: x + 1.0\n    g = mk\n    0\n",
        ),
        (
            "[text] result",
            "fn mk(x: f64):\n    [\"a\"]\n\nfn main() -> i64:\n    var g: fn(f64) -> [f64] = \\x: [x]\n    g = mk\n    0\n",
        ),
        (
            "procedure (no value)",
            "fn log(x: f64):\n    print(x)\n\nfn main() -> i64:\n    var g: fn(f64) -> f64 = \\x: x + 1.0\n    g = log\n    0\n",
        ),
        (
            "procedure (no value), defined later",
            "fn main() -> i64:\n    var g: fn(f64) -> f64 = \\x: x + 1.0\n    g = log\n    0\n\nfn log(x: f64):\n    print(x)\n",
        ),
        (
            "open local",
            "fn mk(x: f64):\n    x * 2.0\n\nfn main() -> i64:\n    var g = \\x: x\n    g = mk\n    0\n",
        ),
        (
            "array size",
            "fn mk(x: f64):\n    [x, x]\n\nfn main() -> i64:\n    var g: fn(f64) -> [f64; 3] = \\x: [x, x, x]\n    g = mk\n    0\n",
        ),
    ] {
        let err = lower_err(source);
        assert!(err.contains("E1003"), "{what}: must stay E1003, got {err:?}");
    }
}

// Todo 1146: an untyped lambda parameter is an open position, and so is an
// array element it leaves `any`: `\x: [x, x]` bound to a local is
// `fn(any) -> [any; 2]` and must unify with `fn(f64) -> [f64]` (the literal
// passed directly already did). Like Rust, the local then keeps that one
// signature.
#[test]
fn untyped_lambda_local_with_array_result_fits_typed_slot() {
    let source = format!("{APPLY}\nfn main() -> i64:\n    val h = \\x: [x, x]\n    val r = apply(h, 2.0)\n    0\n");
    if let Err(e) = parse_and_lower(&source) {
        panic!("\\x: [x, x] local must fit fn(f64) -> [f64]: {e}");
    }
    let assigned = "fn main() -> i64:\n    val h = \\x: [x, x]\n    var g: fn(f64) -> [f64] = \\x: [x]\n    g = h\n    0\n";
    if let Err(e) = parse_and_lower(assigned) {
        panic!("\\x: [x, x] local must be assignable to fn(f64) -> [f64]: {e}");
    }
}

#[test]
fn untyped_lambda_local_with_array_result_keeps_one_signature() {
    let two_open = "fn apply(g: fn(f64, text) -> [f64], x: f64) -> f64:\n    g(x, \"a\")[0]\n\nfn main() -> i64:\n    val h = \\x, y: [y]\n    val r = apply(h, 2.0)\n    0\n";
    assert!(lower_err(two_open).contains("E1003"), "[any] from two open parameters of different types must not fit [f64]");
    let nested = format!("{APPLY}\nfn main() -> i64:\n    val h = \\x: [[x]]\n    val r = apply(h, 2.0)\n    0\n");
    assert!(lower_err(&nested).contains("E1003"), "[[any]] must not fit [f64]");
    let text_elem = "fn apply(g: fn(f64) -> [text], x: f64) -> i64:\n    g(x).len()\n\nfn main() -> i64:\n    val h = \\x: [x, x]\n    val r = apply(h, 2.0)\n    0\n";
    assert!(lower_err(text_elem).contains("E1003"), "[any] from an f64 parameter must not fit [text]");
    let text_assign = "fn main() -> i64:\n    val h = \\x: [x, x]\n    var g: fn(f64) -> [text] = \\x: [\"a\"]\n    g = h\n    0\n";
    assert!(lower_err(text_assign).contains("E1003"), "[any] from an f64 parameter must not be assigned to [text]");
    let apply3 = "fn apply(g: fn(f64) -> [f64; 3], x: f64) -> f64:\n    g(x)[2]\n";
    let short = format!("{apply3}\nfn main() -> i64:\n    val h = \\x: [x, x]\n    val r = apply(h, 2.0)\n    0\n");
    assert!(lower_err(&short).contains("E1003"), "[any; 2] must not fit [f64; 3]");
    let rebound = format!(
        "{APPLY}\nfn apply_text(g: fn(text) -> [text], x: text) -> i64:\n    g(x).len()\n\nfn main() -> i64:\n    val h = \\x: [x, x]\n    val r = apply(h, 2.0)\n    val n = apply_text(h, \"a\")\n    0\n"
    );
    assert!(
        lower_err(&rebound).contains("E1003"),
        "h bound to fn(f64) -> [f64] must not then fit fn(text) -> [text]"
    );
}

// Review of todos 1145/1146 (Fable, 2026-12-11): every shape below was
// accepted and printed garbage under the JIT. A named fn written into a
// typed fn local is accepted only when every value path of its body is
// PROVEN to fit the slot's result; an untyped lambda's array element only
// when it is the parameter itself or of a concrete fitting type.
#[test]
fn fn_slot_unproven_results_are_rejected() {
    const G: &str = "fn main() -> i64:\n    var g: fn(f64) -> f64 = \\x: x + 1.0\n    g = mk\n    0\n";
    for (what, mk) in [
        ("open result from an unannotated helper", "fn helper(x: f64):\n    \"txt\"\n\nfn mk(x: f64):\n    helper(x)\n"),
        ("text/f64 branches", "fn mk(x: f64):\n    if x > 1.0:\n        \"big\"\n    else:\n        2.0\n"),
        ("early int return", "fn mk(x: f64):\n    if x > 1.0:\n        return 7\n    x\n"),
        ("early nil return", "fn mk(x: f64):\n    if x > 1.0:\n        return nil\n    x\n"),
        ("bare early return", "fn mk(x: f64):\n    if x > 1.0:\n        return\n    x\n"),
        ("assignment tail", "fn mk(x: f64):\n    var y = x\n    y = y + 1.0\n"),
        ("while tail", "fn mk(x: f64):\n    var i = 0\n    while i < 2:\n        i = i + 1\n"),
        ("int literal into f64", "fn mk(x: f64):\n    3\n"),
    ] {
        for source in [format!("{mk}\n{G}"), format!("{G}\n{mk}")] {
            let err = lower_err(&source);
            assert!(err.contains("E1003"), "{what}: must be E1003, got {err:?}\n{source}");
        }
    }
    let text_slot = "fn helper(x: f64):\n    x * 2.0\n\nfn mk(x: f64):\n    helper(x)\n\nfn main() -> i64:\n    var g: fn(f64) -> text = \\x: \"a\"\n    g = mk\n    0\n";
    assert!(lower_err(text_slot).contains("E1003"), "f64 result into fn(f64) -> text");
}

#[test]
fn fn_slot_unproven_array_elements_are_rejected() {
    const APPLY2: &str = "fn apply(g: fn(f64) -> [f64], x: f64) -> f64:\n    g(x)[0] + g(x)[1]\n";
    for (what, lambda) in [
        ("text element", "\\x: [x, \"a\"]"),
        ("any from an unannotated call", "\\x: [t(x), t(x)]"),
        ("bool element", "\\x: [x / 2, x > 1.0]"),
        ("nil element", "\\x: [x, nil]"),
    ] {
        let arg = format!("fn t(v: f64):\n    \"txt\"\n\n{APPLY2}\nfn main() -> i64:\n    val h = {lambda}\n    val r = apply(h, 2.5)\n    0\n");
        assert!(lower_err(&arg).contains("E1003"), "{what} (argument): {}", lower_err(&arg));
        let assign = format!("fn t(v: f64):\n    \"txt\"\n\nfn main() -> i64:\n    val h = {lambda}\n    var g: fn(f64) -> [f64] = \\x: [x]\n    g = h\n    0\n");
        assert!(lower_err(&assign).contains("E1003"), "{what} (assignment): {}", lower_err(&assign));
    }
}

#[test]
fn fn_slot_bound_lambda_keeps_its_signature() {
    let alias = "fn main() -> i64:\n    val h = \\x: [x, x]\n    val h2 = h\n    var g: fn(f64) -> [f64] = \\x: [x]\n    g = h2\n    var t: fn(text) -> [text] = \\x: [x]\n    t = h\n    0\n";
    assert!(lower_err(alias).contains("E1003"), "alias bound to f64 must not then fit fn(text): {}", lower_err(alias));
    let direct = "fn apply(g: fn(f64) -> [f64], x: f64) -> f64:\n    g(x)[0]\n\nfn main() -> i64:\n    val h = \\x: [x, x]\n    val r = apply(h, 2.5)\n    val z = h(\"s\")\n    0\n";
    assert!(lower_err(direct).contains("E1003"), "direct call with text after binding to f64: {}", lower_err(direct));
    let direct_ok = "fn apply(g: fn(f64) -> [f64], x: f64) -> f64:\n    g(x)[0]\n\nfn main() -> i64:\n    val h = \\x: [x, x]\n    val r = apply(h, 2.5)\n    val z = h(1.5)\n    0\n";
    if let Err(e) = parse_and_lower(direct_ok) {
        panic!("direct call with f64 after binding to f64 must lower: {e}");
    }
}

#[test]
fn concrete_function_arguments_and_initializers_require_matching_results() {
    let apply = "fn apply(g: fn(f64) -> f64) -> f64:\n    g(2.0)\n";
    for body in ["print(x)", "nil", "helper(x)", "if x > 1.0:\n        return 3\n    x"] {
        let source = format!(
            "fn helper(x: f64):\n    \"text\"\nfn candidate(x: f64):\n    {body}\n{apply}\nfn main() -> i64:\n    val r = apply(candidate)\n    0\n"
        );
        assert!(lower_err(&source).contains("E1003"), "{body}");
    }
    let init = "fn mk(x: f64):\n    \"text\"\nfn main() -> i64:\n    val g: fn(f64) -> f64 = mk\n    0\n";
    assert!(lower_err(init).contains("E1003"));
    let mixed = "fn apply(g: fn(f64) -> [f64]) -> f64:\n    g(2.0)[0]\nfn main() -> i64:\n    val r = apply(\\x: [x, \"a\"])\n    0\n";
    assert!(lower_err(mixed).contains("E1003"));
}

#[test]
fn bound_lambda_checks_named_and_open_arguments() {
    let prefix = "fn apply(g: fn(f64) -> [f64]) -> f64:\n    g(2.0)[0]\nfn helper(x: f64):\n    \"text\"\nfn main() -> i64:\n    val h = \\x: [x, x]\n    val first = apply(h)\n";
    for call in ["h(x: \"text\")", "h(helper(1.0))"] {
        assert!(lower_err(&format!("{prefix}    val r = {call}\n    0\n")).contains("E1003"));
    }
    parse_and_lower(&format!("{prefix}    val r = h(x: 3.0)\n    0\n")).expect("matching named argument");
}

#[test]
fn mixed_array_results_do_not_acquire_the_first_elements_signature() {
    let apply = "fn apply(g: fn(f64) -> [f64]) -> f64:\n    g(2.0)[0]\n";
    for main in [
        "val h = \\x: [1.0, nil]\n    val r = apply(h)",
        "val r = apply(\\x: [x, nil])",
        "val h = \\x: [1.0, \"a\"]\n    var g: fn(f64) -> [f64] = \\x: [x]\n    g = h",
        "val g: fn(f64) -> [f64] = \\x: [1.0, \"a\"]",
    ] {
        assert!(lower_err(&format!("{apply}\nfn main() -> i64:\n    {main}\n    0\n")).contains("E1003"));
    }
    for body in ["[x, \"a\"]", "val a = [x, \"a\"]\n    a"] {
        let src = format!("fn mk(x: f64):\n    {body}\nfn main() -> i64:\n    val g: fn(f64) -> [f64] = mk\n    0\n");
        assert!(lower_err(&src).contains("E1003"));
    }
    let nested = "fn apply(g: fn(f64) -> [[f64]]) -> f64:\n    g(2.0)[0][0]\nfn main() -> i64:\n    val r = apply(\\x: [[1.0, \"a\"]])\n    0\n";
    assert!(lower_err(nested).contains("E1003"));
    let alias = "fn mk(x: f64):\n    \"a\"\nfn main() -> i64:\n    val f = mk\n    val g: fn(f64) -> f64 = f\n    0\n";
    assert!(lower_err(alias).contains("E1003"));
}

#[test]
fn unsized_inferred_result_cannot_satisfy_a_fixed_array_length() {
    let src = "fn forward(values: [f64]):\n    values\nfn main() -> i64:\n    var pick: fn([f64]) -> [f64; 2] = \\a: [1.5, 2.5]\n    pick = forward\n    0\n";
    assert!(lower_err(src).contains("E1003"));
    let narrow = "fn narrow(values: [f64; 2]):\n    values.len()\nfn main() -> i64:\n    var pick: fn([f64]) -> i64 = \\a: a.len()\n    pick = narrow\n    0\n";
    assert!(lower_err(narrow).contains("E1003"));
}

#[test]
fn tuple_results_preserve_array_member_evidence() {
    let prefix = "fn mk(x: f64):\n    (x, [1.0, \"a\"])\n";
    let src = format!("{prefix}\nfn main() -> i64:\n    var g: fn(f64) -> (f64, [f64]) = \\x: (x, [x])\n    g = mk\n    0\n");
    assert!(lower_err(&src).contains("E1003"));
}

#[test]
fn mutable_function_alias_cannot_reuse_the_initial_result_proof() {
    let prelude = "fn a(x: f64):\n    x * 2.0\nfn b(x: f64):\n    \"text\"\nfn apply(g: fn(f64) -> f64) -> f64:\n    g(2.0)\n";
    for tail in ["var g: fn(f64) -> f64 = \\x: x\n    g = f", "val copy = f\n    val r = apply(copy)"] {
        let src = format!("{prelude}\nfn main() -> i64:\n    var f = a\n    f = b\n    {tail}\n    0\n");
        assert!(lower_err(&src).contains("E1003"));
    }
    let stable = format!("{prelude}\nfn main() -> i64:\n    val f = a\n    val copy = f\n    val r = apply(copy)\n    0\n");
    parse_and_lower(&stable).expect("immutable named alias remains callable");
}

#[test]
fn bound_array_arguments_require_the_declared_element_type_and_length() {
    let prefix = "fn use_callback(g: fn([f64]) -> i64) -> i64:\n    g([1.0])\nfn main() -> i64:\n    val h = \\a: 1\n    val first = use_callback(h)\n";
    let src = format!("{prefix}    val r = h([1.0, \"bad\"])\n    0\n");
    assert!(lower_err(&src).contains("E1003"));
    parse_and_lower(&format!("{prefix}    val r = h([1.0, 2.0])\n    0\n")).expect("homogeneous argument");
    let short = "fn use_callback(g: fn([f64; 2]) -> i64) -> i64:\n    g([1.0, 2.0])\nfn source(a: [f64]) -> i64:\n    val h = \\x: 1\n    val first = use_callback(h)\n    h(a)\n";
    assert!(lower_err(short).contains("E1003"));
}

#[test]
fn open_slot_does_not_erase_an_unproven_closure_result() {
    let src = "fn apply_any(g: fn(f64) -> any):\n    g(2.0)\nfn apply(g: fn(f64) -> f64) -> f64:\n    g(2.0)\nfn main() -> i64:\n    val h = \\x: [x, \"bad\"][1]\n    apply_any(h)\n    apply(h)\n";
    assert!(lower_err(src).contains("E1003"));
}

#[test]
fn array_projections_cannot_prove_a_callable_result_type() {
    for body in ["[x, \"bad\"][1]", "val a = [x, \"bad\"]\n    val b = a[1]\n    b", "val a = [x, \"bad\"]\n    val repeated = [a; 2]\n    repeated[0][1]"] {
        let src = format!("fn mk(x: f64):\n    {body}\nfn main() -> i64:\n    val g: fn(f64) -> f64 = mk\n    0\n");
        assert!(lower_err(&src).contains("E1003"), "{body}");
    }
    let scalar = "fn main() -> i64:\n    val id: fn(f64) -> f64 = \\x: [x, \"bad\"][1]\n    0\n";
    assert!(lower_err(scalar).contains("E1003"));
    let array = "fn main() -> i64:\n    val id: fn(f64) -> [f64] = \\x: [1.0, [x, \"bad\"][1]]\n    0\n";
    assert!(lower_err(array).contains("E1003"));
}
