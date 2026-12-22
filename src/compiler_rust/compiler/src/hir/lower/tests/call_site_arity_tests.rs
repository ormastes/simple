use super::parse_and_lower_lenient;

#[test]
fn free_fn_rejects_too_few_and_too_many_args() {
    let err_few = parse_and_lower_lenient(
        "fn add(a: i64, b: i64) -> i64:\n    a + b\nfn main() -> i64:\n    add(1)\n",
    )
    .expect_err("expected too-few error");
    assert!(
        err_few.to_string().contains("requires argument(s) b"),
        "unexpected error: {err_few}"
    );

    let err_many = parse_and_lower_lenient(
        "fn add(a: i64, b: i64) -> i64:\n    a + b\nfn main() -> i64:\n    add(1, 2, 3)\n",
    )
    .expect_err("expected too-many error");
    assert!(
        err_many
            .to_string()
            .contains("accepts at most 2 argument(s), but 3 were provided"),
        "unexpected error: {err_many}"
    );
}

#[test]
fn free_fn_accepts_default_and_zero_param_calls() {
    parse_and_lower_lenient(
        "fn zero() -> i64:\n    42\nfn pair(a: i64, b: i64 = 10) -> i64:\n    a + b\nfn main() -> i64:\n    zero() + pair(1) + pair(1, 2)\n",
    )
    .expect("valid default and zero-param calls should lower");

    let err_zero = parse_and_lower_lenient(
        "fn zero() -> i64:\n    42\nfn main() -> i64:\n    zero(1)\n",
    )
    .expect_err("expected excess arg on zero-param fn");
    assert!(
        err_zero
            .to_string()
            .contains("accepts at most 0 argument(s), but 1 were provided"),
        "unexpected error: {err_zero}"
    );
}

#[test]
fn instance_method_checks_arity_and_respects_defaults_and_self() {
    let err_few = parse_and_lower_lenient(
        "class Box:\n    var base: i64 = 0\n    fn m3(a: i64, b: i64, c: i64) -> i64:\n        self.base + c * 1000 + a * 10 + b\nfn main() -> i64:\n    var bx = Box(base: 0)\n    bx.m3(7, 8)\n",
    )
    .expect_err("expected method too-few error");
    assert!(
        err_few.to_string().contains("requires argument(s) c"),
        "unexpected error: {err_few}"
    );

    let err_many = parse_and_lower_lenient(
        "class Box:\n    var base: i64 = 0\n    fn m3(a: i64, b: i64, c: i64) -> i64:\n        self.base + c * 1000 + a * 10 + b\nfn main() -> i64:\n    var bx = Box(base: 0)\n    bx.m3(7, 8, 9, 11)\n",
    )
    .expect_err("expected method too-many error");
    assert!(
        err_many
            .to_string()
            .contains("accepts at most 3 argument(s), but 4 were provided"),
        "unexpected error: {err_many}"
    );

    parse_and_lower_lenient(
        "class Box:\n    var base: i64 = 0\n    fn add(a: i64, b: i64 = 5) -> i64:\n        self.base + a + b\nfn main() -> i64:\n    var bx = Box(base: 0)\n    bx.add(1) + bx.add(1, 2)\n",
    )
    .expect("valid method default calls should lower");
}

#[test]
fn static_method_checks_arity_and_respects_defaults() {
    let err_few = parse_and_lower_lenient(
        "struct Util:\n    dummy: i64\nimpl Util:\n    static fn s3(a: i64, b: i64, c: i64) -> i64:\n        c * 1000 + a * 10 + b\nfn main() -> i64:\n    Util.s3(7, 8)\n",
    )
    .expect_err("expected static method too-few error");
    assert!(
        err_few.to_string().contains("requires argument(s) c"),
        "unexpected error: {err_few}"
    );

    let err_many = parse_and_lower_lenient(
        "struct Util:\n    dummy: i64\nimpl Util:\n    static fn s3(a: i64, b: i64, c: i64) -> i64:\n        c * 1000 + a * 10 + b\nfn main() -> i64:\n    Util.s3(7, 8, 9, 10)\n",
    )
    .expect_err("expected static method too-many error");
    assert!(
        err_many
            .to_string()
            .contains("accepts at most 3 argument(s), but 4 were provided"),
        "unexpected error: {err_many}"
    );

    parse_and_lower_lenient(
        "struct Util:\n    dummy: i64\nimpl Util:\n    static fn s2(a: i64, b: i64 = 10) -> i64:\n        a + b\nfn main() -> i64:\n    Util.s2(1) + Util.s2(1, 2)\n",
    )
    .expect("valid static method default calls should lower");
}
