//! A spec started on the JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) counts every example
//! once, whatever the nesting of its groups.
//! doc/08_tracking/bug/db/seed_jit_spec_entry_loses_failures_before_a_nested_group_2026-12-24.sdn

use std::process::Command;

fn run_on_the_jit(spec: &std::path::Path) -> (Option<i32>, String) {
    run_on_the_jit_strict(spec, "1")
}

fn run_on_the_jit_strict(spec: &std::path::Path, strict: &str) -> (Option<i32>, String) {
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_simple"))
        .current_dir(repo_root)
        .env("SIMPLE_JIT_SPEC_ENTRY", "1")
        .env("SIMPLE_JIT_STRICT_ALL", strict)
        .env("SIMPLE_EXECUTION_MODE", "jit")
        .arg("run")
        .arg(spec)
        .output()
        .expect("run simple");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.code(), text)
}

fn run_source(source: &str) -> (Option<i32>, String) {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("counts_spec.spl");
    std::fs::write(&spec, source).unwrap();
    run_on_the_jit(&spec)
}

#[test]
fn a_failure_before_a_nested_group_fails_the_spec() {
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .unwrap();
    let fixture = repo_root.join("test/fixtures/repro/boot_seed/jit_spec_entry_loses_failure_before_nested_group.spl");
    let (code, text) = run_on_the_jit(&fixture);
    assert!(
        text.contains("executed on cranelift-jit: 1 passed, 1 failed, 0 skipped"),
        "{text}"
    );
    assert_eq!(code, Some(1), "{text}");
}

#[test]
fn nested_groups_count_each_example_once() {
    let (code, text) = run_source(
        r#"use std.spec.{describe, context, it, expect, skip_it}

describe "first":
    it "fails before a nested group":
        expect(1).to_equal(2)
    context "level one":
        it "passes":
            expect(1).to_equal(1)
        describe "level two":
            it "fails deep":
                expect("a").to_equal("b")
            it "passes deep":
                expect(2).to_equal(2)
        it "fails after level two":
            expect(3).to_equal(4)
    it "passes after the nested groups":
        expect(true).to_equal(true)

describe "second":
    it "passes":
        expect(5).to_equal(5)
    skip_it "is skipped":
        expect(1).to_equal(2)
"#,
    );
    for line in [
        "2 examples, 1 failures",
        "4 examples, 2 failures",
        "6 examples, 3 failures",
        "1 examples, 0 failures",
        "executed on cranelift-jit: 4 passed, 3 failed, 1 skipped",
    ] {
        assert!(text.contains(line), "missing `{line}` in:\n{text}");
    }
    assert_eq!(code, Some(1), "{text}");
}

#[test]
fn an_example_outside_every_group_is_counted() {
    let (code, text) =
        run_source("use std.spec.{it, expect}\n\nit \"fails outside any group\":\n    expect(1).to_equal(2)\n");
    assert!(
        text.contains("executed on cranelift-jit: 0 passed, 1 failed, 0 skipped"),
        "{text}"
    );
    assert_eq!(code, Some(1), "{text}");
}

/// seed_jit_spec_entry_before_each_failure_is_not_counted_2026-12-24:
/// `before_each` and `after_each` hooks genuinely execute on cranelift-jit
/// (not falling back to the interpreter) and propagate failures into each
/// example's verdict.
#[test]
fn before_each_and_after_each_failures_fail_examples_on_cranelift_jit() {
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .unwrap();
    let fixture = repo_root.join("test/fixtures/repro/boot_seed/jit_spec_entry_before_each_failure_passes.spl");

    for strict in ["1", "0"] {
        let (code, text) = run_on_the_jit_strict(&fixture, strict);
        assert!(
            text.contains("executed on cranelift-jit: 0 passed, 1 failed, 0 skipped"),
            "strict={strict}: expected cranelift-jit failure verdict in:\n{text}"
        );
        assert_eq!(code, Some(1), "strict={strict}:\n{text}");
    }

    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("hook_in_helper_spec.spl");
    std::fs::write(
        &spec,
        r#"use std.spec.{describe, it, expect, after_each}

fn helper_group():
    describe "nested in a helper":
        after_each:
            expect(1).to_equal(2)
        it "passes itself":
            expect(1).to_equal(1)

describe "outer":
    it "runs outer example":
        expect(1).to_equal(1)
    helper_group()
"#,
    )
    .unwrap();
    let (code, text) = run_on_the_jit(&spec);
    assert!(
        text.contains("executed on cranelift-jit: 1 passed, 1 failed, 0 skipped"),
        "{text}"
    );
    assert_eq!(code, Some(1), "{text}");
}

#[test]
fn before_each_and_after_each_run_once_per_example_on_cranelift_jit() {
    let (code, text) = run_source(
        r#"use std.spec.{describe, it, expect, before_each, after_each}

var before_runs = 0
var after_runs = 0

describe "per-example hooks":
    before_each:
        before_runs = before_runs + 1
    after_each:
        after_runs = after_runs + 1

    it "first example":
        expect(before_runs).to_equal(1)
        expect(after_runs).to_equal(0)

    it "second example":
        expect(before_runs).to_equal(2)
        expect(after_runs).to_equal(1)

    it "third example":
        expect(before_runs).to_equal(3)
        expect(after_runs).to_equal(2)

describe "verify final hook counts after group ended":
    it "ran before_each and after_each exactly three times":
        expect(before_runs).to_equal(3)
        expect(after_runs).to_equal(3)
"#,
    );
    assert!(
        text.contains("executed on cranelift-jit: 4 passed, 0 failed, 0 skipped"),
        "{text}"
    );
    assert_eq!(code, Some(0), "{text}");
}

#[test]
fn nested_describe_hooks_preserve_order_and_sibling_isolation_on_cranelift_jit() {
    let (code, text) = run_source(
        r#"use std.spec.{describe, context, it, expect, before_each, after_each}

var trace = ""

describe "outer":
    before_each:
        trace = trace + "B_out;"
    after_each:
        trace = trace + "A_out;"

    context "inner":
        before_each:
            trace = trace + "B_in;"
        after_each:
            trace = trace + "A_in;"

        it "nested example":
            trace = trace + "IT_in;"
            expect(trace).to_equal("B_out;B_in;IT_in;")

    it "outer after inner":
        trace = trace + "IT_out;"
        expect(trace).to_equal("B_out;B_in;IT_in;A_in;A_out;B_out;IT_out;")

describe "sibling":
    it "has no leaked outer or inner hooks":
        trace = trace + "IT_sib;"
        expect(trace).to_equal("B_out;B_in;IT_in;A_in;A_out;B_out;IT_out;A_out;IT_sib;")
"#,
    );
    assert!(
        text.contains("executed on cranelift-jit: 3 passed, 0 failed, 0 skipped"),
        "{text}"
    );
    assert_eq!(code, Some(0), "{text}");
}

#[test]
fn failing_example_still_runs_after_each_and_failing_after_each_fails_example() {
    let (code, text) = run_source(
        r#"use std.spec.{describe, it, expect, fail, before_each, after_each}

var cleanup_count = 0

describe "after_each resilience":
    after_each:
        cleanup_count = cleanup_count + 1

    it "fails body but still runs after_each":
        expect(10).to_equal(20)

    it "observes cleanup from failed previous example":
        expect(cleanup_count).to_equal(1)

describe "failing after_each and fail() in hooks":
    before_each:
        fail("before boom")

    it "fails from before_each fail()":
        expect(1).to_equal(1)

describe "failing after_each alone":
    after_each:
        fail("after boom")

    it "passing body fails from after_each":
        expect(1).to_equal(1)
"#,
    );
    assert!(
        text.contains("executed on cranelift-jit: 1 passed, 3 failed, 0 skipped"),
        "{text}"
    );
    assert_eq!(code, Some(1), "{text}");
}

#[test]
fn hooks_support_immutable_captures_and_named_fns_while_mutable_local_capture_fails_closed() {
    let (code, text) = run_source(
        r#"use std.spec.{describe, it, expect, before_each, after_each}

var named_runs = 0
fn bump_named():
    named_runs = named_runs + 1

describe "immutable local capture and named fn hook":
    val expected = 42
    before_each(bump_named)
    before_each:
        expect(expected).to_equal(42)

    it "first":
        expect(named_runs).to_equal(1)

    it "second":
        expect(named_runs).to_equal(2)
"#,
    );
    assert!(
        text.contains("executed on cranelift-jit: 2 passed, 0 failed, 0 skipped"),
        "{text}"
    );
    assert_eq!(code, Some(0), "{text}");

    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("mut_local_hook_spec.spl");
    std::fs::write(
        &spec,
        r#"use std.spec.{describe, it, expect, before_each}

describe "mutable local capture":
    var local_count = 0
    before_each:
        local_count = local_count + 1
    it "sees mutation":
        expect(local_count).to_equal(1)
"#,
    )
    .unwrap();
    let (code_strict, text_strict) = run_on_the_jit_strict(&spec, "1");
    assert!(!text_strict.contains("executed on cranelift-jit"), "{text_strict}");
    assert!(text_strict.contains("capturing mutable local"), "{text_strict}");
    assert_ne!(code_strict, Some(0), "{text_strict}");

    let (code_fallback, text_fallback) = run_on_the_jit_strict(&spec, "0");
    assert!(!text_fallback.contains("executed on cranelift-jit"), "{text_fallback}");
    assert!(text_fallback.contains("passed=1 failed=0"), "{text_fallback}");
    assert_eq!(code_fallback, Some(0), "{text_fallback}");
}

#[test]
fn non_zero_arity_and_invalid_hook_args_fail_closed_without_crash() {
    let cases: [(&str, &str); 5] = [
        (
            "one_arg_box_fn",
            r#"use std.spec.{describe, it, expect, before_each}

struct BoxVal:
    v: i64

fn bad_box(x: BoxVal):
    expect(x.v).to_equal(1)

describe "bad box fn":
    before_each(bad_box)
    it "never sigsegvs":
        expect(1).to_equal(1)
"#,
        ),
        (
            "one_arg_box_lambda",
            r#"use std.spec.{describe, it, expect, before_each}

struct BoxVal:
    v: i64

describe "bad box lambda":
    before_each(fn(x: BoxVal): expect(x.v).to_equal(1))
    it "never sigsegvs":
        expect(1).to_equal(1)
"#,
        ),
        (
            "one_arg_int_fn",
            r#"use std.spec.{describe, it, expect, before_each}

fn bad_int(x: i64):
    val _ = x

describe "bad int fn":
    before_each(bad_int)
    it "never false green":
        expect(1).to_equal(1)
"#,
        ),
        (
            "non_callable_int",
            r#"use std.spec.{describe, it, expect, before_each}

describe "non callable":
    before_each(42)
    it "never false green":
        expect(1).to_equal(1)
"#,
        ),
        (
            "missing_arg",
            r#"use std.spec.{describe, it, expect, before_each}

describe "missing arg":
    before_each()
    it "never false green":
        expect(1).to_equal(1)
"#,
        ),
    ];

    for (label, src) in cases {
        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join(format!("{label}_spec.spl"));
        std::fs::write(&spec, src).unwrap();

        let (code_strict, text_strict) = run_on_the_jit_strict(&spec, "1");
        assert!(
            !text_strict.contains("executed on cranelift-jit"),
            "{label} strict should fail closed:\n{text_strict}"
        );
        assert!(
            code_strict.is_some_and(|c| c > 0),
            "{label} strict must exit cleanly non-zero (no signal/SIGSEGV), got {code_strict:?}:\n{text_strict}"
        );

        let (code_non_strict, text_non_strict) = run_on_the_jit_strict(&spec, "0");
        assert!(
            !text_non_strict.contains("executed on cranelift-jit"),
            "{label} non-strict should not produce JIT verdict:\n{text_non_strict}"
        );
        if label != "missing_arg" {
            assert!(
                code_non_strict.is_some_and(|c| c > 0),
                "{label} non-strict must exit cleanly non-zero (no false green/signal), got {code_non_strict:?}:\n{text_non_strict}"
            );
        }
    }
}

#[test]
fn sibling_describe_reusing_local_name_var_then_val_succeeds_on_cranelift_jit() {
    let (code, text) = run_source(
        r#"use std.spec.{describe, it, expect, before_each}

describe "first":
    var y = 0
    it "uses mutable local y":
        y = y + 1
        expect(y).to_equal(1)

describe "second":
    val y = 99
    before_each:
        expect(y).to_equal(99)
    it "captures only live immutable y":
        expect(y).to_equal(99)
"#,
    );
    assert!(
        text.contains("executed on cranelift-jit: 2 passed, 0 failed, 0 skipped"),
        "{text}"
    );
    assert_eq!(code, Some(0), "{text}");
}

#[test]
fn higher_order_hook_variable_with_expect_runs_on_cranelift_jit() {
    let (code_ok, text_ok) = run_source(
        r#"use std.spec.{describe, it, expect, before_each}

describe "higher order hook pass":
    val h = fn(): expect(1).to_equal(1)
    before_each(h)
    it "passes with higher-order expect hook":
        expect(2).to_equal(2)
"#,
    );
    assert!(
        text_ok.contains("executed on cranelift-jit: 1 passed, 0 failed, 0 skipped"),
        "{text_ok}"
    );
    assert_eq!(code_ok, Some(0), "{text_ok}");

    let (code_fail, text_fail) = run_source(
        r#"use std.spec.{describe, it, expect, before_each}

describe "higher order hook fail":
    val h = fn(): expect(1).to_equal(2)
    before_each(h)
    it "fails when higher-order expect hook fails":
        expect(2).to_equal(2)
"#,
    );
    assert!(
        text_fail.contains("executed on cranelift-jit: 0 passed, 1 failed, 0 skipped"),
        "{text_fail}"
    );
    assert_eq!(code_fail, Some(1), "{text_fail}");
}

#[test]
fn non_spec_lambdas_with_bdd_named_params_are_not_hijacked_on_cranelift_jit() {
    let dir = tempfile::tempdir().unwrap();
    let prog = dir.path().join("non_spec_bdd_param_names.spl");
    std::fs::write(
        &prog,
        r#"var called = 0

fn bump(v: i64):
    called = v

fn double_it(x: i64) -> i64:
    x * 2

fn inc(x: i64) -> i64:
    x + 1

fn main() -> i64:
    val run = fn(test: fn(i64)): test(99)
    run(bump)
    val f_test = fn(test: fn(i64) -> i64) -> i64: test(21)
    val f_skip = fn(skip): skip(9)
    val f_expect = fn(expect: fn(i64) -> i64) -> i64: expect(41)
    val r_test = f_test(double_it)
    val r_skip = f_skip(inc)
    val r_expect = f_expect(inc)
    print "CALLED={called} R_TEST={r_test} R_SKIP={r_skip} R_EXPECT={r_expect}"
    0
"#,
    )
    .unwrap();
    let (code, text) = run_on_the_jit(&prog);
    assert_eq!(code, Some(0), "{text}");
    assert!(
        text.contains("CALLED=99 R_TEST=42 R_SKIP=10 R_EXPECT=42"),
        "non-spec lambdas with test/skip/expect params must not be hijacked:\n{text}"
    );
    assert!(
        !text.contains("examples,") && !text.contains("executed on cranelift-jit"),
        "ordinary non-spec program must not emit BDD harness output:\n{text}"
    );
}

/// seed_jit_spec_entry_library_hook_and_after_all_failures_pass_2026-12-24:
/// `after_all` and `before_all` must also be recorded as dropped so failing
/// suite hooks never produce a false-green JIT verdict.
#[test]
fn after_all_and_before_all_hooks_do_not_get_a_jit_verdict() {
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .unwrap();
    let fixture = repo_root.join("test/fixtures/repro/boot_seed/jit_spec_entry_after_all_failure_passes.spl");
    let (code, text) = run_on_the_jit(&fixture);
    assert!(!text.contains("executed on cranelift-jit"), "{text}");
    assert!(text.contains("after_all hook"), "{text}");
    assert_ne!(code, Some(0), "{text}");

    let (code, text) = run_on_the_jit_strict(&fixture, "0");
    assert!(!text.contains("executed on cranelift-jit"), "{text}");
    assert!(text.contains("outcome=ERROR"), "{text}");
    assert_eq!(code, Some(1), "{text}");

    let (code, text) = run_source(
        r#"use std.spec.*

describe "before_all":
    before_all:
        expect(1).to_equal(2)
    it "passes":
        expect(1).to_equal(1)
"#,
    );
    assert!(!text.contains("executed on cranelift-jit"), "{text}");
    assert!(text.contains("before_all hook"), "{text}");
    assert_ne!(code, Some(0), "{text}");
}
