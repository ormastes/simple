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

/// Hooks are not lowered for this route (the block runs once, in place, and a
/// failed expectation in it is cleared by the next example), so a spec with a
/// hook must not get a verdict from it: under the strict switch the test
/// command sets it stops, otherwise the interpreter runs it.
#[test]
fn a_spec_with_a_hook_does_not_get_a_jit_verdict() {
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .unwrap();
    let fixture = repo_root.join("test/fixtures/repro/boot_seed/jit_spec_entry_before_each_failure_passes.spl");
    let (code, text) = run_on_the_jit(&fixture);
    assert!(!text.contains("executed on cranelift-jit"), "{text}");
    assert!(text.contains("before_each hook"), "{text}");
    assert_ne!(code, Some(0), "{text}");

    let (code, text) = run_on_the_jit_strict(&fixture, "0");
    assert!(!text.contains("executed on cranelift-jit"), "{text}");
    assert!(text.contains("passed=0 failed=1"), "{text}");
    assert_eq!(code, Some(1), "{text}");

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
    helper_group()
"#,
    )
    .unwrap();
    let (code, text) = run_on_the_jit(&spec);
    assert!(!text.contains("executed on cranelift-jit"), "{text}");
    assert_ne!(code, Some(0), "{text}");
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
