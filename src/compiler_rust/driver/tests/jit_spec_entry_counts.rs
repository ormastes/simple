//! A spec started on the JIT (`SIMPLE_JIT_SPEC_ENTRY=1`) counts every example
//! once, whatever the nesting of its groups.
//! doc/08_tracking/bug/db/seed_jit_spec_entry_loses_failures_before_a_nested_group_2026-12-24.sdn

use std::process::Command;

fn run_on_the_jit(spec: &std::path::Path) -> (Option<i32>, String) {
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_simple"))
        .current_dir(repo_root)
        .env("SIMPLE_JIT_SPEC_ENTRY", "1")
        .env("SIMPLE_JIT_STRICT_ALL", "1")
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
