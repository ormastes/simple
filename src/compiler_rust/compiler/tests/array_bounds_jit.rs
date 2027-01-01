//! Exercise native Cranelift without interpreter fallback.
use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;
use std::process::Command;

fn execute(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

#[test]
fn bare_index_reports_bounds() {
    const CHILD: &str = "SIMPLE_ARRAY_BOUNDS_CHILD";
    if std::env::var_os(CHILD).is_some() {
        let result = execute("fn main() -> i64:\n    val xs: [i64] = [10, 20, 30]\n    return xs[9]\n");
        panic!("invalid read returned {result}");
    }
    let child = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "bare_index_reports_bounds", "--nocapture"])
        .env(CHILD, "1")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&child.stderr);
    assert_eq!(child.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.contains("array index out of bounds: index is 9 but length is 3"),
        "{stderr}"
    );
}

#[test]
fn bare_lookup_and_typed_option_have_distinct_display() {
    let result = execute(
        r#"
fn render(value: i64?) -> text:
    "{value}"

fn render_debug(value: i64?) -> text:
    "{value:?}"

fn main() -> i64:
    val xs: [i64] = [10, 20, 30]
    if "{xs.get(9)}" != "nil": return 1
    if (xs.get(9) ?? -1) != -1: return 2
    if "{xs.get(2)}" != "30": return 3
    val ys: [i64] = [1, 2, 3]
    if "{ys.get(2)}" != "3": return 4
    val empty: [i64] = []
    if "{empty.get(0)}" != "nil": return 5
    # Owner decision 2026-12-05: `{x}` renders `T?` bare, `{x:?}` renders Option::Some/None.
    if render(xs.get(9)) != "nil": return 6
    if render(ys.get(2)) != "3": return 7
    if render_debug(xs.get(9)) != "Option::None": return 9
    if render_debug(ys.get(2)) != "Option::Some(3)": return 10
    if "{ys.at(2)} {ys.at(3)}" != "3 nil": return 8
    return 0
"#,
    );
    assert_eq!(result, 0);
}

#[test]
fn valid_index_and_negative_wrap_keep_three() {
    assert_eq!(
        execute("fn main() -> i64:\n    val xs: [i64] = [1, 2, 3]\n    return xs[2] + xs[-1]\n"),
        6
    );
}

#[test]
fn sentinel_fixture_reports_values_before_the_bounds_trap() {
    const CHILD: &str = "SIMPLE_SENTINEL_FIXTURE_CHILD";
    if std::env::var_os(CHILD).is_some() {
        // End the libtest progress prefix before the fixture writes its first row.
        println!();
        execute(include_str!(
            "../../../../test/fixtures/jit_array_oob_nil_sentinel/main.spl"
        ));
        panic!("execution continued after an invalid array index");
    }
    let child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "sentinel_fixture_reports_values_before_the_bounds_trap",
            "--nocapture",
        ])
        .env(CHILD, "1")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&child.stderr);
    let stdout = String::from_utf8_lossy(&child.stdout);
    assert_eq!(child.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.contains("array index out of bounds: index is 9 but length is 3"),
        "{stderr}"
    );
    for row in ["miss=nil", "inbounds_get=3", "inbounds_idx=3"] {
        assert!(stdout.lines().any(|line| line == row), "{stdout}");
    }
    assert!(!stdout.contains("val="), "{stdout}");
}
