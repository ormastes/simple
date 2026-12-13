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
fn optional_miss_formats_as_none() {
    let result = execute(
        r#"
fn main() -> i64:
    val xs: [i64] = [10, 20, 30]
    if "{xs.get(9)}" != "Option::None": return 1
    if (xs.get(9) ?? -1) != -1: return 2
    if "{xs.get(2)}" != "Option::Some(30)": return 3
    val ys: [i64] = [1, 2, 3]
    if "{ys.get(2)}" != "Option::Some(3)": return 4
    val empty: [i64] = []
    if "{empty.get(0)}" != "Option::None": return 5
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
