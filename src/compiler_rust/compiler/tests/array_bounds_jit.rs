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

/// Bug `seed_index_store_known_by_missing_result_2026-12-23`:
/// Codegen distinguishes `a[i] = v` (traps on out-of-bounds) from `a.set(i, v)`
/// (returns false, continues) by whether the writer call's `dest` register is
/// `None` or `Some(_)`. Pin every array writer (`i64`, `u8`, `bool`, `text`,
/// `u32`, `u64`, `f64`, and generic `[any]`):
/// 1. In MIR, unread `a.set(9, v)` keeps `dest: Some(_)` while `a[9] = v` has
///    `dest: None`.
/// 2. On Cranelift JIT, unread `a.set(9, v)` on a 3-element array continues
///    and leaves the array untouched, while `a[9] = v` stops with
///    `array index out of bounds: index is 9 but length is 3`.
#[test]
fn all_array_writers_unread_set_goes_on_and_index_assign_stops() {
    use simple_compiler::mir::MirInst;

    const WRITERS: &[(&str, &str, &str, &str)] = &[
        (
            "i64",
            "fn main() -> i64:\n    var a: [i64] = [10, 20, 30]\n    a.set(9, 99)\n    if a.len() != 3: return 1\n    if a[0] != 10 or a[2] != 30: return 2\n    0\n",
            "fn main() -> i64:\n    var a: [i64] = [10, 20, 30]\n    a[9] = 99\n    0\n",
            "rt_typed_words_i64_set",
        ),
        (
            "u8",
            "fn main() -> i64:\n    var a: [u8] = [1, 2, 3]\n    a.set(9, 99)\n    if a.len() != 3: return 1\n    if a[0] != 1 or a[2] != 3: return 2\n    0\n",
            "fn main() -> i64:\n    var a: [u8] = [1, 2, 3]\n    a[9] = 99\n    0\n",
            "rt_typed_bytes_u8_set",
        ),
        (
            "bool",
            "fn main() -> i64:\n    var a: [bool] = [true, false, true]\n    a.set(9, false)\n    if a.len() != 3: return 1\n    if not a[0] or a[1] or not a[2]: return 2\n    0\n",
            "fn main() -> i64:\n    var a: [bool] = [true, false, true]\n    a[9] = false\n    0\n",
            "rt_index_set",
        ),
        (
            "text",
            "fn main() -> i64:\n    var a: [text] = [\"a\", \"b\", \"c\"]\n    a.set(9, \"z\")\n    if a.len() != 3: return 1\n    if a[0] != \"a\" or a[2] != \"c\": return 2\n    0\n",
            "fn main() -> i64:\n    var a: [text] = [\"a\", \"b\", \"c\"]\n    a[9] = \"z\"\n    0\n",
            "rt_array_set_text",
        ),
        (
            "u32",
            "fn main() -> i64:\n    var a: [u32] = [1, 2, 3]\n    val v: u32 = 99\n    a.set(9, v)\n    if a.len() != 3: return 1\n    if a[0] != 1 or a[2] != 3: return 2\n    0\n",
            "fn main() -> i64:\n    var a: [u32] = [1, 2, 3]\n    val v: u32 = 99\n    a[9] = v\n    0\n",
            "rt_typed_words_u32_set",
        ),
        (
            "u64",
            "fn main() -> i64:\n    var a: [u64] = [1, 2, 3]\n    val v: u64 = 99\n    a.set(9, v)\n    if a.len() != 3: return 1\n    if a[0] != 1 or a[2] != 3: return 2\n    0\n",
            "fn main() -> i64:\n    var a: [u64] = [1, 2, 3]\n    val v: u64 = 99\n    a[9] = v\n    0\n",
            "rt_typed_words_u64_set",
        ),
        (
            "f64",
            "fn main() -> i64:\n    var a: [f64] = [1.0, 2.0, 3.0]\n    a.set(9, 9.0)\n    if a.len() != 3: return 1\n    if a[0] != 1.0 or a[2] != 3.0: return 2\n    0\n",
            "fn main() -> i64:\n    var a: [f64] = [1.0, 2.0, 3.0]\n    a[9] = 9.0\n    0\n",
            "rt_typed_f64_set",
        ),
        (
            "generic",
            "fn main() -> i64:\n    var a: [any] = [10, 20, 30]\n    a.set(9, 99)\n    if a.len() != 3: return 1\n    0\n",
            "fn main() -> i64:\n    var a: [any] = [10, 20, 30]\n    a[9] = 99\n    0\n",
            "rt_index_set",
        ),
    ];

    const CHILD: &str = "SIMPLE_ARRAY_STORE_WRITER_CHILD";
    if let Ok(kind) = std::env::var(CHILD) {
        let (_, _, assign_src, _) = WRITERS
            .iter()
            .find(|(name, _, _, _)| *name == kind)
            .unwrap_or_else(|| panic!("unknown writer kind: {kind}"));
        let result = execute(assign_src);
        panic!("out-of-bounds index assignment for `{kind}` unexpectedly returned {result}");
    }

    let is_writer_call = |name: &str| {
        matches!(
            name,
            "rt_array_set"
                | "rt_array_set_text"
                | "rt_index_set"
                | "rt_typed_bytes_u8_set"
                | "rt_typed_words_u32_set"
                | "rt_typed_words_u64_set"
                | "rt_typed_words_i64_set"
                | "rt_typed_f64_set"
        )
    };

    for &(kind, set_src, assign_src, expected_assign_writer) in WRITERS {
        // 1. MIR check: unread a.set(9, v) keeps dest: Some(_); a[9] = v has dest: None.
        let set_ast = Parser::new(set_src).parse().expect("parse set_src");
        let set_hir = hir::lower(&set_ast).expect("hir set_src");
        let set_mir = mir::lower_to_mir(&set_hir).expect("mir set_src");
        let set_calls: Vec<_> = set_mir
            .functions
            .iter()
            .flat_map(|f| f.blocks.iter())
            .flat_map(|b| b.instructions.iter())
            .filter_map(|inst| match inst {
                MirInst::Call { dest, target, .. } if is_writer_call(target.name()) => Some((target.name(), dest.is_some())),
                _ => None,
            })
            .collect();
        assert_eq!(
            set_calls.len(),
            1,
            "{kind}: expected exactly one writer call for unread a.set(9, v), got {set_calls:?}"
        );
        assert!(
            set_calls[0].1,
            "{kind}: unread a.set(9, v) MUST keep its result register (dest: Some) so codegen does not trap"
        );

        let assign_ast = Parser::new(assign_src).parse().expect("parse assign_src");
        let assign_hir = hir::lower(&assign_ast).expect("hir assign_src");
        let assign_mir = mir::lower_to_mir(&assign_hir).expect("mir assign_src");
        let assign_calls: Vec<_> = assign_mir
            .functions
            .iter()
            .flat_map(|f| f.blocks.iter())
            .flat_map(|b| b.instructions.iter())
            .filter_map(|inst| match inst {
                MirInst::Call { dest, target, .. } if is_writer_call(target.name()) => Some((target.name(), dest.is_some())),
                _ => None,
            })
            .collect();
        assert_eq!(
            assign_calls,
            vec![(expected_assign_writer, false)],
            "{kind}: a[9] = v must emit {expected_assign_writer} with dest: None"
        );

        // 2. JIT execution: unread a.set(9, v) goes on and leaves the array intact.
        assert_eq!(
            execute(set_src),
            0,
            "{kind}: unread a.set(9, v) on short array must continue cleanly on Cranelift JIT"
        );

        // 3. JIT execution: a[9] = v traps with out-of-bounds message and exits 1.
        let child = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "all_array_writers_unread_set_goes_on_and_index_assign_stops",
                "--nocapture",
            ])
            .env(CHILD, kind)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&child.stderr);
        assert_eq!(
            child.status.code(),
            Some(1),
            "{kind}: a[9] = v must exit 1 on Cranelift JIT, stderr={stderr}"
        );
        assert!(
            stderr.contains("array index out of bounds: index is 9 but length is 3"),
            "{kind}: a[9] = v must report out-of-bounds error, stderr={stderr}"
        );
    }
}
