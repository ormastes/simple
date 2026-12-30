//! A bare capitalized/SCREAMING_SNAKE name in a `match` arm compares against a
//! known module-level constant instead of silently binding every value, and
//! refuses an unknown capitalized name in both the interpreter and JIT.
//! Bug: seed_match_arm_named_constant_takes_every_value_2026-12-25

use std::collections::HashSet;
use std::fs;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};

fn with_loaded(
    files: &[(&str, &str)],
    entry: &str,
    answer: impl FnOnce(&simple_parser::ast::Module) -> Result<i64, String>,
) -> Result<i64, String> {
    let dir = tempfile::tempdir().expect("tempdir");
    let src = dir.path().join("src");
    fs::create_dir_all(&src).unwrap();
    for (name, body) in files {
        fs::write(src.join(name), body).unwrap();
    }
    let main = src.join("main.spl");
    fs::write(&main, entry).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main, &mut HashSet::new())
        .map_err(|e| e.to_string())?;
    interpreter::set_current_file(Some(main.clone()));
    let result = answer(&module);
    interpreter::set_current_file(None);
    result
}

fn jit(files: &[(&str, &str)], entry: &str) -> Result<i64, String> {
    with_loaded(files, entry, |module| {
        let hir_module = hir::lower(module).map_err(|e| e.to_string())?;
        let mir_module = mir::lower_to_mir(&hir_module).map_err(|e| e.to_string())?;
        let mut jit = JitCompiler::new_static().expect("JIT");
        jit.compile_module(&mir_module).map_err(|e| e.to_string())?;
        Ok(unsafe { jit.call_i64_void("main").expect("run") })
    })
}

fn interpreted(files: &[(&str, &str)], entry: &str) -> Result<i64, String> {
    with_loaded(files, entry, |module| {
        interpreter::evaluate_module(&module.items)
            .map(i64::from)
            .map_err(|e| e.to_string())
    })
}

#[test]
fn match_arm_named_u32_constants_compares_in_interpreter_and_jit() {
    let entry = r#"
val A: u32 = 2
val B: u32 = 3

struct Req:
    code: u32

fn classify_case(x: u32) -> i64:
    match x:
        case A: 1
        case B: 2
        case _: 3

fn classify_bare(x: u32) -> i64:
    match x:
        A: 4
        B: 5
        _: 6

fn classify_field(r: Req) -> i64:
    var out: i64 = 0
    match r.code:
        case A:
            out = 7
        case B:
            out = 8
        case _:
            out = 9
    out

fn main() -> i64:
    val c1 = classify_case(1u32) * 100 + classify_case(2u32) * 10 + classify_case(3u32)
    val c2 = classify_bare(1u32) * 100 + classify_bare(2u32) * 10 + classify_bare(3u32)
    val c3 = classify_field(Req(code: 1u32)) * 100 + classify_field(Req(code: 2u32)) * 10 + classify_field(Req(code: 3u32))
    c1 * 1000000 + c2 * 1000 + c3
"#;
    let expected = 312_645_978;
    assert_eq!(interpreted(&[], entry), Ok(expected));
    assert_eq!(jit(&[], entry), Ok(expected));
}

#[test]
fn match_arm_imported_text_or_and_tuple_constants_compare_in_both_engines() {
    let files = [(
        "ops.spl",
        "pub val NET_SEND: u32 = 2\npub val NET_RECV: u32 = 3\npub const TAG_OK: text = \"ok\"\n",
    )];
    let entry = r#"
use ops.{NET_SEND, NET_RECV, TAG_OK}

fn check_op(op: u32) -> i64:
    match op:
        case NET_SEND | NET_RECV: 1
        case _: 0

fn check_tag(s: text) -> i64:
    match s:
        case TAG_OK: 5
        case _: 9

fn check_pair(a: u32, b: u32) -> i64:
    match (a, b):
        case (NET_SEND, NET_RECV): 4
        case _: 8

fn main() -> i64:
    check_op(1u32) * 10000 + check_op(2u32) * 1000 + check_op(3u32) * 100 + check_tag("ok") * 10 + check_pair(2u32, 3u32)
"#;
    let expected = 1154;
    assert_eq!(interpreted(&files, entry), Ok(expected));
    assert_eq!(jit(&files, entry), Ok(expected));
}

#[test]
fn match_arm_unknown_or_mutable_capitalized_name_is_refused_in_both_engines() {
    let unknown_const = r#"
fn classify(x: u32) -> i64:
    match x:
        case NO_SUCH_CONST: 1
        case _: 2

fn main() -> i64:
    classify(1u32)
"#;
    for (engine, res) in [
        ("interpreter", interpreted(&[], unknown_const)),
        ("jit", jit(&[], unknown_const)),
    ] {
        let err = res.expect_err(engine);
        assert!(
            err.contains("NO_SUCH_CONST") && err.contains("irrefutable BINDING"),
            "{engine}: {err}"
        );
    }

    let mutable_global = r#"
var MUT_CODE: u32 = 2

fn classify(x: u32) -> i64:
    match x:
        case MUT_CODE: 1
        case _: 2

fn main() -> i64:
    classify(2u32)
"#;
    for (engine, res) in [
        ("interpreter", interpreted(&[], mutable_global)),
        ("jit", jit(&[], mutable_global)),
    ] {
        let err = res.expect_err(engine);
        assert!(
            err.contains("MUT_CODE") && err.contains("irrefutable BINDING"),
            "{engine}: {err}"
        );
    }
}

#[test]
fn match_arm_lowercase_name_remains_a_binding_even_with_same_named_module_val() {
    let entry = r#"
val other: i64 = 99

fn classify(x: i64) -> i64:
    match x:
        case 0: 100
        case other: other + 1

fn main() -> i64:
    classify(5)
"#;
    assert_eq!(interpreted(&[], entry), Ok(6));
    assert_eq!(jit(&[], entry), Ok(6));
}
