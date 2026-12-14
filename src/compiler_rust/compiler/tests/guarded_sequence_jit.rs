//! Regression for jit_narrowed_optional_reads_the_box_2026-12-12.
//! Call the Cranelift library directly so a lowering error cannot fall back.
use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn assert_jit(src: &str, expected: i64) {
    let ast = Parser::new(src).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    let value = unsafe { jit.call_i64_void("main").expect("execute main") };
    assert_eq!(value, expected);
}

#[test]
fn early_nil_return_narrows_bytes_for_length() {
    assert_jit(
        r#"
fn length(x: [u8]?) -> i64:
    if x == nil: return 0
    return x.len()
fn main() -> i64:
    val bytes: [u8] = [1, 2, 3]
    return length(Some(bytes)) + length(nil)
"#,
        3,
    );
}

#[test]
fn is_some_narrows_bytes_for_typed_argument() {
    assert_jit(
        r#"
fn take_bytes(payload: [u8]) -> i64:
    payload.len()
fn length(x: [u8]?) -> i64:
    if x.is_some():
        return take_bytes(x)
    return 0
fn main() -> i64:
    val bytes: [u8] = [1, 2, 3, 4]
    return length(Some(bytes))
"#,
        4,
    );
}

#[test]
fn guarded_text_equality_concatenation_and_option_use() {
    assert_jit(
        r#"
fn check(x: text?) -> i64:
    if x != nil:
        if x == "abc":
            if x + "!" == "abc!" and x.unwrap() == "abc": return 7
    return 0
fn main() -> i64:
    return check(Some("abc")) + check(nil)
"#,
        7,
    );
}

#[test]
fn guarded_array_index_reads_payload() {
    assert_jit(
        r#"
fn second(x: [i64]?) -> i64:
    if x != nil: return x[1]
    return 0
fn main() -> i64:
    return second(Some([2, 17, 5]))
"#,
        17,
    );
}

#[test]
fn bare_lifted_text_and_array_keep_their_lengths() {
    assert_jit(
        r#"
fn make_text() -> text?:
    return "abc"
fn make_list() -> [i64]?:
    return [1, 2]
fn main() -> i64:
    val x = make_text()
    val y = make_list()
    if x == nil: return 0
    if y == nil: return 0
    return x.len() * 10 + y.len()
"#,
        32,
    );
}

#[test]
fn optional_consumers_and_payload_reads_can_mix() {
    assert_jit(
        r#"
fn keep(x: text?) -> text?:
    x
fn check(x: text?) -> i64:
    if x == nil: return 0
    val y: text? = keep(x)
    if y == nil: return 0
    if "abc" != x: return 0
    if y.unwrap() != "abc": return 0
    return x.len() + y.len()
fn main() -> i64:
    return check(Some("abc")) + check(nil)
"#,
        6,
    );
}

#[test]
fn guard_proof_does_not_escape_or_survive_reassignment() {
    for body in [
        "if x != nil: pass\n    return x == \"abc\"",
        "if x == nil: return false\n    x = nil\n    return x == \"abc\"",
    ] {
        let src = format!("fn check(a: text?) -> bool:\n    var x: text? = a\n    {body}\n");
        let ast = Parser::new(&src).parse().expect("parse");
        let err = hir::lower(&ast)
            .err()
            .expect("optional comparison requires a live guard");
        assert!(err.to_string().contains("E1003"), "{err}");
    }
}

#[test]
fn guarded_slice_and_named_argument_respect_declared_slots() {
    assert_jit(
        r#"
fn count(extra: i64, data: [i64]) -> i64:
    return extra + data.len()
fn check(xs: [i64]?) -> i64:
    if xs == nil: return 0
    val tail = xs[1:3]
    return count(data: xs, extra: tail.len())
fn main() -> i64:
    return check(Some([1, 2, 3, 4]))
"#,
        6,
    );
}
