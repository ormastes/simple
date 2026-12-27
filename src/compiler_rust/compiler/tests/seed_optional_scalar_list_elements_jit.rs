//! Bug `seed_jit_optional_scalar_list_elements_misread_2026-12-23`:
//!
//! 1. `xs[1] = 3` on a `[i64?]` (or any `[T?]` / `Dict<K, T?>`) must box the
//!    raw scalar `3` into a tagged `RuntimeValue`; storing raw `3` collided
//!    with `RuntimeValue::NIL` (`0b011 == 3`), so `xs[1]` read back as `None`.
//! 2. `[u8?]` and `[u64?]` literals (`[5u8, None, 3u8]`, `[5u64, None, 3u64]`,
//!    annotated or inferred, and all-present `[5u8, 3u8]` typed as `[u8?]`)
//!    must keep their optional element type instead of collapsing to packed
//!    `[u8]` / `[u64]`, where `None` (`3`) was stored and read back as `3`.
use simple_compiler::codegen::JitCompiler;
use simple_compiler::interpreter;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
fn check_i64_index_assign_three() -> i64:
    var a: [i64?] = [5, None, 7]
    a[1] = 3
    if (a[0] ?? 99) != 5:
        return 1
    if (a[1] ?? 99) != 3:
        return 2
    if (a[2] ?? 99) != 7:
        return 3
    if not a[1].is_some():
        return 4
    a[1] = None
    if a[1].is_some():
        return 5
    if (a[1] ?? 99) != 99:
        return 6
    0

fn check_u8_optional_list() -> i64:
    var c: [u8?] = [5u8, None, 3u8]
    if (c[0] ?? 99u8) != 5u8:
        return 1
    if (c[1] ?? 99u8) != 99u8:
        return 2
    if (c[2] ?? 99u8) != 3u8:
        return 3
    if c[1].is_some():
        return 4
    c[1] = 3u8
    if (c[1] ?? 99u8) != 3u8:
        return 5
    if not c[1].is_some():
        return 6
    c[0] = None
    if (c[0] ?? 99u8) != 99u8:
        return 7
    0

fn check_u64_optional_list() -> i64:
    var d: [u64?] = [5u64, None, 3u64]
    if (d[0] ?? 99u64) != 5u64:
        return 1
    if (d[1] ?? 99u64) != 99u64:
        return 2
    if (d[2] ?? 99u64) != 3u64:
        return 3
    if d[1].is_some():
        return 4
    d[1] = 3u64
    if (d[1] ?? 99u64) != 3u64:
        return 5
    if not d[1].is_some():
        return 6
    d[0] = None
    if (d[0] ?? 99u64) != 99u64:
        return 7
    0

fn check_u8_u64_all_present_then_none() -> i64:
    var c: [u8?] = [5u8, 3u8]
    c[1] = None
    if (c[0] ?? 99u8) != 5u8 or (c[1] ?? 99u8) != 99u8:
        return 1
    var d: [u64?] = [5u64, 3u64]
    d[1] = None
    if (d[0] ?? 99u64) != 5u64 or (d[1] ?? 99u64) != 99u64:
        return 2
    0

fn check_unannotated_optional_u8_u64() -> i64:
    val c = [5u8, None, 3u8]
    if (c[0] ?? 99u8) != 5u8 or (c[1] ?? 99u8) != 99u8 or (c[2] ?? 99u8) != 3u8:
        return 1
    val d = [5u64, None, 3u64]
    if (d[0] ?? 99u64) != 5u64 or (d[1] ?? 99u64) != 99u64 or (d[2] ?? 99u64) != 3u64:
        return 2
    val lead_none = [None, 3u8]
    if (lead_none[0] ?? 99u8) != 99u8 or (lead_none[1] ?? 99u8) != 3u8:
        return 3
    0

fn check_bool_and_dict_optional() -> i64:
    var bs: [bool?] = [false, None]
    bs[1] = true
    if (bs[0] ?? true) != false:
        return 1
    if (bs[1] ?? false) != true:
        return 2
    var m: Dict<text, i64?> = {"k": None}
    m["k"] = 3
    if (m["k"] ?? 99) != 3:
        return 3
    0

fn main() -> i64:
    val r1 = check_i64_index_assign_three()
    if r1 != 0:
        return 100 + r1
    val r2 = check_u8_optional_list()
    if r2 != 0:
        return 200 + r2
    val r3 = check_u64_optional_list()
    if r3 != 0:
        return 300 + r3
    val r4 = check_u8_u64_all_present_then_none()
    if r4 != 0:
        return 400 + r4
    val r5 = check_unannotated_optional_u8_u64()
    if r5 != 0:
        return 500 + r5
    val r6 = check_bool_and_dict_optional()
    if r6 != 0:
        return 600 + r6
    0
"#;

#[test]
fn optional_scalar_list_elements_jit_and_interpreter_parity() {
    let ast = Parser::new(SOURCE).parse().expect("fixture grammar");
    let hir = hir::lower(&ast).expect("fixture HIR");
    let mir = mir::lower_to_mir(&hir).expect("fixture MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir).expect("fixture compiles");

    for name in [
        "check_i64_index_assign_three",
        "check_u8_optional_list",
        "check_u64_optional_list",
        "check_u8_u64_all_present_then_none",
        "check_unannotated_optional_u8_u64",
        "check_bool_and_dict_optional",
        "main",
    ] {
        // SAFETY: every fixture function takes no arguments and returns i64.
        let got = unsafe { jit.call_i64_void(name) }.expect(name);
        assert_eq!(got, 0, "JIT {name} returned {got}");
    }

    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let interp_src = format!("{SOURCE}\nmain = main()\n");
    let interp_ast = Parser::new(&interp_src).parse().expect("interp grammar");
    let interp_got = interpreter::evaluate_module(&interp_ast.items).expect("interp runs") as i64;
    assert_eq!(interp_got, 0, "interpreter main returned {interp_got}");
}
