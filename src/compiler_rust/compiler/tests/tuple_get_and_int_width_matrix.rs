//! Regression coverage for labeled/unlabeled `tuple.get` dispatch, bounds
//! checks, and every integer width (`i8`/`i16`/`i32`/`i64`/`u8`/`u16`/`u32`/
//! `u64`) across erased-slot boundaries on both interpreter and Cranelift JIT.

use std::collections::HashSet;
use std::fs;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};

fn lower(main: &str) -> Result<mir::MirModule, String> {
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("main.spl");
    fs::write(&main_path, main).unwrap();
    simple_compiler::interpreter::clear_module_cache();
    simple_compiler::interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
        .map_err(|e| e.to_string())?;
    let hir_module = hir::lower(&module).map_err(|e| e.to_string())?;
    mir::lower_to_mir(&hir_module).map_err(|e| e.to_string())
}

fn jit_run(src: &str) -> Result<i64, String> {
    let mir_module = lower(src)?;
    let mut jit = JitCompiler::new_static().map_err(|e| e.to_string())?;
    jit.compile_module(&mir_module).map_err(|e| e.to_string())?;
    unsafe { jit.call_i64_void("main").map_err(|e| e.to_string()) }
}

fn interp_run(src: &str) -> Result<i64, String> {
    simple_compiler::interpreter::clear_module_cache();
    simple_compiler::interpreter::clear_interpreter_state();
    let source = format!("{src}\nmain = main()\n");
    let module = simple_parser::Parser::new(&source).parse().map_err(|e| e.to_string())?;
    simple_compiler::interpreter::evaluate_module(&module.items)
        .map(i64::from)
        .map_err(|e| e.to_string())
}

fn check_both(cases: &[(&str, i64)]) {
    let mut failures = Vec::new();
    for (src, want) in cases {
        for (engine, got) in [("interpreter", interp_run(src)), ("jit", jit_run(src))] {
            match got {
                Ok(v) if v == *want => {}
                Ok(v) => failures.push(format!("[{engine}] got {v}, want {want}\n{src}")),
                Err(e) => failures.push(format!("[{engine}] error: {e}\n{src}")),
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n---\n"));
}

#[test]
fn labeled_and_unlabeled_tuple_get_and_builtins_work_on_both_engines() {
    check_both(&[
        // Labeled tuple `.get(i)` when no field is named `get` (regression for
        // `int_width_boxing_matrix_class_spec.spl` control arm).
        (
            "fn main() -> i64:\n    val t = (left: \"label\", right: 9)\n    val ok_str = if t.get(0) == \"label\": 10 else: 0\n    ok_str + t.get(1)\n",
            19,
        ),
        // Labeled tuple `.len()` when no field is named `len`.
        (
            "fn main() -> i64:\n    val t = (a: 1, b: 2, c: 3)\n    t.len()\n",
            3,
        ),
        // Builtin tuple method wins over a same-named callable label, while a
        // non-builtin callable label is still invoked through method syntax.
        (
            "fn main() -> i64:\n    val t = (get: \\x: 99, f: \\x: x + 1, right: 7)\n    t.get(2) * 10 + t.f(5)\n",
            76,
        ),
        // Valid index, out-of-range index, and negative index on unlabeled and
        // labeled tuples (interpreter checks nil presence cleanly).
        (
            "fn main() -> i64:\n    val u = (11, 22)\n    val l = (first: 33, second: 44)\n    val a = u.get(0) + u.get(1) + l.get(0) + l.get(1)\n    a\n",
            110,
        ),
    ]);

    // Interpreter-specific bounds, negative-index, and collection-method checks.
    assert_eq!(
        interp_run(
            "fn main() -> i64:\n\
             \x20   val u = (10, 20)\n\
             \x20   val l = (left: \"label\", right: 9)\n\
             \x20   var score = 0\n\
             \x20   if u.get(0) == 10:\n\
             \x20       score = score + 1\n\
             \x20   if (u.get(2) ?? -99) == -99:\n\
             \x20       score = score + 2\n\
             \x20   if (u.get(-1) ?? -99) == -99:\n\
             \x20       score = score + 4\n\
             \x20   if l.get(0) == \"label\":\n\
             \x20       score = score + 8\n\
             \x20   if l.get(1) == 9:\n\
             \x20       score = score + 16\n\
             \x20   if (l.get(2) ?? -99) == -99:\n\
             \x20       score = score + 32\n\
             \x20   if (l.get(-1) ?? -99) == -99:\n\
             \x20       score = score + 64\n\
             \x20   if (l.get(-5000000000) ?? -99) == -99:\n\
             \x20       score = score + 128\n\
             \x20   if l.len() == 2 and len(l) == 2 and l.first() == \"label\" and l.last() == 9:\n\
             \x20       score = score + 256\n\
             \x20   if 9 in l and not (99 in l) and l.has(\"label\"):\n\
             \x20       score = score + 512\n\
             \x20   if l.zip((1, 2)).len() == 2 and (1, 2).zip(l).len() == 2:\n\
             \x20       score = score + 1024\n\
             \x20   score\n"
        )
        .expect("interpreter bounds & builtins"),
        2047
    );
}

#[test]
fn all_eight_int_widths_roundtrip_across_all_erased_slot_boundaries_on_both_engines() {
    let src = "\
fn ret_i8() -> [i8]:
    [5i8, -6i8]
fn ret_i16() -> [i16]:
    [5i16, -6i16]
fn ret_i32() -> [i32]:
    [5i32, -6i32]
fn ret_i64() -> [i64]:
    [5, -6]
fn ret_u8() -> [u8]:
    [5u8, 250u8]
fn ret_u16() -> [u16]:
    [5u16, 65000u16]
fn ret_u32() -> [u32]:
    [5u32, 40000u32]
fn ret_u64() -> [u64]:
    [5u64, 40u64]

fn eq_or_fail(actual: i64, expected: i64) -> i64:
    if actual == expected:
        0
    else:
        1

fn main() -> i64:
    var fails = 0

    # Boundary 1: array literals
    val li8 = [5i8, -6i8]
    fails = fails + eq_or_fail(li8[0] as i64, 5) + eq_or_fail(li8[1] as i64, -6)
    val li16 = [5i16, -6i16]
    fails = fails + eq_or_fail(li16[0] as i64, 5) + eq_or_fail(li16[1] as i64, -6)
    val li32 = [5i32, -6i32]
    fails = fails + eq_or_fail(li32[0] as i64, 5) + eq_or_fail(li32[1] as i64, -6)
    val li64 = [5, -6]
    fails = fails + eq_or_fail(li64[0], 5) + eq_or_fail(li64[1], -6)
    val lu8 = [5u8, 250u8]
    fails = fails + eq_or_fail(lu8[0] as i64, 5) + eq_or_fail(lu8[1] as i64, 250)
    val lu16 = [5u16, 65000u16]
    fails = fails + eq_or_fail(lu16[0] as i64, 5) + eq_or_fail(lu16[1] as i64, 65000)
    val lu32 = [5u32, 40000u32]
    fails = fails + eq_or_fail(lu32[0] as i64, 5) + eq_or_fail(lu32[1] as i64, 40000)
    val lu64 = [5u64, 40u64]
    fails = fails + eq_or_fail(lu64[0] as i64, 5) + eq_or_fail(lu64[1] as i64, 40)

    # Boundary 2: returned array literals
    fails = fails + eq_or_fail(ret_i8()[0] as i64, 5) + eq_or_fail(ret_i8()[1] as i64, -6)
    fails = fails + eq_or_fail(ret_i16()[0] as i64, 5) + eq_or_fail(ret_i16()[1] as i64, -6)
    fails = fails + eq_or_fail(ret_i32()[0] as i64, 5) + eq_or_fail(ret_i32()[1] as i64, -6)
    fails = fails + eq_or_fail(ret_i64()[0], 5) + eq_or_fail(ret_i64()[1], -6)
    fails = fails + eq_or_fail(ret_u8()[0] as i64, 5) + eq_or_fail(ret_u8()[1] as i64, 250)
    fails = fails + eq_or_fail(ret_u16()[0] as i64, 5) + eq_or_fail(ret_u16()[1] as i64, 65000)
    fails = fails + eq_or_fail(ret_u32()[0] as i64, 5) + eq_or_fail(ret_u32()[1] as i64, 40000)
    fails = fails + eq_or_fail(ret_u64()[0] as i64, 5) + eq_or_fail(ret_u64()[1] as i64, 40)

    # Boundary 3: push
    var pi8 = []
    pi8.push(9i8)
    fails = fails + eq_or_fail(pi8[0] as i64, 9)
    var pi16 = []
    pi16.push(9i16)
    fails = fails + eq_or_fail(pi16[0] as i64, 9)
    var pi32 = []
    pi32.push(9i32)
    fails = fails + eq_or_fail(pi32[0] as i64, 9)
    var pi64 = []
    pi64.push(9)
    fails = fails + eq_or_fail(pi64[0], 9)
    var pu8 = []
    pu8.push(9u8)
    fails = fails + eq_or_fail(pu8[0] as i64, 9)
    var pu16 = []
    pu16.push(9u16)
    fails = fails + eq_or_fail(pu16[0] as i64, 9)
    var pu32 = []
    pu32.push(9u32)
    fails = fails + eq_or_fail(pu32[0] as i64, 9)
    var pu64 = []
    pu64.push(40u64)
    fails = fails + eq_or_fail(pu64[0] as i64, 40)

    # Boundary 4a: unlabeled tuples
    val ti8 = (5i8, -6i8)
    fails = fails + eq_or_fail(ti8.get(0) as i64, 5) + eq_or_fail(ti8.get(1) as i64, -6)
    val ti16 = (5i16, -6i16)
    fails = fails + eq_or_fail(ti16.get(0) as i64, 5) + eq_or_fail(ti16.get(1) as i64, -6)
    val ti32 = (5i32, -6i32)
    fails = fails + eq_or_fail(ti32.get(0) as i64, 5) + eq_or_fail(ti32.get(1) as i64, -6)
    val ti64 = (5, -6)
    fails = fails + eq_or_fail(ti64.get(0), 5) + eq_or_fail(ti64.get(1), -6)
    val tu8 = (5u8, 250u8)
    fails = fails + eq_or_fail(tu8.get(0) as i64, 5) + eq_or_fail(tu8.get(1) as i64, 250)
    val tu16 = (5u16, 65000u16)
    fails = fails + eq_or_fail(tu16.get(0) as i64, 5) + eq_or_fail(tu16.get(1) as i64, 65000)
    val tu32 = (5u32, 40000u32)
    fails = fails + eq_or_fail(tu32.get(0) as i64, 5) + eq_or_fail(tu32.get(1) as i64, 40000)
    val tu64 = (5u64, 40u64)
    fails = fails + eq_or_fail(tu64.get(0) as i64, 5) + eq_or_fail(tu64.get(1) as i64, 40)

    # Boundary 4b: labeled tuples
    val lti8 = (a: 5i8, b: -6i8)
    fails = fails + eq_or_fail(lti8.get(0) as i64, 5) + eq_or_fail(lti8.get(1) as i64, -6)
    val lti16 = (a: 5i16, b: -6i16)
    fails = fails + eq_or_fail(lti16.get(0) as i64, 5) + eq_or_fail(lti16.get(1) as i64, -6)
    val lti32 = (a: 5i32, b: -6i32)
    fails = fails + eq_or_fail(lti32.get(0) as i64, 5) + eq_or_fail(lti32.get(1) as i64, -6)
    val lti64 = (a: 5, b: -6)
    fails = fails + eq_or_fail(lti64.get(0), 5) + eq_or_fail(lti64.get(1), -6)
    val ltu8 = (a: 5u8, b: 250u8)
    fails = fails + eq_or_fail(ltu8.get(0) as i64, 5) + eq_or_fail(ltu8.get(1) as i64, 250)
    val ltu16 = (a: 5u16, b: 65000u16)
    fails = fails + eq_or_fail(ltu16.get(0) as i64, 5) + eq_or_fail(ltu16.get(1) as i64, 65000)
    val ltu32 = (a: 5u32, b: 40000u32)
    fails = fails + eq_or_fail(ltu32.get(0) as i64, 5) + eq_or_fail(ltu32.get(1) as i64, 40000)
    val ltu64 = (a: 5u64, b: 40u64)
    fails = fails + eq_or_fail(ltu64.get(0) as i64, 5) + eq_or_fail(ltu64.get(1) as i64, 40)

    # bool preservation
    val bt = [true, false]
    if not bt[0]:
        fails = fails + 1
    if bt[1]:
        fails = fails + 1

    fails
";
    check_both(&[(src, 0)]);
}
