//! Regression test for `seed_interp_large_u64_assignment_and_list_signed_2026-12-24`.
//!
//! Assignments to `u64` / `u64?` variables (local and module-global), typed
//! array literals `[u64]` / `[u64?]` / `[u64; N]`, and index stores into typed
//! `[u64]` arrays must coerce unsuffixed literals above `i64::MAX` to unsigned
//! `Value::UInt` instead of printing `-1`.

use simple_compiler::interpreter;
use simple_parser::Parser;

fn run_bits(source: &str) -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new(source).parse().expect("source must parse");
    interpreter::evaluate_module(&module.items).expect("source must run") as i64
}

#[test]
fn large_u64_assignments_and_array_literals_stay_unsigned() {
    let bits = run_bits(
        r#"
var G_OPT: u64? = 1
var G_PLAIN: u64 = 1

fn main() -> i64:
    var bits = 0
    # Exact bug reproducer shape:
    var v: u64? = 1
    v = 18446744073709551615
    val l: [u64] = [18446744073709551615]
    if "{v ?? 0u64}" == "18446744073709551615": bits = bits + 1
    if "{l[0]}" == "18446744073709551615": bits = bits + 2

    # Transition nil -> large u64 -> nil -> Some(large u64):
    var vn: u64? = nil
    vn = 18446744073709551615
    if "{vn.unwrap()}" == "18446744073709551615": bits = bits + 4
    vn = nil
    if (vn ?? 99u64) == 99u64: bits = bits + 8
    vn = Some(18446744073709551615)
    if "{vn.unwrap()}" == "18446744073709551615": bits = bits + 16

    # Plain u64 reassignment and module-global reassignments:
    var u: u64 = 1
    u = 18446744073709551615
    G_OPT = 18446744073709551615
    G_PLAIN = 18446744073709551615
    if "{u}" == "18446744073709551615": bits = bits + 32
    if "{G_OPT.unwrap()}" == "18446744073709551615": bits = bits + 64
    if "{G_PLAIN}" == "18446744073709551615": bits = bits + 128

    # Typed array index store:
    var a: [u64] = [0]
    a[0] = 18446744073709551615
    if "{a[0]}" == "18446744073709551615": bits = bits + 256

    # Optional element array literal and fixed-size array literal:
    val lo: [u64?] = [18446744073709551615, nil, Some(18446744073709551615)]
    if "{lo[0].unwrap()}" == "18446744073709551615": bits = bits + 512
    if (lo[1] ?? 7u64) == 7u64: bits = bits + 1024
    if "{lo[2].unwrap()}" == "18446744073709551615": bits = bits + 2048

    val lf: [u64; 1] = [18446744073709551615]
    if "{lf[0]}" == "18446744073709551615": bits = bits + 4096

    # Byte array packing remains unaffected:
    val bytes: [u8] = [1, 255]
    if bytes.len() == 2 and bytes[0] == 1 and bytes[1] == 255: bits = bits + 8192

    bits

main = main()
"#,
    );
    assert_eq!(bits, (1 << 14) - 1);
}

#[test]
fn function_typed_slot_reassignment_retains_e1003_and_param_stores_coerce() {
    let bits = run_bits(
        r#"
fn write_param(a: [u64]) -> text:
    a[0] = 18446744073709551615
    "{a[0]}"

fn main() -> i64:
    var arr: [u64] = [0]
    if write_param(arr) == "18446744073709551615": 1 else: 0

main = main()
"#,
    );
    assert_eq!(bits, 1);

    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let bad = Parser::new(
        r#"
fn main() -> i64:
    var cb: fn(i64) -> u8 = \x: 0
    cb = \x: 256
    0

main = main()
"#,
    )
    .parse()
    .expect("bad source must parse");
    let err = interpreter::evaluate_module(&bad.items).expect_err("out-of-range u8 lambda reassignment must fail");
    assert!(
        err.to_string().contains("E1003") && err.to_string().contains("256"),
        "unexpected error: {err}"
    );
}
