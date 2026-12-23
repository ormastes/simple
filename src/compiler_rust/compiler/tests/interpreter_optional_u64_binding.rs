//! Regression test for `seed_interp_optional_u64_binding_prints_signed_2026-12-23`.
//!
//! Optional unsigned and signed scalar annotations (`u64?`, `u8?`, `i8?`, ...)
//! must coerce bare literals and `Some(x)` payloads to the declared width while
//! preserving `nil` and `None`.

use simple_compiler::interpreter;
use simple_parser::Parser;

fn run_bits(source: &str) -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new(source).parse().expect("source must parse");
    interpreter::evaluate_module(&module.items).expect("source must run") as i64
}

#[test]
fn optional_u64_bindings_preserve_unsigned_max() {
    let bits = run_bits(
        r#"
val U: u64? = 18446744073709551615
val U_SOME: u64? = Some(18446744073709551615)
val U_NIL: u64? = nil
val U_NONE: u64? = None

class Box64:
    x: u64?

fn show_opt(x: u64?) -> text:
    "{x ?? 0u64}"

fn max_opt() -> u64?:
    18446744073709551615

fn main() -> i64:
    var bits = 0
    val local_u: u64? = 18446744073709551615
    var mut_u: u64? = 18446744073709551615
    val b = Box64(x: 18446744073709551615)
    if "{U ?? 0u64}" == "18446744073709551615": bits = bits + 1
    if "{U.unwrap()}" == "18446744073709551615": bits = bits + 2
    if "{U_SOME.unwrap()}" == "18446744073709551615": bits = bits + 4
    if (U_NIL ?? 42u64) == 42u64: bits = bits + 8
    if (U_NONE ?? 42u64) == 42u64: bits = bits + 16
    if "{local_u.unwrap()}" == "18446744073709551615": bits = bits + 32
    if "{mut_u.unwrap()}" == "18446744073709551615": bits = bits + 64
    if show_opt(18446744073709551615) == "18446744073709551615": bits = bits + 128
    if show_opt(nil) == "0": bits = bits + 256
    if "{max_opt().unwrap()}" == "18446744073709551615": bits = bits + 512
    if "{b.x.unwrap()}" == "18446744073709551615": bits = bits + 1024
    bits

main = main()
"#,
    );
    assert_eq!(bits, (1 << 11) - 1);
}

#[test]
fn optional_narrow_unsigned_and_signed_bindings_coerce_width() {
    let bits = run_bits(
        r#"
fn main() -> i64:
    var bits = 0
    val n256 = 256
    val n257 = 257
    val n128 = 128
    val n129 = 129
    val bu: u8? = n256
    val bu2: u8? = 255
    val bu_some: u8? = Some(n257)
    val si: i8? = n128
    val si_some: i8? = Some(n129)
    val si_nil: i8? = nil
    if (bu ?? 9u8) == 0u8: bits = bits + 1
    if (bu2 ?? 0u8) == 255u8: bits = bits + 2
    if (bu_some ?? 0u8) == 1u8: bits = bits + 4
    if (si ?? 0i8) == -128i8: bits = bits + 8
    if (si_some ?? 0i8) == -127i8: bits = bits + 16
    if (si_nil ?? 7i8) == 7i8: bits = bits + 32
    bits

main = main()
"#,
    );
    assert_eq!(bits, (1 << 6) - 1);
}
