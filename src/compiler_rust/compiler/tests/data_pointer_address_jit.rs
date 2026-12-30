//! `.ptr()` hands out a machine address. Cast to an integer it must stay that
//! address: untyped, the cast unboxed it like a tagged number and gave an eighth.
use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
extern fn rt_array_data_ptr(a: [u8]) -> i64
extern fn rt_array_data_ptr_text(a: [i64]) -> i64
extern fn rt_string_data(s: text) -> i64

fn array_i64() -> bool:
    val b: [u8] = [65u8, 66u8, 67u8, 68u8]
    b.ptr() as i64 == rt_array_data_ptr(b)
fn array_u64() -> bool:
    val b: [u8] = [65u8, 66u8, 67u8, 68u8]
    b.ptr() as u64 == rt_array_data_ptr(b) as u64
fn array_local() -> bool:
    val b: [u8] = [65u8, 66u8, 67u8, 68u8]
    val p = b.ptr()
    p as i64 == rt_array_data_ptr(b)
fn array_of_words() -> bool:
    val b: [i64] = [65, 66]
    b.ptr() as i64 == rt_array_data_ptr_text(b)
fn data_ptr_name() -> bool:
    val b: [u8] = [65u8, 66u8]
    b.data_ptr() as u64 == rt_array_data_ptr(b) as u64
fn of_parameter(xs: [u8]) -> bool:
    xs.ptr() as u64 == rt_array_data_ptr(xs) as u64
fn array_parameter() -> bool:
    of_parameter([65u8, 66u8])
class Port:
    buffer: [u8]
fn array_field() -> bool:
    val port = Port(buffer: [65u8, 66u8])
    port.buffer.ptr() as u64 == rt_array_data_ptr(port.buffer) as u64
fn array_pushed() -> bool:
    var time: [u8] = []
    for _ in 0..16:
        time.push(0u8)
    time.ptr() as u64 == rt_array_data_ptr(time) as u64
fn string_i64() -> bool:
    val s: text = "abc"
    s.ptr() as i64 == rt_string_data(s)
"#;

#[test]
fn a_data_pointer_cast_to_an_integer_is_the_address() {
    let ast = Parser::new(SOURCE).parse().expect("fixture grammar");
    let hir = hir::lower(&ast).expect("fixture HIR");
    let mir = mir::lower_to_mir(&hir).expect("fixture MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir).expect("fixture compiles");
    let wrong: Vec<&str> = [
        "array_i64",
        "array_u64",
        "array_local",
        "array_of_words",
        "data_ptr_name",
        "array_parameter",
        "array_field",
        "array_pushed",
        "string_i64",
    ]
    .into_iter()
    // SAFETY: every fixture function takes nothing and returns a bool.
    .filter(|name| unsafe { jit.call_i64_void(name) }.expect(name) & 1 != 1)
    .collect();
    assert!(wrong.is_empty(), "{wrong:?}");
}
