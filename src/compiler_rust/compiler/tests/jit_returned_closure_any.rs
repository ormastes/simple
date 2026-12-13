//! Direct JIT probes. Interpreter fallback would hide a rejected closure ABI.
use simple_compiler::{codegen::JitCompiler, hir, mir};
use simple_parser::Parser;

fn compile(source: &str) -> Result<JitCompiler, String> {
    let ast = Parser::new(source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("JIT");
    jit.compile_module(&mir).map_err(|e| e.to_string())?;
    Ok(jit)
}

#[test]
fn captured_handle_crosses_any_return_to_typed_call() {
    let source = r#"
fn make_adder(n: i64) -> any:
    \x: x + n

fn main() -> i64:
    val f: (i64) -> i64 = make_adder(1)
    return f(41)
"#;
    let jit = compile(source).expect("direct closure return should compile");
    assert_eq!(unsafe { jit.call_i64_void("main").expect("main") }, 42);
}

#[test]
fn bare_extern_pointer_is_still_refused() {
    let source = include_str!("../../../../test/fixtures/repro/compiler/jit_closure/f10_extern_fn_as_value.spl");
    let reason = compile(source).err().expect("bare extern pointer must be rejected");
    assert!(
        reason.contains("loads a named function as a callable value"),
        "{reason}"
    );
}

#[test]
fn erased_call_signature_is_still_refused() {
    let source = r#"
fn make_adder(n: i64) -> any:
    \x: x + n

fn main():
    val f = make_adder(1)
    print(f(41))
"#;
    let reason = compile(source).err().expect("missing result encoding");
    assert!(reason.contains("the call boundary types"), "{reason}");
}

#[test]
fn explicit_return_preserves_a_non_capturing_handle() {
    let source = r#"
fn mk() -> any:
    return \x: x + 100

fn main() -> i64:
    val f: (i64) -> i64 = mk()
    return f(23)
"#;
    let jit = compile(source).expect("explicit closure return");
    assert_eq!(unsafe { jit.call_i64_void("main").expect("main") }, 123);
}
