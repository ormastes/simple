//! `.unwrap()` on an optional array accessor (`pop`/`first`/`last`/`remove`)
//! must lower to the CHECKED unwrap typed as the element, not to dynamic
//! dispatch typed ANY. Pairs with the pure-Simple MIR spec
//! `test/01_unit/compiler/mir/pop_unwrap_checked_lowering_spec.spl`.
//! Regression: doc/08_tracking/bug/stage2_unwrap_on_array_pop_yields_nil_2026-09-13.md
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn lower(source: &str) -> mir::MirModule {
    let ast = Parser::new(source).parse().expect("fixture grammar");
    let hir = hir::lower(&ast).expect("fixture HIR");
    mir::lower_to_mir(&hir).expect("fixture MIR")
}

fn call_count(function: &mir::MirFunction, callee: &str) -> usize {
    function
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|instruction| {
            matches!(instruction, mir::MirInst::Call { target, .. } if target.name() == callee)
        })
        .count()
}

#[test]
fn accessor_unwrap_lowers_to_checked_unwrap_in_mir() {
    let source = r#"
fn pop_scalar() -> i64:
    var xs = [1, 2]
    xs.pop().unwrap()
fn first_scalar() -> i64:
    val xs = [1, 2]
    xs.first().unwrap()
fn last_scalar() -> i64:
    val xs = [1, 2]
    xs.last().unwrap()
fn remove_scalar() -> i64:
    var xs = [1, 2]
    xs.remove(0).unwrap()
fn pop_tuple() -> i64:
    var xs = [(1, true), (2, false)]
    val (n, f) = xs.pop().unwrap()
    n
"#;
    let module = lower(source);
    for name in ["pop_scalar", "first_scalar", "last_scalar", "remove_scalar", "pop_tuple"] {
        let function = module.functions.iter().find(|f| f.name == name).unwrap();
        let debug = format!("{function:?}");
        assert_eq!(
            call_count(function, "rt_unwrap_or_trap"),
            1,
            "{name}: the checked unwrap helper must be called exactly once:\n{debug}"
        );
        assert!(
            !debug.contains("\"unwrap\""),
            "{name}: `.unwrap()` must not remain a dynamic method dispatch:\n{debug}"
        );
    }
}

#[test]
fn accessor_unwrap_and_coalesce_evaluate_the_accessor_once() {
    let source = r#"
fn make() -> [i64]:
    [1, 2]
fn via_unwrap() -> i64:
    make().pop().unwrap()
fn via_coalesce() -> i64:
    make().pop() ?? -1
"#;
    let module = lower(source);
    for name in ["via_unwrap", "via_coalesce"] {
        let function = module.functions.iter().find(|f| f.name == name).unwrap();
        assert_eq!(call_count(function, "make"), 1, "{name}: receiver producer called once");
    }
}

#[test]
fn pop_unwrap_fixture_executes_in_jit() {
    use simple_compiler::codegen::JitCompiler;

    let source = include_str!("../../../../test/fixtures/compiler/pop_unwrap_checked.spl");
    let module = lower(source);
    let mut jit = JitCompiler::new_static().expect("bootstrap Cranelift JIT");
    jit.compile_module(&module).expect("fixture code generation");
    let result = unsafe { jit.call_i64_void("main").expect("fixture execution") };
    assert_eq!(result, 0, "pop/unwrap/coalesce fixture failed at case {result}");
}

/// seed_unwrap_on_enum_list_element_returns_payload_2026-12-25
#[test]
fn enum_list_unwrap_and_expect_keep_the_element_in_jit() {
    use simple_compiler::codegen::JitCompiler;

    let source = include_str!("../../../../test/fixtures/compiler/enum_list_unwrap.spl");
    let module = lower(source);
    let mut jit = JitCompiler::new_static().expect("bootstrap Cranelift JIT");
    jit.compile_module(&module).expect("fixture code generation");
    let result = unsafe { jit.call_i64_void("main").expect("fixture execution") };
    assert_eq!(result, 0, "enum list fixture failed at case {result}");
}

/// A user enum element is its own unwrapped value: its payload must not be read.
/// Regression: doc/08_tracking/bug/seed_unwrap_of_array_accessor_reads_user_enum_payload_2026-12-25.md
#[test]
fn accessor_unwrap_keeps_a_user_enum_element() {
    let source = r#"
struct Leaf:
    id: i64
enum Node:
    Expr(node: Leaf)
    Stmt(node: Leaf)
fn pop_enum(input: [Node]) -> Node:
    var xs = input
    xs.pop().unwrap()
fn first_enum(xs: [Node]) -> Node:
    xs.first().unwrap()
fn last_enum(xs: [Node]) -> Node:
    xs.last().unwrap()
fn remove_enum(input: [Node]) -> Node:
    var xs = input
    xs.remove(0).unwrap()
"#;
    let module = lower(source);
    for name in ["pop_enum", "first_enum", "last_enum", "remove_enum"] {
        let function = module.functions.iter().find(|f| f.name == name).unwrap();
        assert_eq!(call_count(function, "rt_unwrap_or_trap"), 1, "{name}: {function:?}");
        assert_eq!(call_count(function, "rt_enum_payload"), 0, "{name}: {function:?}");
    }
}

/// `.expect(msg)` on array accessors keeps static struct types even when field
/// names collide across structs, and user enums declaring `Ok`/`Err` are not
/// misclassified as builtin `Result`.
/// Regression: doc/08_tracking/bug/seed_unwrap_of_array_accessor_reads_user_enum_payload_2026-12-25.md
#[test]
fn accessor_expect_preserves_struct_field_and_user_reply_enum() {
    use simple_compiler::codegen::JitCompiler;

    let source = r#"
struct Decoy:
    pad: text
    n: text

struct Part:
    n: i64

enum Reply:
    Ok(code: i64)
    Err(code: i64)

fn reply_code(r: Reply) -> i64:
    match r:
        case Reply.Ok(c): 40 + c
        case Reply.Err(c): 50 + c
        case _: -1

fn maybe_part(k: i64) -> Part?:
    if k == 0: return None
    Part(n: k)

fn maybe_reply(k: i64) -> Reply?:
    if k == 0: return None
    Reply.Err(k)

fn main() -> i64:
    val d = Decoy(pad: "a", n: "b")
    if d.n != "b": return 1
    var parts = [Part(n: 10), Part(n: 20)]
    if parts.first().expect("none").n != 10: return 2
    if parts.last().expect("none").n != 20: return 3
    if parts.pop().expect("none").n != 20: return 4
    if parts.remove(0).expect("none").n != 10: return 5
    if maybe_part(7).expect("none").n != 7: return 6

    var replies = [Reply.Err(5), Reply.Ok(4)]
    if reply_code(replies.last().expect("none")) != 44: return 7
    val popped = replies.pop().expect("none")
    if reply_code(popped) != 44: return 8
    if reply_code(replies.last().expect("none")) != 55: return 9
    val bound_reply = replies.last()
    if reply_code(bound_reply.expect("none")) != 55: return 10
    if reply_code(maybe_reply(6).expect("none")) != 56: return 11
    0
"#;
    let module = lower(source);
    let mut jit = JitCompiler::new_static().expect("bootstrap Cranelift JIT");
    jit.compile_module(&module).expect("fixture code generation");
    let result = unsafe { jit.call_i64_void("main").expect("fixture execution") };
    assert_eq!(result, 0, "accessor expect regression failed at case {result}");
}
