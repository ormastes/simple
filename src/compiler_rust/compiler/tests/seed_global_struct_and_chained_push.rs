use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

fn run_interpreter(source: &str) -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new(source).parse().expect("source must parse for interpreter");
    interpreter::evaluate_module(&module.items).expect("interpreter must succeed") as i64
}

fn run_jit(source: &str) -> i64 {
    run_jit_with(source, false)
}

fn run_jit_lenient(source: &str) -> i64 {
    run_jit_with(source, true)
}

fn run_jit_with(source: &str, lenient: bool) -> i64 {
    let ast = Parser::new(source).parse().expect("source must parse for JIT");
    let hir_module = if lenient {
        hir::lower_lenient(&ast).expect("source must lower to HIR (lenient)")
    } else {
        hir::lower(&ast).expect("source must lower to HIR")
    };
    let mir_module = mir::lower_to_mir_jit(&hir_module).expect("source must lower to MIR JIT");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

fn assert_parity(name: &str, source: &str, expected: i64) {
    let interp = run_interpreter(source);
    let jit = run_jit(source);
    assert_eq!(interp, expected, "{name}: interpreter mismatch");
    assert_eq!(jit, expected, "{name}: JIT mismatch (interp={interp}, jit={jit})");
}

#[test]
fn module_scalar_struct_is_copied_and_trait_vtable_header_is_present() {
    let src = r#"
struct Route:
    n: i64

trait Named:
    fn label() -> i64

struct T:
    a: i64
    b: i64

impl Named for T:
    fn label() -> i64:
        self.a * 10 + self.b

var p = Route(n: 1)
var t = T(a: 1, b: 2)

fn direct(q: Route):
    q.n = 5

fn direct_trait(q: T):
    q.a = 9

fn main() -> i64:
    direct(p)
    val r1 = p.n
    if r1 != 1:
        return 100 + r1
    val c = p
    p.n = 9
    val r2 = c.n
    val r3 = p.n

    val ta = t.a
    val tb = t.b
    val tl = t.label()
    direct_trait(t)
    val ta2 = t.a
    val t2 = t
    t.a = 7
    val t2a = t2.a
    val t2b = t2.b

    if r2 != 1:
        return 2
    if r3 != 9:
        return 3
    if ta != 1:
        return 4
    if tb != 2:
        return 5
    if tl != 12:
        return 6
    if ta2 != 1:
        return 7
    if t2a != 1:
        return 8
    if t2b != 2:
        return 9
    return 0
"#;
    let jit = run_jit_lenient(src);
    assert_eq!(jit, 0, "module_scalar_struct_and_trait_vtable: JIT mismatch (jit={jit})");
    let interp = run_interpreter(src);
    assert_eq!(interp, 0, "module_scalar_struct_and_trait_vtable: interpreter mismatch (interp={interp})");
}

#[test]
fn chained_list_mutations_keep_every_step_in_interpreter_and_jit() {
    let fixture = r#"
fn two(mut b: [u8], v: i64):
    b.push((v & 0xff) as u8).push(((v >> 8) & 0xff) as u8)

fn main() -> i64:
    var a = [1]
    a.push(2).push(3)
    var b: [u8] = []
    two(b, 515)
    if a.len() != 3:
        return 1
    if a[0] != 1:
        return 2
    if a[1] != 2:
        return 3
    if a[2] != 3:
        return 4
    if b.len() != 2:
        return 5
    if (b[0] as i64) != 3:
        return 6
    if (b[1] as i64) != 2:
        return 7
    return 0
"#;
    assert_parity("chained_change_seed_fixture", fixture, 0);

    let extended = r#"
struct Bag:
    items: [i64]

fn source(values: [i64]) -> [i64]:
    values

fn main() -> i64:
    var p = [1]
    p.push(2).push(3).push(4)
    if p.len() != 4 or p[3] != 4:
        return 1

    var bag = Bag(items: [10])
    bag.items.push(20).push(30)
    if bag.items.len() != 3 or bag.items[2] != 30:
        return 2

    var q = [1]
    var u = q.push(2).push(3)
    u.push(9)
    if q.len() != 3 or u.len() != 4:
        return 3

    val tmp = [1].push(2).push(3)
    if tmp.len() != 3 or tmp[2] != 3:
        return 4

    var g = [1]
    val popped = g.push(2).pop()
    if g.len() != 1 or popped != 2:
        return 6

    return 0
"#;
    assert_parity("chained_list_mutations_extended", extended, 0);

    // Note: `m.insert(0, 5).push(3)` in MIR currently calls `rt_array_copy`
    // in `lowering_expr_method.rs:1886`, so verify it on the interpreter here
    // (separate follow-up from push/append chaining).
    let insert_chain = r#"
fn main() -> i64:
    var m = [1]
    m.insert(0, 5).push(3)
    m.len() * 100 + m[0] * 10 + m[2]
"#;
    assert_eq!(run_interpreter(insert_chain), 353);

    // Non-place temporary returned from a function keeps interpreter isolation.
    // (In JIT, `fn source(v): v` aliases its param — separate bug
    // native_returned_array_param_aliases_caller_2026-12-23.)
    let temp_fn = r#"
fn source(values: [i64]) -> [i64]:
    values

fn main() -> i64:
    val orig = [1]
    val updated = source(orig).push(2).push(3)
    orig.len() * 10 + updated.len()
"#;
    assert_eq!(run_interpreter(temp_fn), 13);
}
