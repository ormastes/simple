//! Parity tests for Type Alias (`type`), Class Alias (`alias`), and Function Alias
//! (`fn a = b`) across both Rust seed execution engines (interpreter and Cranelift JIT).

use std::collections::HashSet;
use std::fs;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

fn jit_run(src: &str) -> Result<i64, String> {
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("main.spl");
    fs::write(&main_path, src).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
        .map_err(|e| e.to_string())?;
    let hir_module = hir::lower(&module).map_err(|e| e.to_string())?;
    let mir_module = mir::lower_to_mir(&hir_module).map_err(|e| e.to_string())?;
    let mut jit = JitCompiler::new_static().map_err(|e| e.to_string())?;
    jit.compile_module(&mir_module).map_err(|e| e.to_string())?;
    unsafe { jit.call_i64_void("main").map_err(|e| e.to_string()) }
}

fn interp_run(src: &str) -> Result<i64, String> {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!("{src}\nmain = main()\n");
    let module = Parser::new(&source).parse().map_err(|e| e.to_string())?;
    interpreter::evaluate_module(&module.items)
        .map(i64::from)
        .map_err(|e| e.to_string())
}

fn check_both(cases: &[(&str, i64)]) {
    let mut failures = Vec::new();
    for (src, want) in cases {
        for (engine, got) in [("interpreter", interp_run(src)), ("jit", jit_run(src))] {
            match got {
                Ok(v) if v == *want => {}
                Ok(v) => failures.push(format!("[{engine}] got {v}, want {want}\nsrc:\n{src}")),
                Err(e) => failures.push(format!("[{engine}] error: {e}\nsrc:\n{src}")),
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn function_alias_basic_chained_builtin_and_deprecated_on_both_engines() {
    let basic_and_chained = r#"
fn add(a: i64, b: i64) -> i64:
    a + b

fn sum = add
fn total = sum
pub fn exported_total = total

@deprecated("Use sum instead")
fn old_add = add

fn main() -> i64:
    sum(3, 4) + total(10, 20) + exported_total(1, 2) + old_add(1, 1)
"#;

    let builtin_alias = r#"
fn size = len

fn main() -> i64:
    val xs = [10, 20, 30, 40]
    size(xs)
"#;

    check_both(&[(basic_and_chained, 42), (builtin_alias, 4)]);
}

#[test]
fn class_alias_and_type_alias_constructors_and_static_methods_on_both_engines() {
    let class_and_type_aliases = r#"
struct Point:
    x: i64
    y: i64

impl Point:
    static fn make(x: i64, y: i64) -> Point:
        Point(x: x, y: y)

type Point2D = Point
alias Point3 = Point
pub alias PublicPoint = Point3

@deprecated("Use PublicPoint instead")
alias OldPoint = Point

fn main() -> i64:
    val p1: Point2D = Point2D(x: 1, y: 2)
    val p2 = Point2D.make(3, 4)
    val p3: Point3 = Point3(x: 5, y: 6)
    val p4: PublicPoint = PublicPoint.make(7, 8)
    val p5 = OldPoint(x: 3, y: 3)
    p1.x + p1.y + p2.x + p2.y + p3.x + p3.y + p4.x + p4.y + p5.x + p5.y
"#;

    let generic_class_alias = r#"
struct Box<T>:
    value: T

alias IntBox = Box<i64>

fn main() -> i64:
    val b: IntBox = IntBox(value: 42)
    b.value
"#;

    check_both(&[(class_and_type_aliases, 42), (generic_class_alias, 42)]);
}

#[test]
fn method_aliases_in_impl_and_class_on_both_engines() {
    let impl_method_aliases = r#"
struct Counter:
    n: i64

impl Counter:
    fn value() -> i64:
        self.n

    fn add_val(delta: i64) -> i64:
        self.n + delta

    pub fn get = value
    fn read = get
    fn plus = add_val

fn main() -> i64:
    val c = Counter(n: 10)
    c.get() + c.read() + c.plus(12)
"#;

    let class_method_aliases = r#"
class Boxed:
    v: i64

    fn value() -> i64:
        self.v

    pub fn get = value
    fn read = get

    static fn make(x: i64) -> Boxed:
        Boxed(v: x)

    pub fn build = make

fn main() -> i64:
    val b = Boxed.build(14)
    b.get() + b.read() + b.value()
"#;

    check_both(&[(impl_method_aliases, 42), (class_method_aliases, 42)]);

    // Method alias error checks (cycle, duplicate, conflict, unresolved target)
    assert!(Parser::new("impl Foo:\n    fn a = b\n    fn b = a\n").parse().is_err());
    assert!(Parser::new("impl Foo:\n    fn f() -> i64:\n        1\n    fn g = f\n    fn g = f\n")
        .parse()
        .is_err());
    assert!(Parser::new("impl Foo:\n    fn f() -> i64:\n        1\n    fn f = f\n")
        .parse()
        .is_err());
    assert!(Parser::new("impl Foo:\n    fn g = missing\n").parse().is_err());
    assert!(Parser::new("class Foo:\n    x: i64\n    fn g = missing\n")
        .parse()
        .is_err());
}

#[test]
fn forward_declared_aliases_work_on_both_engines() {
    let forward_fn_and_class = r#"
fn total = sum
fn sum = add

fn add(a: i64, b: i64) -> i64:
    a + b

alias P2 = P1
alias P1 = Point
type Num2 = Num1
type Num1 = i64

struct Point:
    x: Num2
    y: Num2

fn main() -> i64:
    val p: P2 = P2(x: 10, y: 12)
    total(p.x, p.y) + sum(10, 10)
"#;

    check_both(&[(forward_fn_and_class, 42)]);
}

#[test]
fn alias_cycles_and_syntax_errors_rejected() {
    assert!(Parser::new("fn bad =\nfn main() -> i64:\n    0\n").parse().is_err());
    assert!(Parser::new("fn f = mod.g\nfn main() -> i64:\n    0\n").parse().is_err());
    assert!(Parser::new("alias Bad =\nfn main() -> i64:\n    0\n").parse().is_err());

    // Mutual cycles rejected on BOTH engines
    assert!(jit_run("fn a = b\nfn b = a\nfn main() -> i64:\n    0\n").is_err());
    assert!(interp_run("fn a = b\nfn b = a\nfn main() -> i64:\n    0\n").is_err());
    assert!(jit_run("alias A = B\nalias B = A\nfn main() -> i64:\n    0\n").is_err());
    assert!(interp_run("alias A = B\nalias B = A\nfn main() -> i64:\n    0\n").is_err());
    assert!(interp_run("fn loop_fn = loop_fn\nfn main() -> i64:\n    0\n").is_err());

    // Uncalled missing target rejected on BOTH engines
    assert!(interp_run("fn ghost = no_such_fn\nfn main() -> i64:\n    0\n").is_err());
    assert!(jit_run("fn ghost = no_such_fn\nfn main() -> i64:\n    0\n").is_err());
}
