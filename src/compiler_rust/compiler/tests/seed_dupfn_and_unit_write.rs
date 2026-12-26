use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;
use std::sync::{Mutex, MutexGuard};

static INTERP_LOCK: Mutex<()> = Mutex::new(());

fn lock_interp() -> MutexGuard<'static, ()> {
    INTERP_LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

fn run_interp(src: &str) -> Result<i32, String> {
    let _guard = lock_interp();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let parsed = Parser::new(src).parse().map_err(|e| format!("parse: {e}"))?;
    interpreter::evaluate_module(&parsed.items).map_err(|e| format!("{e}"))
}

fn run_jit(src: &str) -> Result<i64, String> {
    let parsed = Parser::new(src).parse().map_err(|e| format!("parse: {e}"))?;
    let hir_module = hir::lower(&parsed).map_err(|e| format!("hir: {e}"))?;
    let mir_module = mir::lower_to_mir(&hir_module).map_err(|e| format!("mir: {e}"))?;
    let mut jit = JitCompiler::new_static().map_err(|e| format!("jit init: {e}"))?;
    jit.compile_module(&mir_module).map_err(|e| format!("jit compile: {e}"))?;
    unsafe { jit.call_i64_void("main").map_err(|e| format!("jit run: {e}")) }
}

#[test]
fn duplicate_top_level_function_refused_in_interpreter_and_jit() {
    let dup = r#"
pub fn pick(code: i64) -> i64:
    100 + code

pub fn pick(code: i64) -> i64:
    200 + code

fn main() -> i64:
    pick(1)
"#;
    let ierr = run_interp(dup).expect_err("interpreter must reject duplicate fn");
    assert!(ierr.contains("pick") && ierr.contains("defined twice"), "ierr={ierr}");
    let jerr = run_jit(dup).expect_err("JIT must reject duplicate fn");
    assert!(jerr.contains("pick") && jerr.contains("defined twice"), "jerr={jerr}");
}

#[test]
fn generic_alpha_equivalent_duplicate_refused_in_interpreter_and_jit() {
    let dup = r#"
fn id<T>(x: T) -> T:
    x

fn id<U>(x: U) -> U:
    x

fn main() -> i64:
    id(7)
"#;
    assert!(run_interp(dup).unwrap_err().contains("defined twice"));
    assert!(run_jit(dup).unwrap_err().contains("defined twice"));
}

#[test]
fn bodyless_forward_decl_keeps_body_definition_in_interpreter_and_jit() {
    let fwd = r#"
fn pick(code: i64) -> i64:
    100 + code

pub fn pick(code: i64) -> i64

fn main() -> i64:
    pick(1)
"#;
    assert_eq!(run_interp(fwd).expect("interpreter accepts forward decl"), 101);
    assert_eq!(run_jit(fwd).expect("JIT accepts forward decl"), 101);
}

#[test]
fn unit_and_newtype_me_methods_refused_in_interpreter_and_jit() {
    let src = r#"
unit Dist: i64 as dd
impl Dist:
    me bump():
        self.value = self.value + 1

fn main() -> i64:
    0
"#;
    let ierr = run_interp(src).expect_err("interpreter must reject unit me method");
    assert!(ierr.contains("W-UNIT-WRITE") && ierr.contains("p = Dist(...)"), "ierr={ierr}");
    let jerr = run_jit(src).expect_err("JIT must reject unit me method");
    assert!(jerr.contains("W-UNIT-WRITE") && jerr.contains("p = Dist(...)"), "jerr={jerr}");
}

#[test]
fn unit_field_writes_refused_in_interpreter_and_jit() {
    let cases = [
        (
            "param_plain",
            r#"
unit Dist: i64 as dd
fn write(d: Dist) -> i64:
    d.value = 6
    d.value
fn main() -> i64:
    write(Dist(value: 5))
"#,
        ),
        (
            "param_compound",
            r#"
unit Dist: i64 as dd
fn add_one(d: Dist) -> i64:
    d.value += 1
    d.value
fn main() -> i64:
    add_one(Dist(value: 5))
"#,
        ),
        (
            "nested_field",
            r#"
unit Dist: i64 as dd
struct Leg:
    len: Dist
fn main() -> i64:
    var l = Leg(len: Dist(value: 5))
    l.len.value = 6
    l.len.value
"#,
        ),
        (
            "indexed_unit",
            r#"
unit Dist: i64 as dd
fn main() -> i64:
    var xs = [Dist(value: 5)]
    xs[0].value = 6
    xs[0].value
"#,
        ),
    ];

    for (name, src) in cases {
        let ierr = run_interp(src).expect_err(&format!("{name} interp must refuse unit field write"));
        assert!(ierr.contains("W-UNIT-WRITE") && ierr.contains("store a new value"), "{name} ierr={ierr}");
        let jerr = run_jit(src).expect_err(&format!("{name} jit must refuse unit field write"));
        assert!(jerr.contains("W-UNIT-WRITE") && jerr.contains("store a new value"), "{name} jerr={jerr}");
    }
}

#[test]
fn unit_whole_value_replacement_and_struct_mutation_still_work() {
    let src = r#"
unit Dist: i64 as dd
struct Leg:
    len: Dist
struct Box:
    value: i64

fn main() -> i64:
    var d = Dist(value: 5)
    d = Dist(value: 6)
    var l = Leg(len: Dist(value: 5))
    l.len = Dist(value: 7)
    var b = Box(value: 1)
    b.value = 2
    if d.value != 6:
        return 1
    if l.len.value != 7:
        return 2
    if b.value != 2:
        return 3
    0
"#;
    assert_eq!(run_interp(src).expect("interpreter positive case"), 0);
    assert_eq!(run_jit(src).expect("JIT positive case"), 0);
}
