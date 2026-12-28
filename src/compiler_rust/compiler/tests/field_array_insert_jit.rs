use simple_compiler::codegen::JitCompiler;
use simple_compiler::hir;
use simple_compiler::mir;
use simple_parser::Parser;

fn run_jit(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

#[test]
fn struct_field_array_insert_persists_in_cranelift_jit() {
    let src = r#"
struct Buf:
    data: [i64]

fn main() -> i64:
    var b = Buf(data: [1])
    b.data.push(2)
    b.data.insert(0, 3)
    if b.data.len() != 3:
        return 1
    if b.data[0] != 3:
        return 2
    if b.data[1] != 1:
        return 3
    if b.data[2] != 2:
        return 4
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn class_field_array_insert_persists_in_cranelift_jit() {
    let src = r#"
class Holder:
    data: [i64]

fn main() -> i64:
    var h = Holder(data: [1, 2])
    h.data.insert(1, 99)
    if h.data.len() != 3:
        return 1
    if h.data[0] != 1:
        return 2
    if h.data[1] != 99:
        return 3
    if h.data[2] != 2:
        return 4
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn nested_field_array_insert_persists_in_cranelift_jit() {
    let src = r#"
class Inner:
    data: [i64]

class Outer:
    inner: Inner

fn main() -> i64:
    var o = Outer(inner: Inner(data: [10]))
    o.inner.data.insert(0, 7)
    if o.inner.data.len() != 2:
        return 1
    if o.inner.data[0] != 7:
        return 2
    if o.inner.data[1] != 10:
        return 3
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn out_of_range_field_array_insert_traps_in_cranelift_jit() {
    if std::env::var_os("SIMPLE_TEST_EXPECT_OOB_TRAP").is_some() {
        let src = r#"
struct Buf:
    data: [i64]

fn main() -> i64:
    var b = Buf(data: [1, 2])
    b.data.insert(10, 9)
    0
"#;
        run_jit(src);
        panic!("expected rt_trap_index_oob to terminate process");
    }
    let output = std::process::Command::new(std::env::current_exe().expect("current_exe"))
        .args([
            "--exact",
            "out_of_range_field_array_insert_traps_in_cranelift_jit",
            "--nocapture",
        ])
        .env("SIMPLE_TEST_EXPECT_OOB_TRAP", "1")
        .output()
        .expect("spawn child test");
    assert_eq!(output.status.code(), Some(1), "expected exit code 1");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("array index out of bounds: index is 10 but length is 2"),
        "unexpected stderr: {stderr}"
    );
}

#[test]
fn field_array_insert_evaluates_owner_once() {
    let src = r#"
class Buf:
    data: [i64]

var calls = 0

fn get_buf(b: Buf) -> Buf:
    calls = calls + 1
    b

fn main() -> i64:
    val b = Buf(data: [10])
    get_buf(b).data.insert(0, 5)
    if calls != 1:
        return 1
    if b.data.len() != 2 or b.data[0] != 5 or b.data[1] != 10:
        return 2
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn local_array_insert_still_persists() {
    let src = r#"
fn main() -> i64:
    var a = [1, 3]
    a.insert(1, 2)
    if a.len() != 3 or a[0] != 1 or a[1] != 2 or a[2] != 3:
        return 1
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn nonzero_field_index_array_insert_preserves_preceding_field() {
    let src = r#"
struct TaggedBuf:
    tag: i64
    data: [i64]

fn main() -> i64:
    var b = TaggedBuf(tag: 42, data: [10, 30])
    b.data.insert(1, 20)
    if b.tag != 42:
        return 1
    if b.data.len() != 3:
        return 2
    if b.data[0] != 10 or b.data[1] != 20 or b.data[2] != 30:
        return 3
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn trait_class_field_array_insert_preserves_vtable() {
    let src = r#"
trait Score:
    fn score() -> i64

class Scorer:
    data: [i64]

impl Score for Scorer:
    fn score() -> i64:
        self.data.len() * 10 + self.data[0]

fn call_score(s: dyn Score) -> i64:
    s.score()

fn main() -> i64:
    var s = Scorer(data: [2])
    s.data.insert(0, 5)
    if s.data.len() != 2 or s.data[0] != 5 or s.data[1] != 2:
        return 1
    if call_score(s) != 25:
        return 2
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn nested_value_struct_field_array_insert_persists() {
    let src = r#"
struct Inner:
    data: [i64]

struct Outer:
    tag: i64
    inner: Inner

fn main() -> i64:
    var o = Outer(tag: 7, inner: Inner(data: [10, 30]))
    o.inner.data.insert(1, 20)
    if o.tag != 7:
        return 1
    if o.inner.data.len() != 3:
        return 2
    if o.inner.data[0] != 10 or o.inner.data[1] != 20 or o.inner.data[2] != 30:
        return 3
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn float_field_array_insert_persists() {
    let src = r#"
struct FBuf:
    data: [f64]

fn main() -> i64:
    var b = FBuf(data: [1.5, 3.5])
    b.data.insert(1, 2.5)
    if b.data.len() != 3:
        return 1
    if b.data[0] != 1.5 or b.data[1] != 2.5 or b.data[2] != 3.5:
        return 2
    0
"#;
    assert_eq!(run_jit(src), 0);
}

#[test]
fn labeled_tuple_field_array_insert_preserves_siblings() {
    let src = r#"
fn main() -> i64:
    var t = (data: [1, 2], n: 99)
    t.data.insert(0, 3)
    if t.n != 99:
        return 1
    if t.data.len() != 3:
        return 2
    if t.data[0] != 3 or t.data[1] != 1 or t.data[2] != 2:
        return 3
    0
"#;
    assert_eq!(run_jit(src), 0);
}
