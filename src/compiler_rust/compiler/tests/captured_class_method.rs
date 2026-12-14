//! Exercise native Cranelift without interpreter fallback.
use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn execute(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");

    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

#[test]
fn captured_class_keeps_its_own_substring() {
    let src = r#"
class Shadow:
    s: text
impl Shadow:
    fn substring(self, start: i64) -> text:
        self.s
fn captured(sc: Shadow) -> i64:
    val cut = \unused:
        return sc.substring(1)
    val t = cut(0)
    t.len()
fn constructed(w: text) -> i64:
    val cut = \unused:
        return Shadow(s: w).substring(1)
    val t = cut(0)
    t.len()
fn main() -> i64:
    val w = "x" + "yz"
    val sc = Shadow(s: w)
    val a = captured(sc)
    val b = constructed(w)
    if a != 3: return 1
    if b != 3: return 2
    return 0
"#;
    assert_eq!(execute(src), 0);
}

#[test]
fn local_capture_and_builtin_text_keep_distinct_dispatch() {
    let src = r#"
class Label:
    content: text
impl Label:
    fn substring(self, start: i64) -> text:
        self.content
fn main() -> i64:
    val label = Label(content: "kept")
    val text_value = "abc"
    val custom = \n:
        return label.substring(n)
    val builtin = \n:
        return text_value.substring(n)
    val bounded = \n:
        return text_value.substring(0, n)
    if custom(1) != "kept": return 1
    if builtin(1) != "bc": return 2
    if bounded(2) != "ab": return 3
    return 0
"#;
    assert_eq!(execute(src), 0);
}
