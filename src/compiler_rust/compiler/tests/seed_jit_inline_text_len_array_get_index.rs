//! cranelift_inline_text_len_array_get_raw_index_2026-12-09: on the Cranelift
//! lanes (JIT and native), `ts.get(t.len() - 2)` with `t` text read element 1
//! instead of element 8, `t.len() - 7` answered None instead of Some(e3), and
//! `t.len() + 6` (16, past the end) answered Some(e2). `str.len` returns a raw
//! i64, but `build_vreg_types` had no arm for it, so the `BinOp` result was
//! untyped and `Array.get` passed the RAW index to `rt_get`, which reads a
//! TAGGED one (`raw >> 3`). Each check sets one bit of the result on a
//! mismatch; 0 means every shape answered like the interpreter.
//!
//! The untyped-index checks (`g`, `h`) pin the other direction: an index whose
//! static type is erased arrives TAGGED, and must keep reaching `rt_get`
//! as-is (`rt_at` would read a tagged 8 as 64).
use simple_parser::Parser;

fn jit_evaluate(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("valid source");
    let mut lowerer = simple_compiler::hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    let hir = lowerer.lower_module(&ast).expect("HIR lowering");
    let mir = simple_compiler::mir::lower_to_mir(&hir).expect("MIR lowering");
    let mut jit = simple_compiler::codegen::JitCompiler::new_static().expect("static JIT");
    jit.compile_module(&mir).expect("JIT compilation");
    unsafe { jit.call_i64_void("main").expect("JIT execution") }
}

const TEXT_ELEMS: &str = "fn bit(ok: bool, k: i64) -> i64:
    if ok:
        return 0
    k

fn g(xs: [text], k) -> text:
    xs.get(k) ?? \"<none>\"

fn h(xs: [text], ks) -> text:
    var acc = \"\"
    for k in ks:
        acc = acc + (xs.get(k) ?? \"<none>\") + \",\"
    acc

fn erased_inline(d, s: text) -> text:
    d.get(s.len() - 2) ?? \"<none>\"

fn main() -> i64:
    val ts: [text] = [\"e0\", \"e1\", \"e2\", \"e3\", \"e4\", \"e5\", \"e6\", \"e7\", \"e8\", \"e9\"]
    val t = \"0123456789\"
    var r = bit((ts.get(t.len() - 2) ?? \"<none>\") == \"e8\", 1)
    r = r + bit((ts.get(t.len() - 9) ?? \"<none>\") == \"e1\", 2)
    r = r + bit((ts.get(t.len() - 7) ?? \"<none>\") == \"e3\", 4)
    r = r + bit(ts.get(t.len() + 6).is_none(), 8)
    r = r + bit(ts.get(t.len() - 18).is_none(), 16)
    r = r + bit((ts.get(t.byte_len() - 2) ?? \"<none>\") == \"e8\", 32)
    r = r + bit((ts.at(t.len() - 2) ?? \"<none>\") == \"e8\", 64)
    r = r + bit(g(ts, 8) == \"e8\", 128)
    r = r + bit(g(ts, 3) == \"e3\", 256)
    val ks: [i64] = [8, 1, 3]
    r = r + bit(h(ts, ks) == \"e8,e1,e3,\", 512)
    r = r + bit(erased_inline(ts, t) == \"e8\", 1024)
    var di: Dict<i64, text> = {}
    di[8] = \"d8\"
    di[1] = \"d1\"
    r = r + bit(erased_inline(di, t) == \"d8\", 2048)
    r = r + bit((ts.get(t.char_count() - 2) ?? \"<none>\") == \"e8\", 4096)
    r = r + bit((ts.get(t.length() - 2) ?? \"<none>\") == \"e8\", 8192)
    r = r + bit((ts.get(di.len() + 6) ?? \"<none>\") == \"e8\", 16384)
    val tp = (1, 2, 3)
    r = r + bit((ts.get(tp.len() + 5) ?? \"<none>\") == \"e8\", 32768)
    r
";

const I64_ELEMS: &str = "fn bit(ok: bool, k: i64) -> i64:
    if ok:
        return 0
    k

fn main() -> i64:
    val xs: [i64] = [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
    val t = \"0123456789\"
    var r = bit((xs.get(t.len() - 2) ?? -1) == 18, 1)
    r = r + bit((xs.get(t.len() - 7) ?? -1) == 13, 2)
    r = r + bit(xs.get(t.len() + 6).is_none(), 4)
    val k = t.len() - 2
    r = r + bit((xs.get(k) ?? -1) == 18, 8)
    r = r + bit((xs.get(xs.len() - 2) ?? -1) == 18, 16)
    r
";

#[test]
fn inline_text_len_index_reads_the_right_text_element() {
    assert_eq!(jit_evaluate(TEXT_ELEMS), 0);
}

#[test]
fn inline_text_len_index_reads_the_right_i64_element() {
    assert_eq!(jit_evaluate(I64_ELEMS), 0);
}
