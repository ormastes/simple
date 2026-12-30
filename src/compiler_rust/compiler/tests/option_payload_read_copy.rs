//! `if val m = opt` / `opt.is_some()` on an `Option` / `Result` of a value
//! struct: a name that is only read reads the payload in place, every other
//! name keeps its private copy. The copy of a pure read was never freed
//! (`seed_option_payload_read_copy_never_freed_2026-12-30`).

mod common;

use common::lower_to_mir;
use simple_compiler::codegen::JitCompiler;
use simple_compiler::interpreter;
use simple_compiler::mir::MirInst;
use simple_compiler::pipeline::{NativeBuildConfig, NativeProjectBuilder};
use simple_parser::Parser;
use std::path::PathBuf;
use std::process::Command;

const SOURCE: &str = r#"
struct In:
    v: i64

struct S:
    n: i64
    name: text
    inner: In

class Hold:
    s: S

class Box1:
    o: S?
    list: [S]

    me put(n: i64):
        self.o = Some(mk(n))

    me read_then_put() -> i64:
        var t = 0
        if val m = self.o:
            self.put(4)
            val other = mk(9)
            t = m.n + m.inner.v + other.n * 0
        t

    me read_then_poke() -> i64:
        var t = 0
        if val m = self.o:
            self.poke(8)
            t = m.n
        t

    me poke(n: i64):
        self.o!.n = n

fn mk(n: i64) -> S:
    S(n: n, name: "s{n}", inner: In(v: n + 1))

fn raise(mut s: S) -> i64:
    s.n = s.n + 100
    s.n

fn pos_if_val() -> i64:
    var opt: S? = Some(mk(1))
    var t = 0
    if val m = opt:
        t = m.n + m.inner.v
    t

fn pos_text_field() -> i64:
    var opt: S? = Some(mk(1))
    var t = 0
    if val m = opt:
        t = m.name.len()
    t

fn pos_is_some_unused() -> i64:
    var opt: S? = Some(mk(1))
    var t = 0
    if opt.is_some():
        t = 1
    t

fn pos_is_some_read() -> i64:
    var opt: S? = Some(mk(3))
    var t = 0
    if opt.is_some():
        t = opt.n
    t

fn pos_loop_reassign_after_read() -> i64:
    var opt: S? = Some(mk(3))
    var t = 0
    var i = 0
    while val m = opt:
        t = t + m.n
        i = i + 1
        opt = if i < 4: Some(mk(i)) else: None
    t

fn pos_result_match() -> i64:
    var r: Result<S, i64> = Ok(mk(4))
    match r:
        case Ok(m): m.n + m.inner.v
        case Err(e): e

fn pos_match_as_value() -> i64:
    var r: Result<S, i64> = Ok(mk(4))
    val t = 1 + match r:
        case Ok(m): m.n
        case Err(e): e
    t

fn pos_call_on_private_local() -> i64:
    var opt: Option<S> = Some(mk(1))
    var t = 0
    if val m = opt:
        t = mk(5).n + m.n
    t

fn neg_write_source_struct() -> i64:
    var s = mk(1)
    val o = Some(s)
    var t = 0
    if val m = o:
        s.n = 9
        t = m.n
    t

fn neg_write_source_in_list() -> i64:
    var xs = [mk(1), mk(2)]
    val o = Some(xs[0])
    var t = 0
    if val m = o:
        xs[0].n = 9
        t = m.n
        xs[0] = mk(8)
        val other = mk(7)
        t = t * 10 + m.inner.v + other.n * 0
    t

fn neg_write_source_in_field() -> i64:
    val h = Hold(s: mk(1))
    val o = Some(h.s)
    var t = 0
    if val m = o:
        h.s.n = 9
        t = m.n
    t

fn write_param(mut p: S, o: S?) -> i64:
    var t = 0
    if val m = o:
        p.n = 9
        t = m.n
    t

fn neg_write_source_param() -> i64:
    var s = mk(1)
    write_param(s, Some(s))

fn write_list_param(mut xs: [S]) -> i64:
    val o = Some(xs[0])
    var t = 0
    if val m = o:
        xs[0].n = 9
        t = m.n
    t

fn neg_write_source_list_param() -> i64:
    var xs = [mk(1)]
    write_list_param(xs)

fn neg_self_field_call() -> i64:
    val b = Box1(o: Some(mk(1)), list: [])
    b.read_then_put() * 100 + b.read_then_poke()

fn neg_option_kept_after_read() -> i64:
    var opt: S? = Some(mk(1))
    var keep: [S?] = []
    var t = 0
    if opt.is_some():
        t = opt.n
    keep.push(opt)
    opt = Some(mk(7))
    val other = mk(9)
    if val k = keep[0]:
        t = t * 10 + k.n + k.inner.v + other.n * 0
    t

fn neg_write_name() -> i64:
    var opt: S? = Some(mk(1))
    if val m = opt:
        var w = m
        w.n = 50
        w.inner.v = 60
    if var q = opt:
        q.n = 70
        q.inner.v = 80
    if val z = opt:
        return z.n * 10 + z.inner.v
    0

fn neg_reassign_while_used() -> i64:
    var opt: S? = Some(mk(1))
    var t = 0
    if val m = opt:
        opt = Some(mk(7))
        val other = mk(9)
        t = m.n + m.inner.v + other.n * 0
    t

fn neg_nil_while_used() -> i64:
    var opt: S? = Some(mk(1))
    var t = 0
    if val m = opt:
        opt = nil
        val other = mk(9)
        t = m.n + m.inner.v + other.n * 0
    t

fn neg_payload_write_while_used() -> i64:
    var opt: S? = Some(mk(1))
    var t = 0
    if val m = opt:
        opt!.n = 9
        t = m.n
    t

fn neg_other_holder_write() -> i64:
    var opt: S? = Some(mk(1))
    var other = opt
    var t = 0
    if val m = opt:
        other!.n = 9
        t = m.n
    t

fn neg_object_field_reassigned() -> i64:
    val b = Box1(o: Some(mk(1)), list: [])
    var t = 0
    if val m = b.o:
        b.put(8)
        t = m.n + m.inner.v
    t

fn neg_object_method_writes() -> i64:
    val b = Box1(o: Some(mk(1)), list: [])
    var t = 0
    if val m = b.o:
        b.poke(8)
        t = m.n
    t

fn neg_closure_changes() -> i64:
    var opt: S? = Some(mk(1))
    val b = Box1(o: opt, list: [])
    val f = \n: b.put(n)
    var t = 0
    if val m = b.o:
        f(9)
        t = m.n
    t

fn neg_kept_in_field() -> i64:
    var opt: S? = Some(mk(1))
    val b = Box1(o: None, list: [])
    if val m = opt:
        b.o = Some(m)
        b.o!.n = 5
    if val z = opt:
        return z.n
    0

fn neg_kept_in_list() -> i64:
    var opt: S? = Some(mk(1))
    var xs: [S] = []
    if val m = opt:
        xs.push(m)
    xs[0].n = 5
    opt = nil
    val other = mk(9)
    xs[0].n * 10 + xs[0].inner.v + other.n * 0

fn neg_kept_in_closure() -> i64:
    var opt: S? = Some(mk(1))
    var t = 0
    if val m = opt:
        val f = \: m.n
        opt = Some(mk(7))
        t = f()
    t

fn neg_passed_to_writer() -> i64:
    var opt: S? = Some(mk(1))
    var t = 0
    if val m = opt:
        t = raise(m)
    if val z = opt:
        t = t * 10 + z.n
    t

fn give(o: S?) -> S:
    if val m = o:
        return m
    mk(0)

fn neg_returned() -> i64:
    var opt: S? = Some(mk(1))
    var got = give(opt)
    got.n = 5
    if val z = opt:
        return got.n * 10 + z.n
    0

fn neg_nested_result() -> i64:
    var r: Result<S?, i64> = Ok(Some(mk(1)))
    var t = 0
    match r:
        case Ok(o):
            if val m = o:
                r = Err(3)
                val other = mk(9)
                t = m.n + m.inner.v + other.n * 0
        case Err(e): t = e
    t

fn neg_loop_reassign_in_body() -> i64:
    var opt: S? = Some(mk(1))
    var t = 0
    if val m = opt:
        var i = 0
        while i < 3:
            t = t * 10 + m.n
            opt = Some(mk(i + 5))
            i = i + 1
    t

fn neg_is_some_reassign() -> i64:
    var opt: S? = Some(mk(1))
    var t = 0
    if opt.is_some():
        t = opt.n
        opt = Some(mk(7))
        t = t * 10 + opt.unwrap().n
    t
"#;

/// The same declarations and a module variable that can hold an `S`: every call
/// may then change it, so these cases have a source of their own.
const GLOBAL_CASES: &str = r#"
var G: S? = None

fn set_g(n: i64):
    G = Some(mk(n))

fn neg_global_changed_by_call() -> i64:
    set_g(1)
    var t = 0
    if val m = G:
        set_g(6)
        t = m.n + m.inner.v
    t

fn neg_kept_in_global() -> i64:
    var opt: S? = Some(mk(1))
    if val m = opt:
        G = Some(m)
    opt = nil
    val other = mk(9)
    if val g = G:
        return g.n + g.inner.v + other.n * 0
    0
"#;

/// Read-only names: no copy. Values from the interpreter.
const READS: &[(&str, i64)] = &[
    ("pos_if_val", 3),
    ("pos_text_field", 2),
    ("pos_is_some_unused", 1),
    ("pos_is_some_read", 3),
    ("pos_loop_reassign_after_read", 9),
    ("pos_result_match", 9),
    ("pos_match_as_value", 5),
    ("pos_call_on_private_local", 6),
];

/// Names that are written, kept or handed out, or whose `Option` changes while
/// they are in use.
const KEEPS: &[(&str, i64)] = &[
    ("neg_write_name", 12),
    ("neg_reassign_while_used", 3),
    ("neg_nil_while_used", 3),
    ("neg_payload_write_while_used", 1),
    ("neg_other_holder_write", 1),
    ("neg_object_field_reassigned", 3),
    ("neg_object_method_writes", 1),
    ("neg_closure_changes", 1),
    ("neg_kept_in_field", 1),
    ("neg_kept_in_list", 52),
    ("neg_kept_in_closure", 1),
    ("neg_passed_to_writer", 1011),
    ("neg_returned", 51),
    ("neg_nested_result", 3),
    ("neg_loop_reassign_in_body", 111),
    ("neg_write_source_struct", 1),
    ("neg_write_source_in_list", 12),
    ("neg_write_source_in_field", 1),
    ("neg_write_source_param", 1),
    ("neg_write_source_list_param", 1),
    ("neg_self_field_call", 304),
];

const GLOBALS: &[(&str, i64)] = &[("neg_global_changed_by_call", 3), ("neg_kept_in_global", 3)];

/// The `Option` is assigned or kept after the last read of the name.
const AFTER: &[(&str, i64)] = &[("neg_is_some_reassign", 17), ("neg_option_kept_after_read", 13)];

fn cases() -> impl Iterator<Item = &'static (&'static str, i64)> {
    READS.iter().chain(KEEPS).chain(AFTER).chain(GLOBALS)
}

fn source_of(name: &str) -> String {
    let globals = GLOBALS.iter().any(|(n, _)| *n == name);
    format!("{SOURCE}{}", if globals { GLOBAL_CASES } else { "" })
}

fn mir(source: &str) -> simple_compiler::mir::MirModule {
    let ast = Parser::new(source).parse().expect("parse");
    let mut lowerer = simple_compiler::hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lower_to_mir(&lowerer.lower_module(&ast).expect("HIR"), None).expect("MIR")
}

/// `(function, expected, got)` of every case whose value is wrong.
fn wrong(run: &dyn Fn(&str) -> i64) -> Vec<(&'static str, i64, i64)> {
    cases()
        .map(|&(name, want)| (name, want, run(name)))
        .filter(|(_, want, got)| want != got)
        .collect()
}

fn copies(m: &simple_compiler::mir::MirModule, name: &str) -> usize {
    let f = m.functions.iter().find(|f| f.name == name).expect("fixture function");
    f.blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::AggregateCopy { .. }))
        .count()
}

#[test]
fn only_a_name_that_is_just_read_loses_its_copy() {
    let m = mir(SOURCE);
    let copied: Vec<_> = READS.iter().filter(|(name, _)| copies(&m, name) > 0).collect();
    assert!(copied.is_empty(), "a pure read copies the payload: {copied:?}");
    // The binding of these cases is in a helper, not in the case itself.
    let binders = |name: &str| match name {
        "neg_returned" => vec!["give"],
        "neg_write_source_list_param" => vec!["write_list_param"],
        "neg_self_field_call" => vec!["Box1.read_then_put", "Box1.read_then_poke"],
        _ => vec![],
    };
    let bare: Vec<_> = KEEPS
        .iter()
        .filter(|(name, _)| match binders(name) {
            fns if fns.is_empty() => copies(&m, name) == 0,
            fns => fns.iter().any(|f| copies(&m, f) == 0),
        })
        .collect();
    assert!(bare.is_empty(), "must keep a private copy: {bare:?}");
    let m = mir(&source_of(GLOBALS[0].0));
    let bare: Vec<_> = GLOBALS.iter().filter(|(name, _)| copies(&m, name) == 0).collect();
    assert!(bare.is_empty(), "must keep a private copy: {bare:?}");
}

#[test]
fn values_interpreter() {
    let bad = wrong(&|name| {
        interpreter::clear_module_cache();
        interpreter::clear_interpreter_state();
        let ast = Parser::new(&format!("{}\nmain = {name}()\n", source_of(name)))
            .parse()
            .expect("parse");
        interpreter::evaluate_module(&ast.items).expect("interpret") as i64
    });
    assert!(bad.is_empty(), "(case, expected, got): {bad:?}");
}

#[test]
fn values_jit() {
    let bad = wrong(&|name| {
        let m = mir(&format!("{}\nfn main() -> i64:\n    {name}()\n", source_of(name)));
        let mut jit = JitCompiler::new_static().expect("Cranelift");
        jit.compile_module(&m).expect("compile");
        unsafe { jit.call_i64_void("main").expect("run") }
    });
    assert!(bad.is_empty(), "(case, expected, got): {bad:?}");
}

#[test]
fn values_native() {
    let calls: String = cases()
        .map(|(name, _)| format!("    print \"{name} {{{name}()}}\"\n"))
        .collect();
    let want: String = cases().map(|(name, v)| format!("{name} {v}\n")).collect();
    let temp = tempfile::tempdir().expect("tempdir");
    let src = temp.path().join("src");
    std::fs::create_dir_all(&src).expect("src");
    std::fs::write(
        src.join("main.spl"),
        format!("{SOURCE}{GLOBAL_CASES}\nfn main():\n{calls}"),
    )
    .expect("write");
    let bin = temp.path().join("probe");
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let result = NativeProjectBuilder::new(repo, bin.clone())
        .config(NativeBuildConfig {
            backend: "cranelift".to_string(),
            entry_closure: true,
            parallel: false,
            num_threads: Some(1),
            cache_dir: Some(temp.path().join("cache")),
            ..NativeBuildConfig::default()
        })
        .source_dir(src.clone())
        .entry_file(src.join("main.spl"))
        .build()
        .expect("native build");
    assert_eq!(result.failed, 0, "{:?}", result.failures);
    let out = Command::new(&bin).output().expect("run");
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        want,
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}
