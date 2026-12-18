//! Regression and copy-count tests for `seed_param_struct_escape_shares_array_buffer_2026-12-16`:
//! escaping by-value value-struct parameters (`f_id`, `f_ret`, `f_tup`, `me set_direct`,
//! `put`, `wrap_put`, `pair(x) -> [x, x]`, `mk2(x, x)`) isolate the caller's and sibling
//! array buffers when the caller still observes them afterwards, while `lex_next`-shaped
//! calls (`slot_store(loaded)` followed by scalar-only reads/calls) keep zero per-token
//! `rt_array_copy` emissions.

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{CallTarget, MirInst};
use simple_compiler::{hir, mir};
use simple_parser::Parser;

const ESCAPE_DEFS: &str = r#"
struct Lx:
    chars: [text]
    pos: i64
    kind: i64
    cur_start: i64
    cur_text: text

struct Holder:
    lx: Lx

var g_slot: [Lx] = []

fn f_id(l: Lx) -> Lx:
    l

fn f_ret(l: Lx) -> Lx:
    return l

fn f_tup(l: Lx) -> (Lx, i64):
    (l, 1)

impl Holder:
    me set_direct(l: Lx):
        self.lx = l

fn put(l: Lx):
    g_slot[0] = l

fn wrap_put(l: Lx):
    put(l)

fn mk2(a: Lx, b: Lx) -> (Lx, Lx):
    (a, b)

struct V:
    data: [i64]

fn pair(x: V) -> [V]:
    [x, x]

var scalar_sink: [i64] = [0]

fn save_scalars(l: Lx):
    scalar_sink[0] = l.pos + l.kind + l.cur_start

fn lex_next_with_scalar_reads() -> i64:
    var loaded: Lx = g_slot[0]
    loaded.pos = loaded.pos + 1
    loaded.kind = 7
    put(loaded)
    save_scalars(loaded)
    val p = loaded.pos
    val s = loaded.cur_start
    val t = loaded.cur_text
    if t == "ok":
        return p + s + loaded.kind
    p + loaded.kind
"#;

fn run_jit(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

fn is_call(i: &MirInst, name: &str) -> bool {
    matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(name))
}

fn per_token_copies(m: &mir::MirModule, name: &str) -> usize {
    let root = m
        .functions
        .iter()
        .find(|f| f.name == name || f.name.ends_with(&format!(".{name}")))
        .unwrap_or_else(|| panic!("no {name}"));
    let count = |func: &mir::MirFunction| {
        func.blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .filter(|i| is_call(i, "rt_array_copy"))
            .count()
    };
    let callees: Vec<&str> = root
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter_map(|i| match i {
            MirInst::Call { target, .. } => Some(target.name()),
            _ => None,
        })
        .collect();
    count(root)
        + callees
            .iter()
            .filter_map(|c| m.functions.iter().find(|f| f.name == *c))
            .map(count)
            .sum::<usize>()
}

#[test]
fn f_id_isolates_caller_array_buffer() {
    let src = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    val a = Lx(chars: [\"a\", \"b\", \"c\"], pos: 1, kind: 1, cur_start: 0, cur_text: \"ok\")\n    var m = f_id(a)\n    m.chars.push(\"z\")\n    a.chars.len() * 10 + m.chars.len()\n"
    );
    assert_eq!(run_jit(&src), 34);
}

#[test]
fn f_ret_isolates_caller_array_buffer() {
    let src = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    val a = Lx(chars: [\"a\", \"b\", \"c\"], pos: 1, kind: 1, cur_start: 0, cur_text: \"ok\")\n    var m = f_ret(a)\n    m.chars.push(\"z\")\n    a.chars.len() * 10 + m.chars.len()\n"
    );
    assert_eq!(run_jit(&src), 34);
}

#[test]
fn f_tup_isolates_caller_array_buffer() {
    let src = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    val a = Lx(chars: [\"a\", \"b\", \"c\"], pos: 1, kind: 1, cur_start: 0, cur_text: \"ok\")\n    val p = f_tup(a)\n    var q = p.0\n    q.chars.push(\"z\")\n    a.chars.len() * 10 + q.chars.len()\n"
    );
    assert_eq!(run_jit(&src), 34);
}

#[test]
fn set_direct_isolates_caller_array_buffer() {
    let src = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    val a = Lx(chars: [\"a\", \"b\", \"c\"], pos: 1, kind: 1, cur_start: 0, cur_text: \"ok\")\n    var h = Holder(lx: Lx(chars: [], pos: 0, kind: 0, cur_start: 0, cur_text: \"\"))\n    h.set_direct(a)\n    h.lx.chars.push(\"z\")\n    a.chars.len() * 10 + h.lx.chars.len()\n"
    );
    assert_eq!(run_jit(&src), 34);
}

#[test]
fn put_and_transitive_wrap_put_isolate_caller_array_buffer() {
    let src_put = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    g_slot = [Lx(chars: [], pos: 0, kind: 0, cur_start: 0, cur_text: \"\")]\n    val a = Lx(chars: [\"a\", \"b\", \"c\"], pos: 1, kind: 1, cur_start: 0, cur_text: \"ok\")\n    put(a)\n    var popped: Lx = g_slot[0]\n    popped.chars.push(\"z\")\n    a.chars.len() * 10 + popped.chars.len()\n"
    );
    assert_eq!(run_jit(&src_put), 34);

    let src_wrap = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    g_slot = [Lx(chars: [], pos: 0, kind: 0, cur_start: 0, cur_text: \"\")]\n    val a = Lx(chars: [\"a\", \"b\", \"c\"], pos: 1, kind: 1, cur_start: 0, cur_text: \"ok\")\n    wrap_put(a)\n    var popped: Lx = g_slot[0]\n    popped.chars.push(\"z\")\n    a.chars.len() * 10 + popped.chars.len()\n"
    );
    assert_eq!(run_jit(&src_wrap), 34);
}

#[test]
fn pair_repeated_array_element_isolates_caller_and_siblings() {
    let src = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    val v = V(data: [101])\n    var r = pair(v)\n    r[0].data[0] = 909\n    v.data[0] * 1000000 + r[1].data[0] * 1000 + r[0].data[0]\n"
    );
    assert_eq!(run_jit(&src), 101101909);
}

#[test]
fn mk2_duplicate_escaping_args_isolate_caller_and_each_other() {
    let src = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    val x = Lx(chars: [\"a\", \"b\", \"c\"], pos: 1, kind: 1, cur_start: 0, cur_text: \"ok\")\n    val res = mk2(x, x)\n    var r0 = res.0\n    var r1 = res.1\n    r0.chars.push(\"z\")\n    x.chars.len() * 100 + r1.chars.len() * 10 + r0.chars.len()\n"
    );
    assert_eq!(run_jit(&src), 334);
}

#[test]
fn lex_next_with_scalar_reads_keeps_zero_array_copies() {
    let src = format!(
        "{ESCAPE_DEFS}\nfn main() -> i64:\n    g_slot = [Lx(chars: [\"a\", \"b\"], pos: 2, kind: 0, cur_start: 4, cur_text: \"ok\")]\n    val r = lex_next_with_scalar_reads()\n    r * 10 + scalar_sink[0]\n"
    );
    let hir = parse_and_lower(&src);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    assert_eq!(per_token_copies(&mir, "lex_next_with_scalar_reads"), 0);
    // loaded.pos 2->3, cur_start 4, kind 7 => r = 3 + 4 + 7 = 14; scalar_sink[0] = 3 + 7 + 4 = 14 => 154
    assert_eq!(run_jit(&src), 154);
}

#[test]
fn imported_transient_promote_emits_zero_copies_and_preserves_pointer_identity() {
    use simple_compiler::hir::Lowerer;
    use simple_compiler::module_resolver::ModuleResolver;

    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path().to_path_buf();
    let src = root.join("src");
    std::fs::create_dir_all(&src).expect("create src dir");

    let transient_api_path = src.join("transient_api.spl");
    let transient_api_src = r#"
extern fn rt_transient_heap_promote<T>(value: T) -> bool
extern fn rt_transient_heap_adopt<T>(value: T) -> bool

pub fn transient_promote<T>(mut value: T) -> bool:
    rt_transient_heap_promote(value)

pub fn transient_heap_promote_v1<T>(mut value: T) -> bool:
    rt_transient_heap_promote(value)

pub fn transient_adopt<T>(mut value: T) -> bool:
    rt_transient_heap_adopt(value)

pub fn transient_heap_adopt_v1<T>(mut value: T) -> bool:
    rt_transient_heap_adopt(value)
"#;
    std::fs::write(&transient_api_path, transient_api_src).expect("write transient_api.spl");

    let main_path = src.join("main.spl");
    let main_src = r#"
use transient_api.{transient_promote, transient_heap_promote_v1, transient_adopt, transient_heap_adopt_v1}

extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_pause() -> bool
extern fn rt_transient_array_scope_end() -> bool
extern fn rt_transient_heap_promote<T>(value: T) -> bool

struct Payload:
    items: [i64]
    meta: {text: i64}

fn build_and_promote_one(x: i64, k_val: i64) -> Payload:
    val b = rt_transient_array_scope_begin()
    val p = Payload(items: [x], meta: {"k": k_val})
    val pause = rt_transient_array_scope_pause()
    val ok = transient_promote(p)
    val e = rt_transient_array_scope_end()
    if not b or not pause or not ok or not e:
        return Payload(items: [-1], meta: {"k": -1})
    p

fn build_and_promote_v1(x: i64, k_val: i64) -> Payload:
    val b = rt_transient_array_scope_begin()
    val p = Payload(items: [x], meta: {"k": k_val})
    val pause = rt_transient_array_scope_pause()
    val ok = transient_heap_promote_v1(p)
    val e = rt_transient_array_scope_end()
    if not b or not pause or not ok or not e:
        return Payload(items: [-1], meta: {"k": -1})
    p

fn exercise_adopt_and_rt(mut p: Payload) -> i64:
    val _a1 = transient_adopt(p)
    val _a2 = transient_heap_adopt_v1(p)
    val _r1 = rt_transient_heap_promote(p)
    p.items[0] + p.meta["k"]

fn main() -> i64:
    val p1 = build_and_promote_one(41, 7)
    val p2 = build_and_promote_v1(53, 9)
    # Open and close a fresh transient scope to overwrite any unpromoted slots.
    val _sb = rt_transient_array_scope_begin()
    val _junk1 = [111, 222, 333]
    val _junk2 = {"x": 999}
    val _se = rt_transient_array_scope_end()
    val _p1_sum = exercise_adopt_and_rt(p1)
    p1.items[0] * 100000 + p1.meta["k"] * 10000 + p2.items[0] * 100 + p2.meta["k"]
"#;
    std::fs::write(&main_path, main_src).expect("write main.spl");

    let api_ast = Parser::new(transient_api_src).parse().expect("parse api");
    let mut api_lowerer = Lowerer::with_module_resolver(ModuleResolver::new(root.clone(), src.clone()), transient_api_path);
    api_lowerer.set_strict_mode(false);
    let api_hir = api_lowerer.lower_module(&api_ast).expect("HIR api");
    let api_mir = mir::lower_to_mir(&api_hir).expect("MIR api");

    let main_ast = Parser::new(main_src).parse().expect("parse main");
    let mut main_lowerer = Lowerer::with_module_resolver(ModuleResolver::new(root, src), main_path);
    main_lowerer.set_strict_mode(false);
    let main_hir = main_lowerer.lower_module(&main_ast).expect("HIR main");
    assert!(main_hir.imported_function_names.contains("transient_promote"));
    assert!(main_hir.imported_function_names.contains("transient_heap_promote_v1"));
    assert!(main_hir.imported_function_names.contains("transient_adopt"));
    assert!(main_hir.imported_function_names.contains("transient_heap_adopt_v1"));

    let main_mir = mir::lower_to_mir(&main_hir).expect("MIR main");

    for fn_name in ["build_and_promote_one", "build_and_promote_v1", "exercise_adopt_and_rt"] {
        let func = main_mir
            .functions
            .iter()
            .find(|f| f.name == fn_name)
            .unwrap_or_else(|| panic!("missing {fn_name}"));
        let insts: Vec<&MirInst> = func.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
        let agg_copies = insts
            .iter()
            .filter(|i| matches!(i, MirInst::AggregateCopy { .. }))
            .count();
        let array_copies = insts.iter().filter(|i| is_call(i, "rt_array_copy")).count();
        let alloc_calls = insts.iter().filter(|i| is_call(i, "rt_alloc")).count();
        assert_eq!(agg_copies, 0, "{fn_name} must emit 0 AggregateCopy instructions: {insts:#?}");
        assert_eq!(array_copies, 0, "{fn_name} must emit 0 rt_array_copy calls: {insts:#?}");
        assert_eq!(alloc_calls, 0, "{fn_name} must emit 0 rt_alloc calls: {insts:#?}");
    }

    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&api_mir).expect("compile api_mir");
    jit.compile_module(&main_mir).expect("compile main_mir");
    let got = unsafe { jit.call_i64_void("main").expect("execute main") };
    assert_eq!(got, 41 * 100000 + 7 * 10000 + 53 * 100 + 9);
}
