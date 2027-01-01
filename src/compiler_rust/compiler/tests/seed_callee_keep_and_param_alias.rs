//! Integration and MIR copy-count tests for:
//! 1. `seed_kept_array_argument_shares_buffer_with_field_2026-12-30`
//! 2. `seed_array_and_option_parameter_share_caller_storage_2026-12-31`

use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{CallTarget, MirInst};
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

fn lower_hir(source: &str) -> hir::HirModule {
    let ast = Parser::new(source).parse().expect("parse");
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    lowerer.lower_module(&ast).expect("HIR")
}

fn count_calls(m: &mir::MirModule, fn_name: &str, callee: &str) -> usize {
    let func = m
        .functions
        .iter()
        .find(|f| f.name == fn_name || f.name.ends_with(&format!(".{fn_name}")))
        .unwrap_or_else(|| panic!("function `{fn_name}` not found"));
    func.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(callee)))
        .count()
}

fn run_interp(source: &str) -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let interp_src = format!("{source}\nmain = main()\n");
    let ast = Parser::new(&interp_src).parse().expect("parse for interpreter");
    interpreter::evaluate_module(&ast.items).expect("run interpreter") as i64
}

fn run_jit(source: &str) -> i64 {
    let hir = lower_hir(source);
    let mir = mir::lower_to_mir_jit(&hir).expect("JIT MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

#[test]
fn kept_array_argument_isolates_field_and_copies_once_in_callee() {
    let source = r#"
var M: [[u8]] = []

fn keep(b: [u8]) -> i64:
    if M.len() == 1 and M[0].len() == b.len() and M[0][0] == b[0]:
        return 1
    M = [b]
    0

fn rd(b: [u8]) -> i64:
    b[1].to_i64()

class Font:
    data: [u8]

    me plain():
        keep(self.data)

    me later_direct() -> i64:
        self.data[1].to_i64()

    me adv_direct() -> i64:
        val s = keep(self.data)
        s + self.later_direct()

    me later_call() -> i64:
        rd(self.data)

    me adv_call() -> i64:
        val s = keep(self.data)
        s + self.later_call()

fn main() -> i64:
    M = []
    var f1 = Font(data: [1u8, 7u8])
    f1.plain()
    M[0][1] = 9u8
    val p1 = f1.data[1].to_i64()

    M = []
    var f2 = Font(data: [2u8, 7u8])
    val _a2 = f2.adv_direct()
    M[0][1] = 9u8
    val p2 = f2.data[1].to_i64()

    M = []
    var f3 = Font(data: [3u8, 7u8])
    val _a3 = f3.adv_call()
    M[0][1] = 9u8
    val p3 = f3.data[1].to_i64()

    p1 * 100 + p2 * 10 + p3
"#;
    let hir = lower_hir(source);
    let mir_mod = mir::lower_to_mir(&hir).expect("MIR");
    assert_eq!(count_calls(&mir_mod, "keep", "rt_array_copy"), 1);
    assert_eq!(count_calls(&mir_mod, "Font.plain", "rt_array_copy"), 0);
    assert_eq!(count_calls(&mir_mod, "Font.adv_direct", "rt_array_copy"), 0);
    assert_eq!(count_calls(&mir_mod, "Font.adv_call", "rt_array_copy"), 0);
    let interp_val = run_interp(source);
    let jit_val = run_jit(source);
    assert_eq!(interp_val, 777);
    assert_eq!(jit_val, interp_val);
}

#[test]
fn readonly_array_and_option_params_preserve_entry_values_across_global_and_sibling_writes() {
    let source = r#"
struct S:
    n: i64

class Hold:
    arr: [i64]
    o: S?

var gh = Hold(arr: [3], o: Some(S(n: 3)))

fn hit():
    gh.arr[0] = 103
    gh.o!.n = 103

fn rd_arr(a: [i64]) -> i64:
    hit()
    a[0]

fn rd_opt(o: S?) -> i64:
    hit()
    o!.n

fn rd_sibling(h: Hold, a: [i64], o: S?) -> i64:
    h.arr[0] = 203
    h.o!.n = 303
    a[0] * 10 + o!.n

fn rd_before_hit(a: [i64], o: S?) -> i64:
    val v = a[0] + o!.n
    hit()
    v

fn main() -> i64:
    gh = Hold(arr: [3], o: Some(S(n: 3)))
    val r1 = rd_arr(gh.arr)
    gh = Hold(arr: [3], o: Some(S(n: 3)))
    val r2 = rd_opt(gh.o)
    var lh = Hold(arr: [4], o: Some(S(n: 5)))
    val r3 = rd_sibling(lh, lh.arr, lh.o)
    gh = Hold(arr: [3], o: Some(S(n: 3)))
    val r4 = rd_before_hit(gh.arr, gh.o)
    r1 * 10000 + r2 * 1000 + r3 * 10 + r4
"#;
    let hir = lower_hir(source);
    let mir_jit = mir::lower_to_mir_jit(&hir).expect("JIT MIR");

    // `rd_arr` copies `a` at entry and frees the private copy on exit in JIT;
    // `rd_before_hit` reads before `hit()`, so it makes zero entry copies.
    assert_eq!(count_calls(&mir_jit, "rd_arr", "rt_array_copy"), 1);
    assert_eq!(count_calls(&mir_jit, "rd_arr", "rt_array_free"), 1);
    assert_eq!(count_calls(&mir_jit, "rd_before_hit", "rt_array_copy"), 0);

    // r1=3, r2=3, r3=45, r4=6 => 30000 + 3000 + 450 + 6 = 33456
    let interp_val = run_interp(source);
    let jit_val = run_jit(source);
    assert_eq!(interp_val, 33456);
    assert_eq!(jit_val, interp_val);
}

#[test]
fn dead_local_move_and_memoized_sfnt_callers_plan_zero_caller_copies() {
    let source = r#"
struct SfntFont:
    blob: [u8]
    num_tables: i64

var _sfnt_parsed: [SfntFont] = []
var _raw_kept: [[u8]] = []

fn _parse_first_font(blob: [u8]) -> SfntFont?:
    if blob.len() < 4:
        return None
    Some(SfntFont(blob: blob, num_tables: blob[1].to_i64()))

fn parse_offset_table(blob: [u8]) -> SfntFont?:
    var i = 0
    while i < _sfnt_parsed.len():
        val known = _sfnt_parsed[i]
        if known.blob == blob:
            return Some(known)
        i = i + 1
    match _parse_first_font(blob):
        case Some(font):
            var kept = _sfnt_parsed
            kept.push(font)
            _sfnt_parsed = kept
            Some(font)
        case None:
            None

fn glyph_advance(blob: [u8]) -> i64:
    val f = parse_offset_table(blob)
    if f.is_some():
        return f!.num_tables + blob[0].to_i64()
    0

fn move_dead_local() -> i64:
    var fresh: [u8] = [4u8, 8u8]
    _raw_kept = [fresh]
    _raw_kept[0][1].to_i64()

fn main() -> i64:
    _sfnt_parsed = []
    _raw_kept = []
    var b: [u8] = [10u8, 12u8, 3u8, 4u8]
    val a1 = glyph_advance(b)
    val a2 = glyph_advance(b)
    var cached = _sfnt_parsed[0]
    cached.blob[1] = 99u8
    _sfnt_parsed[0] = cached
    val orig = b[1].to_i64()
    val moved = move_dead_local()
    a1 * 10000 + a2 * 100 + orig * 10 + moved
"#;
    let hir = lower_hir(source);
    let mir_mod = mir::lower_to_mir(&hir).expect("MIR");
    assert_eq!(count_calls(&mir_mod, "_parse_first_font", "rt_array_copy"), 0);
    assert_eq!(count_calls(&mir_mod, "glyph_advance", "rt_array_copy"), 0);
    assert_eq!(count_calls(&mir_mod, "move_dead_local", "rt_array_copy"), 0);

    // a1=22, a2=22, orig=12, moved=8 => 220000 + 2200 + 120 + 8 = 222328
    let interp_val = run_interp(source);
    let jit_val = run_jit(source);
    assert_eq!(interp_val, 222328);
    assert_eq!(jit_val, interp_val);
}

#[test]
fn mutually_recursive_branching_and_readonly_diamond_lower_without_blowup() {
    // Models exported_type_visibility_v1.spl (many mutually recursive branches
    // passing a struct/array parameter) plus a deep diamond of read-only helpers.
    let source = r#"
struct Sym:
    tag: i64

struct Tab:
    syms: [Sym]

struct Node:
    kind: i64
    items: [Node]

fn walk_list(tab: Tab, nodes: [Node], depth: i64) -> i64:
    var acc = 0
    for n in nodes:
        acc = acc + walk_node(tab, n, depth + 1)
    acc

fn walk_node(tab: Tab, node: Node, depth: i64) -> i64:
    if depth > 6:
        return 0
    if node.kind == 0: return tab.syms[0].tag
    if node.kind == 1: return walk_list(tab, node.items, depth)
    if node.kind == 2: return walk_list(tab, node.items, depth) + 1
    if node.kind == 3: return walk_list(tab, node.items, depth) + 2
    if node.kind == 4: return walk_list(tab, node.items, depth) + 3
    if node.kind == 5: return walk_list(tab, node.items, depth) + 4
    if node.kind == 6: return walk_list(tab, node.items, depth) + 5
    if node.kind == 7: return walk_list(tab, node.items, depth) + 6
    if node.kind == 8: return walk_list(tab, node.items, depth) + 7
    if node.kind == 9: return walk_list(tab, node.items, depth) + 8
    if node.kind == 10: return walk_list(tab, node.items, depth) + 9
    if node.kind == 11: return walk_list(tab, node.items, depth) + 10
    if node.kind == 12: return walk_list(tab, node.items, depth) + 11
    if node.kind == 13: return walk_list(tab, node.items, depth) + 12
    if node.kind == 14: return walk_list(tab, node.items, depth) + 13
    if node.kind == 15: return walk_list(tab, node.items, depth) + 14
    if node.kind == 16: return walk_list(tab, node.items, depth) + 15
    if node.kind == 17: return walk_list(tab, node.items, depth) + 16
    if node.kind == 18: return walk_list(tab, node.items, depth) + 17
    if node.kind == 19: return walk_list(tab, node.items, depth) + 18
    0

fn d0(a: [i64]) -> i64: a[0]
fn d1(a: [i64]) -> i64: d0(a) + d0(a)
fn d2(a: [i64]) -> i64: d1(a) + d1(a)
fn d3(a: [i64]) -> i64: d2(a) + d2(a)
fn d4(a: [i64]) -> i64: d3(a) + d3(a)
fn d5(a: [i64]) -> i64: d4(a) + d4(a)
fn d6(a: [i64]) -> i64: d5(a) + d5(a)
fn d7(a: [i64]) -> i64: d6(a) + d6(a)
fn d8(a: [i64]) -> i64: d7(a) + d7(a)
fn d9(a: [i64]) -> i64: d8(a) + d8(a)
fn d10(a: [i64]) -> i64: d9(a) + d9(a)

fn main() -> i64:
    val tab = Tab(syms: [Sym(tag: 7)])
    val leaf = Node(kind: 0, items: [])
    val root = Node(kind: 3, items: [leaf])
    val w = walk_node(tab, root, 0)
    val d = d10([1])
    w * 10000 + d
"#;
    let start = std::time::Instant::now();
    let hir = lower_hir(source);
    let mir_mod = mir::lower_to_mir(&hir).expect("MIR");
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_secs() < 10,
        "MIR lowering took {:?}, expected <10s (exponential callee-walk blowup)",
        elapsed
    );
    assert_eq!(count_calls(&mir_mod, "d10", "rt_array_copy"), 0);
    assert_eq!(count_calls(&mir_mod, "walk_node", "rt_array_copy"), 0);
    // w = 7 + 2 = 9, d = 2^10 = 1024 => 91024
    let jit_val = run_jit(source);
    assert_eq!(jit_val, 91024);
}
