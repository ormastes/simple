//! Differential (interpreter vs Cranelift JIT) & MIR copy-count tests for
//! `stored_array_copy_preexisting_mut_and_push_aliasing_2026-12-17`:
//!
//! 1. `g(b, b)` with overwritten `mut xs` and aliased by-value `ys` (arrays, structs, dicts)
//! 2. `h.absorb(h.items)` where `me` receiver and by-value arg alias (class & struct receivers)
//! 3. Reassigned `mut` parameter (`mut v: Box` passes; `mut xs: [i64]` blocked outside exclusive files)
//! 4. Pushing a value struct with an array field (`out.push(v)`) then mutating source or pushed slot

use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{CallTarget, MirInst};
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

fn run_interp(source: &str) -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let wrapped = format!("{source}\nmain = main()\n");
    let module = Parser::new(&wrapped).parse().expect("parse wrapped");
    interpreter::evaluate_module(&module.items).expect("interp eval") as i64
}

fn run_jit(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

fn assert_parity(name: &str, source: &str, expected: i64) {
    let interp = run_interp(source);
    let jit = run_jit(source);
    assert_eq!(interp, expected, "{name}: interpreter mismatch");
    assert_eq!(jit, expected, "{name}: JIT mismatch (interp={interp}, jit={jit})");
}

fn array_copies_in(source: &str, func_name: &str) -> usize {
    let ast = Parser::new(source).parse().expect("parse");
    let hir = hir::lower_lenient(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == func_name || f.name.ends_with(&format!(".{func_name}")))
        .unwrap_or_else(|| panic!("function {func_name} not found"));
    f.blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_copy")))
        .count()
}

#[test]
fn case1_aliased_mut_and_by_value_array_args() {
    let src = r#"
fn g(mut xs: [i64], ys: [i64]) -> i64:
    xs[0] = 3
    val seen = ys[0]
    xs = [9]
    seen * 100 + xs[0] * 10 + ys[0]

fn main() -> i64:
    var b = [2]
    g(b, b)
"#;
    assert_parity("case1_g_b_b", src, 292);
}

#[test]
fn case1_aliased_by_value_first_and_mut_second_and_value_struct() {
    let src_rev = r#"
fn g_rev(ys: [i64], mut xs: [i64]) -> i64:
    xs[0] = 3
    val seen = ys[0]
    xs = [9]
    seen * 100 + xs[0] * 10 + ys[0]

fn main() -> i64:
    var b = [2]
    g_rev(b, b)
"#;
    assert_parity("case1_g_rev_b_b", src_rev, 292);

    let src_struct = r#"
struct Box:
    data: [i64]

fn g_box(mut xs: Box, ys: Box) -> i64:
    xs.data[0] = 3
    val seen = ys.data[0]
    xs = Box(data: [9])
    seen * 100 + xs.data[0] * 10 + ys.data[0]

fn main() -> i64:
    var v = Box(data: [2])
    g_box(v, v)
"#;
    assert_parity("case1_g_box_v_v", src_struct, 292);
}

#[test]
fn case1_aliased_dict_args() {
    let src = r#"
fn g_dict(mut d1: Dict<text, i64>, d2: Dict<text, i64>) -> i64:
    d1["k"] = 3
    val seen = d2["k"]
    seen * 10 + d1["k"]

fn main() -> i64:
    var d = {"k": 2}
    g_dict(d, d)
"#;
    assert_parity("case1_g_dict", src, 23);
}

#[test]
fn case2_me_method_aliased_receiver_field_arg() {
    let src = r#"
class Holder:
    items: [i64]

impl Holder:
    me absorb(xs: [i64]) -> i64:
        self.items[0] = 3
        xs[0] * 100 + self.items[0] * 10 + self.items.len()

fn main() -> i64:
    var h = Holder(items: [2])
    h.absorb(h.items)
"#;
    assert_parity("case2_h_absorb_h_items", src, 231);
}

#[test]
fn case2_struct_receiver_and_aliased_class_handle() {
    let src_struct = r#"
struct StHolder:
    items: [i64]

impl StHolder:
    me absorb(xs: [i64]) -> i64:
        self.items[0] = 3
        xs[0] * 100 + self.items[0] * 10 + self.items.len()

fn main() -> i64:
    var h = StHolder(items: [2])
    h.absorb(h.items)
"#;
    assert_parity("case2_struct_absorb", src_struct, 231);

    let src_alias = r#"
class Holder:
    items: [i64]

impl Holder:
    me absorb(xs: [i64]) -> i64:
        self.items[0] = 3
        xs[0] * 100 + self.items[0] * 10 + self.items.len()

fn main() -> i64:
    var h = Holder(items: [2])
    var h2 = h
    h.absorb(h2.items)
"#;
    assert_parity("case2_aliased_class_handle", src_alias, 231);
}

#[test]
fn case3_reassigned_mut_struct_param_reaches_caller() {
    let src = r#"
struct Box:
    data: [i64]

fn reset_box(mut b: Box):
    b = Box(data: [7])

fn main() -> i64:
    var v = Box(data: [1])
    reset_box(v)
    v.data[0]
"#;
    assert_parity("case3_reset_mut_struct", src, 7);
}

#[test]
fn case3_reassigned_mut_array_param_reaches_caller() {
    let src = r#"
fn reset(mut xs: [i64]):
    xs = [7]

fn main() -> i64:
    var b = [1]
    reset(b)
    b[0]
"#;
    assert_parity("case3_reset_mut_array", src, 7);
}

#[test]
fn case3_reassigned_mut_array_grow_shrink_empty_and_alias_parity() {
    let src_grow = r#"
fn grow(mut xs: [i64]):
    xs = [7, 8, 9, 10, 11]

fn main() -> i64:
    var b = [1]
    grow(b)
    b.len() * 100 + b[0] * 10 + b[4] - 11
"#;
    assert_parity("case3_grow_mut_array", src_grow, 570);

    let src_shrink = r#"
fn shrink(mut xs: [i64]):
    xs = [7]

fn main() -> i64:
    var b = [1, 2, 3, 4, 5, 6]
    shrink(b)
    b.len() * 10 + b[0]
"#;
    assert_parity("case3_shrink_mut_array", src_shrink, 17);

    let src_empty = r#"
fn clear_rebind(mut xs: [i64]):
    xs = []

fn main() -> i64:
    var b = [1, 2, 3]
    clear_rebind(b)
    b.len()
"#;
    assert_parity("case3_empty_mut_array", src_empty, 0);

    let src_early_and_snapshot = r#"
fn rebind_early(mut xs: [i64], flag: bool) -> i64:
    var tmp = xs
    if flag:
        xs = [9, 10]
        return tmp[0] * 100 + xs[0] * 10 + xs.len()
    xs = xs
    tmp[0]

fn main() -> i64:
    var a = [2, 3]
    val r1 = rebind_early(a, true)
    var b = [4, 5]
    val r2 = rebind_early(b, false)
    r1 * 10000 + a[1] * 100 + r2 * 10 + b.len()
"#;
    assert_parity("case3_early_return_snapshot_and_self", src_early_and_snapshot, 2921042);

    let src_g_caller_writeback = r#"
fn g(mut xs: [i64], ys: [i64]) -> i64:
    xs[0] = 3
    val seen = ys[0]
    xs = [9]
    seen * 100 + xs[0] * 10 + ys[0]

fn main() -> i64:
    var b = [2]
    val res = g(b, b)
    res * 10 + b[0]
"#;
    assert_parity("case1_g_b_b_writeback_to_caller", src_g_caller_writeback, 2929);

    let src_g_rev_caller_writeback = r#"
fn g_rev(ys: [i64], mut xs: [i64]) -> i64:
    xs[0] = 3
    val seen = ys[0]
    xs = [9]
    seen * 100 + xs[0] * 10 + ys[0]

fn main() -> i64:
    var b = [2]
    val res = g_rev(b, b)
    res * 10 + b[0]
"#;
    assert_parity("case1_g_rev_b_b_writeback_to_caller", src_g_rev_caller_writeback, 2929);
}

#[test]
fn case4_push_value_struct_then_mutate_source_or_dest() {
    let src_mut_src = r#"
struct Box:
    data: [i64]

fn main() -> i64:
    var xs: [Box] = []
    var v = Box(data: [1, 2])
    xs.push(v)
    v.data[0] = 2
    xs[0].data[0] * 10 + v.data[0]
"#;
    assert_parity("case4_push_struct_mutate_src", src_mut_src, 12);

    let src_mut_dst = r#"
struct Box:
    data: [i64]

fn main() -> i64:
    var xs: [Box] = []
    var v = Box(data: [1, 2])
    xs.push(v)
    xs[0].data[0] = 2
    xs[0].data[0] * 10 + v.data[0]
"#;
    assert_parity("case4_push_struct_mutate_dst", src_mut_dst, 21);

    let src_assign = r#"
struct Box:
    data: [i64]

fn main() -> i64:
    var xs: [Box] = []
    var v = Box(data: [1, 2])
    xs = xs.push(v)
    v.data[0] = 2
    xs[0].data[0] * 10 + v.data[0]
"#;
    assert_parity("case4_push_struct_reassigned", src_assign, 12);
}

#[test]
fn prevention_read_only_aliased_calls_and_unmutated_push_keep_zero_copies() {
    let src = r#"
class Holder:
    items: [i64]
    tag: i64

impl Holder:
    me bump_tag(xs: [i64]) -> i64:
        self.tag = self.tag + 1
        xs[0] + self.items[0] + self.tag

fn sum_both(xs: [i64], ys: [i64]) -> i64:
    xs[0] + ys[0]

fn ro_call() -> i64:
    var b = [2]
    sum_both(b, b)

fn ro_method() -> i64:
    var h = Holder(items: [2], tag: 0)
    h.bump_tag(h.items)

struct Box:
    data: [i64]

fn ro_push() -> i64:
    var xs: [Box] = []
    val v = Box(data: [1, 2])
    xs.push(v)
    xs[0].data[0]
"#;
    assert_eq!(array_copies_in(src, "ro_call"), 0, "ro_call must emit 0 copies");
    assert_eq!(array_copies_in(src, "ro_method"), 0, "ro_method must emit 0 copies");
    assert_eq!(array_copies_in(src, "ro_push"), 0, "ro_push must emit 0 copies");
}
