//! Regression and copy-count tests for `stored_array_copy_preexisting_mut_and_push_aliasing_2026-12-17`:
//! - Case (1): Call-argument aliasing with a mutating sibling argument (`g(b, b)`,
//!   `rdw(b, b)`, `g_struct(s, s.data)`) without a trailing write in the caller.
//! - Case (2): `me` method receiver aliasing a by-value argument (`h.absorb(h.items)`,
//!   `h.absorb_struct(h.v)`), while keeping read-only `fn` methods and disjoint-field
//!   `me` methods (`h.bump_tag(h.items)`) at zero `rt_array_copy` emissions.
//! - Case (4): `xs.push(v); v.data[0] = 2` isolates pushed value-struct array fields.

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{CallTarget, MirInst};
use simple_compiler::{hir, mir};
use simple_parser::Parser;

const DEFS: &str = r#"
struct V:
    data: [i64]

struct S:
    data: [i64]

class H:
    items: [i64]
    tag: i64

impl H:
    me absorb(xs: [i64]) -> i64:
        self.items[0] = 3
        xs[0] * 100 + self.items[0] * 10 + self.items.len()

    fn read(xs: [i64]) -> i64:
        self.items[0] + xs[0]

    me bump_tag(xs: [i64]) -> i64:
        self.tag = self.tag + 1
        xs[0] + self.tag

class HV:
    v: V
    tag: i64

impl HV:
    me absorb_struct(x: V) -> i64:
        self.v.data[0] = 3
        x.data[0] * 100 + self.v.data[0] * 10 + self.v.data.len()

    me bump_tag_struct(x: V) -> i64:
        self.tag = self.tag + 1
        x.data[0] + self.tag

fn g(mut xs: [i64], ys: [i64]) -> i64:
    xs[0] = 3
    val seen = ys[0]
    xs = [9]
    seen * 100 + xs[0] * 10 + ys[0]

fn rdw(mut xs: [i64], ys: [i64]) -> i64:
    xs[0] = 3
    ys[0] * 10 + xs[0]

fn g_struct(mut s: S, xs: [i64]) -> i64:
    s.data[0] = 3
    xs[0] * 10 + s.data[0]
"#;

fn run(main_body: &str) -> i64 {
    let source = format!("{DEFS}\nfn main() -> i64:\n{main_body}");
    let ast = Parser::new(&source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

fn mir_copies_in(fn_defs: &str, fn_name: &str) -> usize {
    let source = format!("{DEFS}\n{fn_defs}\nfn main() -> i64:\n    0\n");
    let hir = parse_and_lower(&source);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == fn_name)
        .unwrap_or_else(|| panic!("function {fn_name} not found"));
    f.blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_array_copy")))
        .count()
}

#[test]
fn case1_g_b_b_overwritten_mut_copies_by_value_sibling() {
    let ans = run("    var b = [2]\n    g(b, b)\n");
    assert_eq!(ans, 292);
}

#[test]
fn case1_rdw_b_b_without_trailing_write_copies_by_value_sibling() {
    let ans = run("    var b = [2]\n    rdw(b, b)\n");
    assert_eq!(ans, 23);
}

#[test]
fn case1_g_struct_s_and_field_without_trailing_write_copies_field() {
    let ans = run("    var s = S(data: [2])\n    g_struct(s, s.data)\n");
    assert_eq!(ans, 23);
}

#[test]
fn case2_me_method_absorb_receiver_field_alias_copies_arg() {
    let ans = run("    var h = H(items: [2], tag: 0)\n    h.absorb(h.items)\n");
    assert_eq!(ans, 231);
}

#[test]
fn case2_me_method_absorb_struct_field_alias_copies_arg() {
    let ans = run("    var h = HV(v: V(data: [2]), tag: 0)\n    h.absorb_struct(h.v)\n");
    assert_eq!(ans, 231);
}

#[test]
fn case4_push_value_struct_then_mutate_source_isolates_pushed_copy() {
    let ans = run(concat!(
        "    var xs: [V] = []\n",
        "    var v = V(data: [1])\n",
        "    xs.push(v)\n",
        "    v.data[0] = 2\n",
        "    xs[0].data[0] * 10 + v.data[0]\n",
    ));
    assert_eq!(ans, 12);
}

#[test]
fn negative_controls_keep_zero_array_copies() {
    let defs = r#"
fn caller_non_aliasing() -> i64:
    var a = [2]
    var b = [4]
    g(a, b)

fn caller_readonly_method() -> i64:
    var h = H(items: [2], tag: 0)
    h.read(h.items)

fn caller_disjoint_me_method() -> i64:
    var h = H(items: [2], tag: 0)
    h.bump_tag(h.items)

fn caller_disjoint_me_struct_method() -> i64:
    var h = HV(v: V(data: [2]), tag: 0)
    h.bump_tag_struct(h.v)
"#;
    assert_eq!(mir_copies_in(defs, "caller_non_aliasing"), 0);
    assert_eq!(mir_copies_in(defs, "caller_readonly_method"), 0);
    assert_eq!(mir_copies_in(defs, "caller_disjoint_me_method"), 0);
    assert_eq!(mir_copies_in(defs, "caller_disjoint_me_struct_method"), 0);
}
