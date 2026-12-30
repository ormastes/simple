//! Bug `seed_value_struct_param_copied_when_sibling_param_is_mut_2026-12-23`:
//!
//! `site_j_keeps_entry_copy` previously refused to elide the entry copy of a
//! read-only value-struct parameter whenever ANY sibling parameter was `mut`.
//! It must skip the entry copy when every `mut` sibling parameter's type is
//! provably disjoint from the struct's reachable mutable storage (e.g. a
//! primitive scalar, `text`, disjoint array element type, or disjoint struct),
//! while KEEPING the entry copy whenever a `mut` sibling can reach the struct
//! or any of its mutable fields (same struct, outer container, inner array,
//! shared mutable field type, or `Any`) so writes through an aliasing `mut`
//! parameter never show in the by-value struct parameter.
use simple_compiler::codegen::JitCompiler;
use simple_compiler::hir::lower;
use simple_compiler::interpreter;
use simple_compiler::mir::{lower_to_mir, MirInst};
use simple_parser::Parser;

const SOURCE: &str = r#"
struct Inner:
    v: i64

struct Big:
    tag: i64
    data: [i64]
    opt: i64?

struct DisjointOther:
    count: i64
    bytes: [u8]

struct Outer:
    inner: Inner
    extra: i64

struct SharedHolder:
    nums: [i64]

fn ro_helper(b: Big) -> i64:
    b.tag + b.data[0]

# --- Disjoint mut siblings: must ELIDE the entry copy of `b: Big` ---

fn read_with_mut_scalar(b: Big, mut acc: i64) -> i64:
    acc = acc + b.tag
    acc + b.data[0]

fn read_with_mut_u8_index(b: Big, mut out: [u8]) -> i64:
    out[0] = 7u8
    b.tag + b.data[0]

fn read_with_mut_u8_push(b: Big, mut out: [u8]) -> i64:
    out.push(9u8)
    b.tag + b.data[0]

fn read_with_mut_disjoint_struct(b: Big, mut o: DisjointOther) -> i64:
    o.count = o.count + 1
    b.tag + b.data[0]

fn read_with_mut_disjoint_struct_and_ro_call(b: Big, mut o: DisjointOther) -> i64:
    o.count = o.count + 1
    ro_helper(b)

# --- Aliasing mut siblings: must KEEP the entry copy ---

fn alias_same_struct(b: Big, mut other: Big) -> i64:
    other.tag = 999
    b.tag

fn alias_inner_array(b: Big, mut acc: [i64]) -> i64:
    acc[0] = 999
    b.data[0]

fn alias_outer_struct(s: Inner, mut o: Outer) -> i64:
    o.inner.v = 999
    s.v

fn alias_shared_array_holder(b: Big, mut h: SharedHolder) -> i64:
    h.nums[0] = 999
    b.data[0]

fn main() -> i64:
    val b = Big(tag: 10, data: [42, 7], opt: Some(3))
    var acc: i64 = 5
    if read_with_mut_scalar(b, acc) != 57:
        return 1
    var bytes: [u8] = [1u8, 2u8]
    if read_with_mut_u8_index(b, bytes) != 52:
        return 2
    if bytes[0] != 7u8:
        return 3
    if read_with_mut_u8_push(b, bytes) != 52:
        return 4
    if bytes.len() != 3:
        return 5
    var o = DisjointOther(count: 1, bytes: [4u8])
    if read_with_mut_disjoint_struct(b, o) != 52:
        return 6
    if o.count != 2:
        return 7
    if read_with_mut_disjoint_struct_and_ro_call(b, o) != 52:
        return 8
    if o.count != 3:
        return 9

    # Aliasing checks: writes through mut sibling MUST NOT show in by-value struct!
    var b_same = Big(tag: 11, data: [20], opt: None)
    if alias_same_struct(b_same, b_same) != 11:
        return 10
    if b_same.tag != 999:
        return 11

    var b_arr = Big(tag: 12, data: [33, 44], opt: None)
    if alias_inner_array(b_arr, b_arr.data) != 33:
        return 12
    if b_arr.data[0] != 999:
        return 13

    var out_s = Outer(inner: Inner(v: 77), extra: 1)
    if alias_outer_struct(out_s.inner, out_s) != 77:
        return 14
    if out_s.inner.v != 999:
        return 15

    var sh = SharedHolder(nums: [55])
    if alias_shared_array_holder(b, sh) != 42:
        return 16
    0
"#;

fn count_aggregate_copies(func_name: &str, type_name: &str) -> usize {
    let ast = Parser::new(SOURCE).parse().expect("fixture parses");
    let hir = lower(&ast).expect("fixture HIR lowers");
    let mir = lower_to_mir(&hir).expect("fixture MIR lowers");
    let funcs: Vec<_> = mir.functions.iter().filter(|f| f.name == func_name).collect();
    assert_eq!(funcs.len(), 1, "expected exactly one MIR function `{func_name}`");
    funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter(|inst| matches!(inst, MirInst::AggregateCopy { type_name: Some(n), .. } if n == type_name))
        .count()
}

#[test]
fn disjoint_mut_sibling_elides_entry_copy() {
    for func in [
        "read_with_mut_scalar",
        "read_with_mut_u8_index",
        "read_with_mut_u8_push",
        "read_with_mut_disjoint_struct",
        "read_with_mut_disjoint_struct_and_ro_call",
    ] {
        assert_eq!(
            count_aggregate_copies(func, "Big"),
            0,
            "{func} has only disjoint mut sibling(s) and must elide the Big entry copy"
        );
    }
}

#[test]
fn aliasing_mut_sibling_keeps_entry_copy() {
    for (func, ty) in [
        ("alias_same_struct", "Big"),
        ("alias_inner_array", "Big"),
        ("alias_outer_struct", "Inner"),
        ("alias_shared_array_holder", "Big"),
    ] {
        assert!(
            count_aggregate_copies(func, ty) >= 1,
            "{func} has a potentially aliasing mut sibling and must keep the {ty} entry copy"
        );
    }
}

#[test]
fn disjoint_and_aliasing_mut_sibling_jit_and_interpreter_parity() {
    let ast = Parser::new(SOURCE).parse().expect("fixture parses");
    let hir = lower(&ast).expect("fixture HIR lowers");
    let mir = lower_to_mir(&hir).expect("fixture MIR lowers");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir).expect("fixture compiles");
    // SAFETY: main takes no arguments and returns i64.
    let jit_rc = unsafe { jit.call_i64_void("main") }.expect("JIT main runs");
    assert_eq!(jit_rc, 0, "JIT main failed at step {jit_rc}");

    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let interp_src = format!("{SOURCE}\nmain = main()\n");
    let interp_ast = Parser::new(&interp_src).parse().expect("interp parses");
    let interp_rc = interpreter::evaluate_module(&interp_ast.items).expect("interp runs") as i64;
    assert_eq!(interp_rc, 0, "interpreter main failed at step {interp_rc}");
}
