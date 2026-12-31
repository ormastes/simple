//! Packed `[f64]` array lane: a literal bound to a slot declared `[f64]`, and
//! a read / write / push whose STATIC element type is exactly `f64`, lower to
//! `rt_array_new_with_cap_f64` and `rt_typed_f64_{at,set,push}` with raw
//! doubles — no per-element box.

use super::common::compile_to_mir;
use crate::mir::function::MirModule;
use crate::mir::{CallTarget, MirInst};

fn count(mir: &MirModule, pred: impl Fn(&MirInst) -> bool) -> usize {
    mir.functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter(|i| pred(i))
        .count()
}

fn calls(mir: &MirModule, name: &str) -> usize {
    count(mir, |i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(name)))
}

fn f64_lane_calls(mir: &MirModule) -> usize {
    ["rt_array_new_with_cap_f64", "rt_typed_f64_at", "rt_typed_f64_set", "rt_typed_f64_push"]
        .iter()
        .map(|name| calls(mir, name))
        .sum()
}

fn box_floats(mir: &MirModule) -> usize {
    count(mir, |i| matches!(i, MirInst::BoxFloat { .. }))
}

fn array_lits(mir: &MirModule) -> usize {
    count(mir, |i| matches!(i, MirInst::ArrayLit { .. }))
}

fn lower_with_lane(source: &str, lane: bool) -> MirModule {
    let mut parser = simple_parser::Parser::new(source);
    let ast = parser.parse().expect("parse failed");
    let hir_module = crate::hir::lower(&ast).expect("hir lower failed");
    crate::mir::lower_to_mir_with_word_lane(&hir_module, lane).expect("mir lower failed")
}

#[test]
fn f64_literal_allocates_packed_and_pushes_raw() {
    let mir = compile_to_mir("fn test():\n    val a: [f64] = [1.0, 2.5, 4.0]\n").unwrap();
    assert_eq!(calls(&mir, "rt_array_new_with_cap_f64"), 1);
    assert_eq!(calls(&mir, "rt_typed_f64_push"), 3);
    assert_eq!(box_floats(&mir), 0);
    assert_eq!(array_lits(&mir), 0);
}

#[test]
fn inferred_f64_binding_takes_the_lane() {
    let mir = compile_to_mir("fn test():\n    val a = [1.0, 2.5]\n").unwrap();
    assert_eq!(calls(&mir, "rt_array_new_with_cap_f64"), 1);
    assert_eq!(calls(&mir, "rt_typed_f64_push"), 2);
    assert_eq!(box_floats(&mir), 0);
}

#[test]
fn empty_declared_f64_literal_allocates_packed() {
    let mir = compile_to_mir("fn test():\n    var a: [f64] = []\n").unwrap();
    assert_eq!(calls(&mir, "rt_array_new_with_cap_f64"), 1);
    assert_eq!(array_lits(&mir), 0);
}

#[test]
fn f64_literal_assigned_to_a_declared_f64_slot_takes_the_lane() {
    let mir = compile_to_mir("fn test():\n    var a: [f64] = []\n    a = [1.0, 2.5]\n").unwrap();
    assert_eq!(calls(&mir, "rt_array_new_with_cap_f64"), 2);
    assert_eq!(calls(&mir, "rt_typed_f64_push"), 2);
    assert_eq!(box_floats(&mir), 0);
}

#[test]
fn f64_literal_outside_a_declared_slot_stays_boxed() {
    // Call argument, return value: no declared `[f64]` binding at the literal.
    let mir = compile_to_mir(
        "fn take(a: [f64]) -> f64:\n    return a[0]\nfn make() -> [f64]:\n    return [3.0]\nfn test() -> f64:\n    return take([1.0, 2.5])\n",
    )
    .unwrap();
    assert_eq!(calls(&mir, "rt_array_new_with_cap_f64"), 0);
    assert_eq!(calls(&mir, "rt_typed_f64_push"), 0);
    assert_eq!(box_floats(&mir), 3);
}

#[test]
fn f64_literal_bound_to_an_any_slot_stays_boxed() {
    // The literal's own type is `[f64]`, the DECLARED slot is `[any]`: a later
    // non-float push must not meet a packed array.
    let mir = compile_to_mir("fn test():\n    val a: [any] = [1.0, 2.0]\n").unwrap();
    assert_eq!(f64_lane_calls(&mir), 0);
    assert_eq!(box_floats(&mir), 2);
}

#[test]
fn f64_index_read_is_one_raw_typed_call() {
    let mir = compile_to_mir("fn test(a: [f64], i: i64) -> f64:\n    return a[i]\n").unwrap();
    assert_eq!(calls(&mir, "rt_typed_f64_at"), 1);
    assert_eq!(calls(&mir, "rt_array_get"), 0);
    assert_eq!(calls(&mir, "rt_index_get"), 0);
    assert_eq!(count(&mir, |i| matches!(i, MirInst::UnboxFloat { .. })), 0);
    assert_eq!(count(&mir, |i| matches!(i, MirInst::BoxInt { .. })), 0);
}

#[test]
fn f64_index_write_is_one_raw_typed_call() {
    let mir = compile_to_mir("fn test(i: i64, v: f64):\n    var a: [f64] = [1.0]\n    a[i] = v\n").unwrap();
    assert_eq!(calls(&mir, "rt_typed_f64_set"), 1);
    assert_eq!(calls(&mir, "rt_index_set"), 0);
    assert_eq!(calls(&mir, "rt_array_set"), 0);
    assert_eq!(box_floats(&mir), 0);
    assert_eq!(count(&mir, |i| matches!(i, MirInst::BoxInt { .. })), 0);
}

/// Codegen reads the missing `dest` as "the assignment `a[i] = v`" and stops the
/// program when the writer wrote nothing; an unread `a.set(i, v)` answers false.
#[test]
fn only_the_index_assignment_has_no_dest() {
    let without_dest = |source: &str| {
        let mir = compile_to_mir(source).unwrap();
        assert_eq!(calls(&mir, "rt_typed_f64_set"), 1);
        count(&mir, |i| {
            matches!(i, MirInst::Call { dest: None, target, .. }
                if target == &CallTarget::from_name("rt_typed_f64_set"))
        })
    };
    assert_eq!(without_dest("fn test(i: i64, v: f64):\n    var a: [f64] = [1.0]\n    a[i] = v\n"), 1);
    assert_eq!(without_dest("fn test(i: i64, v: f64):\n    var a: [f64] = [1.0]\n    a.set(i, v)\n"), 0);
}

#[test]
fn integer_literal_stored_into_f64_array_is_a_raw_double() {
    let mir = compile_to_mir("fn test():\n    var a: [f64] = [1.0]\n    a[0] = 3\n").unwrap();
    assert_eq!(calls(&mir, "rt_typed_f64_set"), 1);
    assert_eq!(calls(&mir, "rt_index_set"), 0);
    assert_eq!(count(&mir, |i| matches!(i, MirInst::ConstFloat { value, .. } if *value == 3.0)), 1);
}

#[test]
fn f64_push_statement_and_expression_are_raw_typed_calls() {
    let mir = compile_to_mir("fn test(v: f64):\n    var a: [f64] = []\n    a.push(v)\n").unwrap();
    assert_eq!(calls(&mir, "rt_typed_f64_push"), 1);
    assert_eq!(calls(&mir, "rt_array_push"), 0);
    assert_eq!(box_floats(&mir), 0);

    let mir =
        compile_to_mir("fn test(v: f64) -> [f64]:\n    var a: [f64] = []\n    val b = a.push(v)\n    return b\n").unwrap();
    assert_eq!(calls(&mir, "rt_typed_f64_push"), 1);
    assert_eq!(calls(&mir, "rt_array_push"), 0);
    assert_eq!(box_floats(&mir), 0);
}

#[test]
fn f64_compound_assignment_reads_and_writes_through_the_lane() {
    let mir = compile_to_mir("fn test(v: f64):\n    var a: [f64] = [1.0]\n    a[0] += v\n").unwrap();
    assert_eq!(calls(&mir, "rt_typed_f64_at"), 1);
    assert_eq!(calls(&mir, "rt_typed_f64_set"), 1);
    assert_eq!(box_floats(&mir), 0);
}

#[test]
fn f64_for_in_reads_through_the_lane() {
    let mir =
        compile_to_mir("fn test(a: [f64]) -> f64:\n    var s = 0.0\n    for x in a:\n        s = s + x\n    return s\n").unwrap();
    assert_eq!(calls(&mir, "rt_typed_f64_at"), 1);
    assert_eq!(calls(&mir, "rt_array_get"), 0);
    assert_eq!(count(&mir, |i| matches!(i, MirInst::UnboxFloat { .. })), 0);
}

#[test]
fn nested_f64_array_types_only_the_leaf() {
    let mir = compile_to_mir("fn test(m: [[f64]]) -> f64:\n    return m[0][1]\n").unwrap();
    assert_eq!(calls(&mir, "rt_typed_f64_at"), 1);
    assert_eq!(calls(&mir, "rt_array_get"), 1);

    // The leaves of a nested literal are not bound to a declared `[f64]` slot:
    // they stay boxed, and the typed read falls back at run time.
    let mir = compile_to_mir("fn test():\n    val m = [[1.0, 2.0], [3.0, 4.0]]\n").unwrap();
    assert_eq!(f64_lane_calls(&mir), 0);
    assert_eq!(box_floats(&mir), 4);
}

#[test]
fn i64_array_is_unchanged() {
    let mir = compile_to_mir(
        "fn test(v: i64) -> i64:\n    var a = [10, 20]\n    a[0] = v\n    a.push(v)\n    return a[1]\n",
    )
    .unwrap();
    assert_eq!(f64_lane_calls(&mir), 0);
    assert_eq!(calls(&mir, "rt_typed_words_i64_at"), 1);
    assert_eq!(calls(&mir, "rt_typed_words_i64_set"), 1);
}

#[test]
fn any_array_is_unchanged() {
    let mir = compile_to_mir(
        "fn test(v: f64):\n    var a: [any] = [1.0]\n    a[0] = v\n    a.push(v)\n    val x = a[0]\n",
    )
    .unwrap();
    assert_eq!(f64_lane_calls(&mir), 0);
    assert!(box_floats(&mir) >= 3, "an `any` slot still receives a boxed float");
}

#[test]
fn f32_array_is_unchanged() {
    let mir = compile_to_mir(
        "fn test(v: f32) -> f32:\n    var a: [f32] = [v]\n    a[0] = v\n    a.push(v)\n    return a[0]\n",
    )
    .unwrap();
    assert_eq!(f64_lane_calls(&mir), 0);
}

#[test]
fn any_value_into_f64_array_is_checked_before_the_raw_store() {
    // HIR wraps an `any` written into a `[f64]` in
    // `rt_float_array_numeric_input`, which accepts only runtime float values
    // and traps (exit 70) on integers behind `any` and all other non-floats
    // (decided 2026-12-25, Fable). Only that checked f64 reaches the raw
    // store, so the runtime still decides; the boxed generic store is gone.
    let mir = compile_to_mir("fn test(a: [f64], v: any):\n    var b = a\n    b[0] = v\n    b.push(v)\n").unwrap();
    assert_eq!(calls(&mir, "rt_float_array_numeric_input"), 2);
    assert_eq!(calls(&mir, "rt_typed_f64_set"), 1);
    assert_eq!(calls(&mir, "rt_typed_f64_push"), 1);
}

#[test]
fn large_repeated_f64_literal_stays_one_repeat_call() {
    let n = super::super::lowering_expr_collection::ARRAY_LITERAL_REPEAT_MIN + 1;
    let elems = vec!["0.5"; n].join(", ");
    let mir = compile_to_mir(&format!("fn test():\n    val a: [f64] = [{elems}]\n")).unwrap();
    assert_eq!(calls(&mir, "rt_array_repeat"), 1);
    assert_eq!(f64_lane_calls(&mir), 0);
}

#[test]
fn lane_off_emits_no_f64_lane_symbols() {
    // Freestanding/WASM runtimes do not define rt_typed_f64_*.
    let source = "fn test(v: f64) -> f64:\n    var a: [f64] = [1.0, 2.0]\n    a[0] = v\n    a.push(v)\n    for x in a:\n        val y = x\n    return a[1]\n";
    assert_eq!(f64_lane_calls(&lower_with_lane(source, true)), 7);
    let off = lower_with_lane(source, false);
    assert_eq!(f64_lane_calls(&off), 0);
    assert_eq!(box_floats(&off), 4);
}

#[test]
fn integer_literal_pushed_into_f64_array_is_a_raw_double() {
    let mir = compile_to_mir("fn test():\n    var a: [f64] = []\n    a.push(3)\n    val b = a.push(-4)\n").unwrap();
    assert_eq!(calls(&mir, "rt_typed_f64_push"), 2);
    assert_eq!(calls(&mir, "rt_array_push"), 0);
    assert_eq!(count(&mir, |i| matches!(i, MirInst::ConstFloat { value, .. } if *value == 3.0 || *value == -4.0)), 2);
    assert_eq!(count(&mir, |i| matches!(i, MirInst::BoxInt { .. })), 0);
}

#[test]
fn integer_literal_inserted_into_f64_array_is_a_boxed_float() {
    // `insert` splices a one-element boxed array, so the item is boxed; an
    // int literal into a `[f64]` is the float constant (owner decision
    // 2026-11-13), on a local and on a parameter receiver, lane on or off.
    let source = "fn test(p: [f64]) -> [f64]:\n    var a: [f64] = [1.0]\n    val b = a.insert(0, 5)\n    return p.insert(1, -2)\n";
    for lane in [true, false] {
        let mir = lower_with_lane(source, lane);
        assert_eq!(count(&mir, |i| matches!(i, MirInst::BoxInt { .. })), 0, "lane {lane}");
        assert_eq!(
            count(&mir, |i| matches!(i, MirInst::ConstFloat { value, .. } if *value == 5.0 || *value == -2.0)),
            2,
            "lane {lane}"
        );
    }
}

/// Joining two lists needs a check only where the argument may be no list, or
/// may put something else than a float into a list of floats.
#[test]
fn concat_is_checked_only_where_the_types_leave_it_open() {
    for (left, right, checked) in [
        ("[f64]", "[i64]", 1),
        ("[f64]", "[text]", 1),
        ("[f64]", "any", 1),
        ("[i64]", "any", 1),
        ("[f64]", "[f64]", 0),
        ("[i64]", "[i64]", 0),
    ] {
        let source = format!("fn join(a: {left}, b: {right}) -> {left}:\n    a.concat(b)\n");
        let mir = compile_to_mir(&source).unwrap();
        assert_eq!(calls(&mir, "rt_array_concat_checked"), checked, "{left} {right}");
        assert_eq!(calls(&mir, "rt_array_concat"), 1 - checked, "{left} {right}");
    }
}

#[test]
fn concat_with_a_known_scalar_is_a_lowering_error() {
    for argument in ["\"ab\"", "5", "2.5", "true"] {
        let source = format!("fn join(a: [i64]) -> [i64]:\n    a.concat({argument})\n");
        let ast = simple_parser::Parser::new(&source).parse().expect("parse failed");
        let error = crate::hir::lower(&ast).expect_err(argument).to_string();
        assert!(error.contains("concat expects an array argument"), "{argument}: {error}");
    }
}

#[test]
fn f64_repeat_in_declared_and_inferred_slots_uses_packed_lane() {
    for source in [
        "fn test(n: i64):\n    var a: [f64] = [1.0; n]\n",
        "fn test(n: i64):\n    val a = [1.0; n]\n",
        "fn test(n: i64, v: f64):\n    var a: [f64] = [v; n]\n",
        "fn test(n: i64):\n    var a: [f64] = []\n    a = [1.0; n]\n",
        "fn test():\n    var a: [f64] = [1.0; 300]\n",
        "fn test(v: f64):\n    var a: [f64] = [v; 300]\n",
    ] {
        let mir = compile_to_mir(source).unwrap();
        assert!(calls(&mir, "rt_array_new_with_cap_f64") >= 1, "{source}");
        assert_eq!(calls(&mir, "rt_typed_f64_push"), 1, "{source}");
        assert_eq!(calls(&mir, "rt_array_repeat"), 0, "{source}");
        assert_eq!(box_floats(&mir), 0, "{source}");
    }
}

#[test]
fn f64_repeat_in_struct_field_and_return_uses_packed_lane() {
    let source = concat!(
        "struct DepthBuf:\n",
        "    zbuf: [f64]\n",
        "fn empty_depth(n: i64) -> [f64]:\n",
        "    [1.0; n]\n",
        "fn explicit_depth(n: i64) -> [f64]:\n",
        "    return [1.0; n]\n",
        "fn make_buf(n: i64) -> DepthBuf:\n",
        "    DepthBuf(zbuf: [1.0; n])\n",
    );
    let mir = compile_to_mir(source).unwrap();
    assert_eq!(calls(&mir, "rt_array_new_with_cap_f64"), 3);
    assert_eq!(calls(&mir, "rt_typed_f64_push"), 3);
    assert_eq!(calls(&mir, "rt_array_repeat"), 0);
    assert_eq!(box_floats(&mir), 0);
}

#[test]
fn f64_repeat_bound_to_any_slot_or_return_stays_boxed() {
    let source = concat!(
        "struct AnyHolder:\n",
        "    items: [any]\n",
        "fn make_any(n: i64) -> [any]:\n",
        "    [1.0; n]\n",
        "fn test(n: i64):\n",
        "    var a: [any] = [1.0; n]\n",
        "    val h = AnyHolder(items: [1.0; n])\n",
    );
    let mir = compile_to_mir(source).unwrap();
    assert_eq!(f64_lane_calls(&mir), 0);
    assert_eq!(calls(&mir, "rt_array_repeat"), 3);
    assert_eq!(box_floats(&mir), 3);
}

#[test]
fn f64_repeat_lane_off_stays_boxed() {
    let source = "fn empty_depth(n: i64) -> [f64]:\n    val a: [f64] = [1.0; n]\n    return [1.0; n]\n";
    let off = lower_with_lane(source, false);
    assert_eq!(f64_lane_calls(&off), 0);
    assert_eq!(calls(&off, "rt_array_repeat"), 2);
}

#[test]
fn f64_repeat_in_fn_return_if_branches_uses_packed_lane() {
    let source = concat!(
        "fn empty_depth_if(c: bool, n: i64) -> [f64]:\n",
        "    if c:\n",
        "        val d = 1\n",
        "        [1.0; n]\n",
        "    else:\n",
        "        val d = 2\n",
        "        [2.0; n]\n",
    );
    let mir = compile_to_mir(source).unwrap();
    assert_eq!(calls(&mir, "rt_array_new_with_cap_f64"), 2);
    assert_eq!(calls(&mir, "rt_typed_f64_push"), 2);
    assert_eq!(calls(&mir, "rt_array_repeat"), 0);
    assert_eq!(box_floats(&mir), 0);
}

#[test]
fn f64_repeat_in_non_return_if_blocks_and_lambdas_stays_boxed() {
    let source = concat!(
        "fn take_any(xs: [any]):\n",
        "    val n = xs.len()\n",
        "fn make_any_ret(cond: bool, n: i64) -> [any]:\n",
        "    return if cond:\n",
        "        val dummy = 1\n",
        "        [1.0; n]\n",
        "    else:\n",
        "        val dummy = 2\n",
        "        [2.0; n]\n",
        "fn test(cond: bool, n: i64) -> [f64]:\n",
        "    var a: [any] = if cond:\n",
        "        val dummy = 1\n",
        "        [1.0; n]\n",
        "    else:\n",
        "        val dummy = 2\n",
        "        [1.0; 300]\n",
        "    a = if cond:\n",
        "        val dummy = 3\n",
        "        [1.0; n]\n",
        "    else:\n",
        "        val dummy = 4\n",
        "        [2.0; n]\n",
        "    take_any(if cond: [1.0; n] else: [2.0; n])\n",
        "    var d: [any] = match cond:\n",
        "        case true:\n",
        "            val dummy = 5\n",
        "            [1.0; n]\n",
        "        case _:\n",
        "            val dummy = 6\n",
        "            [2.0; n]\n",
        "    val mk = \\k: [1.0; k]\n",
        "    val _ignored = mk(n)\n",
        "    [1.0; n]\n",
    );
    let mir = compile_to_mir(source).unwrap();
    // Only the genuine top-level function return `[1.0; n]` in `test` takes the packed lane.
    assert_eq!(calls(&mir, "rt_array_new_with_cap_f64"), 1);
    assert_eq!(calls(&mir, "rt_typed_f64_push"), 1);
    // All 11 non-return / `[any]` / `match` / lambda repeats stay boxed via `rt_array_repeat`.
    assert_eq!(calls(&mir, "rt_array_repeat"), 11);
}
