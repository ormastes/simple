//! A dropped `Option<[S]>` / `Result<[S], E>` whose `Some` / `Ok` payload is
//! a FRESH array literal is freed at the caller: the variant is read while the
//! box is alive (`rt_enum_check_variant`), the box goes through the fail-closed
//! `rt_enum_release_fresh`, and only in the `Some` / `Ok` branch the payload
//! array is released (`rt_array_free`, plus a per-element loop when every
//! element is a block the array alone holds).
//!
//! Callee = every result leaf is `Some([..])` / `nil` or `Ok([..])` / `Err(..)`
//! where `[..]` is a non-empty literal of owned value-struct elements or of
//! primitives (`returned_struct_free::compute_fresh_wrapped_array_returns`).
//!
//! Caller = `val r = f(..)` read only by variant tests (`is_some`, `is_ok`, ...)
//! or a discarded `f(..)` statement. A bound payload (`if val Some(a) = r`,
//! `match`, `.unwrap()`, `?`) keeps everything in this change.
//!
//! Bug: doc/08_tracking/bug/native_array_drop_never_frees_2026-12-05.md

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::mir::{MirInst, Terminator};

const SOURCE: &str = r#"
struct Memo:
    length: i64

class Node:
    v: i64

var KEEP: [Memo] = []
var KEEP_OPT: [Memo]? = nil

fn make(n: i64) -> Memo:
    Memo(length: n)

# ---- fresh wrapped-array callees -----------------------------------------------------

fn find(n: i64) -> [Memo]?:
    if n > 0:
        return Some([Memo(length: n), make(n)])
    nil

fn load(n: i64) -> Result<[Memo], text>:
    if n < 0:
        return Err("neg")
    Ok([Memo(length: n), Memo(length: n + 1)])

fn load_code(n: i64) -> Result<[Memo], i64>:
    if n < 0:
        return Err(n)
    Ok([make(n)])

fn ints(n: i64) -> [i64]?:
    if n > 0:
        return Some([n, n + 1, n + 2])
    nil

fn ints_ok(n: i64) -> Result<[i64], text>:
    if n < 0:
        return Err("neg")
    Ok([n, n])

fn place_elems(m: Memo) -> [Memo]?:
    Some([m])

fn nodes(n: i64) -> [Node]?:
    Some([Node(v: n)])

# ---- NOT fresh callees ---------------------------------------------------------------

fn from_global() -> [Memo]?:
    Some(KEEP)

fn mixed_leaves(n: i64, a: [Memo]) -> [Memo]?:
    if n > 0:
        return Some([Memo(length: n)])
    Some(a)

fn empty_lit() -> [Memo]?:
    Some([])

# ---- positive callers ----------------------------------------------------------------

fn drop_some_test(n: i64) -> i64:
    val r = find(n)
    var k = 0
    if r.is_some():
        k = 1
    k

fn drop_early(n: i64) -> i64:
    val r = find(n)
    if n > 5:
        return 7
    if r.is_some():
        return 1
    0

fn drop_none_test(n: i64) -> bool:
    val r = find(n)
    r.is_none()

fn drop_ok_test(n: i64) -> bool:
    val r = load(n)
    r.is_ok()

fn drop_err_test(n: i64) -> bool:
    val r = load_code(n)
    r.is_err()

fn drop_prim(n: i64) -> bool:
    val r = ints(n)
    r.is_some()

fn drop_prim_ok(n: i64) -> bool:
    val r = ints_ok(n)
    r.is_ok()

fn drop_discarded(n: i64) -> i64:
    find(n)
    0

fn drop_discarded_ok(n: i64) -> i64:
    load(n)
    0

fn drop_in_loop(n: i64) -> i64:
    var i = 0
    var acc = 0
    while i < n:
        val r = find(i)
        if r.is_some():
            acc = acc + 1
        i = i + 1
    acc

fn drop_loop_break(n: i64) -> i64:
    var i = 0
    var acc = 0
    while i < n:
        val r = find(i)
        if i > 3:
            break
        if r.is_some():
            acc = acc + 1
        i = i + 1
    acc

fn take(o: [Memo]?) -> bool:
    o.is_some()

fn keep_passed(n: i64) -> bool:
    val r = find(n)
    take(r)

fn drop_class_buffer(n: i64) -> bool:
    val r = nodes(n)
    r.is_some()

# ---- negative callers ----------------------------------------------------------------

fn keep_if_val(n: i64) -> i64:
    val r = find(n)
    if val Some(a) = r:
        return a.len()
    0

fn keep_match(n: i64) -> i64:
    val r = find(n)
    match r:
        Some(a):
            a.len()
        nil:
            0

fn keep_unwrap(n: i64) -> i64:
    val r = find(n)
    r.unwrap().len()

fn keep_if_val_ok(n: i64) -> i64:
    val r = load(n)
    if val Ok(a) = r:
        return a.len()
    0

fn keep_match_result(n: i64) -> i64:
    val r = load(n)
    match r:
        Ok(a):
            a.len()
        Err(e):
            0

fn keep_try(n: i64) -> Result<i64, text>:
    val r = load(n)
    val a = r?
    Ok(a.len())

fn keep_returned(n: i64) -> [Memo]?:
    val r = find(n)
    r

fn keep_stored(n: i64) -> bool:
    val r = find(n)
    KEEP_OPT = r
    r.is_some()

fn keep_alias(n: i64) -> bool:
    val r = find(n)
    val s = r
    s.is_some()

fn keep_captured(n: i64) -> bool:
    val r = find(n)
    val f = \: r.is_some()
    f()

fn keep_place_elems(m: Memo) -> bool:
    val r = place_elems(m)
    r.is_some()

fn keep_from_global() -> bool:
    val r = from_global()
    r.is_some()

fn keep_mixed_leaves(n: i64, a: [Memo]) -> bool:
    val r = mixed_leaves(n, a)
    r.is_some()

fn keep_empty_lit() -> bool:
    val r = empty_lit()
    r.is_some()

fn keep_tail_value(n: i64) -> [Memo]?:
    find(n)
"#;

/// (`rt_array_free` calls, element-release loops, `rt_enum_release_fresh`
/// calls, `rt_enum_check_variant` calls) in the named function.
fn counts_in(func_name: &str) -> (usize, usize, usize, usize) {
    counts_in_source(SOURCE, func_name)
}

fn counts_in_source(source: &str, func_name: &str) -> (usize, usize, usize, usize) {
    let hir = parse_and_lower(source);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let funcs: Vec<_> = mir.functions.iter().filter(|f| f.name == func_name).collect();
    assert_eq!(funcs.len(), 1, "fixture must lower exactly one {func_name}");
    let calls = |name: &str| {
        funcs
            .iter()
            .flat_map(|f| f.blocks.iter())
            .flat_map(|b| b.instructions.iter())
            .filter(|i| matches!(i, MirInst::Call { target, .. } if target.name() == name))
            .count()
    };
    let loops = funcs
        .iter()
        .flat_map(|f| f.locals.iter())
        .filter(|l| l.name == "__array_release_index")
        .count();
    (
        calls("rt_array_free"),
        loops,
        calls("rt_enum_release_fresh"),
        calls("rt_enum_check_variant"),
    )
}

/// The variant gate is read before the box is released, in the same block;
/// that block touches no `rt_array_*` (a `None` / `Err` payload is never
/// read) and ends in a `Branch` on the gate's result.
fn gate_precedes_release(func_name: &str) -> bool {
    let hir = parse_and_lower(SOURCE);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let f = mir.functions.iter().find(|f| f.name == func_name).unwrap();
    f.blocks.iter().any(|b| {
        let calls: Vec<(&str, Option<_>)> = b
            .instructions
            .iter()
            .filter_map(|i| match i {
                MirInst::Call { target, dest, .. } => Some((target.name(), *dest)),
                _ => None,
            })
            .collect();
        // The gate is the LAST variant check before the release (`r.is_ok()`
        // itself may lower to an earlier `rt_enum_check_variant`).
        let Some(r) = calls.iter().position(|(n, _)| *n == "rt_enum_release_fresh") else {
            return false;
        };
        let Some(g) = calls[..r].iter().rposition(|(n, _)| *n == "rt_enum_check_variant") else {
            return false;
        };
        let payload_first = calls[..r].iter().any(|(n, _)| *n == "rt_enum_payload");
        let no_array = !calls.iter().any(|(n, _)| n.starts_with("rt_array_"));
        let branches_on_gate = matches!(b.terminator, Terminator::Branch { cond, .. } if Some(cond) == calls[g].1);
        g < r && payload_first && no_array && branches_on_gate
    })
}

// ---- POSITIVE ------------------------------------------------------------------------

#[test]
fn option_of_fresh_struct_array_is_freed_with_its_elements() {
    for name in ["drop_some_test", "drop_none_test", "drop_discarded", "drop_in_loop"] {
        let (af, loops, rel, _) = counts_in(name);
        assert_eq!((af, loops, rel), (1, 1, 1), "{name}");
        assert!(
            gate_precedes_release(name),
            "{name}: variant gate must be read before the box release"
        );
    }
    // two `return` edges + fall-through; a `break` edge + the loop-body list end
    for (name, n) in [("drop_early", 3), ("drop_loop_break", 2)] {
        let (af, loops, rel, _) = counts_in(name);
        assert_eq!((af, loops, rel), (n, n, n), "{name}");
    }
}

#[test]
fn result_ok_of_fresh_struct_array_is_freed_with_its_elements() {
    for name in ["drop_ok_test", "drop_err_test", "drop_discarded_ok"] {
        let (af, loops, rel, _) = counts_in(name);
        assert_eq!((af, loops, rel), (1, 1, 1), "{name}");
        assert!(
            gate_precedes_release(name),
            "{name}: variant gate must be read before the box release"
        );
    }
}

#[test]
fn primitive_payload_frees_the_buffer_only() {
    for name in ["drop_prim", "drop_prim_ok"] {
        let (af, loops, rel, _) = counts_in(name);
        assert_eq!((af, loops, rel), (1, 0, 1), "{name}");
        assert!(gate_precedes_release(name), "{name}");
    }
}

// ---- NEGATIVE ------------------------------------------------------------------------

#[test]
fn bound_or_escaping_payload_is_kept() {
    for name in [
        "keep_if_val",
        "keep_match",
        "keep_unwrap",
        "keep_if_val_ok",
        "keep_match_result",
        "keep_try",
        "keep_passed",
        "keep_returned",
        "keep_stored",
        "keep_alias",
        "keep_captured",
        "keep_tail_value",
    ] {
        let (af, loops, rel, _) = counts_in(name);
        assert_eq!((af, loops, rel), (0, 0, 0), "{name}");
    }
}

#[test]
fn callee_that_is_not_a_fresh_wrapped_array_is_kept() {
    for name in [
        "keep_place_elems",
        "keep_from_global",
        "keep_mixed_leaves",
        "keep_empty_lit",
        "drop_class_buffer",
    ] {
        let (af, loops, rel, _) = counts_in(name);
        assert_eq!((af, loops, rel), (0, 0, 0), "{name}");
    }
}

// ---- a user top-level `fn is_some` / `is_none` / `is_ok` -----------------------------
//
// On a `[S]?` receiver HIR keeps `r.is_some()` a `MethodCall`. Lowered as a bare
// `MethodCallStatic`, cranelift binds it to a user top-level fn of that name first,
// which can retain the box the caller then frees (use-after-free). The interpreter
// answers `is_some` / `is_none` on an optional with the builtin, so lowering must
// too; `is_ok` / `is_err` are not optional tests and stay an escape.

const USER_VARIANT_FN_PREFIX: &str = r#"
struct Memo:
    length: i64

var KEEP: [Memo]? = nil

fn find(n: i64) -> [Memo]?:
    if n > 0:
        return Some([Memo(length: n), Memo(length: n + 1)])
    nil
"#;

fn user_variant_fn_source(method: &str, result: &str) -> String {
    format!(
        "{USER_VARIANT_FN_PREFIX}\nfn {method}(o: [Memo]?) -> bool:\n    KEEP = o\n    {result}\n\nfn probe(n: i64) -> bool:\n    val r = find(n)\n    r.{method}()\n"
    )
}

fn probe_method_calls(source: &str, method: &str) -> (usize, usize) {
    let hir = parse_and_lower(source);
    let mir = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let f = mir.functions.iter().find(|f| f.name == "probe").unwrap();
    let insts = || f.blocks.iter().flat_map(|b| b.instructions.iter());
    let user = insts()
        .filter(|i| {
            matches!(i, MirInst::MethodCallStatic { func_name, .. } if func_name == method)
                || matches!(i, MirInst::Call { target, .. } if target.name() == method)
        })
        .count();
    let builtin_name = format!("rt_{method}");
    let builtin = insts()
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target.name() == builtin_name))
        .count();
    (user, builtin)
}

#[test]
fn optional_variant_test_uses_the_builtin_over_a_user_fn() {
    for (method, result) in [("is_some", "true"), ("is_none", "false")] {
        let source = user_variant_fn_source(method, result);
        let (user, builtin) = probe_method_calls(&source, method);
        assert_eq!(
            (user, builtin),
            (0, 1),
            "{method}: must lower to rt_{method}, never the user fn"
        );
        let (af, loops, rel, _) = counts_in_source(&source, "probe");
        assert_eq!((af, loops, rel), (1, 1, 1), "{method}");
    }
}

#[test]
fn result_style_test_on_an_optional_is_an_escape() {
    for method in ["is_ok", "is_err"] {
        let source = user_variant_fn_source(method, "true");
        let (af, loops, rel, _) = counts_in_source(&source, "probe");
        assert_eq!((af, loops, rel), (0, 0, 0), "{method}: a user fn may retain the box");
    }
}

// ---- a user top-level `fn rt_is_some` / `rt_is_none` / `rt_enum_check_variant` --------
//
// The release planner trusts these three names to read only the box. Codegen
// binds a call by name to a source-defined body first (cranelift
// `compile_call`, the `has_defined_local_function` branch): a module that
// defines one with a body hijacks every variant test lowering emits, including
// the planner's own `rt_enum_check_variant` gate, and the body may keep the box
// the caller then frees. Such a module frees no wrapped value. An `extern fn`
// declaration of the same name is still the runtime symbol and changes nothing.
// Todo 898 (c).

const USER_RT_PREFIX: &str = r#"
struct Memo:
    length: i64

var KEEP: [Memo]? = nil
var KEEP_RES: Result<[Memo], text> = Err("none")
var KEEP_ONE: Memo? = nil

fn find(n: i64) -> [Memo]?:
    if n > 0:
        return Some([Memo(length: n), Memo(length: n + 1)])
    nil

fn load(n: i64) -> Result<[Memo], text>:
    if n > 0:
        return Ok([Memo(length: n), Memo(length: n + 1)])
    Err("bad")

fn make_some(n: i64) -> Option<Memo>:
    if n > 0:
        return Some(Memo(length: n))
    None

fn probe_some(n: i64) -> bool:
    val r = find(n)
    r.is_some()

fn probe_none(n: i64) -> bool:
    val r = find(n)
    r.is_none()

fn probe_ok(n: i64) -> bool:
    val r = load(n)
    r.is_ok()

fn probe_struct(n: i64) -> bool:
    val r = make_some(n)
    r.is_some()
"#;

/// Every release the planner emits in `func_name`: (`rt_array_free`,
/// element loops, `rt_enum_release_fresh`).
fn releases(source: &str, func_name: &str) -> (usize, usize, usize) {
    let (af, loops, rel, _) = counts_in_source(source, func_name);
    (af, loops, rel)
}

#[test]
fn user_defined_rt_variant_test_disables_wrapped_releases() {
    let baseline = USER_RT_PREFIX.to_string();
    // Without a user definition every probe is released (sanity pin).
    assert_eq!(releases(&baseline, "probe_some"), (1, 1, 1));
    assert_eq!(releases(&baseline, "probe_none"), (1, 1, 1));
    assert_eq!(releases(&baseline, "probe_ok"), (1, 1, 1));
    assert_eq!(releases(&baseline, "probe_struct").2, 1);

    for user_fn in [
        "fn rt_is_some(o: [Memo]?) -> bool:\n    KEEP = o\n    true\n",
        "fn rt_is_none(o: [Memo]?) -> bool:\n    KEEP = o\n    false\n",
        "fn rt_enum_check_variant(o: Result<[Memo], text>, e: i64, d: i64) -> bool:\n    KEEP_RES = o\n    true\n",
    ] {
        let source = format!("{USER_RT_PREFIX}\n{user_fn}");
        for probe in ["probe_some", "probe_none", "probe_ok", "probe_struct"] {
            assert_eq!(
                releases(&source, probe),
                (0, 0, 0),
                "{probe} with a user `{}`: the body may keep the box",
                user_fn.lines().next().unwrap()
            );
        }
    }
}

#[test]
fn extern_rt_variant_test_declaration_keeps_wrapped_releases() {
    let source = format!("{USER_RT_PREFIX}\nextern fn rt_is_some(value: i64) -> bool\n");
    assert_eq!(releases(&source, "probe_some"), (1, 1, 1));
    assert_eq!(releases(&source, "probe_ok"), (1, 1, 1));
}

/// An `extern fn` declaration next to a same-named BODY does not make the
/// body the runtime: codegen still binds the body (`has_defined_local_function`),
/// so the module frees no wrapped value (review of todo 898 c).
#[test]
fn extern_declaration_beside_a_body_still_disables_wrapped_releases() {
    let source = format!(
        "{USER_RT_PREFIX}\nextern fn rt_is_some(value: i64) -> bool\n\nfn rt_is_some(o: [Memo]?) -> bool:\n    KEEP = o\n    true\n"
    );
    for probe in ["probe_some", "probe_ok", "probe_struct"] {
        assert_eq!(releases(&source, probe), (0, 0, 0), "{probe}");
    }
}
