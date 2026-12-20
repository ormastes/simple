//! Every argument expression of a bare call is evaluated exactly once.
//!
//! An imported fn is registered more than once in `FUNCTION_OVERLOADS`, so a
//! bare call to it takes the Priority-4 overload probe, which evaluates the
//! arguments to score candidates. When no candidate scores -- a `u8` value
//! offered to an `i64` parameter fails `value_matches_type` -- the call fell
//! through to the flat-map Priority 5, which evaluated the argument
//! expressions AGAIN. A side-effecting argument such as `reader.read_u8()`
//! therefore ran twice: `reverse_reference_shard_decode_v1` read the byte
//! after the coverage tag and failed with `unknown_rr_coverage`.
//! Bug: doc/08_tracking/bug/seed_call_arg_double_eval_after_overload_probe_2026-11-28.md
use simple_compiler::interpreter;
use std::collections::HashSet;
use std::fs;
use tempfile::tempdir;

const LIB: &str = "pub class Ctr:\n    calls: i64\n\n    me fn next_byte() -> i64:\n        self.calls = self.calls + 1\n        val b: u8 = 7\n        b\n\npub enum Tag:\n    Seven\n\npub fn take_tag(tag: i64) -> i64:\n    tag\n\npub fn tag_of(tag: i64) -> Tag?:\n    if tag == 7: return Some(Tag.Seven)\n    None\n";

fn run_program(main: &str) -> Result<i32, String> {
    let dir = tempdir().unwrap();
    let pkg = dir.path().join("src").join("pkg");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("arg_once_lib.spl"), LIB).unwrap();
    let main_path = pkg.join("main.spl");
    fs::write(&main_path, main).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module =
        simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new()).unwrap();
    interpreter::set_current_file(Some(main_path.to_path_buf()));
    let result = interpreter::evaluate_module(&module.items);
    interpreter::set_current_file(None);
    result.map_err(|e| format!("{e:?}"))
}

#[test]
fn imported_fn_with_unscored_arg_evaluates_the_argument_once() {
    let main = "use arg_once_lib.{Ctr, take_tag}\n\nfn main() -> i64:\n    val c = Ctr(calls: 0)\n    val got = take_tag(c.next_byte())\n    c.calls * 100 + got\n";
    // Before the fix: calls == 2 -> 207.
    assert_eq!(run_program(main), Ok(107));
}

#[test]
fn option_returning_imported_fn_sees_the_first_value() {
    let main = "use arg_once_lib.{Ctr, Tag, tag_of}\n\nfn main() -> i64:\n    val c = Ctr(calls: 0)\n    val got = tag_of(c.next_byte())\n    val hit = if got.is_some(): 1 else: 0\n    c.calls * 10 + hit\n";
    assert_eq!(run_program(main), Ok(11));
}


#[test]
fn side_effecting_index_inside_an_argument_runs_once() {
    // Write-back place capture used to evaluate the index expression again.
    let main = "use arg_once_lib.{Ctr, take_tag}\n\nfn main() -> i64:\n    val c = Ctr(calls: 0)\n    val xs: [i64] = [5, 6, 7]\n    val got = take_tag(xs[c.next_byte() - 6])\n    c.calls * 100 + got\n";
    assert_eq!(run_program(main), Ok(106));
}

// `mut`-parameter write-back through an element whose index is a method call,
// a `len()` expression, or a nested index: the index runs once and the callee's
// mutation still reaches that element (local fn = AST path, imported fn =
// overload-probe path).
const WB_LIB: &str = "pub class Box:\n    n: i64\n\npub fn bump_imported(mut b: Box):\n    b.n = b.n + 10\n\npub fn push_imported(mut xs: [i64]):\n    xs.push(9)\n\npub fn push_after_imported(a: i64, mut xs: [i64]):\n    xs.push(9)\n";

const WB_MAIN_HEAD: &str = "use arg_once_lib.{Ctr}\nuse wb_lib.{Box, bump_imported, push_imported, push_after_imported}\n\nfn bump_local(mut b: Box):\n    b.n = b.n + 10\n\nfn push_local(mut xs: [i64]):\n    xs.push(9)\n\nfn push_after_local(a: i64, mut xs: [i64]):\n    xs.push(9)\n\nfn zero() -> i64:\n    0\n\nfn pair(a: i64, b: i64) -> i64:\n    a * 10 + b\n\n";

fn run_wb(body: &str) -> Result<i32, String> {
    let dir = tempdir().unwrap();
    let pkg = dir.path().join("src").join("pkg");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(pkg.join("arg_once_lib.spl"), LIB).unwrap();
    fs::write(pkg.join("wb_lib.spl"), WB_LIB).unwrap();
    let main_path = pkg.join("main.spl");
    fs::write(&main_path, format!("{WB_MAIN_HEAD}fn main() -> i64:\n{body}")).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module =
        simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new()).unwrap();
    interpreter::set_current_file(Some(main_path.to_path_buf()));
    let result = interpreter::evaluate_module(&module.items);
    interpreter::set_current_file(None);
    result.map_err(|e| format!("{e:?}"))
}

#[test]
fn mut_param_write_back_through_a_method_call_index() {
    for bump in ["bump_local", "bump_imported"] {
        let body = format!(
            "    val c = Ctr(calls: 0)\n    var boxes: [Box] = [Box(n: 0), Box(n: 0)]\n    {bump}(boxes[c.next_byte() - 6])\n    c.calls * 100 + boxes[1].n\n"
        );
        // calls == 1 and boxes[1].n == 10.
        assert_eq!(run_wb(&body), Ok(110), "{bump}");
    }
}

#[test]
fn mut_param_write_back_through_a_len_index() {
    for push in ["push_local", "push_imported"] {
        let body = format!(
            "    var g: [[i64]] = [[1], [2]]\n    {push}(g[g.len() - 1])\n    g[1].len() * 10 + g[0].len()\n"
        );
        assert_eq!(run_wb(&body), Ok(21), "{push}");
    }
}

#[test]
fn mut_param_write_back_through_a_nested_index() {
    for push in ["push_local", "push_imported"] {
        let body = format!(
            "    val ks: [text] = [\"b\"]\n    var m: Dict<text, [i64]> = {{\"a\": [1], \"b\": [2]}}\n    {push}(m[ks[0]])\n    m[\"b\"].len() * 10 + m[\"a\"].len()\n"
        );
        assert_eq!(run_wb(&body), Ok(21), "{push}");
    }
}

// Review repro: an earlier argument that is a call (`zero()`) must not cost
// the later element argument its `mut` write-back. Base gives 2.
#[test]
fn mut_param_write_back_survives_an_earlier_call_argument() {
    for push in ["push_after_local", "push_after_imported"] {
        let body = format!(
            "    var grid: [[i64]] = [[1], [2]]\n    {push}(zero(), grid[grid.len() - 1])\n    grid[1].len() * 10 + grid[0].len()\n"
        );
        assert_eq!(run_wb(&body), Ok(21), "{push}");
    }
}

// Arguments run left to right: `c.calls` is read before `xs[c.next_byte() - 6]`
// advances it, so pair sees 0 and index 1 -> 0 * 10 + 6, and calls == 1.
#[test]
fn arguments_evaluate_in_source_order() {
    let body = "    val c = Ctr(calls: 0)\n    val xs: [i64] = [5, 6, 7]\n    val got = pair(c.calls, xs[c.next_byte() - 6])\n    got * 10 + c.calls\n";
    assert_eq!(run_wb(body), Ok(61));
}

// A user `__getitem__` or operator overload inside an argument index must run
// once. The pure-index shortcut used to treat every `Index`/`Binary` as side
// effect free, so `resolve_place` ran the user method and the plain argument
// read ran it again (hits == 2). `struct` values dispatch these dunders; a
// module-level counter is the oracle.
// Bug: doc/08_tracking/bug/seed_call_arg_operator_index_may_run_twice_2026-11-30.md
const DUNDER_HEAD: &str = "var hits: i64 = 0\n\nstruct Idx:\n    base: i64\n    fn __getitem__(i: i64) -> i64:\n        hits = hits + 1\n        self.base + i\n\nstruct Num:\n    v: i64\n    fn __add__(other: Num) -> i64:\n        hits = hits + 1\n        self.v + other.v\n\nfn take(a: i64) -> i64:\n    a\n\nfn push_one(mut xs: [i64]):\n    xs.push(9)\n\n";

fn run_dunder(body: &str) -> Result<i32, String> {
    run_program(&format!("{DUNDER_HEAD}fn main() -> i64:\n{body}"))
}

#[test]
fn user_getitem_inside_an_argument_index_runs_once() {
    // take(xs[o[1]]) -> xs[1] == 6, hits == 1.
    let body = "    val o = Idx(base: 0)\n    val xs: [i64] = [5, 6, 7]\n    val got = take(xs[o[1]])\n    hits * 100 + got\n";
    assert_eq!(run_dunder(body), Ok(106));
}

#[test]
fn user_getitem_inside_a_mut_argument_index_runs_once_and_writes_back() {
    // push_one(g[o[1]]) grows g[1], hits == 1.
    let body = "    val o = Idx(base: 0)\n    var g: [[i64]] = [[1], [2]]\n    push_one(g[o[1]])\n    hits * 100 + g[1].len() * 10 + g[0].len()\n";
    assert_eq!(run_dunder(body), Ok(121));
}

#[test]
fn user_add_inside_an_argument_index_runs_once() {
    // take(xs[a + b]) -> xs[1] == 6, hits == 1.
    let body = "    val a = Num(v: 0)\n    val b = Num(v: 1)\n    val xs: [i64] = [5, 6, 7]\n    val got = take(xs[a + b])\n    hits * 100 + got\n";
    assert_eq!(run_dunder(body), Ok(106));
}

#[test]
fn user_add_inside_a_mut_argument_index_runs_once_and_writes_back() {
    let body = "    val a = Num(v: 0)\n    val b = Num(v: 1)\n    var g: [[i64]] = [[1], [2]]\n    push_one(g[a + b])\n    hits * 100 + g[1].len() * 10 + g[0].len()\n";
    assert_eq!(run_dunder(body), Ok(121));
}

#[test]
fn builtin_operator_and_field_indices_still_write_back() {
    // Scalar operands (locals and a field) keep the plain path and write back.
    let body = "    val o = Idx(base: 1)\n    val j = 0\n    var g: [[i64]] = [[1], [2], [3]]\n    push_one(g[o.base + j])\n    push_one(g[-j + 2])\n    hits * 100 + g[1].len() * 10 + g[2].len()\n";
    assert_eq!(run_dunder(body), Ok(22));
}
