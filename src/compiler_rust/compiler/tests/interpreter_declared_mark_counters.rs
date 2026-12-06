//! Todo 896: re-binding a declared `T?` / narrow-int name allocates nothing
//! per iteration. A loop body's `val x: i64?` reuses its frame slot, so the
//! `DECLARED_WIDTH_KEY_INSERTS` counter (one per new key) does not grow with
//! the iteration count. One test in this binary: the counters are process
//! globals, so no other test may run beside it.

use std::sync::atomic::Ordering;

use simple_compiler::interpreter;
use simple_compiler::perf_counters::{self, DECLARED_WIDTH_KEY_INSERTS, DECLARED_WIDTH_TABLE_ALLOCS};
use simple_parser::Parser;

/// (result, key inserts, table allocs) of one run.
fn run_counted(src: &str) -> (i64, u64, u64) {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new(src).parse().expect("source must parse");
    let keys = DECLARED_WIDTH_KEY_INSERTS.load(Ordering::Relaxed);
    let tables = DECLARED_WIDTH_TABLE_ALLOCS.load(Ordering::Relaxed);
    let result = interpreter::evaluate_module(&module.items).expect("source must run") as i64;
    (
        result,
        DECLARED_WIDTH_KEY_INSERTS.load(Ordering::Relaxed) - keys,
        DECLARED_WIDTH_TABLE_ALLOCS.load(Ordering::Relaxed) - tables,
    )
}

/// Two typed names re-bound every iteration, plus two alternating blocks
/// that each bind their own typed name.
fn rebind_loop(iterations: i64) -> String {
    format!(
        "fn main() -> i64:
    var acc = 0
    var i = 0
    while i < {iterations}:
        val x: i64? = i
        val y: i32 = 2
        if x.is_some(): acc = acc + y
        if i >= 0:
            val a: i32 = 1
            acc = acc + a
        if i >= 0:
            val b: i64? = nil
            if b.is_none(): acc = acc + 1
        i = i + 1
    acc
main = main()
"
    )
}

/// One frame marking `n` distinct names (past the inline limit), then
/// reading them back.
fn many_names(n: usize) -> String {
    let mut src = String::from("fn main() -> i64:\n    var acc = 0\n");
    for k in 0..n {
        src.push_str(&format!("    val n{k}: i32 = {k}\n"));
    }
    for k in 0..n {
        src.push_str(&format!("    acc = acc + n{k}\n"));
    }
    src.push_str("    acc\nmain = main()\n");
    src
}

#[test]
fn loop_rebind_leaves_key_inserts_flat() {
    perf_counters::set_enabled(true);

    let (few, few_keys, few_tables) = run_counted(&rebind_loop(3));
    let (many, many_keys, many_tables) = run_counted(&rebind_loop(300));
    assert_eq!(few, 3 * 4);
    assert_eq!(many, 300 * 4);
    assert!(few_keys > 0, "the typed bindings must be recorded at all");
    assert_eq!(many_keys, few_keys, "key inserts must not grow with iterations");
    assert_eq!(many_tables, few_tables, "one table per frame, not per iteration");

    // Past the inline limit the frame switches to a map; values and the
    // per-name insert count stay exact.
    let (small_sum, small_keys, _) = run_counted(&many_names(10));
    let (sum, keys, _) = run_counted(&many_names(40));
    assert_eq!(small_sum, (0..10).sum::<i64>());
    assert_eq!(sum, (0..40).sum::<i64>());
    assert_eq!(keys, small_keys * 4, "small={small_keys} large={keys}");
}
