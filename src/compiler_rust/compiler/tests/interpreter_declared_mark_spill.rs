//! Todo 926: a frame with more than 16 distinct typed `T?` names keeps one
//! key per name. Two sibling blocks of 12 typed names each never hold more
//! than 16 live marks at once, so the inline table used to reuse dead slots
//! and evict the other block's keys: every iteration re-allocated them. The
//! values (`Some` / `None` presence and payloads) must be identical either
//! way. One test in this binary: the counters are process globals.

use std::sync::atomic::Ordering;

use simple_compiler::interpreter;
use simple_compiler::perf_counters::{self, DECLARED_WIDTH_KEY_INSERTS};
use simple_parser::Parser;

/// (result, key inserts) of one run.
fn run_counted(src: &str) -> (i64, u64) {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new(src).parse().expect("source must parse");
    let keys = DECLARED_WIDTH_KEY_INSERTS.load(Ordering::Relaxed);
    let result = interpreter::evaluate_module(&module.items).expect("source must run") as i64;
    (result, DECLARED_WIDTH_KEY_INSERTS.load(Ordering::Relaxed) - keys)
}

/// `val <p>k: i64? = None | Some(i * mul + k)` for k in 0..n, then each read
/// back through `is_some` / `unwrap` / `is_none`.
fn typed_block(src: &mut String, indent: &str, p: &str, n: usize, modulo: i64, mul: i64) {
    for k in 0..n {
        src.push_str(&format!(
            "{indent}val {p}{k}: i64? = if (i + {k}) % {modulo} == 0: None else: Some(i * {mul} + {k})\n"
        ));
    }
    for k in 0..n {
        src.push_str(&format!(
            "{indent}if {p}{k}.is_some():\n{indent}    total = total + {p}{k}.unwrap()\n"
        ));
        src.push_str(&format!("{indent}if {p}{k}.is_none():\n{indent}    nones = nones + 1\n"));
    }
}

fn expected(iterations: i64, n: i64, modulo: i64, mul: i64) -> (i64, i64) {
    let (mut total, mut nones) = (0, 0);
    for i in 0..iterations {
        for k in 0..n {
            if (i + k) % modulo == 0 {
                nones += 1;
            } else {
                total += i * mul + k;
            }
        }
    }
    (total, nones)
}

const HEAD: &str = "fn main() -> i64:\n    var total = 0\n    var nones = 0\n    var i = 0\n";
const TAIL: &str = "        i = i + 1\n    total * 1000 + nones\nmain = main()\n";

/// 20 typed names live together in one loop body.
fn straight_loop(iterations: i64) -> String {
    let mut src = format!("{HEAD}    while i < {iterations}:\n");
    typed_block(&mut src, "        ", "o", 20, 3, 1);
    src.push_str(TAIL);
    src
}

/// Two sibling blocks of 12 typed names each (24 distinct, <= 16 live).
fn sibling_loop(iterations: i64) -> String {
    let mut src = format!("{HEAD}    while i < {iterations}:\n        if i >= 0:\n");
    typed_block(&mut src, "            ", "a", 12, 3, 1);
    src.push_str("        if i >= 0:\n");
    typed_block(&mut src, "            ", "c", 12, 5, 2);
    src.push_str(TAIL);
    src
}

#[test]
fn spilled_typed_optionals_keep_values_and_one_key_per_name() {
    perf_counters::set_enabled(true);

    let mut straight_keys = Vec::new();
    let mut sibling_keys = Vec::new();
    for iterations in [3, 300] {
        let (total, nones) = expected(iterations, 20, 3, 1);
        let (result, keys) = run_counted(&straight_loop(iterations));
        assert_eq!(result, total * 1000 + nones, "straight loop, {iterations} iterations");
        straight_keys.push(keys);

        let (ta, na) = expected(iterations, 12, 3, 1);
        let (tc, nc) = expected(iterations, 12, 5, 2);
        let (result, keys) = run_counted(&sibling_loop(iterations));
        assert_eq!(result, (ta + tc) * 1000 + na + nc, "sibling blocks, {iterations} iterations");
        sibling_keys.push(keys);
    }
    assert!(straight_keys[0] >= 20, "every typed name is recorded: {straight_keys:?}");
    assert_eq!(straight_keys[0], straight_keys[1], "straight loop: key inserts flat in iterations");
    assert!(sibling_keys[0] >= 24, "every typed name is recorded: {sibling_keys:?}");
    assert_eq!(sibling_keys[0], sibling_keys[1], "sibling blocks: key inserts flat in iterations");
}
