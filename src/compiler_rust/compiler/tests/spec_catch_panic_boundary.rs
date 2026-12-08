//! Seed panic-capture boundary behind `std.spec.expect_panic`.
//!
//! `spec_catch_panic(block)` calls `block()`; a `panic(...)` inside it becomes
//! the returned message, no panic returns None, and every other error still
//! propagates so a typo inside the block cannot read as "panicked".
use simple_compiler::interpreter;
use std::collections::HashSet;
use std::fs;
use tempfile::tempdir;

fn run_program(main: &str) -> Result<i32, String> {
    let dir = tempdir().unwrap();
    let pkg = dir.path().join("src").join("pkg");
    fs::create_dir_all(&pkg).unwrap();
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
fn panic_inside_block_returns_its_message() {
    let main = "fn main() -> i64:\n    val m = spec_catch_panic(fn(): panic(\"capacity exceeded\"))\n    if (m ?? \"\") == \"capacity exceeded\": 7 else: 1\n";
    assert_eq!(run_program(main), Ok(7));
}

#[test]
fn completed_block_returns_none() {
    let main = "fn main() -> i64:\n    val m = spec_catch_panic(fn(): 1 + 1)\n    if m.is_none(): 7 else: 1\n";
    assert_eq!(run_program(main), Ok(7));
}

#[test]
fn panic_from_a_nested_call_is_caught_and_execution_continues() {
    let main = "fn inner(n: i64) -> i64:\n    if n > 2:\n        panic(\"too deep: {n}\")\n    inner(n + 1)\n\nfn plain(n: i64) -> i64:\n    n + 1\n\nfn main() -> i64:\n    val m = spec_catch_panic(fn(): inner(0))\n    val again = spec_catch_panic(fn(): inner(0))\n    val after = plain(5)\n    if (m ?? \"\") == \"too deep: 3\" and (again ?? \"\") == \"too deep: 3\" and after == 6: 7 else: 1\n";
    assert_eq!(run_program(main), Ok(7));
}

#[test]
fn bare_panic_reads_as_panic() {
    let main = "fn main() -> i64:\n    val m = spec_catch_panic(fn(): panic())\n    if (m ?? \"\") == \"panic\": 7 else: 1\n";
    assert_eq!(run_program(main), Ok(7));
}

#[test]
fn non_panic_error_is_not_swallowed() {
    let main = "fn main() -> i64:\n    val m = spec_catch_panic(fn(): no_such_function_here())\n    7\n";
    let result = run_program(main);
    assert!(result.is_err(), "undefined call inside the block must propagate, got {result:?}");
}

#[test]
fn side_effects_before_the_panic_are_kept() {
    let main = "class Box:\n    n: i64\n\nfn main() -> i64:\n    val b = Box(n: 0)\n    val m = spec_catch_panic(fn():\n        b.n = 5\n        panic(\"stop\")\n    )\n    if (m ?? \"\") == \"stop\": b.n + 2 else: 1\n";
    assert_eq!(run_program(main), Ok(7));
}

#[test]
fn panic_while_binding_an_argument_is_caught() {
    // `name_callee` prefixes argument-binding errors with
    // "in call to `take` ...: panic: ..."; the boundary matches on the PANIC
    // code, so the original message still comes back.
    let main = "fn make_key() -> i64:\n    panic(\"bad key\")\n    0\n\nfn take(k: i64) -> i64:\n    k\n\nfn main() -> i64:\n    val m = spec_catch_panic(fn(): take(make_key()))\n    if (m ?? \"\") == \"bad key\": 7 else: 1\n";
    assert_eq!(run_program(main), Ok(7));
}

#[test]
fn panic_in_a_method_argument_is_caught() {
    let main = "class Store:\n    n: i64\n\n    me insert(k: i64):\n        self.n = self.n + k\n\nfn make_key() -> i64:\n    panic(\"no key\")\n    0\n\nfn main() -> i64:\n    val s = Store(n: 0)\n    val m = spec_catch_panic(fn(): s.insert(make_key()))\n    if (m ?? \"\") == \"no key\" and s.n == 0: 7 else: 1\n";
    assert_eq!(run_program(main), Ok(7));
}

#[test]
fn assertion_failure_is_not_a_panic() {
    let main = "fn check(n: i64) -> i64:\n    assert n > 0, \"n must be positive\"\n    n\n\nfn main() -> i64:\n    val m = spec_catch_panic(fn(): check(0))\n    7\n";
    let result = run_program(main);
    assert!(result.is_err(), "an assert failure must propagate, got {result:?}");
}

#[test]
fn error_text_that_starts_with_panic_is_not_a_panic() {
    let main = "fn check(n: i64) -> i64:\n    assert n > 0, \"panic: fake\"\n    n\n\nfn main() -> i64:\n    val m = spec_catch_panic(fn(): check(0))\n    7\n";
    let result = run_program(main);
    assert!(result.is_err(), "only a real panic is caught, got {result:?}");
}

#[test]
fn isolated_worker_thread_panic_is_caught_by_spec_catch_panic() {
    let main = "extern fn rt_thread_spawn_isolated(closure: Any, data: Any) -> i64
extern fn rt_thread_join(handle: i64) -> Any
extern fn rt_thread_free(handle: i64)

class Cell:
    v: i64
    me complete(x: i64):
        self.v = x

fn panicking_worker() -> i64:
    panic(\"worker boom\")
    0

fn publish(f: fn() -> i64, cell: Cell) -> i64:
    cell.complete(f())
    1

fn main() -> i64:
    val cell = Cell(v: 0)
    val m = spec_catch_panic(fn():
        val h = rt_thread_spawn_isolated(\\d: publish(panicking_worker, cell), nil)
        val res = rt_thread_join(h)
        rt_thread_free(h)
        res
    )
    if (m ?? \"\") == \"worker boom\": 7 else: 1
";
    assert_eq!(run_program(main), Ok(7));
}
